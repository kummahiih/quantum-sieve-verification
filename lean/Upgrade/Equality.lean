import Upgrade.Bands

/-! Saturation at the three-band lower bound in Theorem 2. -/

noncomputable section
namespace QS.Bands

open scoped InnerProductSpace ComplexConjugate
open Submodule Module SupportPrice SupportFourier

variable {L w A B : ℕ} {U V : ℤ → ℂ}

def D (L w : ℕ) (f : ℕ → ℂ) : Submodule ℂ (Blocks L) :=
  span ℂ (Set.range (band L w f))

theorem dimension (hL : 0 < L) (hw : w ≤ L) (f : ℕ → ℂ)
    (nz : ∀ t, t < L → f t ≠ 0) : finrank ℂ (D L w f) = w := by
  rw [D, finrank_span_eq_card (band_independent hL hw f nz), Fintype.card_fin]

/-- At saturation an orthogonal third band is fixed by the first two. -/
theorem complement (sat : L = 3*w) {P Q R : Submodule ℂ (Blocks L)}
    (p : finrank ℂ P = w) (q : finrank ℂ Q = w) (r : finrank ℂ R = w)
    (pq : P ⟂ Q) (pr : P ⟂ R) (qr : Q ⟂ R) : R = (P ⊔ Q)ᗮ := by
  have h : P ⊔ Q ⟂ R := sup_le pr.le qr.le
  apply eq_of_le_of_finrank_eq h.ge
  have a := finrank_sup_add_finrank_inf_eq P Q
  rw [pq.disjoint.eq_bot] at a
  simp at a
  have b := finrank_add_finrank_orthogonal (P ⊔ Q)
  rw [finrank_euclideanSpace, Fintype.card_fin] at b
  omega

/-- Multiplication by a common character shifts both descriptions of
the same vector. Comparing their full Fourier coordinates leaves only
the constant term in the quotient of the two rows. -/
theorem proportional (hL : 0 < L) (hw : 0 < w) (le : 2*w ≤ L) (f g : ℕ → ℂ)
    (nz : ∀ t, t < L → f t ≠ 0) (sub : D L w g ≤ D L w f) :
    ∃ c : ℂ, ∀ t < L, g t = c * f t := by
  let _ : NeZero L := ⟨by omega⟩
  let i : Fin w := ⟨0,hw⟩
  let j : Fin w := ⟨w-1, by omega⟩
  have rep (b : Fin w) : ∃ c : Fin w → ℂ, ∑ k, c k • band L w f k = band L w g b :=
    (mem_span_range_iff_exists_fun ℂ).mp (sub (subset_span (Set.mem_range_self b)))
  obtain ⟨c,hc⟩ := rep i
  obtain ⟨d,hd⟩ := rep j
  let low (b : Fin w) : Fin L := ⟨b.val, by omega⟩
  let high (b : Fin w) : Fin L := ⟨b.val+j.val, by dsimp [j]; omega⟩
  have shift : ∑ b, c b • band L L f (high b) =
      ∑ b, d b • band L L f (low b) := by
    have rhs : (fun b => band L L f (low b)) = band L w f := rfl
    change _ = ∑ b, d b • (fun b => band L L f (low b)) b
    rw [rhs, hd]
    apply PiLp.ext
    intro t
    have h := congrArg (fun v : Blocks L => v t) hc
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at h ⊢
    let a := chi L (30*(j.val : ℤ)*t.val)
    have hz : chi L 0 = 1 := (circle L hL).zero
    have hi : band L w g i t = g t := by
      change g t * chi L (30*(0 : ℤ)*t.val) = _
      simp [hz]
    rw [hi] at h
    change _ = g t * a
    rw [← h, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    change c b * (f t * chi L (30*((↑(b.val+j.val) : ℤ))*t.val)) =
      c b * (f t * chi L (30*(b.val : ℤ)*t.val)) * a
    rw [Nat.cast_add, show 30*((b.val : ℤ)+j.val)*t.val =
      30*(b.val : ℤ)*t.val + 30*(j.val : ℤ)*t.val by ring]
    have add (x y : ℤ) : chi L (x+y) = chi L x * chi L y := (circle L hL).add x y
    rw [add]
    unfold a
    ring
  have li := band_independent hL le_rfl f nz
  have top := li.span_eq_top_of_card_eq_finrank (by simp [Blocks])
  let e := Basis.mk li top.ge
  have coord (x y : Fin L) : e.coord x (band L L f y) = if y = x then 1 else 0 := by
    have he : e y = band L L f y := Basis.mk_apply _ _ _
    rw [← he, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  have zero (b : Fin w) (hb : b ≠ i) : c b = 0 := by
    have eq := congrArg (e.coord (high b)) shift
    simp only [map_sum, map_smul, smul_eq_mul, coord] at eq
    have ne (a : Fin w) : low a ≠ high b := by
      intro h
      have := congrArg Fin.val h
      dsimp [low, high, j] at this
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      omega
    have inj (a : Fin w) : high a = high b ↔ a = b := by
      rw [Fin.ext_iff]
      simp [high, Fin.ext_iff]
    simpa [ne, inj] using eq
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun b _ hb => by rw [zero b hb, zero_smul])] at hc
  refine ⟨c i, fun t ht => ?_⟩
  have e0 := congrArg (fun v : Blocks L => v ⟨t,ht⟩) hc.symm
  have hz : chi L 0 = 1 := (circle L hL).zero
  change g t * chi L (30*(0 : ℤ)*t) = c i * (f t * chi L (30*(0 : ℤ)*t)) at e0
  simpa [hz] using e0

/-- If two consecutive lifts of a full row have the same band, the
row is an eigenvector of block translation on the entire integer lift. -/
theorem row_step (hL : 0 < L) (sat : L = 3*w) (F : ℤ → ℂ) (r : ℤ)
    (per : Periodic L F) (nz : ∀ t, t < L → row F r t ≠ 0)
    (full : F (r+30) ≠ 0) (eq : D L w (row F (r+30)) = D L w (row F r)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ x : ℤ, x%30 = r%30 → F (x+30) = a * F x := by
  obtain ⟨a,step⟩ := proportional hL (by omega : 0 < w) (by omega) _ _ nz eq.le
  refine ⟨a, ?_, ?_⟩
  · intro h
    have := step 0 hL
    simp [row, h, full] at this
  · intro x hx
    let i := (x-r)/30
    let t := (i % (L : ℤ)).toNat
    let k := i / (L : ℤ)
    have hm := Int.emod_nonneg i (show (L : ℤ) ≠ 0 by omega)
    have hl := Int.emod_lt_of_pos i (show 0 < (L : ℤ) by omega)
    have ht : (t : ℤ) = i % (L : ℤ) := Int.toNat_of_nonneg hm
    have e : x = 30*(t : ℤ)+r+k*(30*L : ℕ) := by
      have ei : 30*i = x-r := by unfold i; omega
      have ek : (t : ℤ) + k*L = i := ht ▸ Int.emod_add_ediv_mul i L
      push_cast
      rw [show k*(30*(L : ℤ)) = 30*(k*L) by ring]
      omega
    rw [e, add_right_comm _ _ (30 : ℤ), per, per,
      show 30*(t : ℤ)+r+30 = 30*t+(r+30) by omega]
    exact step t (by omega)

theorem scale_space (f g : ℕ → ℂ) (c : ℂ) (step : ∀ t : ℕ, g t = c * f t) :
    D L w g ≤ D L w f := by
  apply span_le.mpr
  rintro _ ⟨b,rfl⟩
  have eq : band L w g b = c • band L w f b := by
    apply PiLp.ext
    intro t
    change g t * _ = c * (f t * _)
    rw [step, mul_assoc]
  rw [eq]
  exact Submodule.smul_mem _ _ (subset_span (Set.mem_range_self b))

theorem equal_lifts {r : ℤ} {F : ℤ → ℂ} {a : ℂ}
    (na : a ≠ 0) (step : ∀ x : ℤ, x%30 = r%30 → F (x+30) = a * F x)
    (y : ℤ) (hy : y%30 = r%30) : D L w (row F y) = D L w (row F r) := by
  have hop (x : ℤ) (hx : x%30 = r%30) : D L w (row F (x+30)) = D L w (row F x) := by
    have h (t : ℕ) : row F (x+30) t = a * row F x t := by
      unfold row
      rw [← add_assoc, step _ (by omega)]
    exact le_antisymm (scale_space _ _ a h) (scale_space _ _ a⁻¹
        (fun t => by rw [h, inv_mul_cancel_left₀ na]))
  suffices ∀ i : ℤ, D L w (row F (r+30*i)) = D L w (row F r) by
    simpa only [show r+30*((y-r)/30) = y by omega] using this ((y-r)/30)
  intro i
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show r+30*((n : ℤ)+1) = r+30*n+30 by omega, hop _ (by omega)]
    exact ih
  | pred n ih =>
    rw [← hop (r+30*(-(n : ℤ)-1)) (by omega),
        show r+30*(-(n : ℤ)-1)+30 = r+30*(-(n : ℤ)) by omega]
    exact ih

set_option maxHeartbeats 300000 in
/-- All occupied rows have a common block ratio on the first word,
and a separate ratio on each residue of the second word. -/
theorem saturation (hL : 0 < L) (hA : 10 ≤ A) (sat : L = 3*(2*B+1))
    (t : Tests (circle L hL) A B U V)
    (u : ∀ x, x%6 = 3 → U x ≠ 0)
    (v : ∀ x, (x%30 = 5 ∨ x%30 = 25) → V x ≠ 0) :
    ∃ a b c : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      (∀ x : ℤ, U (x+30) = a * U x) ∧
      (∀ x : ℤ, x%30 = 5 → V (x+30) = b * V x) ∧
      (∀ x : ℤ, x%30 = 25 → V (x+30) = c * V x) := by
  let w := 2*B+1
  let P (r : ℤ) := D L w (row U r)
  let Q (s : ℤ) := D L w (row V s)
  have size : L = 3*w := sat
  have dimP (r : ℤ) (hr : r%6 = 3) : finrank ℂ (P r) = w :=
    dimension hL (by omega) _ (fun i _ => u _ (by omega))
  have dimQ (s : ℤ) (hs : s%30 = 5 ∨ s%30 = 25) : finrank ℂ (Q s) = w :=
    dimension hL (by omega) _ (fun i _ => v _ (by omega))
  have mix (r s : ℤ) (hr : r%6 = 3) (hs : s%30 = 5 ∨ s%30 = 25)
      (lo : -20 ≤ s-r) (hi : s-r ≤ 20) : Q s ⟂ P r := by
    apply isOrtho_span.mpr
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact isolated_pair (B := B) hL U V t.leftPeriod t.rightPeriod r s (by
      intro x ux vy
      exact five_unique U V (s-r) t.leftMask t.rightMask x r ux vy (u _ hr)
        (by rw [add_sub_cancel]; exact v _ hs)) (fun d => t.mixed _ d (by omega) (by omega)) i j
  have self (r s : ℤ) (hr : r%30 = 5 ∨ r%30 = 25) (hs : s%30 = 5 ∨ s%30 = 25)
      (ne : r%30 ≠ s%30) (lo : -20 ≤ s-r) (hi : s-r ≤ 20) : Q s ⟂ Q r := by
    apply isOrtho_span.mpr
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact isolated_pair (B := B) hL V V t.rightPeriod t.rightPeriod r s (by
      intro x vx vy
      have hx := t.rightMask _ vx
      have hy := t.rightMask _ vy
      have em : (x+(s-r))%30 = (x%30 + (s%30-r%30)) % 30 := by
        rw [Int.add_emod, Int.sub_emod s r, Int.add_emod_emod]
      rw [em] at hy
      rcases hr with hr|hr <;> rcases hs with hs|hs <;>
        rcases hx with hx|hx <;> simp [hr,hs,hx] at ne hy ⊢) (by
        intro d dl dh
        exact (SupportGram.off_shift _ _ _ U V bar.zero t.leftMask t.rightMask
          (s-r) d (by omega) (by omega) (by omega)
          (t.matchDiag (s-r) d (by omega) (by omega) dl dh)).2) i j
  have pair (r s y : ℤ) (hr : r%6 = 3) (hs : s%30 = 5 ∨ s%30 = 25)
      (hy : y%30 = 5 ∨ y%30 = 25) (ne : s%30 ≠ y%30)
      (h₁ : -20 ≤ s-r ∧ s-r ≤ 20) (h₂ : -20 ≤ y-r ∧ y-r ≤ 20)
      (h₃ : -20 ≤ s-y ∧ s-y ≤ 20) : Q y = (P r ⊔ Q s)ᗮ :=
    complement size (dimP _ hr) (dimQ _ hs) (dimQ _ hy)
      (mix r s hr hs h₁.1 h₁.2).symm (mix r y hr hy h₂.1 h₂.2).symm
      (self y s hy hs ne.symm h₃.1 h₃.2)
  have q5 : Q 35 = Q 5 :=
    (pair 21 25 35 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans
    (pair 21 25 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).symm
  have q25 : Q 25 = Q (-5) :=
    (pair 9 5 25 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans
    (pair 9 5 (-5) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).symm
  obtain ⟨b, nb, hb⟩ := row_step hL size V 5 t.rightPeriod
    (fun i _ => v _ (by clear * - i; omega)) (v _ (by decide)) (by rw [show (5:ℤ)+30 = 35 by decide]; exact q5)
  obtain ⟨c, nc, hc⟩ := row_step hL size V (-5) t.rightPeriod
    (fun i _ => v _ (by clear * - i; omega)) (v _ (by decide)) (by rw [show (-5:ℤ)+30 = 25 by decide]; exact q25)
  have allU (r : ℤ) (hr : r%6 = 3) : P r = (Q 5 ⊔ Q 25)ᗮ := by
    apply complement size (dimQ 5 (by decide)) (dimQ 25 (by decide)) (dimP _ hr)
      (self 25 5 (by decide) (by decide) (by decide) (by decide) (by decide))
    · let y := r + 15 - ((r+15-5)%30)
      have hy : y%30 = 5 := by unfold y; omega
      have eq : Q y = Q 5 := equal_lifts nb hb y hy
      rw [← eq]
      exact mix _ _ hr (.inl hy) (by unfold y; omega) (by unfold y; omega)
    · let y := r + 15 - ((r+15-25)%30)
      have hy : y%30 = 25 := by unfold y; omega
      have eq : Q y = Q 25 := (equal_lifts nc hc y (by omega)).trans q25.symm
      rw [← eq]
      exact mix _ _ hr (.inr hy) (by unfold y; omega) (by unfold y; omega)
  obtain ⟨a, na, ha⟩ := row_step hL size U 3 t.leftPeriod
    (fun i _ => u _ (by omega)) (u _ (by decide))
    (by rw [show (3:ℤ)+30 = 33 by decide]; exact (allU 33 (by decide)).trans (allU 3 (by decide)).symm)
  refine ⟨a,b,c,na,nb,nc,?_,fun x h => hb x (by omega),fun x h => hc x (by omega)⟩
  intro x
  by_cases hx : x%6 = 3
  · have eq := (allU x hx).trans (allU 3 (by decide)).symm
    obtain ⟨k, hk⟩ := proportional hL (by omega : 0 < w) (by omega) (row U 3)
      (row U x) (fun i _ => u _ (by omega)) eq.le
    have h0 : U x = k * U 3 := by simpa [row] using hk 0 hL
    have h1 : U (30+x) = k * U (3+30) := by
      simpa [row, show (30 : ℤ)+3 = 3+30 by decide] using hk 1 (by omega)
    rw [add_comm x, h1, ha _ rfl, h0]
    ring
  · have z : U x = 0 := Classical.byContradiction fun h => hx (t.leftMask _ h)
    have z' : U (x+30) = 0 := Classical.byContradiction fun h => by have := t.leftMask _ h; omega
    simp [z,z']



private lemma common_eigen {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y z w : E) (a : ℂ) (hx : x = a • y)
    (xx : ⟪x,x⟫_ℂ = ⟪z,z⟫_ℂ) (yy : ⟪y,y⟫_ℂ = ⟪w,w⟫_ℂ)
    (xy : ⟪x,y⟫_ℂ = ⟪z,w⟫_ℂ) (yx : ⟪y,x⟫_ℂ = ⟪w,z⟫_ℂ) :
    z = a • w := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have eq : ⟪z-a • w,z-a • w⟫_ℂ = ⟪x-a • y,x-a • y⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      xx, yy, xy, yx]
  rw [eq, hx, sub_self, inner_zero_left]

/-- At lag 30 the two V images must satisfy the same linear relation
as the two U images. The lag-2 comparison forbids this. -/
theorem exclude_shift (hL : 0 < L) (hA : 15 ≤ A)
    (t : Tests (circle L hL) A B U V)
    (u : U 3 ≠ 0) (v : V 5 ≠ 0) (a b : ℂ)
    (ha : ∀ x : ℤ, U (x+30) = a * U x)
    (hb : ∀ x : ℤ, x%30 = 5 → V (x+30) = b * V x) : False := by
  let i : Weyl.Label A B := ⟨-15,0,by omega,by omega⟩
  let j : Weyl.Label A B := ⟨15,0,by omega,by omega⟩
  let err := fun F (p : Weyl.Label A B) => Weyl.error (circle L hL) F p
  have left (F : ℤ → ℂ) (k : Fin (30*L)) : err F i k = F (k.val+15) := by
    change F ((k.val : ℤ)-(-15)) * (circle L hL).χ (0 * _) = _
    rw [zero_mul, (circle L hL).zero, mul_one, sub_neg_eq_add]
  have right (F : ℤ → ℂ) (k : Fin (30*L)) : err F j k = F ((k.val : ℤ)-15) := by
    change F ((k.val : ℤ)-15) * (circle L hL).χ (0 * _) = _
    rw [zero_mul, (circle L hL).zero, mul_one]
  have shift : err U i = a • err U j := by
    apply PiLp.ext
    intro k
    rw [PiLp.smul_apply, smul_eq_mul, left, right, show (k.val : ℤ)+15 = k.val-15+30 by omega, ha]
  have kl := (Weyl.kl_iff_recovery _).mpr (Weyl.tests_recovery (circle L hL) (fun _ => rfl) t)
  have both : err V i = a • err V j := common_eigen _ _ _ _ a shift
    (kl i i).2 (kl j j).2 (kl i j).2 (kl j i).2
  have same : b = a := by
    let k : Fin (30*L) := ⟨20,by omega⟩
    have e := congrArg (fun w : Weyl.Register L => w k) both
    dsimp only at e
    rw [PiLp.smul_apply, smul_eq_mul, left, right] at e
    change V (5+30) = a * V 5 at e
    rw [hb 5 (by decide)] at e
    exact mul_right_cancel₀ v e
  subst b
  have prop (n : ℕ) : V 5 * row U 3 n = U 3 * row V 5 n := by
    induction n with
    | zero => simp [row, mul_comm]
    | succ n ih =>
      unfold row at ih ⊢
      rw [show 30*((n.succ : ℕ) : ℤ)+3 = 30*n+3+30 by omega,
          show 30*((n.succ : ℕ) : ℤ)+5 = 30*n+5+30 by omega, ha, hb _ (by omega)]
      rw [mul_left_comm, ih, mul_left_comm]
  let z : Fin (2*B+1) := ⟨0,by omega⟩
  have pair := isolated_pair (B:=B) hL U V t.leftPeriod t.rightPeriod 3 5
    (by intro x ux vy; have := t.leftMask _ ux; have := t.rightMask _ vy; omega)
    (fun d => t.mixed _ d (by omega) (by omega)) z z
  let f := band L (2*B+1) (row U 3) z
  let g := band L (2*B+1) (row V 5) z
  have rel : V 5 • f = U 3 • g := by
    apply PiLp.ext
    intro k
    change V 5 * (row U 3 k * _) = U 3 * (row V 5 k * _)
    rw [← mul_assoc, prop, mul_assoc]
  have eq : ⟪V 5 • f,V 5 • f⟫_ℂ = 0 := by
    conv_lhs => lhs; rw [rel]
    rw [inner_smul_left, inner_smul_right, show ⟪g,f⟫_ℂ = 0 from pair, mul_zero, mul_zero]
  have fz := (smul_eq_zero.mp (inner_self_eq_zero.mp eq)).resolve_left v
  have at0 := congrArg (fun p : Blocks L => p ⟨0,hL⟩) fz
  change row U 3 0 * chi L _ = 0 at at0
  exact u (by simpa [row] using (mul_eq_zero.mp at0).resolve_right (chi_nonzero _ _))


end QS.Bands

namespace QS

open SupportPrice

/-- At the three-band length the extra lag 30 excludes every full pair
at position radius at least 15. -/
theorem full_exclusion {L A B : ℕ} {U V : ℤ → ℂ}
    (hL : 0 < L) (hA : 15 ≤ A) (sat : L = 3*(2*B+1))
    (t : Tests (circle L hL) A B U V)
    (u : ∀ x, x%6 = 3 → U x ≠ 0)
    (v : ∀ x, (x%30 = 5 ∨ x%30 = 25) → V x ≠ 0) : False := by
  obtain ⟨a,b,c,_,_,_,ha,hb,_⟩ := Bands.saturation hL (by omega) sat t u v
  exact Bands.exclude_shift hL hA t (u 3 (by decide)) (v 5 (by decide)) a b ha hb

end QS
end
