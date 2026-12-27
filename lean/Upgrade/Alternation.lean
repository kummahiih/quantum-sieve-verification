import Upgrade.Circle
import LatticeFiltration.SupportAlternation
import LatticeFiltration.SupportPrice

/-!
The short-register necessity in Theorem 5 and all three lower bounds
of Theorem 6. The proof constructs a lift from a normalized word, removes
vacancies from the moment equations and signs each angular cut on that lift.
-/
namespace QS.Alternation

open SupportAlternation SupportFourier

section Finite

open Lean.Grind
variable {F : Type} [Lean.Grind.Field F]

/-- Occupied sites on the lift (x,x+n]. -/
def samples (P : Int → Prop) [DecidablePred P] (x : Nat) : Nat → List Int
  | 0 => []
  | n+1 => samples P x n ++ if P (x + (n+1 : Nat) : Nat) then [↑(x+(n+1))] else []

theorem sample_mem (P : Int → Prop) [DecidablePred P] (x n : Nat)
    {i : Int} (hi : i ∈ samples P x n) : x < i ∧ i ≤ (x+n : Nat) ∧ P i := by
  induction n with
  | zero => simp [samples] at hi
  | succ n ih =>
    rw [samples] at hi
    rcases List.mem_append.mp hi with h | h
    · obtain ⟨hl,hu,hp⟩ := ih h
      exact ⟨hl, by omega, hp⟩
    · split at h
      · simp only [List.mem_singleton] at h
        subst i
        exact ⟨by omega, by omega, by assumption⟩
      · contradiction

theorem sample_order (P : Int → Prop) [DecidablePred P] (x n : Nat) :
    (samples P x n).Pairwise (· < ·) := by
  induction n with
  | zero => simp [samples]
  | succ n ih =>
    rw [samples]
    split
    · refine List.pairwise_append.mpr ⟨ih, by simp, ?_⟩
      intro i hi j hj
      have := sample_mem P x n hi
      simp only [List.mem_singleton] at hj
      omega
    · simpa

theorem append_sum (xs ys : List F) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp [Lean.Grind.AddCommMonoid.zero_add]
  | cons x xs ih => simp [ih, Lean.Grind.AddCommMonoid.add_assoc]

theorem sample_sum (P : Int → Prop) [DecidablePred P] (x n : Nat) (f : Int → F)
    (off : ∀ i, ¬ P i → f i = 0) :
    ((samples P x n).map f).sum = total n (fun i => f ((x+1+i : Nat) : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [samples, List.map_append, append_sum, total, ih,
      show x+1+n = x+(n+1) by omega]
    split
    · simp [Lean.Grind.AddCommMonoid.add_zero]
    · rename_i h
      rw [off _ h]
      rfl

theorem total_rot (N a : Nat) (f : Nat → F) (per : ∀ i, f (N+i) = f i) :
    total N (fun i => f (a+i)) = total N f := by
  have e := total_add a N f
  rw [Nat.add_comm a, total_add,
    show (fun i => f (N+i)) = f from funext per, Lean.Grind.AddCommMonoid.add_comm] at e
  grind

/-- The selected list, with its endpoints, contains only occupied
sites and is strictly ordered. Its weighted sum is over a complete turn. -/
theorem full_turn (N x : Nat) (hN : 0 < N) (P : Int → Prop)
    (hx : P x) (hz : P ((x : Int)+N)) :
    ∃ ys : List Int,
      (∀ i ∈ (x : Int) :: (ys ++ [(x : Int)+N]), P i) ∧
      ((x : Int) :: (ys ++ [(x : Int)+N])).Pairwise (· < ·) ∧
      (∀ i ∈ ys ++ [(x : Int)+N], (x : Int) < i ∧ i ≤ (x : Int)+N) ∧
      ∀ f : Int → F, (∀ i, ¬ P i → f i = 0) → (∀ i : Nat, f (N+i : Nat) = f i) →
        ((ys ++ [(x : Int)+N]).map f).sum = total N (fun i => f i) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have he : samples P x (n+1) = samples P x n ++ [(x : Int)+(n+1 : Nat)] := by
    rw [samples, Int.natCast_add, ite_eq_left hz]
  refine ⟨samples P x n, ?_⟩
  rw [← he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | mem
    · exact hx
    · exact (sample_mem _ _ _ mem).2.2
  · exact List.pairwise_cons.mpr ⟨fun i hi => (sample_mem _ _ _ hi).1,
      sample_order _ _ _⟩
  · intro i hi
    have := sample_mem _ _ _ hi
    omega
  · intro f off per
    rw [sample_sum _ _ _ _ off]
    exact total_rot _ _ (fun i => f i) per

/-- Comparison sums make the signed moments vanish in a rotated turn. -/
theorem signed_moments (N B : Nat) (ω : F) (star : F → F) (U V h : Int → F)
    (perU : ∀ i k : Int, U (i+k*N) = U i)
    (perV : ∀ i k : Int, V (i+k*N) = V i)
    (order : ω ^ N = 1) (square : ∀ i : Int, h i * h i = ω ^ i)
    (diag : ∀ d : Int, -2*B ≤ d → d ≤ 2*B →
      cross N ω star U U 0 d = cross N ω star V V 0 d)
    (xs : List Int)
    (turn : ∀ f : Int → F, (∀ i, ¬ (U i ≠ 0 ∨ V i ≠ 0) → f i = 0) →
      (∀ i : Nat, f (N+i : Nat) = f i) →
      (xs.map f).sum = total N (fun i => f i)) :
    Moments (fun i => V i * star (V i) - U i * star (U i)) h xs (2*B+1) := by
  intro d lo hi
  unfold weighted
  rw [turn]
  · have eq := diag d (by omega) (by omega)
    rw [← Lean.Grind.AddCommGroup.sub_eq_zero_iff.mpr eq.symm]
    unfold cross
    generalize N = n
    induction n with
    | zero => simp [total]; grind
    | succ n ih =>
      rw [total, total, total, ih, Int.add_zero]
      dsimp only
      rw [square, Lean.Grind.Field.zpow_natCast, SupportFourier.phase]
      grind
  · intro i hi
    have hu : U i = 0 := Classical.byContradiction fun hu => hi (.inl hu)
    have hv : V i = 0 := Classical.byContradiction fun hv => hi (.inr hv)
    dsimp only
    rw [hu, hv]
    grind
  · intro i
    have eq : ((N+i : Nat) : Int) = (i : Int) + 1*N := by omega
    dsimp only
    rw [square, square, Lean.Grind.Field.zpow_natCast, Lean.Grind.Field.zpow_natCast, Lean.Grind.Semiring.pow_add,
      order, Lean.Grind.Semiring.one_mul, eq, perV, perU]

/-- Local analytic data. The concrete instance below is constructed for
every positive circumference. -/
structure Angular (N : Nat) (ω : F) (star : F → F) where
  p : Positive F
  h : Int → F
  a : Int → F
  b : Int → F
  order : ω ^ N = 1
  primitive : distinctPowers N ω
  starzero : ∀ z, star z = 0 ↔ z = 0
  modpos : ∀ z, z ≠ 0 → p.mem (z * star z)
  square : ∀ i : Int, h i * h i = ω ^ i
  sines : ∀ i c : Int, -(N : Int) < i-c → i-c < (N : Int) →
    p.mem (signed (decide (i < c)) (factor h a b i c))

/-- The selected sites are x and the entries of ys. The last endpoint
is a second copy of x. The label is true on U and false on V. -/
def Selection (A B N : Nat) (U V : Int → F) (s : Int → Bool) : Prop :=
  ∃ (x : Int) (ys : List Int),
    V x ≠ 0 ∧
    (∀ i ∈ x :: (ys ++ [x+N]), U i ≠ 0 ∨ V i ≠ 0) ∧
    (x :: (ys ++ [x+N])).Pairwise (fun i j => i < j ∧ (s i ≠ s j → 2*A < j-i)) ∧
    ys.length + 1 = 2*(2*B+1) ∧
    Alternates s false (ys ++ [x+N]) ∧ Gaps A x (ys ++ [x+N])

theorem select_of_tests {M L A B : Nat} {ω : F} {star : F → F}
    (angles : Angular (M*L) ω star) (mpos : 0 < M) (lpos : 0 < L)
    (short : L < 2*(2*B+1)) (U V : Int → F) (s : Int → Bool)
    (perU : ∀ i k : Int, U (i+k*(M*L : Nat)) = U i)
    (perV : ∀ i k : Int, V (i+k*(M*L : Nat)) = V i)
    (labU : ∀ i, U i ≠ 0 → s i = true)
    (labV : ∀ i, V i ≠ 0 → s i = false)
    (unique : ∀ j : Int, -2*A ≤ j → j ≤ 2*A → uniqueCross M U V j)
    (norm : cross (M*L) ω star U U 0 0 = 1)
    (mixed : ∀ j d : Int, -2*A ≤ j → j ≤ 2*A → -2*B ≤ d → d ≤ 2*B →
      cross (M*L) ω star U V j d = 0)
    (diag : ∀ d : Int, -2*B ≤ d → d ≤ 2*B →
      cross (M*L) ω star U U 0 d = cross (M*L) ω star V V 0 d) :
    Selection A B (M*L) U V s := by
  let N := M*L
  have pos : 0 < N := Nat.mul_pos mpos lpos
  have occupied : ∃ x : Nat, V x ≠ 0 := by
    apply Classical.byContradiction
    intro absent
    have zero : cross (M*L) ω star V V 0 0 = 0 := by
      apply total_zero
      intro x _
      have vx : V x = 0 := Classical.byContradiction (fun h => absent ⟨x,h⟩)
      rw [vx, Lean.Grind.Semiring.zero_mul, Lean.Grind.Semiring.zero_mul]
    exact Lean.Grind.Field.zero_ne_one (zero.symm.trans ((diag 0 (by omega) (by omega)).symm.trans norm))
  obtain ⟨x, vx⟩ := occupied
  have vz : V ((x : Int)+N) ≠ 0 := by
    rw [show (x : Int)+N = x + 1*(M*L : Nat) by unfold N; omega, perV]
    exact vx
  obtain ⟨xs, occ, ord, interval, turn⟩ := full_turn (F := F) N x pos
    (fun i => U i ≠ 0 ∨ V i ≠ 0) (.inr vx) (.inr vz)
  have sep (i j : Int) (ui : U i ≠ 0) (vj : V j ≠ 0)
      (lo : -2*A ≤ j-i) (hi : j-i ≤ 2*A) : False := by
    have no := short_cross M L B ω star U V (j-i) mpos short angles.primitive
      angles.starzero (unique (j-i) lo hi) (fun d => mixed (j-i) d lo hi)
    have e := SupportPrice.lift_pair N pos U V perU perV (j-i) no i ui
    rw [show i+(j-i) = j by omega] at e
    exact vj e
  have spaced : ((x : Int) :: (xs ++ [(x : Int)+N])).Pairwise
      (fun i j => i < j ∧ (s i ≠ s j → 2*A < j-i)) := by
    apply ord.imp_of_mem
    intro i j hi hj lt
    refine ⟨lt, ?_⟩
    intro ne
    by_cases close : 2*A < j-i
    · exact close
    rcases occ i hi with ui | vi <;> rcases occ j hj with uj | vj
    · exact (ne ((labU i ui).trans (labU j uj).symm)).elim
    · exact (sep i j ui vj (by omega) (by omega)).elim
    · exact (sep j i uj vi (by omega) (by omega)).elim
    · exact (ne ((labV i vi).trans (labV j vj).symm)).elim
  have mom := signed_moments N B ω star U V angles.h perU perV angles.order
    angles.square diag _ turn
  have enough := changes_of_moments angles.p s _ _ angles.a angles.b xs ((x : Int)+N)
    (2*B+1) ord.tail (by
      intro i _ h
      have e := angles.square i
      rw [h, Lean.Grind.Semiring.zero_mul] at e
      exact power_ne_zero _ angles.primitive.1 i e.symm) (by
      intro i hi
      rw [labV _ vz]
      rcases occ i (List.mem_cons_of_mem _ hi) with ui | vi
      · have hv : V i = 0 := Classical.byContradiction fun vi =>
          Bool.noConfusion ((labU i ui).symm.trans (labV i vi))
        rw [labU _ ui]
        simp [signed, hv, Lean.Grind.Semiring.zero_mul]
        have e : -(0 - U i * star (U i)) = U i * star (U i) := by grind
        rw [e]
        exact angles.modpos _ ui
      · have hu : U i = 0 := Classical.byContradiction fun ui =>
          Bool.noConfusion ((labU i ui).symm.trans (labV i vi))
        rw [labV _ vi]
        simp [signed, hu, Lean.Grind.Semiring.zero_mul]
        have e : V i * star (V i) - 0 = V i * star (V i) := by grind
        rw [e]
        exact angles.modpos _ vi)
    (by
      intro i hi c hc
      have := interval i hi
      have := interval c hc
      exact angles.sines i c (by omega) (by omega)) mom
  have same := (labV _ vz).trans (labV _ vx).symm
  rw [same] at enough
  obtain ⟨ys, sub, len, alt⟩ :=
    cyclic_selection s x ((x : Int)+N) xs (2*B+1) same (by omega) enough
  have sub' := (sub.append_right [(x : Int)+N]).cons_cons (x : Int)
  have selected := spaced.sublist sub'
  exact ⟨x, ys, vx, fun i hi => occ i (sub'.subset hi), selected, len,
    by rwa [labV _ vx] at alt, alternating_gaps (selected.imp (fun e => e.2)) alt⟩

end Finite

open SupportPrice
open Lean.Grind in
theorem optional_chain {F : Type} [Lean.Grind.Field F] {r : SupportQuadrature.Ray F}
    {bar : SupportQuadrature.Conjugation r} {A B L : Nat} (γ : Circle bar L)
    (angles : Angular (30*L) (γ.χ 1) bar.map)
    (pos : 0 < L) (short : L < 2*(2*B+1))
    (U V : Int → F) (tests : Tests γ A B U V) :
    ∃ x : Int, SubsetGaps.Chain A (2*B+1) x (x+30*L) := by
  obtain ⟨x, ys, vx, occ, ord, len, alt, _⟩ :=
    select_of_tests (A := A) angles (by decide : 0 < 30) pos short U V isU
      tests.leftPeriod tests.rightPeriod
      (fun i hi => by simp [isU, tests.leftMask i hi])
      (fun i hi => v_sign (tests.rightMask i hi))
      (fun j _ _ => five_unique U V j tests.leftMask tests.rightMask)
      tests.norm tests.mixed (fun d => tests.matchDiag 0 d (by omega) (by omega))
  have vm : SubsetGaps.V x := tests.rightMask x vx
  rw [Int.natCast_mul, Int.cast_ofNat_Int] at occ ord alt
  have sites : ∀ i ∈ x :: (ys ++ [x+30*L]), Site i := by
    intro i hi
    exact (occ i hi).imp (tests.leftMask i) (tests.rightMask i)
  refine ⟨x, alternating_chain (xs := ys) vm (by unfold SubsetGaps.V at *; omega) ?_
    len (alternating_prefix _ _ _ _ alt)⟩
  exact ord.imp_of_mem fun {i j} hi hj e => ⟨sites i hi, sites j hj, e⟩

end QS.Alternation

namespace QS.Alternation

open SupportAlternation SupportFourier SupportPrice
open Complex (I)

noncomputable section

def positiveReal : Positive ℂ where
  mem z := z.im = 0 ∧ 0 < z.re
  one := by simp
  nonzero := by simp
  add := by
    rintro z w ⟨zi,zr⟩ ⟨wi,wr⟩
    exact ⟨by simp [zi, wi], add_pos zr wr⟩
  mul := by
    rintro z w ⟨zi,zr⟩ ⟨wi,wr⟩
    exact ⟨by simp [zi, wi], by simpa [zi, wi] using mul_pos zr wr⟩

def half (N : ℕ) (i : ℤ) : ℂ := QS.phase (Real.pi * i / N)
def cut (N : ℕ) (c : ℤ) : ℝ := Real.pi * (c - (1:ℝ)/2) / N
def coeffA (N : ℕ) (c : ℤ) : ℂ := -(QS.phase (-cut N c) * I / 2)
def coeffB (N : ℕ) (c : ℤ) : ℂ := QS.phase (cut N c) * I / 2

theorem factor_sin (N : ℕ) (i c : ℤ) :
    factor (half N) (coeffA N) (coeffB N) i c =
      (Real.sin (Real.pi * (i-c+(1:ℝ)/2) / N) : ℂ) := by
  let t : ℝ := Real.pi * i / N
  let u := cut N c
  rw [show (Real.pi * (i-c+(1:ℝ)/2) / N) = t-u by unfold t u cut; ring]
  change -(QS.phase (-u) * I / 2) * QS.phase t + QS.phase u * I / 2 * QS.phase t ^ (-1 : ℤ) =
    (Real.sin (t-u) : ℂ)
  rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_sub, zpow_neg_one]
  unfold QS.phase
  rw [Complex.ofReal_neg, ← Complex.exp_neg, show -((t:ℂ)-u)*I = u*I+ -(t*I) by ring,
    show ((t:ℂ)-u)*I = -u*I + t*I by ring, Complex.exp_add, Complex.exp_add]
  ring

theorem factor_sign {N : ℕ} (hN : 0 < N) (i c : ℤ)
    (lo : -(N:ℤ) < i-c) (hi : i-c < (N:ℤ)) :
    positiveReal.mem (signed (decide (i < c))
      (factor (half N) (coeffA N) (coeffB N) i c)) := by
  rw [factor_sin]
  have np : 0 < (N:ℝ) := by exact_mod_cast hN
  have lower : -(N:ℝ)+1 ≤ (i:ℝ)-c := by
    exact_mod_cast (show -(N:ℤ)+1 ≤ i-c by omega)
  have upper : (i:ℝ)-c+1 ≤ (N:ℝ) := by
    exact_mod_cast (show i-c+1 ≤ (N:ℤ) by omega)
  have pi := Real.pi_pos
  by_cases lt : i < c
  · have neg : (i:ℝ)+1 ≤ c := by exact_mod_cast (show i+1 ≤ c by omega)
    have sign := Real.sin_neg_of_neg_of_neg_pi_lt
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg pi
        (show (i:ℝ)-c+1/2 < 0 by linarith)) np)
      ((lt_div_iff₀ np).mpr (by
        rw [neg_mul, ← mul_neg]
        exact mul_lt_mul_of_pos_left (by linarith) pi))
    simpa [positiveReal, signed, lt, -Complex.ofReal_sin] using sign
  · have ge : (c:ℝ) ≤ i := by exact_mod_cast (show c ≤ i by omega)
    have sign := Real.sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos pi (show 0 < (i:ℝ)-c+1/2 by linarith)) np)
      ((div_lt_iff₀ np).mpr (mul_lt_mul_of_pos_left (by linarith) pi))
    simpa [positiveReal, signed, lt, -Complex.ofReal_sin] using sign

/-- The fundamental character on N sites, written with the same phase
as the q = 5 model. -/
def root (N : ℕ) : ℂ := QS.phase (2 * Real.pi / N)

theorem root_power {N : ℕ} (hN : 0 < N) (k : ℕ) : root N ^ k = chi N (30*k) := by
  have eq : root N = chi N 30 := by
    unfold root chi
    have pos : 0 < (N:ℝ) := by exact_mod_cast hN
    congr 1
    push_cast
    field_simp
  rw [eq]
  exact frequency (circle N hN) 30 k

theorem root_period {N : ℕ} (hN : 0 < N) : root N ^ N = 1 := by
  rw [root_power hN]
  have z : chi N 0 = 1 := (circle N hN).zero
  rw [← z, chi_primitive hN, sub_zero, Int.emod_self]

theorem root_distinct {N : ℕ} (hN : 0 < N) : distinctPowers N (root N) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  intro k hk hk' eq
  have z : chi N 0 = 1 := (circle N hN).zero
  rw [root_power hN, ← z, chi_primitive hN, sub_zero, ← Int.dvd_iff_emod_eq_zero,
    Int.mul_dvd_mul_iff_left (by decide : (30:ℤ) ≠ 0)] at eq
  have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) eq
  omega

theorem half_square (N : ℕ) (i : ℤ) : half N i * half N i = root N ^ i := by
  unfold half root QS.phase
  rw [← Complex.exp_add, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

def angles (N : ℕ) (hN : 0 < N) : Angular N (root N) bar.map where
  p := positiveReal
  h := half N
  a := coeffA N
  b := coeffB N
  order := root_period hN
  primitive := root_distinct hN
  starzero := SupportPrice.conjugate_zero bar
  modpos := by
    intro z hz
    change positiveReal.mem (z * starRingEnd ℂ z)
    rw [Complex.mul_conj]
    exact ⟨rfl, Complex.normSq_pos.mpr hz⟩
  square := half_square N
  sines := factor_sign hN

/-- Theorem 5, necessity, for arbitrary masks. It is enough that the
occupied sites admit disjoint labels and unique crossings. For prescribed
disjoint masks take s to be the indicator of the first mask. -/
theorem alternating_necessary {M L A B : ℕ} (mpos : 0 < M) (lpos : 0 < L)
    (short : L < 2*(2*B+1)) (U V : ℤ → ℂ) (s : ℤ → Bool)
    (perU : ∀ i k : ℤ, U (i+k*(M*L : ℕ)) = U i)
    (perV : ∀ i k : ℤ, V (i+k*(M*L : ℕ)) = V i)
    (labU : ∀ i, U i ≠ 0 → s i = true)
    (labV : ∀ i, V i ≠ 0 → s i = false)
    (unique : ∀ j : ℤ, -2*A ≤ j → j ≤ 2*A → uniqueCross M U V j)
    (norm : cross (M*L) (root (M*L)) bar.map U U 0 0 = 1)
    (mixed : ∀ j d : ℤ, -2*A ≤ j → j ≤ 2*A → -2*B ≤ d → d ≤ 2*B →
      cross (M*L) (root (M*L)) bar.map U V j d = 0)
    (diag : ∀ d : ℤ, -2*B ≤ d → d ≤ 2*B →
      cross (M*L) (root (M*L)) bar.map U U 0 d =
      cross (M*L) (root (M*L)) bar.map V V 0 d) :
    Selection A B (M*L) U V s :=
  select_of_tests (angles (M*L) (Nat.mul_pos mpos lpos)) mpos lpos short U V s
    perU perV labU labV unique norm mixed diag

/-- Theorem 6, all lower bounds, for the concrete complex model. -/
theorem optional_lower {A B L : ℕ} (hL : 0 < L) (U V : ℤ → ℂ)
    (tests : Tests (circle L hL) A B U V) :
    (1 ≤ A → 2*B+1 ≤ L) ∧ (7 ≤ A → 3*B+2 ≤ L) ∧ (10 ≤ A → 4*B+2 ≤ L) := by
  by_cases short : L < 2*(2*B+1)
  · have eq : (circle L hL).χ 1 = root (30*L) := by
      change chi L 1 = _
      simp [chi, root]
    have angular : Angular (30*L) ((circle L hL).χ 1) bar.map := by
      rw [eq]
      exact angles (30*L) (by omega)
    obtain ⟨x, chain⟩ := optional_chain _ angular hL short U V tests
    obtain ⟨lo, mid, hi⟩ := SubsetGaps.cycle_bounds A L x B chain
    omega
  · omega

end
end QS.Alternation
