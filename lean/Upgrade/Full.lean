import Upgrade.Circle
import Upgrade.Weyl

/-!
The two flat, full-occupancy constructions at q = 5. The proof uses
translation by one block to separate frequencies, including pairs
across a block boundary. A second translation by six sites handles
the autocorrelation of the quadratic phase.
-/

noncomputable section
namespace QS.Full
open SupportPrice SupportFourier
open scoped InnerProductSpace ComplexConjugate

variable {A B L : ℕ} {U V : ℤ → ℂ}

def Flat (U : ℤ → ℂ) : Prop :=
  ∀ x y, U x ≠ 0 → U y ≠ 0 → ‖U x‖ = ‖U y‖

def chirp (x : ℤ) := if x % 6 = 3 then chi 1 (6*(x/6)^2) else 0
def freq (A B : ℕ) (x : ℤ) : ℤ :=
  if A ≤ 4 ∨ x % 30 = 5 then 2*(B : ℤ)+1 else 4*(B : ℤ)+2
def tone (A B L : ℕ) (x : ℤ) :=
  if x % 30 = 5 ∨ x % 30 = 25 then chi L (30*freq A B x*(x/30)) else 0

lemma add_chi (hL : 0 < L) (a b : ℤ) :
    chi L (a+b) = chi L a * chi L b := (circle L hL).add _ _

lemma conj_chi (hL : 0 < L) (a : ℤ) :
    conj (chi L a) = chi L (-a) := (circle L hL).conj _

lemma norm_chi (L : ℕ) (a : ℤ) : ‖chi L a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma chirp_support (x : ℤ) : chirp x ≠ 0 ↔ x % 6 = 3 := by
  by_cases hx : x % 6 = 3 <;> simp [chirp, hx, chi_nonzero]

lemma tone_support (x : ℤ) : tone A B L x ≠ 0 ↔ x % 30 = 5 ∨ x % 30 = 25 := by
  by_cases hx : x % 30 = 5 ∨ x % 30 = 25 <;> simp [tone, hx, chi_nonzero]

lemma chirp_flat : Flat chirp := by
  intro x y hx hy
  rw [chirp_support] at hx hy
  simp [chirp, hx, hy, norm_chi]

lemma tone_flat : Flat (tone A B L) := by
  intro x y hx hy
  rw [tone_support] at hx hy
  simp only [tone, ite_eq_left hx, ite_eq_left hy, norm_chi]

lemma chirp_step (x k : ℤ) : chirp (x+k*30) = chirp x := by
  unfold chirp
  have em : (x+k*30)%6 = x%6 := by omega
  have ed : (x+k*30)/6 = x/6+k*5 := by omega
  rw [em, ed]
  split
  · apply (chi_primitive (L:=1) (by decide) _ _).mpr
    apply Int.emod_eq_zero_of_dvd
    exact ⟨2*(x/6)*k+5*k^2, by push_cast; ring⟩
  · rfl

lemma chirp_period : Periodic L chirp := by
  intro x k
  rw [show x+k*(↑(30*L : ℕ) : ℤ) = x+k*(L:ℤ)*30 by push_cast; ring, chirp_step]

lemma tone_period (hL : 0 < L) : Periodic L (tone A B L) := by
  intro x k
  have em : (x+k*(↑(30*L : ℕ) : ℤ))%30 = x%30 := by
    rw [show x+k*(↑(30*L : ℕ) : ℤ) = x+k*(L:ℤ)*30 by push_cast; ring,
      Int.add_mul_emod_self_right]
  have ed : (x+k*(↑(30*L : ℕ) : ℤ))/30 = x/30+k*L := by
    rw [show x+k*(↑(30*L : ℕ) : ℤ) = x+k*(L:ℤ)*30 by push_cast; ring,
      Int.add_mul_ediv_right _ _ (by decide)]
  unfold tone freq
  rw [em, ed]
  split
  · apply (chi_primitive hL _ _).mpr
    apply Int.emod_eq_zero_of_dvd
    exact ⟨freq A B x * k, by unfold freq; ring⟩
  · rfl

lemma tone_step (hL : 0 < L) (x : ℤ) :
    tone A B L (x+30) = tone A B L x * chi L (30 * freq A B x) := by
  have ef : freq A B (x+30) = freq A B x := by
    unfold freq
    rw [show (x+30)%30 = x%30 by omega]
  unfold tone
  rw [ef, show (x+30)%30 = x%30 by omega, show (x+30)/30 = x/30+1 by omega]
  split
  · rw [mul_add, mul_one, add_chi hL]
  · rw [zero_mul]

def term (L : ℕ) (U V : ℤ → ℂ) (h d x : ℤ) :=
  U x * conj (V (x+h)) * chi L (d*x)

lemma cancel (hL : 0 < L) (pU : Periodic L U) (pV : Periodic L V)
    (h d a : ℤ) (z : ℂ) (ne : z ≠ 1)
    (step : ∀ x, term L U V h d (x+a) = term L U V h d x * z) :
    Weyl.C (circle L hL) U V h d = 0 := by
  let f := term L U V h d
  have p (x : ℤ) : f (x + (↑(30*L : ℕ) : ℤ)) = f x := by
    have e := pU x 1
    have e' := pV (x+h) 1
    rw [one_mul] at e e'
    have c : chi L (d*(x + (↑(30*L : ℕ) : ℤ))) = chi L (d*x) := by
      apply (chi_primitive hL _ _).mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨d, by push_cast; ring⟩
    unfold f term
    rw [e, add_right_comm x _ h, e', c]
  have eq : Weyl.C (circle L hL) U V h d = ∑ i ∈ Finset.range (30*L), f i := by
    unfold Weyl.C cross
    rw [Weyl.total_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [signed_frequency]
    rfl
  rw [eq]
  have ex := Weyl.sum_translate (30*L) f p a
  unfold f at ex
  simp only [step, ← Finset.sum_mul] at ex
  by_contra hn
  exact ne (mul_left_cancel₀ hn (ex.trans (mul_one _).symm))

lemma gap (hL : 0 < L) (k : ℤ) (lo : -(L:ℤ) < k) (hi : k < L) (nz : k ≠ 0) :
    chi L (30*k) ≠ 1 := by
  intro eq
  have z : chi L 0 = 1 := (circle L hL).zero
  have dvd := (chi_primitive hL _ _).mp (eq.trans z.symm)
  rw [sub_zero, ← Int.dvd_iff_emod_eq_zero, Int.mul_dvd_mul_iff_left (by decide)] at dvd
  exact nz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega))

lemma chirp_self (hL : 0 < L) (len : 2*(2*B+1) ≤ L)
    (h d : ℤ) (small : -28 ≤ h ∧ h ≤ 28) (dl : -2*B ≤ d) (dh : d ≤ 2*B)
    (off : h ≠ 0 ∨ d ≠ 0) : Weyl.C (circle L hL) chirp chirp h d = 0 := by
  by_cases hd : d = 0
  · subst d
    have hn := off.resolve_right (by simp)
    by_cases hm : h % 6 = 0
    · let k := h/6
      have hk : h = 6*k := by unfold k; omega
      have nz : chi 1 (-12*k) ≠ 1 := by
        intro bad
        have z : chi 1 0 = 1 := (circle 1 (by decide)).zero
        have ex := (chi_primitive (L:=1) (by decide) _ _).mp (bad.trans z.symm)
        omega
      apply cancel hL chirp_period chirp_period h 0 6 _ nz
      intro x
      have hx : (x+6)%6 = x%6 := by omega
      have hy : (x+6+h)%6 = x%6 := by omega
      have hz : (x+h)%6 = x%6 := by omega
      unfold term chirp
      rw [hx, hy, hz]
      split
      · rw [conj_chi (by decide), conj_chi (by decide), ← add_chi (by decide),
          ← add_chi (by decide), zero_mul, zero_mul,
          show chi L 0 = 1 from (circle L hL).zero, mul_one, mul_one, ← add_chi (by decide)]
        congr 1
        rw [show (x+6)/6 = x/6+1 by omega, show (x+6+h)/6 = x/6+1+k by omega,
          show (x+h)/6 = x/6+k by omega]
        ring
      · simp
    · apply total_zero
      intro x _
      by_cases hx : chirp x = 0
      · rw [hx, zero_mul, zero_mul]
      have hy : chirp (x+h) = 0 := by
        by_contra ne
        have := (chirp_support _).mp ne
        have := (chirp_support _).mp hx
        omega
      rw [hy, bar.zero, mul_zero, zero_mul]
  · apply cancel hL chirp_period chirp_period h d 30 _ (gap hL d (by omega) (by omega) hd)
    intro x
    have step (y : ℤ) : chirp (y+30) = chirp y := by simpa using chirp_step y 1
    unfold term
    rw [add_right_comm x 30 h, step, step, mul_add, mul_comm d 30, add_chi hL]
    ring

lemma mixed (hL : 0 < L) (len : 2*(2*B+1) ≤ L)
    (long : 5 ≤ A → 3*(2*B+1) ≤ L) (pU : Periodic L U)
    (mask : ∀ x, U x ≠ 0 → x % 6 = 3) (step : ∀ x, U (x+30) = U x)
    (h d : ℤ) (dl : -2*B ≤ d) (dh : d ≤ 2*B) :
    Weyl.C (circle L hL) U (tone A B L) h d = 0 := by
  let m := if A ≤ 4 ∨ (3+h)%6 = 5 then 2*(B:ℤ)+1 else 4*(B:ℤ)+2
  have bound : -(L:ℤ) < d-m ∧ d-m < 0 := by unfold m; split <;> omega
  apply cancel hL pU (tone_period hL) h d 30 _
    (gap hL (d-m) bound.1 (by omega) (by omega))
  intro x
  unfold term
  rw [add_right_comm x 30 h, step, tone_step hL]
  by_cases hu : U x = 0
  · simp [hu]
  by_cases hv : tone A B L (x+h) = 0
  · simp [hv]
  have hx := mask x hu
  have hy := (tone_support _).mp hv
  have me : freq A B (x+h) = m := by unfold freq m; split <;> split <;> omega
  rw [me, map_mul, conj_chi hL, mul_add, add_chi hL,
    show 30*(d-m) = -(30*m) + d*30 by ring, add_chi hL]
  ring

lemma tone_self (hL : 0 < L) (ha : A ≤ 14) (len : 2*(2*B+1) ≤ L)
    (h d : ℤ) (hl : -2*A ≤ h) (hh : h ≤ 2*A) (dl : -2*B ≤ d) (dh : d ≤ 2*B)
    (off : h ≠ 0 ∨ d ≠ 0) :
    Weyl.C (circle L hL) (tone A B L) (tone A B L) h d = 0 := by
  let m := if h = 0 then 0 else if h = -10 ∨ h = 20 then -(2*(B:ℤ)+1) else 2*(B:ℤ)+1
  have bound : -(L:ℤ) < d+m ∧ d+m < L ∧ d+m ≠ 0 := by
    unfold m
    split
    · omega
    · split <;> omega
  apply cancel hL (tone_period hL) (tone_period hL) h d 30 _
    (gap hL (d+m) bound.1 bound.2.1 bound.2.2)
  intro x
  unfold term
  rw [add_right_comm x 30 h, tone_step hL, tone_step hL]
  by_cases hu : tone A B L x = 0
  · simp [hu]
  by_cases hv : tone A B L (x+h) = 0
  · simp [hv]
  have hx := (tone_support _).mp hu
  have hy := (tone_support _).mp hv
  have me : freq A B x - freq A B (x+h) = m := by
    unfold freq m
    split <;> split <;> split <;> omega
  rw [map_mul, conj_chi hL, mul_add, add_chi hL,
    show 30*(d+m) = (30*freq A B x + -(30*freq A B (x+h))) + d*30 by rw [← me]; ring,
    add_chi hL, add_chi hL]
  ring

def scaled (s : ℂ) (U : ℤ → ℂ) (x : ℤ) := U x * s

lemma scaled_C (hL : 0 < L) (u v : ℂ) (U V : ℤ → ℂ) (h d : ℤ) :
    Weyl.C (circle L hL) (scaled u U) (scaled v V) h d =
      Weyl.C (circle L hL) U V h d * (u * conj v) := by
  unfold Weyl.C cross scaled
  rw [← total_scale]
  apply total_congr
  intro i _
  rw [bar.mul]
  change _ * (bar.map _ * conj v) * _ = _
  ring

lemma normalizer (hL : 0 < L) (p : Periodic L U) (x : ℕ) (hx : x < 30*L) (hu : U x ≠ 0) :
    ∃ s : ℂ, s ≠ 0 ∧ Weyl.C (circle L hL) (scaled s U) (scaled s U) 0 0 = 1 := by
  let i : Weyl.Label 0 0 := ⟨0,0,by decide,by decide⟩
  let u := Weyl.error (circle L hL) U i
  have nz : u ≠ 0 := by
    intro eq
    have e := congrArg (fun v : Weyl.Register L => v ⟨x,hx⟩) eq
    change U (x-0) * (circle L hL).χ (0*(x-0)) = 0 at e
    rw [sub_zero, zero_mul, (circle L hL).zero, mul_one] at e
    exact hu e
  have ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz)
  have e := Weyl.error_inner (circle L hL) (fun _ => rfl) U U p p i i
  rw [inner_self_eq_norm_sq_to_K, sub_self, mul_zero, neg_zero,
    (circle L hL).zero, one_mul] at e
  refine ⟨(‖u‖ : ℂ)⁻¹, inv_ne_zero ne, ?_⟩
  rw [scaled_C hL, ← e, map_inv₀, Complex.conj_ofReal]
  change (‖u‖ : ℂ)^2 * ((‖u‖ : ℂ)⁻¹ * (‖u‖ : ℂ)⁻¹) = 1
  field_simp

lemma flat_scaled (u : ℂ) (flat : Flat U) : Flat (scaled u U) := by
  intro x y hx hy
  unfold scaled at *
  rw [norm_mul, norm_mul, flat x y (left_ne_zero_of_mul hx) (left_ne_zero_of_mul hy)]

lemma build (hL : 0 < L) (ha : A ≤ 14) (len : 2*(2*B+1) ≤ L)
    (long : 5 ≤ A → 3*(2*B+1) ≤ L) (pU : Periodic L U)
    (mask : ∀ x, U x ≠ 0 ↔ x%6 = 3) (step : ∀ x, U (x+30) = U x)
    (self : ∀ h d : ℤ, -2*A ≤ h → h ≤ 2*A → -2*B ≤ d → d ≤ 2*B →
      (h ≠ 0 ∨ d ≠ 0) → Weyl.C (circle L hL) U U h d = 0) :
    ∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧
      Tests (circle L hL) A B (scaled u U) (scaled v (tone A B L)) ∧
      Weyl.OrthogonalImages (Weyl.family (circle L hL) A B (scaled u U) (scaled v (tone A B L))) := by
  let V := tone A B L
  have pV : Periodic L V := tone_period hL
  obtain ⟨u,nu,hu⟩ := normalizer hL pU 3 (by omega) ((mask _).mpr (by decide))
  obtain ⟨v,nv,hv⟩ := normalizer hL pV 5 (by omega) ((tone_support _).mpr (by decide))
  have tests : Tests (circle L hL) A B (scaled u U) (scaled v V) := by
    refine ⟨fun x k => by unfold scaled; rw [pU],
      fun x k => by unfold scaled; rw [pV],
      fun x h => (mask x).mp (left_ne_zero_of_mul h),
      fun x h => (tone_support x).mp (left_ne_zero_of_mul h), hu, ?_, ?_⟩
    · intro h d _ _ dl dh
      have m := mixed hL len long pU (fun x => (mask x).mp) step h d dl dh
      change Weyl.C (circle L hL) _ _ _ _ = _
      rw [scaled_C hL, m, zero_mul]
    · intro h d l r dl dh
      by_cases off : h ≠ 0 ∨ d ≠ 0
      · change Weyl.C (circle L hL) _ _ _ _ = Weyl.C (circle L hL) _ _ _ _
        rw [scaled_C hL, scaled_C hL, self h d l r dl dh off,
          tone_self hL ha len h d l r dl dh off, zero_mul, zero_mul]
      simp only [not_or, not_not] at off
      rw [off.1, off.2]
      exact hu.trans hv.symm
  refine ⟨u,v,nu,nv,tests, (Weyl.original_iff_phase _ (fun _ => rfl) ha tests).mpr ?_⟩
  intro d dl dh nd
  rw [scaled_C hL, tone_self hL ha len 0 d (by omega) (by omega) dl dh (.inr nd), zero_mul]

/-- Every length at or above the two lower bounds is attained by flat,
full-support words. The original error images are orthogonal. -/
theorem upper (hL : 0 < L) (ha : A ≤ 14) (len : 2*(2*B+1) ≤ L)
    (long : 5 ≤ A → 3*(2*B+1) ≤ L) :
    ∃ U V : ℤ → ℂ, Tests (circle L hL) A B U V ∧
      (∀ x, x%6 = 3 → U x ≠ 0) ∧ (∀ x, x%30 = 5 ∨ x%30 = 25 → V x ≠ 0) ∧
      Flat U ∧ Flat V ∧ Weyl.OrthogonalImages (Weyl.family (circle L hL) A B U V) := by
  obtain ⟨u,v,nu,nv,t,ho⟩ := build hL ha len long chirp_period chirp_support
    (fun x => by simpa using chirp_step x 1)
    (fun h d l r => chirp_self hL len h d (by omega))
  exact ⟨_,_,t, fun x hx => mul_ne_zero ((chirp_support x).mpr hx) nu,
    fun x hx => mul_ne_zero ((tone_support x).mpr hx) nv,
    flat_scaled u chirp_flat, flat_scaled v tone_flat, ho⟩

end QS.Full
