import Upgrade.Selection

/-! The arbitrary-mask criterion with the actual Weyl action on a register
of any positive size N. There is no restriction N ≡ 0 modulo 30 here. -/
noncomputable section
namespace QS.General
open SupportFourier Alternation Weyl
open scoped InnerProductSpace ComplexConjugate

variable {A B M L : ℕ} (N : ℕ)
def Period (N : ℕ) (f : ℤ → ℂ) := ∀ i k : ℤ, f (i+k*N) = f i
def char (N : ℕ) (i : ℤ) := chi N (30*i)

lemma char_eq {N : ℕ} (hn : 0 < N) (i : ℤ) : root N ^ i = char N i := by
  have e : root N = chi N 30 := by
    unfold root chi
    congr 1
    push_cast
    field_simp
  rw [e, ← chi_pow hn 30, ← zpow_mul, chi_pow hn]
  rfl

lemma char_add {N : ℕ} (hn : 0 < N) (i j : ℤ) : char N (i+j) = char N i * char N j := by
  unfold char
  rw [mul_add]
  exact (circle N hn).add _ _

lemma char_conj {N : ℕ} (hn : 0 < N) (i : ℤ) : conj (char N i) = char N (-i) := by
  unfold char
  rw [mul_neg]
  exact (circle N hn).conj _

abbrev Register (N : ℕ) := EuclideanSpace ℂ (Fin (N))

/-- The y coordinate of X^a Z^b U is evaluated at x = y − a. -/
def error (U : ℤ → ℂ) (i : Label A B) : Register N :=
  WithLp.toLp 2 fun y : Fin (N) => U (y.val-i.a) * char N (i.b * (y.val-i.a))

def family (A B : ℕ) (U V : ℤ → ℂ) (p : Label A B × Bool) : Register N :=
  error N (if p.2 then V else U) p.1

abbrev C (U V : ℤ → ℂ) (h d : ℤ) := cross (N) (root N) (starRingEnd ℂ) U V h d

theorem phase_ne_zero (n : ℤ) : char N n ≠ 0 :=
  Complex.exp_ne_zero _

variable {N : ℕ} (hN : 0 < N)
include hN

/-- The scalar phase multiplying C is independent of the logical words.
Its exponent carries the minus sign from the conjugated image. -/
theorem error_inner {A' B' : ℕ} (U V : ℤ → ℂ) (pU : Period N U) (pV : Period N V)
    (i : Label A' B') (j : Label A B) :
    ⟪error N V i, error N U j⟫_ℂ =
      char N (-(i.b * (j.a - i.a))) * C N U V (j.a - i.a) (j.b - i.b) := by
  let h := j.a - i.a
  let d := j.b - i.b
  let t (x : ℤ) := U x * (starRingEnd ℂ) (V (x+h)) * char N (d*x)
  have per (x : ℤ) : t (x + (↑(N : ℕ) : ℤ)) = t x := by
    have a := pU x 1
    have b := pV (x+h) 1
    rw [one_mul] at a b
    have c : char N (d * (x + (↑(N : ℕ) : ℤ))) = char N (d*x) := by
      apply (chi_primitive hN _ _).mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨d, by ring⟩
    unfold t
    rw [a, add_right_comm x _ h, b, c]
  have coeff : C N U V h d = ∑ k ∈ Finset.range (N), t k := by
    unfold C cross
    rw [total_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [char_eq hN]
  change _ = char N (-(i.b * h)) * C N U V h d
  rw [coeff, ← sum_translate _ _ per (-j.a), Finset.mul_sum, ← Fin.sum_univ_eq_sum_range,
    PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  let y : ℤ := k.val
  change (U (y-j.a) * char N (j.b*(y-j.a))) * conj (V (y-i.a) * char N (i.b*(y-i.a))) =
    char N (-(i.b*h)) * t (y + -j.a)
  have arg : (y-j.a)+h = y-i.a := by unfold h; omega
  have ex : j.b*(y-j.a) + -(i.b*(y-i.a)) = -(i.b*h) + d*(y-j.a) := by
    unfold d h
    ring
  have phase := congrArg (char N) ex
  rw [char_add hN, char_add hN] at phase
  unfold t
  rw [← sub_eq_add_neg, arg, map_mul, char_conj hN]
  linear_combination U (y-j.a) * (starRingEnd ℂ) (V (y-i.a)) * phase

/-- The two comparison fields used by the v3 lower bounds. -/
def Comparisons (N A B : ℕ) (U V : ℤ → ℂ) : Prop :=
  ∀ h d, Window A B h d → C N U V h d = 0 ∧ C N U U h d = C N V V h d

theorem kl_iff_comparisons (U V : ℤ → ℂ) (pU : Period N U) (pV : Period N V) :
    KL (family N A B U V) ↔ Comparisons N A B U V := by
  have pair (i j : Label A B) :
      (⟪family N A B U V (i,true), family N A B U V (j,false)⟫_ℂ = 0 ∧
       ⟪family N A B U V (i,false), family N A B U V (j,false)⟫_ℂ =
         ⟪family N A B U V (i,true), family N A B U V (j,true)⟫_ℂ) ↔
      C N U V (j.a-i.a) (j.b-i.b) = 0 ∧
        C N U U (j.a-i.a) (j.b-i.b) = C N V V (j.a-i.a) (j.b-i.b) := by
    change (⟪error N V i, error N U j⟫_ℂ = 0 ∧ ⟪error N U i, error N U j⟫_ℂ =
      ⟪error N V i, error N V j⟫_ℂ) ↔ _
    rw [error_inner hN _ _ pU pV, error_inner hN _ _ pU pU,
      error_inner hN _ _ pV pV, mul_eq_zero, or_iff_right (phase_ne_zero N _),
      mul_right_inj' (phase_ne_zero N _)]
  constructor
  · intro hk h d hd
    obtain ⟨i,j,rfl,rfl⟩ := (window_iff h d).mp hd
    exact (pair i j).mp (hk i j)
  · intro hc i j
    exact (pair i j).mpr (hc _ _ ((window_iff _ _).mpr ⟨i,j,rfl,rfl⟩))

/-- The two families of cyclic comparison equations characterize
coherent recovery on the error span, including degenerate codes. -/
theorem recovery_iff (U V : ℤ → ℂ) (pU : Period N U) (pV : Period N V) :
    Recovery (family N A B U V) ↔ Comparisons N A B U V :=
  (kl_iff_recovery _).symm.trans (kl_iff_comparisons hN U V pU pV)


omit hN in
def Correct (P Q : ℤ → Prop) (A B N : ℕ) (U V : ℤ → ℂ) : Prop :=
  Period N U ∧ Period N V ∧ (∀ x, U x ≠ 0 → P x) ∧ (∀ x, V x ≠ 0 → Q x) ∧
  C N U U 0 0 = 1 ∧ C N V V 0 0 = 1 ∧ Recovery (family N A B U V)

variable {P Q : ℤ → Prop}
theorem valid_iff (U V : ℤ → ℂ) : Valid P Q A B N U V ↔ Correct P Q A B N U V := by
  constructor
  · intro t
    refine ⟨t.perU,t.perV,t.left,t.right,t.norm,
      (t.matchDiag 0 0 (by omega) (by omega) (by omega) (by omega)).symm.trans t.norm,
      (recovery_iff hN U V t.perU t.perV).mpr ?_⟩
    rintro h d ⟨l,r,lo,hi⟩
    exact ⟨t.mixed h d l r lo hi, t.matchDiag h d l r lo hi⟩
  · rintro ⟨pu,pv,mu,mv,nu,_,recov⟩
    have comp := (recovery_iff hN U V pu pv).mp recov
    exact ⟨pu,pv,mu,mv,nu,fun h d l r lo hi => (comp h d ⟨l,r,lo,hi⟩).1,
      fun h d l r lo hi => (comp h d ⟨l,r,lo,hi⟩).2⟩

omit hN in
theorem criterion (hm : 0 < M) (hl : 0 < L)
    (hp : Invariant P M) (hq : Invariant Q M) (disjoint : ∀ i, P i → ¬Q i)
    (unique : UniquePairs P Q A M) (short : L < 2*(2*B+1)) :
    (∃ U V, Correct P Q A B (M*L) U V) ↔ Packing P Q A B (M*L) := by
  simp_rw [← valid_iff (Nat.mul_pos hm hl)]
  exact alternating_selection hm hl hp hq disjoint unique short

theorem sufficient (hp : Invariant P N) (hq : Invariant Q N) (disjoint : ∀ i, P i → ¬Q i)
    (pack : Packing P Q A B N) : ∃ U V, Correct P Q A B N U V := by
  simp_rw [← valid_iff hN]
  exact alternating_sufficient hN hp hq disjoint pack

end QS.General
