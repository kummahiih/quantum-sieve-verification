import Upgrade.Selection
import Upgrade.Full
import Upgrade.Endpoint
import Mathlib.Algebra.Field.Subfield.Basic

/-! The two-period obstruction on the field of crossing-product ratios
for q = 7. Both signs of each of the two relevant frequencies are used.
The amplitudes may be arbitrary complex numbers throughout. -/
noncomputable section
namespace QS.Seven
open SupportFourier Alternation
open scoped ComplexConjugate

def P (x : ℤ) := x%6 = 3
def Q (x : ℤ) := x%2 ≠ 0 ∧ x%3 ≠ 0 ∧ x%5 ≠ 0 ∧ x%7 = 0

def sites (a : ℕ) : Finset ℕ :=
  {a,a+42,a+84,a+126,a+210,a+252,a+294,a+336}

def poly (p : ℕ → ℂ) (z : ℂ) := p 0 + p 1*z + p 2*z^2 + p 3*z^3

def coeff (a : ℕ) (f : ℕ → ℂ) (s : ℂ) (j : ℕ) :=
  f (a+42*j) + s * f (a+42*j+210)

def z (d : ℤ) := chi 14 (d*42)
def parity (d : ℤ) := chi 14 (d*210)

lemma root_eq : root 420 = chi 14 1 := by
  unfold root chi
  congr 1
  push_cast
  ring

lemma pwr (d : ℤ) (x : ℕ) : root 420 ^ (d*x) = chi 14 (d*x) := by
  rw [root_eq, chi_pow (by decide)]

lemma summation (a : ℕ) (f : ℕ → ℂ) (d : ℤ) :
    (∑ x ∈ sites a, f x * root 420 ^ (d*x)) =
      chi 14 (d*a) * poly (coeff a f (parity d)) (z d) := by
  have shift (x k : ℕ) :
      root 420 ^ (d*(↑(x+k : ℕ) : ℤ)) = chi 14 (d*x) * chi 14 (d*k) := by
    rw [pwr, Nat.cast_add, mul_add, Full.add_chi (by decide)]
  have step (k : ℕ) : chi 14 (d*(↑(42*k : ℕ) : ℤ)) = z d ^ k := by
    rw [Nat.cast_mul, show d*((42:ℕ)*(k:ℤ)) = d*42*k by push_cast; ring]
    exact (SupportPrice.frequency (circle 14 (by decide)) _ _).symm
  have e (k : ℕ) : root 420 ^ (d * (↑(a+42*k : ℕ) : ℤ)) = chi 14 (d*a) * z d ^ k := by
    rw [shift,step]
  have e' (k : ℕ) : root 420 ^ (d * (↑(a+42*k+210 : ℕ) : ℤ)) =
      chi 14 (d*a) * z d ^ k * parity d := by
    rw [shift, ← pwr, e]
    rfl
  unfold sites
  simp (disch := simp <;> omega) only [Finset.sum_insert, Finset.sum_singleton]
  rw [show root 420 ^ (d*(a:ℤ)) = _ from e 0,
    show root 420 ^ (d*(↑(a+42 : ℕ) : ℤ)) = _ from e 1,
    show root 420 ^ (d*(↑(a+84 : ℕ) : ℤ)) = _ from e 2,
    show root 420 ^ (d*(↑(a+126 : ℕ) : ℤ)) = _ from e 3,
    show root 420 ^ (d*(↑(a+210 : ℕ) : ℤ)) = _ from e' 0,
    show root 420 ^ (d*(↑(a+252 : ℕ) : ℤ)) = _ from e' 1,
    show root 420 ^ (d*(↑(a+294 : ℕ) : ℤ)) = _ from e' 2,
    show root 420 ^ (d*(↑(a+336 : ℕ) : ℤ)) = _ from e' 3]
  unfold poly coeff
  norm_num [Nat.add_assoc]
  ring

lemma parity_neg (d : ℤ) : parity (-d) = conj (parity d) := by
  rw [parity, parity, neg_mul, Full.conj_chi (by decide)]

lemma parity_one : parity 1 = -1 := by
  unfold parity chi QS.phase
  rw [show 2*Real.pi*((↑((1:ℤ)*210)) : ℝ)/(30*↑(14:ℕ)) = Real.pi by push_cast; ring,
    Complex.exp_pi_mul_I]

lemma parity_two : parity 2 = 1 := by
  have zero : chi 14 0 = 1 := (circle 14 (by decide)).zero
  rw [parity, ← zero, chi_primitive (by decide)]
  decide

def tau : ℂ := ↑((Real.sqrt 5 - 1)/2)

lemma golden_one : z 1 + z (-1) = 1 + tau := by
  unfold z chi
  rw [show 2*Real.pi*(↑((1:ℤ)*42))/(30*↑(14:ℕ)) = Real.pi/5 by push_cast; ring,
    show 2*Real.pi*(↑((-1:ℤ)*42))/(30*↑(14:ℕ)) = -(Real.pi/5) by push_cast; ring,
    phase_pair, Real.cos_pi_div_five]
  unfold tau
  push_cast
  ring

lemma golden_two : z 2 + z (-2) = tau := by
  unfold z chi
  rw [show 2*Real.pi*(↑((2:ℤ)*42))/(30*↑(14:ℕ)) = 2*(Real.pi/5) by push_cast; ring,
    show 2*Real.pi*(↑((-2:ℤ)*42))/(30*↑(14:ℕ)) = -(2*(Real.pi/5)) by push_cast; ring,
    phase_pair, Real.cos_two_mul, Real.cos_pi_div_five]
  apply Complex.ofReal_injective.eq_iff.mpr
  linear_combination 1/4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

lemma inverse (d : ℤ) : z d * z (-d) = 1 := by
  rw [z,z,neg_mul]
  exact SupportPrice.inverse (circle 14 (by decide)) _

/-- Elimination from a cubic tested at reciprocal roots. This argument
does not conjugate the coefficients. -/
lemma cubic (p : ℕ → ℂ) {u v : ℂ} (hu : poly p u = 0) (hv : poly p v = 0)
    (inv : u*v = 1) (ne : u ≠ v) : p 3 - p 1 = (u+v)*p 0 := by
  have reciprocal (a b : ℂ) (ab : a*b = 1) (e : poly p a = 0) :
      p 0*b^2 + p 1*b + p 2 + p 3*a = 0 := by
    unfold poly at e
    linear_combination b^2 * e - (p 1*b + (p 2+p 3*a)*(a*b+1)) * ab
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination reciprocal u v inv hu - reciprocal v u ((mul_comm _ _).trans inv) hv

variable {U V : ℤ → ℂ}

def product (U V : ℤ → ℂ) (x : ℕ) := U x * bar.map (V (x+2))

lemma live (x : ℕ) (lt : x < 420) (u : P x) (v : Q (x+2)) : x ∈ sites 75 := by
  simp only [sites, Finset.mem_insert, Finset.mem_singleton]
  unfold P at u
  unfold Q at v
  omega

lemma roots (t : Valid P Q 1 1 420 U V) (d : ℤ) (lo : -2 ≤ d) (hi : d ≤ 2) :
    poly (coeff 75 (product U V) (parity d)) (z d) = 0 := by
  have e := t.mixed 2 d (by decide) (by decide) (by omega) (by omega)
  unfold cross at e
  rw [Weyl.total_sum] at e
  have short : (∑ x ∈ sites 75, product U V x * root 420 ^ (d*x)) = 0 := by
    refine Eq.trans (Finset.sum_subset (by decide : sites 75 ⊆ Finset.range 420) ?_) e
    intro x hx hn
    by_cases hu : U x = 0
    · simp [product,hu]
    have v : V (x+2) = 0 := by
      by_contra hv
      exact hn (live x (Finset.mem_range.mp hx) (t.left _ hu) (t.right _ hv))
    simp [product,v,bar.zero]
  rw [summation] at short
  exact (mul_eq_zero.mp short).resolve_left (chi_nonzero _ _)

def ratioField (U V : ℤ → ℂ) : Subfield ℂ :=
  Subfield.closure {q : ℂ | ∃ x ∈ sites 75, ∃ y ∈ sites 75, q = product U V x / product U V y}

lemma ratio_mem {x : ℕ} (h : x ∈ sites 75) :
    product U V x / product U V 75 ∈ ratioField U V :=
  Subfield.subset_closure ⟨x,h,75,by decide,rfl⟩

lemma eliminate (s : ℂ) (hs : s ∈ ratioField U V)
    (p : ℕ → ℂ) (hp : p = coeff 75 (product U V) s)
    (base : product U V 75 ≠ 0) (nz : p 0 ≠ 0)
    (lam : ℂ) (rel : p 3 - p 1 = lam * p 0) :
    lam ∈ ratioField U V := by
  let K := ratioField U V
  have mem (j : ℕ) (h : j = 0 ∨ j = 1 ∨ j = 3) : p j / product U V 75 ∈ K := by
    rw [hp, coeff, add_div, mul_div_assoc]
    exact K.add_mem (ratio_mem (by rcases h with rfl | rfl | rfl <;> decide))
      (K.mul_mem hs (ratio_mem (by rcases h with rfl | rfl | rfl <;> decide)))
  have e := K.div_mem (K.sub_mem (mem 3 (by decide)) (mem 1 (by decide))) (mem 0 (by decide))
  rw [← sub_div, rel, mul_div_assoc, mul_div_cancel_right₀ _ (div_ne_zero nz base)] at e
  exact e

/-- Proposition 2. Already the mixed tests and nonvanishing at the
first crossing force the positive square root of five into the
subfield generated by the eight +2 product ratios. -/
theorem sqrt_five (t : Valid P Q 1 1 420 U V) (hu : U 75 ≠ 0) (hv : V 77 ≠ 0) :
    (↑(Real.sqrt 5) : ℂ) ∈ ratioField U V := by
  have base : product U V 75 ≠ 0 :=
    mul_ne_zero hu (fun e => hv (SupportGram.conjugate_zero bar _ e))
  let K := ratioField U V
  have ht : tau ∈ K := by
    by_cases hn : coeff 75 (product U V) (-1) 0 ≠ 0
    · have h := roots t 1 (by decide) (by decide)
      have h' := roots t (-1) (by decide) (by decide)
      rw [parity_one] at h
      rw [parity_neg,parity_one,map_neg,map_one] at h'
      have e := cubic _ h h' (inverse 1) (by unfold z; rw [Ne, chi_primitive (by decide)]; decide)
      rw [golden_one] at e
      have m := eliminate (-1) (K.neg_mem K.one_mem) _ rfl base hn _ e
      exact (add_sub_cancel_left (1:ℂ) tau) ▸ K.sub_mem m K.one_mem
    · have h := roots t 2 (by decide) (by decide)
      have h' := roots t (-2) (by decide) (by decide)
      rw [parity_two] at h
      rw [parity_neg,parity_two,map_one] at h'
      have e := cubic _ h h' (inverse 2) (by unfold z; rw [Ne, chi_primitive (by decide)]; decide)
      rw [golden_two] at e
      have nz : coeff 75 (product U V) 1 0 ≠ 0 := by
        intro bad
        apply base
        have hn' := not_ne_iff.mp hn
        simp only [coeff, mul_zero, add_zero, one_mul, neg_one_mul] at bad hn'
        linear_combination (bad + hn') / 2
      exact eliminate 1 K.one_mem _ rfl base nz _ e
  have eq : tau + tau + 1 = (↑(Real.sqrt 5) : ℂ) := by unfold tau; push_cast; ring
  exact eq ▸ K.add_mem (K.add_mem ht ht) K.one_mem

/-- The four +2 crossing products in one period cannot satisfy even
the first four consecutive tests. -/
theorem one_impossible (t : Valid P Q 1 1 210 U V) (hu : U 75 ≠ 0) (hv : V 77 ≠ 0) :
    False := by
  let a (j : ℕ) := 75+42*j
  let f (j : ℕ) := product U V (a j)
  let w (j : ℕ) := root 210 ^ (a j)
  have hz : ∀ i, i < 4 → w i ≠ 0 :=
    fun i _ => pow_ne_zero (a i) (root_distinct (by decide : 0 < 210)).1
  have sep (i j : ℕ) (lt : i < j) (lj : j < 4) : w i ≠ w j := by
    exact powers_ne (root_distinct (by decide : 0 < 210)) (a i) (a j)
      (by unfold a; omega) (by unfold a; omega)
  have zero (d : ℤ) (lo : -2 ≤ d) (hi : d < -2 + (↑(4:ℕ) : ℤ)) :
      moment 4 w f d = 0 := by
    have e := t.mixed 2 d (by decide) (by decide) (by omega) (by omega)
    unfold cross at e
    rw [Weyl.total_sum] at e
    let s : Finset ℕ := {75,117,159,201}
    have short : (∑ x ∈ s, product U V x * root 210 ^ (d*x)) = 0 := by
      refine Eq.trans (Finset.sum_subset (by decide : s ⊆ Finset.range 210) ?_) e
      intro x hx hn
      by_cases h : U x = 0
      · simp [product,h]
      have v : V (x+2) = 0 := by
        by_contra hv'
        apply hn
        have lt := Finset.mem_range.mp hx
        have hs := live x (by omega) (t.left _ h) (t.right _ hv')
        simp only [s,sites, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        omega
      simp [product,v,bar.zero]
    simp (disch := decide) only [s, Finset.sum_insert, Finset.sum_singleton] at short
    unfold moment
    simp only [total, w, f, ← SupportFourier.phase, zero_add]
    exact Eq.trans (by simp only [a]; norm_num; ring) short
  have dead := SupportFourier.vandermonde 4 w f (-2) hz sep zero 0 (by decide)
  exact (mul_ne_zero hu (fun e => hv (SupportGram.conjugate_zero bar _ e))) dead

end QS.Seven
