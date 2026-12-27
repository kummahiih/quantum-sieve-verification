import LatticeFiltration.SupportScope
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The scalar data of the published proof, realized in the ordinary complex numbers. -/
noncomputable section
namespace QS

open SupportPrice SupportQuadrature Real
open scoped ComplexConjugate

def ray : Ray ℂ where
  mem z := z.im = 0 ∧ 0 ≤ z.re
  zero := by simp
  add := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    exact ⟨by simp [hx,hy], add_nonneg px py⟩
  mul := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    simp [Complex.mul_im, Complex.mul_re, hx, hy, mul_nonneg px py]
  pointed := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩ h
    have e : x.re + y.re = 0 := congrArg Complex.re h
    exact ⟨Complex.ext (by simp; linarith) hx, Complex.ext (by simp; linarith) hy⟩

def bar : Conjugation ray where
  map := conj
  zero := map_zero _
  one := map_one _
  add := map_add _
  sub := map_sub _
  mul := map_mul _
  norm := by
    intro x
    rw [Complex.mul_conj]
    exact ⟨rfl, Complex.normSq_nonneg x⟩

def phase (t : ℝ) : ℂ := Complex.exp (↑t * Complex.I)
def chi (L : ℕ) (j : ℤ) := phase (2 * π * j / (30 * L))

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma phase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
  simp [phase, ← Complex.exp_conj]

lemma phase_eq_iff (x y : ℝ) : phase x = phase y ↔ ∃ k : ℤ, x = y + k * (2 * π) := by
  rw [phase, phase, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  rw [← mul_assoc, ← add_mul, mul_left_inj' Complex.I_ne_zero]
  norm_cast

lemma chi_primitive {L : ℕ} (hL : 0 < L) (i j : ℤ) :
    chi L i = chi L j ↔ (i-j) % (30*(L : ℤ)) = 0 := by
  rw [chi, chi, phase_eq_iff, ← Int.dvd_iff_emod_eq_zero]
  refine exists_congr fun k => ?_
  have pos : (0 : ℝ) < L := by exact_mod_cast hL
  have hp := Real.pi_ne_zero
  constructor
  · intro h
    have eq : (i : ℝ) - j = 30 * L * k := by
      field_simp at h
      linarith
    exact_mod_cast eq
  · intro h
    have eq : (i : ℝ) - j = 30 * L * k := by exact_mod_cast h
    rw [show (i : ℝ) = j + 30 * L * k by linarith]
    field_simp

def circle (L : ℕ) (hL : 0 < L) : Circle bar (L : ℤ) where
  χ := chi L
  zero := by simp [chi, phase]
  add := by
    intro i j
    simp only [chi, Int.cast_add, mul_add, add_div, phase_add]
  «conj» := by
    intro i
    change conj (chi L i) = _
    simp [chi, phase_conj, neg_div]
  primitive := chi_primitive hL

lemma chi_pow {L : ℕ} (hL : 0 < L) (j : ℤ) : chi L 1 ^ j = chi L j :=
  signed_frequency (circle L hL) j

lemma chi_nonzero (L : ℕ) (j : ℤ) : chi L j ≠ 0 := Complex.exp_ne_zero _

end QS
