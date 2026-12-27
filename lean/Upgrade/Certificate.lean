import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Upgrade.Lattice
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Independent verification of the signed Fourier minors in §14. -/
noncomputable section
namespace QS.Certificate
open Polynomial

local instance prime : Fact (Nat.Prime 151) := ⟨by decide⟩

abbrev F := ZMod 151

theorem powers : (6:F)^150 = 1 ∧ (6:F)^75 = 150 ∧ (6:F)^50 = 32 ∧ (6:F)^30 = 59 := by
  decide +kernel

theorem primitive : IsPrimitiveRoot (6:F) 150 := by
  have h : orderOf (6:F) = 150 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) powers.1
    intro p hp hd
    have div := hp.dvd_mul.mp (show p ∣ 2*75 from hd)
    have odd : p ∣ 75 → p = 3 ∨ p = 5 := by
      intro h
      rcases hp.dvd_mul.mp (show p ∣ 3*25 from h) with e | e
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp e)
      · exact .inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp
          ((hp.dvd_mul.mp (show p ∣ 5*5 from e)).elim id id))
    rcases div.imp ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp) odd with rfl|rfl|rfl <;> decide +kernel
  rw [← h]
  exact IsPrimitiveRoot.orderOf _

def d {n : ℕ} (i : Fin n) : ℤ := if i.val = 0 then -2 else if i.val = 1 then -1 else if i.val = 2 then 1 else 2

def minor {n : ℕ} {R : Type} [CommRing R] (z : R) (x : Fin n → ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => z ^ ((d i * (x j:ℤ)) % 150).toNat

def tri : List (Fin 3 → ℕ) :=
  [![5,55,95], ![35,85,125], ![5,65,115], ![35,95,145], ![25,65,125],
   ![5,55,115], ![35,85,145], ![25,65,115], ![55,95,145], ![25,85,125]]

def quad : List (Fin 4 → ℕ) :=
  [![5,25,65,115], ![35,55,95,145], ![25,65,85,125], ![5,55,95,115], ![35,85,125,145]]

theorem table3 : tri.map (fun x => (minor (6:F) x).det) = [73,28,79,142,131,10,39,137,36,80] := by
  simp only [Matrix.det_fin_three]
  decide +kernel

theorem table4 : quad.map (fun x => (minor (6:F) x).det) = [140,140,11,140,140] := by
  have lap (M : Matrix (Fin 4) (Fin 4) F) := Matrix.det_succ_row_zero M
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, Matrix.det_fin_three] at lap
  simp only [lap]
  decide +kernel

theorem cyclo : aeval (6:F) (cyclotomic 150 ℤ) = 0 := by
  rw [aeval_def, ← eval_map, map_cyclotomic]
  exact IsPrimitiveRoot.isRoot_cyclotomic (by decide) primitive

theorem poly_eval {n : ℕ} (x : Fin n → ℕ) {R : Type} [CommRing R] (z : R) :
    aeval z (minor (X : ℤ[X]) x).det = (minor z x).det := by
  let f : ℤ[X] →+* R := (aeval z).toRingHom
  change f _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change aeval z ((X : ℤ[X]) ^ _) = z ^ _
  rw [aeval_X_pow]

def signed {n : ℕ} (z : ℂ) (x : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => z ^ (d i * (x j:ℤ))

theorem signed_eq {n : ℕ} (x : Fin n → ℕ) {z : ℂ} (hz : IsPrimitiveRoot z 150) :
    signed z x = minor z x := by
  ext i j
  let k := d i * (x j:ℤ)
  change z ^ k = z ^ (k%150).toNat
  have ne := hz.ne_zero (by decide)
  rw [← zpow_natCast]
  apply (div_eq_one_iff_eq (zpow_ne_zero _ ne)).mp
  rw [← zpow_sub₀ ne, hz.zpow_eq_one_iff_dvd]
  omega

/-- Only the determinant polynomial is reduced modulo the prime.
All unknowns of the moment system stay in characteristic zero. -/
theorem transfer {n : ℕ} (x : Fin n → ℕ) {z : ℂ} (hz : IsPrimitiveRoot z 150)
    (h : (minor (6:F) x).det ≠ 0) : (signed z x).det ≠ 0 := by
  rw [signed_eq x hz, ← poly_eval]
  intro zero
  have dvd := minpoly.isIntegrallyClosed_dvd (hz.isIntegral (by decide)) zero
  rw [← cyclotomic_eq_minpoly hz (by decide)] at dvd
  obtain ⟨g,e⟩ := dvd
  apply h
  rw [← poly_eval, e, map_mul, cyclo, zero_mul]

theorem all_nonzero {z : ℂ} (hz : IsPrimitiveRoot z 150) :
    (∀ x ∈ tri, (signed z x).det ≠ 0) ∧ (∀ x ∈ quad, (signed z x).det ≠ 0) := by
  constructor
  · intro x hx
    apply transfer x hz
    intro e
    have mem : (0:F) ∈ tri.map (fun x => (minor (6:F) x).det) := List.mem_map.mpr ⟨x,hx,e⟩
    rw [table3] at mem
    exact (by decide : (0:F) ∉ [73,28,79,142,131,10,39,137,36,80]) mem
  · intro x hx
    apply transfer x hz
    intro e
    have mem : (0:F) ∈ quad.map (fun x => (minor (6:F) x).det) := List.mem_map.mpr ⟨x,hx,e⟩
    rw [table4] at mem
    exact (by decide : (0:F) ∉ [140,140,11,140,140]) mem

def translations (xs : List ℕ) :=
  (List.range 5).map (fun t => (xs.map (fun x => (x+30*t)%150)).insertionSort (· ≤ ·))

/-- The columns are in the published increasing order after translating. -/
theorem translated :
    tri.map List.ofFn = translations [5,55,95] ++ translations [5,55,115] ∧
    quad.map List.ofFn = translations [5,25,65,115] := by decide +kernel

/-- A nonzero vector of masses cannot satisfy the four phase tests on
any listed support. Complex coefficients are permitted. -/
def excluded {n : ℕ} (z : ℂ) (x : Fin n → ℕ) :=
  ∀ c : Fin n → ℂ, c ≠ 0 → ¬ ∀ b : ℤ, -2 ≤ b → b ≤ 2 → b ≠ 0 →
    ∑ j : Fin n, z ^ (b*(x j:ℤ)) * c j = 0

theorem excluded_of_det {n : ℕ} {z : ℂ} {x : Fin n → ℕ} (hs : (signed z x).det ≠ 0) :
    excluded z x := by
  intro c ne h
  apply ne
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs))
  rw [Matrix.mulVec_zero]
  funext i
  exact h (d i) (by unfold d; split_ifs <;> decide)
    (by unfold d; split_ifs <;> decide) (by unfold d; split_ifs <;> decide)

theorem no_masses {z : ℂ} (hz : IsPrimitiveRoot z 150) :
    (∀ x ∈ tri, excluded z x) ∧ (∀ x ∈ quad, excluded z x) :=
  ⟨fun x hx => excluded_of_det ((all_nonzero hz).1 x hx),
   fun x hx => excluded_of_det ((all_nonzero hz).2 x hx)⟩
end QS.Certificate
end
