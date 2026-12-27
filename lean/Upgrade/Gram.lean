import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Upgrade.Weyl

/-!
The common error Gram matrix has full rank, whether or not its entries
off the diagonal vanish. A dependence splits into fixed-position blocks.
A dependence in one such block transfers to the other word by KL and
gives a linear recurrence on their difference of phase moments. This
would extend the tested zero window to *all* nonnegative frequencies.
Vandermonde inversion contradicts disjointness and normalization.
-/

noncomputable section
namespace QS.Weyl

open scoped InnerProductSpace ComplexConjugate
open SupportPrice SupportFourier SupportQuadrature

variable {L A B : ℕ} {r : Ray ℂ} {bar : Conjugation r} (γ : Circle bar (L : ℤ))
  {U V : ℤ → ℂ}

/-- For disjoint normalized words the full sequence of diagonal phase
moments cannot coincide. -/
theorem different_moments (t : Tests γ A B U V) :
    ¬ ∀ n : ℕ, C γ U U 0 n = C γ V V 0 n := by
  intro same
  let z (x : ℕ) := γ.χ 1 ^ x
  let p (x : ℕ) := U x * bar.map (U x) - V x * bar.map (V x)
  have hz : ∀ i, i < 30*L → z i ≠ 0 :=
    fun i _ => pow_ne_zero i (primitive_root γ).1
  have eq (d : ℤ) (hd : 0 ≤ d) (_ : d < 0 + (↑(30*L : ℕ) : ℤ)) :
      moment (30*L) z p d = 0 := by
    have e : C γ U U 0 d - C γ V V 0 d = 0 := sub_eq_zero.mpr (by
      simpa [Int.toNat_of_nonneg hd] using same d.toNat)
    unfold C cross at e
    unfold moment
    rw [total_sum]
    rw [total_sum, total_sum, ← Finset.sum_sub_distrib] at e
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro x _
    simp only [p, z, add_zero, sub_mul, SupportFourier.phase]
  obtain ⟨x,hx,hU⟩ := witness γ U t.norm
  have hV : V x = 0 := by
    by_contra hn
    have := t.leftMask _ hU
    have := t.rightMask _ hn
    omega
  have hp := SupportFourier.vandermonde (30*L) z p 0 hz
    (powers_ne (primitive_root γ)) eq x hx
  unfold p at hp
  rw [hV, zero_mul, sub_zero, mul_eq_zero] at hp
  exact hU (hp.elim id (SupportGram.conjugate_zero bar _))

variable (hbar : ∀ z, bar.map z = conj z)
include hbar

/-- All distinct position blocks are orthogonal. -/
theorem off_position (ha : A ≤ 14) (t : Tests γ A B U V) (i j : Label A B)
    (hj : i.a ≠ j.a) : ⟪error γ U i, error γ U j⟫_ℂ = 0 := by
  obtain ⟨l,u,l',u'⟩ := (window_iff (A:=A) (B:=B) _ _).mpr ⟨i,j,rfl,rfl⟩
  have zero := (SupportGram.off_shift _ _ _ U V bar.zero t.leftMask t.rightMask
    (j.a-i.a) (j.b-i.b) (by omega) (by omega) (by omega)
    (t.matchDiag _ _ l u l' u')).1
  rw [error_inner γ hbar _ _ t.leftPeriod t.leftPeriod, C, zero, mul_zero]

/-- Test a putative dependence against a phase translate at the same
position. This comparison need not be inside the tested rectangle. -/
theorem recurrence (pU : Periodic L U) (s : Finset (Label A B)) (i : Label A B)
    (pos : ∀ j ∈ s, j.a = i.a) (c : Label A B → ℂ)
    (hu : ∑ j ∈ s, c j • error γ U j = 0) (k : ℤ) :
    ∑ j ∈ s, c j * C γ U U 0 (j.b - k) = 0 := by
  let q : Label A k.natAbs := ⟨i.a, k, i.ha, by omega⟩
  have e : ⟪error γ U q, ∑ j ∈ s, c j • error γ U j⟫_ℂ = 0 := by
    rw [hu, inner_zero_right]
  rw [inner_sum] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro j hj
  rw [inner_smul_right, error_inner γ hbar _ _ pU pU]
  simp [q, pos j hj, γ.zero]

/-- A nonzero relation at any single shift would extend the initial
window of equal moments to all nonnegative indices. -/
theorem no_phase_relation (t : Tests γ A B U V)
    (s : Finset (Label A B)) (i : Label A B) (hi : i ∈ s)
    (pos : ∀ j ∈ s, j.a = i.a) (top : ∀ j ∈ s, j.b ≤ i.b)
    (c : Label A B → ℂ) (hne : c i ≠ 0)
    (hu : ∑ j ∈ s, c j • error γ U j = 0)
    (hv : ∑ j ∈ s, c j • error γ V j = 0) : False := by
  apply different_moments γ t
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 2*B
    · exact t.matchDiag 0 n (by omega) (by omega) (by omega) (by omega)
    let k : ℤ := i.b - n
    have e := congrArg₂ (· - ·)
      (recurrence γ hbar t.leftPeriod s i pos c hu k)
      (recurrence γ hbar t.rightPeriod s i pos c hv k)
    rw [← Finset.sum_sub_distrib, sub_self, Finset.sum_eq_single_of_mem i hi] at e
    · rw [← mul_sub, mul_eq_zero, or_iff_right hne, sub_eq_zero,
        show i.b - k = n by unfold k; omega] at e
      exact e
    · intro j hj hji
      have neq : j.b ≠ i.b := fun eq => hji (Label.ext (pos j hj) eq)
      have := top j hj
      have := i.hb
      have := j.hb
      have lo : 0 ≤ j.b - k := by unfold k; omega
      have hi' : (j.b - k).toNat < n := by unfold k; omega
      have hn := ih _ hi'
      rw [Int.toNat_of_nonneg lo] at hn
      rw [hn, sub_self]

/-- Linear independence for the full original error family. -/
theorem error_independent (ha : A ≤ 14) (t : Tests γ A B U V) :
    LinearIndependent ℂ (fun i : Label A B => error γ U i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  by_contra hne
  let s := Finset.univ.filter (fun i : Label A B => i.a = k.a ∧ c i ≠ 0)
  have mem (j : Label A B) : j ∈ s ↔ j.a = k.a ∧ c j ≠ 0 := by simp [s]
  obtain ⟨i,hi,top⟩ := s.exists_max_image (fun j => j.b) ⟨k, (mem k).mpr ⟨rfl,hne⟩⟩
  have pos (j : Label A B) (hj : j ∈ s) : j.a = i.a :=
    ((mem j).mp hj).1.trans ((mem i).mp hi).1.symm
  have hu : ∑ j ∈ s, c j • error γ U j = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro j hj
    rw [inner_smul_left, inner_sum]
    have eq : ∑ l ∈ s, ⟪error γ U j, c l • error γ U l⟫_ℂ =
        ∑ l, ⟪error γ U j, c l • error γ U l⟫_ℂ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro l _ hl
      rw [inner_smul_right]
      by_cases h : j.a = l.a
      · have cz : c l = 0 := by
          by_contra n
          exact hl ((mem l).mpr ⟨h.symm.trans ((mem j).mp hj).1,n⟩)
        rw [cz, zero_mul]
      rw [off_position γ hbar ha t j l h, mul_zero]
    rw [eq, ← inner_sum, hc, inner_zero_right, mul_zero]
  have hv : ∑ j ∈ s, c j • error γ V j = 0 := by
    have kl := (kl_iff_recovery _).mpr (tests_recovery γ hbar t)
    have gram (j l : Label A B) : ⟪error γ U j, error γ U l⟫_ℂ =
        ⟪error γ V j, error γ V l⟫_ℂ := (kl j l).2
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have e : ⟪∑ j ∈ s, c j • error γ U j, ∑ j ∈ s, c j • error γ U j⟫_ℂ = 0 := by
      rw [hu, inner_zero_right]
    simpa only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, gram] using e
  exact no_phase_relation γ hbar t s i hi pos top c ((mem i).mp hi).2 hu hv

omit hbar γ in
theorem label_card (A B : ℕ) : Fintype.card (Label A B) = (2*A+1)*(2*B+1) := by
  let e : Label A B ≃ Fin (2*A+1) × Fin (2*B+1) :=
    { toFun := fun i =>
        (⟨(i.a + A).toNat, by have := i.ha; omega⟩,
         ⟨(i.b + B).toNat, by have := i.hb; omega⟩)
      invFun := fun p => ⟨p.1.val - (A : ℤ), p.2.val - (B : ℤ), by omega, by omega⟩
      left_inv := by
        intro i
        have := i.ha
        have := i.hb
        apply Label.ext <;> dsimp <;> omega
      right_inv := by
        rintro ⟨i,j⟩
        apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Full rank of the common Gram matrix on the original integer labels,
without assuming distinguishability, minimal length or B positive. -/
theorem gram_rank (ha : A ≤ 14) (t : Tests γ A B U V) :
    (Matrix.gram ℂ (fun i : Label A B => error γ U i)).rank = (2*A+1)*(2*B+1) := by
  classical
  rw [← label_card]
  apply Matrix.rank_of_isUnit
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_gram_ne_zero_iff_linearIndependent]
  exact error_independent γ hbar ha t

end QS.Weyl
