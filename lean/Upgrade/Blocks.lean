import Upgrade.Gram
import Upgrade.Polygon

/-! Block form, support size and the subspace interpretation of
orthogonal images of the given errors in §11. -/
noncomputable section
namespace QS.Weyl
open scoped InnerProductSpace ComplexConjugate
open Submodule SupportPrice Polygon

/-- Orthogonality on the original labels is precisely pairwise
orthogonality of their two-generator logical image subspaces. -/
theorem orthogonal_subspaces {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : ι × Bool → E) :
    OrthogonalImages x ↔ ∀ i j, i ≠ j →
      span ℂ (Set.range fun k => x (i,k)) ⟂ span ℂ (Set.range fun k => x (j,k)) := by
  constructor
  · intro h i j ne
    apply Submodule.isOrtho_span.mpr
    rintro u ⟨k,rfl⟩ v ⟨l,rfl⟩
    exact h i j ne k l
  · intro h i j ne k l
    exact Submodule.isOrtho_span.mp (h i j ne) ⟨k,rfl⟩ ⟨l,rfl⟩

variable {L A B : ℕ} {U V : ℤ → ℂ} (hL : 0 < L)
include hL

/-- Entrywise form of I ⊗ (m_(b-b')). The first index i is the bra
and the second j is the ket. -/
theorem gram_blocks (ha : A ≤ 14) (t : Tests (circle L hL) A B U V)
    (i j : Label A B) (k : Bool) :
    Matrix.gram ℂ (fun m => family (circle L hL) A B U V (m,k)) i j =
      if i.a = j.a then C (circle L hL) U U 0 (j.b-i.b) else 0 := by
  let γ := circle L hL
  have eq : ⟪error γ U i,error γ U j⟫_ℂ = ⟪error γ V i,error γ V j⟫_ℂ :=
    ((kl_iff_recovery _).mpr (tests_recovery γ (fun _ => rfl) t) i j).2
  have first : ⟪error γ U i,error γ U j⟫_ℂ =
      if i.a = j.a then C γ U U 0 (j.b-i.b) else 0 := by
    split
    · rename_i e
      rw [error_inner γ (fun _ => rfl) _ _ t.leftPeriod t.leftPeriod,
        e,sub_self,mul_zero,neg_zero,γ.zero,one_mul]
    · rename_i e
      exact off_position γ (fun _ => rfl) ha t i j e
  cases k
  · exact first
  · exact eq.symm.trans first

theorem common_gram (ha : A ≤ 14) (t : Tests (circle L hL) A B U V) :
    Matrix.gram ℂ (fun i : Label A B => error (circle L hL) U i) =
    Matrix.gram ℂ (fun i : Label A B => error (circle L hL) V i) := by
  ext i j
  exact (gram_blocks hL ha t i j false).trans (gram_blocks hL ha t i j true).symm

/-- Restrict the independent zero-position images to their actual
occupied coordinates. The restriction loses no linear combination. -/
theorem phase_card {F : ℤ → ℂ}
    (ind : LinearIndependent ℂ (fun i : Label A B => error (circle L hL) F i)) :
    2*B+1 ≤ (occupied (30*L) F).card := by
  let b (i : Fin (2*B+1)) : Label A B := ⟨0,i.val - (B:ℤ),by omega,by omega⟩
  have inj : Function.Injective b := by
    intro i j h
    have e := congrArg Label.b h
    dsimp [b] at e
    omega
  let X (i : Fin (2*B+1)) := error (circle L hL) F (b i)
  have ix : LinearIndependent ℂ X := ind.comp b inj
  let Y (i : Fin (2*B+1)) (j : ↥(occupied (30*L) F)) :=
    X i ⟨j.val,(occupied_iff.mp j.property).1⟩
  have iy : LinearIndependent ℂ Y := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp ix c
    apply PiLp.ext
    intro j
    simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,PiLp.zero_apply]
    by_cases h : F j.val = 0
    · apply Finset.sum_eq_zero
      intro i _
      simp [X,error,b,h]
    · let y : ↥(occupied (30*L) F) := ⟨j.val,occupied_iff.mpr ⟨j.isLt,h⟩⟩
      have e := congrFun hc y
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
      exact e
  simpa only [Fintype.card_fin,Module.finrank_pi,Fintype.card_coe] using
    iy.fintype_card_le_finrank

theorem occupied_bounds (ha : A ≤ 14) (t : Tests (circle L hL) A B U V) :
    2*B+1 ≤ (occupied (30*L) U).card ∧ 2*B+1 ≤ (occupied (30*L) V).card := by
  have a := error_independent (circle L hL) (fun _ => rfl) ha t
  have b : LinearIndependent ℂ (fun i : Label A B => error (circle L hL) V i) := by
    rw [← Matrix.posDef_gram_iff_linearIndependent, ← common_gram hL ha t]
    exact Matrix.posDef_gram_of_linearIndependent a
  exact ⟨phase_card hL a,phase_card hL b⟩

end QS.Weyl
