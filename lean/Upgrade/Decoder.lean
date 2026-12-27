import Upgrade.Weyl

/-!
From a decoder on the error span to an isometry on the entire register.
The extra output bit marks the orthogonal complement. On all corrupted
codewords it is fixed to false, so it carries no logical information.
A final factorization treats arbitrary coherent linear combinations of
errors and an arbitrary finite reference system.
-/
noncomputable section
namespace QS.Weyl
open scoped InnerProductSpace ComplexConjugate
open Submodule

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def tag (k : Bool) : E →ₗ[ℂ] Output E where
  toFun := record k
  map_add' := fun _ _ => PiLp.single_add _ _
  map_smul' := by
    intro c u
    apply PiLp.ext
    intro j
    by_cases h : j = k <;> simp [record,h]

lemma tag_inner (k l : Bool) (x y : E) :
    ⟪tag k x, tag l y⟫_ℂ = if k = l then ⟪x,y⟫_ℂ else 0 := record_inner _ _ _ _

/-- D is extended by the identity on the orthogonal complement, in a
separate output summand. -/
theorem extend_decoder (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (D : S →ₗᵢ[ℂ] Output E) :
    ∃ T : E →ₗᵢ[ℂ] Output (Output E), ∀ x : S, T x = tag false (D x) := by
  let T : E →ₗ[ℂ] Output (Output E) :=
    (tag false).comp (D.toLinearMap.comp S.orthogonalProjectionOnto.toLinearMap) +
    (tag true).comp ((tag false).comp (LinearMap.id - S.starProjection.toLinearMap))
  have applyT (x : E) : T x = tag false (D (S.orthogonalProjectionOnto x)) +
      tag true (tag false (x-S.starProjection x)) := rfl
  have preserve (x y : E) : ⟪T x,T y⟫_ℂ = ⟪x,y⟫_ℂ := by
    rw [applyT,applyT]
    simp only [inner_add_left,inner_add_right,tag_inner,ite_true,Bool.false_eq_true,
      Bool.true_eq_false,ite_false,add_zero,zero_add,D.inner_map_map]
    have ex := starProjection_inner_eq_zero x _ (S.starProjection_apply_mem y)
    have ey := starProjection_inner_eq_zero y _ (S.starProjection_apply_mem x)
    have rev : ⟪S.starProjection x,y-S.starProjection y⟫_ℂ = 0 := by
      rw [← inner_conj_symm,ey,map_zero]
    rw [inner_sub_left] at ex
    rw [inner_sub_right] at rev
    change ⟪S.starProjection x,S.starProjection y⟫_ℂ +
      ⟪x-S.starProjection x,y-S.starProjection y⟫_ℂ = _
    rw [inner_sub_left,inner_sub_right,inner_sub_right,
      sub_eq_zero.mp ex,sub_eq_zero.mp rev]
    ring
  refine ⟨T.isometryOfInner preserve, fun x => ?_⟩
  change T x = _
  rw [applyT,orthogonalProjectionOnto_mem_subspace_eq_self,
    starProjection_mem_subspace_eq_self,sub_self,map_zero,map_zero,add_zero]

/-- Whole-register coherent decoding, with a syndrome depending only on
the error index and a fixed auxiliary output bit. -/
def RegisterRecovery (x : ι × Bool → E) : Prop :=
  ∃ (s : ι → E) (D : E →ₗᵢ[ℂ] Output (Output E)),
    ∀ i k, D (x (i,k)) = tag false (tag k (s i))

theorem register_iff [FiniteDimensional ℂ E] (x : ι × Bool → E) :
    RegisterRecovery x ↔ Recovery x := by
  constructor
  · rintro ⟨s,D,hD⟩
    apply (kl_iff_recovery _).mp
    intro i j
    have e (k l : Bool) : ⟪x (i,k),x (j,l)⟫_ℂ =
        if k=l then ⟪s i,s j⟫_ℂ else 0 := by
      rw [← D.inner_map_map,hD,hD,tag_inner,ite_eq_left rfl,tag_inner]
    simp [e]
  · rintro ⟨s,D,hD⟩
    obtain ⟨T,hT⟩ := extend_decoder _ D
    refine ⟨s,T,fun i k => ?_⟩
    have e := hT (generator x (i,k))
    rw [hD] at e
    exact e

/-- The extension of a complex isometry by the identity on a finite
reference register, expressed in the reference basis. -/
def withReference (R : Type*) [Fintype R] (D : E →ₗᵢ[ℂ] F) :
    PiLp 2 (fun _ : R => E) →ₗᵢ[ℂ] PiLp 2 (fun _ : R => F) :=
  let T : PiLp 2 (fun _ : R => E) →ₗ[ℂ] PiLp 2 (fun _ : R => F) :=
    { toFun := fun x => WithLp.toLp 2 fun r => D (x r)
      map_add' := by
        intro x y
        apply PiLp.ext
        intro r
        simp
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro r
        simp }
  T.isometryOfInner (by
    intro x y
    rw [PiLp.inner_apply,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro r _
    exact D.inner_map_map _ _)

/-- A single decoder works for all error coefficients and every
joint logical-reference state. The syndrome on the right is independent
of both the reference coordinate and the logical label. -/
theorem coherent_reference [FiniteDimensional ℂ E] [Fintype ι]
    {x : ι × Bool → E} (h : Recovery x) :
    ∃ (s : ι → E) (D : E →ₗᵢ[ℂ] Output (Output E)),
    ∀ (R : Type) [Fintype R] (ψ : R → Bool → ℂ) (c : ι → ℂ),
      withReference R D (WithLp.toLp 2 fun r =>
        ∑ i, c i • ∑ k, ψ r k • x (i,k)) =
      WithLp.toLp 2 (fun r =>
        tag false (∑ k, ψ r k • tag k (∑ i, c i • s i))) := by
  obtain ⟨s,D,hD⟩ := (register_iff x).mpr h
  refine ⟨s,D,?_⟩
  intro R inst ψ c
  apply PiLp.ext
  intro r
  change D (∑ i, c i • ∑ k, ψ r k • x (i,k)) =
    tag false (∑ k, ψ r k • tag k (∑ i, c i • s i))
  simp only [map_sum,map_smul,hD,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

end QS.Weyl
