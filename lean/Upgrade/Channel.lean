import Upgrade.Decoder

/-! Exact correction for arbitrary finite noise channels in the error span.
The decoder is fixed before the choice of noise, reference, and input matrix.
Tracing out its flag and the physical syndrome gives the identity channel
on all matrices, in particular on all joint density matrices. -/
noncomputable section
namespace QS.Weyl.Channel
open scoped Matrix ComplexConjugate InnerProductSpace

variable {J ι : Type*} [Fintype J] [Fintype ι]
abbrev Space (J : Type*) := EuclideanSpace ℂ J
abbrev Decoder (J : Type*) [Fintype J] :=
  Space J →ₗᵢ[ℂ] Output (Output (Space J))

/-- The Kraus matrix of one linear combination of errors restricted
to the encoded input. -/
def branch (x : ι × Bool → Space J) (c : ι → ℂ) : Matrix J Bool ℂ :=
  Matrix.of fun j k => (∑ i, c i • x (i,k)) j

def column (K : Matrix J Bool ℂ) (k : Bool) : Space J := WithLp.toLp 2 fun j => K j k

/-- The extended Kraus matrix for one fixed flag b and one syndrome
coordinate j. The reference index is passed through unchanged. -/
def component (R : Type*) [DecidableEq R] (D : Decoder J)
    (K : Matrix J Bool ℂ) (b : Bool) (j : J) : Matrix (R × Bool) (R × Bool) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then (D (column K q.2)) b p.2 j else 0

/-- The two inner sums implement the partial trace over the decoder's
auxiliary flag and its syndrome. The outer sum is over noise branches. -/
def decode {T R : Type*} [Fintype T] [Fintype R] [DecidableEq R]
    (D : Decoder J) (K : T → Matrix J Bool ℂ) (ρ : Matrix (R × Bool) (R × Bool) ℂ) :=
  ∑ t, ∑ b, ∑ j, component R D (K t) b j * ρ * (component R D (K t) b j)ᴴ

variable {x : ι × Bool → Space J} {s : ι → Space J} {D : Decoder J}

lemma branch_decode (hd : ∀ i k, D (x (i,k)) = tag false (tag k (s i)))
    (c : ι → ℂ) (k : Bool) :
    D (column (branch x c) k) = tag false (tag k (∑ i, c i • s i)) := by
  change D (∑ i, c i • x (i,k)) = _
  simp only [map_sum,map_smul,hd]

lemma tag_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (k l : Bool) (x : E) : tag k x l = if l = k then x else 0 :=
  PiLp.single_apply 2 _ k x l

lemma component_scalar (R : Type*) [DecidableEq R]
    (hd : ∀ i k, D (x (i,k)) = tag false (tag k (s i)))
    (c : ι → ℂ) (b : Bool) (j : J) :
    component R D (branch x c) b j =
      (if b = false then (∑ i, c i • s i) j else 0) •
      (1 : Matrix (R × Bool) (R × Bool) ℂ) := by
  ext ⟨r,k⟩ ⟨u,l⟩
  simp only [component,Matrix.of_apply,branch_decode hd,tag_apply]
  by_cases hu : r = u <;> cases b <;> cases k <;> cases l <;>
    simp [hu,tag_apply]

lemma branch_norm (hd : ∀ i k, D (x (i,k)) = tag false (tag k (s i)))
    (c : ι → ℂ) :
    ((branch x c)ᴴ * branch x c) false false =
      ∑ j, star ((∑ i, c i • s i) j) * (∑ i, c i • s i) j := by
  have e := D.inner_map_map (column (branch x c) false) (column (branch x c) false)
  rw [branch_decode hd, tag_inner, ite_eq_left rfl, tag_inner, ite_eq_left rfl] at e
  rw [Matrix.mul_apply]
  simpa only [PiLp.inner_apply,RCLike.inner_apply,column,WithLp.ofLp_toLp,
    Matrix.conjTranspose_apply,Complex.star_def,mul_comm] using e.symm

lemma scalar_action {M : Type*} [Fintype M] [DecidableEq M] (a : ℂ) (ρ : Matrix M M ℂ) :
    (a • (1 : Matrix M M ℂ)) * ρ * (a • (1 : Matrix M M ℂ))ᴴ = (star a * a) • ρ := by
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,smul_smul]

theorem exact_recovery (h : Recovery x) :
    ∃ D : Decoder J,
    ∀ (T R : Type) [Fintype T] [Fintype R] [DecidableEq R] (c : T → ι → ℂ),
      (∑ t, (branch x (c t))ᴴ * branch x (c t)) = 1 →
      ∀ ρ : Matrix (R × Bool) (R × Bool) ℂ, decode D (fun t => branch x (c t)) ρ = ρ := by
  obtain ⟨s,D,hd⟩ := (register_iff _).mpr h
  refine ⟨D,?_⟩
  intro T R _ _ _ c tp ρ
  have norm := congrArg (fun M : Matrix Bool Bool ℂ => M false false) tp
  simp only [Matrix.sum_apply,branch_norm hd,Matrix.one_apply_eq] at norm
  unfold decode
  simp only [component_scalar R hd,scalar_action,Fintype.sum_bool,ite_true,
    Bool.true_eq_false,ite_false,mul_zero,zero_smul,Finset.sum_const_zero,zero_add]
  simp only [← Finset.sum_smul]
  rw [norm, one_smul]


/-- A trace-preserving physical channel restricted along an isometric encoder
is trace preserving on the logical system. -/
theorem restrict_tp [DecidableEq J] {T : Type*} [Fintype T]
    (U : Matrix J Bool ℂ) (hu : Uᴴ * U = 1)
    (K : T → Matrix J J ℂ) (tp : ∑ t, (K t)ᴴ * K t = 1) :
    ∑ t, (K t * U)ᴴ * (K t * U) = 1 := by
  calc
    _ = Uᴴ * (∑ t, (K t)ᴴ * K t) * U := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = 1 := by rw [tp,Matrix.mul_one,hu]

lemma branch_eq (U : Matrix J Bool ℂ) (Y : ι → Matrix J J ℂ)
    (hx : ∀ i k j, x (i,k) j = (Y i * U) j k) (c : ι → ℂ) :
    branch x c = (∑ i, c i • Y i) * U := by
  ext j k
  rw [Matrix.sum_mul]
  simp [branch,Matrix.smul_mul,Matrix.sum_apply,hx]

/-- One decoder simultaneously corrects every trace-preserving noise channel
with Kraus operators in the span of Y, on every logical/reference matrix. -/
theorem physical_recovery [DecidableEq J] (h : Recovery x)
    (U : Matrix J Bool ℂ) (hu : Uᴴ * U = 1)
    (Y : ι → Matrix J J ℂ) (hx : ∀ i k j, x (i,k) j = (Y i * U) j k) :
    ∃ D : Decoder J,
    ∀ (T R : Type) [Fintype T] [Fintype R] [DecidableEq R]
      (K : T → Matrix J J ℂ) (c : T → ι → ℂ),
      (∀ t, K t = ∑ i, c t i • Y i) →
      (∑ t, (K t)ᴴ * K t) = 1 →
      ∀ ρ : Matrix (R × Bool) (R × Bool) ℂ, decode D (fun t => K t * U) ρ = ρ := by
  obtain ⟨D,hd⟩ := exact_recovery h
  refine ⟨D,?_⟩
  intro T R _ _ _ K c hk tp ρ
  have e (t : T) : K t * U = branch x (c t) := by
    rw [hk,branch_eq U Y hx]
  have code := restrict_tp U hu K tp
  simp only [e] at code ⊢
  exact hd T R c code ρ

end QS.Weyl.Channel
