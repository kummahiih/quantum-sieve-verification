import Upgrade.Channel

/-! Necessity of Knill–Laflamme from an arbitrary physical recovery
channel. Only four matrix-unit tests for each individual error are used.
The decoder's scalar action on each corrupted qubit is a conclusion. -/
noncomputable section
namespace QS.Weyl.Channel
open scoped Matrix ComplexConjugate InnerProductSpace

variable {J ι T : Type*} [Fintype J] [Fintype T]

/-- The two columns of the corrupted encoding for a single error. -/
def corrupted (x : ι × Bool → Space J) (i : ι) : Matrix J Bool ℂ :=
  Matrix.of fun j k => x (i,k) j

def fixesUnits (M : T → Matrix Bool Bool ℂ) : Prop :=
  ∀ k l : Bool, ∑ t, M t * Matrix.single k l 1 * (M t)ᴴ = Matrix.single k l 1

lemma unit_entry {M : T → Matrix Bool Bool ℂ} (h : fixesUnits M) (k l a b : Bool) :
    ∑ t, M t a k * conj (M t b l) = if k = a ∧ l = b then 1 else 0 := by
  have e := congrArg (fun A : Matrix Bool Bool ℂ => A a b) (h k l)
  cases k <;> cases l <;>
    simpa [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_bool,Matrix.single_apply] using e

lemma all_zero (f : T → ℂ) (h : ∑ t, f t * conj (f t) = 0) : ∀ t, f t = 0 := by
  simp only [Complex.mul_conj,← Complex.ofReal_sum,Complex.ofReal_eq_zero] at h
  intro t
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp h t
      (Finset.mem_univ _))

lemma scalar_kraus {M : T → Matrix Bool Bool ℂ} (h : fixesUnits M) (t : T) :
    M t = M t false false • (1 : Matrix Bool Bool ℂ) := by
  have off (a b : Bool) (ne : b ≠ a) : M t a b = 0 :=
    all_zero (fun t => M t a b) (by simpa [ne] using unit_entry h b b a a) t
  have d (k l : Bool) : ∑ t, M t k k * conj (M t l l) = 1 :=
    by simpa using unit_entry h k l k l
  have eq : M t true true = M t false false := by
    apply sub_eq_zero.mp
    refine all_zero (fun t => M t true true - M t false false) ?_ t
    simp only [map_sub,sub_mul,mul_sub,Finset.sum_sub_distrib,d,sub_self]
  ext a b
  cases a <;> cases b <;> simp [eq,off false true (by decide),off true false (by decide)]

variable [DecidableEq J]

lemma kraus_gram (D : T → Matrix Bool J ℂ) (tp : ∑ t, (D t)ᴴ * D t = 1)
    (U V : Matrix J Bool ℂ) :
    Uᴴ * V = ∑ t, (D t * U)ᴴ * (D t * V) := by
  calc
    _ = Uᴴ * (∑ t, (D t)ᴴ * D t) * V := by rw [tp,Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq J] in
lemma corrupted_entry (x : ι × Bool → Space J) (i j : ι) (k l : Bool) :
    ⟪x (i,k), x (j,l)⟫_ℂ = ((corrupted x i)ᴴ * corrupted x j) k l := by
  simp [corrupted,PiLp.inner_apply,RCLike.inner_apply,Matrix.mul_apply,mul_comm]

/-- A common trace-preserving decoder correcting each individual error
on the four logical matrix units forces all pairwise KL comparisons. -/
theorem necessary_kl (x : ι × Bool → Space J) (D : T → Matrix Bool J ℂ)
    (tp : ∑ t, (D t)ᴴ * D t = 1)
    (fixes : ∀ i, fixesUnits (fun t => D t * corrupted x i)) : KL x := by
  intro i j
  have gram : (corrupted x i)ᴴ * corrupted x j =
      (∑ t, star ((D t * corrupted x i) false false) * (D t * corrupted x j) false false) •
        (1 : Matrix Bool Bool ℂ) := by
    rw [kraus_gram D tp,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro t _
    conv =>
      lhs
      rw [scalar_kraus (fixes i) t,scalar_kraus (fixes j) t]
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
      smul_smul]
  simp only [corrupted_entry,gram,Matrix.smul_apply,Matrix.one_apply,Bool.true_eq_false,
    ite_false,ite_true,smul_zero,and_self,eq_self]

theorem necessary_recovery (x : ι × Bool → Space J) (D : T → Matrix Bool J ℂ)
    (tp : ∑ t, (D t)ᴴ * D t = 1)
    (fixes : ∀ i, fixesUnits (fun t => D t * corrupted x i)) : Recovery x :=
  (kl_iff_recovery x).mp (necessary_kl x D tp fixes)

end QS.Weyl.Channel
