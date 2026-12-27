import Upgrade.General

/-!
Extremal quadrature on the circle (§12). A weighted square Vandermonde
matrix has an explicit inverse from the zero moments. Multiplying in
the opposite order recovers the weights and forces all ratios between
distinct sites to be nontrivial w-th roots of unity.
-/
noncomputable section
namespace QS.Polygon

open scoped ComplexConjugate
open SupportFourier Alternation

variable {ι : Type*} [Fintype ι] {w N : ℕ}

/-- Only positive frequencies are needed for real weights. Distinctness
of the nodes follows as a conclusion. -/
theorem regular (p : ι → ℝ) (z : ι → ℂ) (card : Fintype.card ι = w)
    (pos : ∀ i, 0 < p i) (unit : ∀ i, ‖z i‖ = 1) (norm : ∑ i, p i = 1)
    (mom : ∀ d : ℕ, 0 < d → d < w → ∑ i, (p i : ℂ) * z i ^ d = 0) :
    (∀ i, p i = 1 / w) ∧ (∀ i j, i ≠ j → z j / z i ≠ 1 ∧ (z j / z i)^w = 1) := by
  classical
  have nz (i : ι) : z i ≠ 0 := by
    intro bad
    have := unit i
    simp [bad] at this
  have phase (d : ℤ) (lo : -(w : ℤ) < d) (hi : d < w) (ne : d ≠ 0) :
      ∑ i, (p i : ℂ) * z i ^ d = 0 := by
    by_cases h : 0 ≤ d
    · have e := mom d.toNat (by omega) (by omega)
      simpa only [← zpow_natCast, Int.toNat_of_nonneg h] using e
    · have e := congrArg (starRingEnd ℂ) (mom (-d).toNat (by omega) (by omega))
      simp only [map_sum,map_mul,Complex.conj_ofReal,← zpow_natCast,Int.toNat_of_nonneg
        (show 0 ≤ -d by omega),zpow_neg,map_inv₀,map_zero] at e
      simp only [map_zpow₀, ← Complex.inv_eq_conj (unit _), inv_zpow, inv_inv] at e
      exact e
  let A : Matrix (Fin w) ι ℂ := Matrix.of fun k i => z i ^ (k.val:ℤ)
  let B : Matrix ι (Fin w) ℂ := Matrix.of fun i k => (p i : ℂ) * (z i ^ (k.val:ℤ))⁻¹
  have ab : A*B = 1 := by
    ext k l
    rw [Matrix.mul_apply,Matrix.one_apply]
    have e (i : ι) : A k i * B i l = (p i : ℂ) * z i ^ ((k.val:ℤ)-l.val) := by
      rw [zpow_sub₀ (nz i)]
      simp only [A,B, Matrix.of_apply,div_eq_mul_inv]
      ring
    simp only [e]
    split
    · rename_i h
      subst l
      simp [← Complex.ofReal_sum,norm]
    · rename_i ne
      exact phase _ (by omega) (by omega) (by omega)
  have ba : B*A = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by rw [Fintype.card_fin,card])).mp ab
  have columns (i j : ι) :
      (p i:ℂ) * (∑ k ∈ Finset.range w, (z j/z i)^k) = if i=j then 1 else 0 := by
    have e := congrArg (fun M : Matrix ι ι ℂ => M i j) ba
    simp only [Matrix.mul_apply,Matrix.one_apply] at e
    rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro k _
    simp only [A,B, Matrix.of_apply, zpow_natCast,div_eq_mul_inv]
    ring
  have weight (i : ι) : p i = 1 / w := by
    have e := columns i i
    simp [div_self (nz i)] at e
    have hw : w ≠ 0 := by
      intro h
      simp [h] at e
    apply Complex.ofReal_injective
    push_cast
    exact (eq_div_iff (by exact_mod_cast hw : (w:ℂ) ≠ 0)).mpr (by simpa [mul_comm] using e)
  refine ⟨weight,?_⟩
  intro i j ij
  have e := columns i j
  rw [ite_eq_right ij,mul_eq_zero,or_iff_right (Complex.ofReal_ne_zero.mpr (pos i).ne')] at e
  constructor
  · intro ratio
    have c := columns i i
    rw [ratio, ← div_self (nz i)] at e
    rw [e,mul_zero,ite_eq_left rfl] at c
    exact zero_ne_one c
  · have g := geom_sum_mul (z j / z i) w
    rw [e, zero_mul] at g
    exact sub_eq_zero.mp g.symm

def occupied (N : ℕ) (U : ℤ → ℂ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun x => U x ≠ 0)

lemma occupied_iff {U : ℤ → ℂ} {i : ℕ} : i ∈ occupied N U ↔ i < N ∧ U i ≠ 0 := by
  classical
  simp [occupied]

lemma diagonal (U : ℤ → ℂ) (d : ℕ) :
    General.C N U U 0 d =
      ∑ i : ↥(occupied N U), (↑(‖U i.val‖^2):ℂ) * (root N ^ i.val)^d := by
  classical
  let f (i : ℕ) := (↑(‖U i‖^2):ℂ) * (root N ^ i)^d
  have e : (∑ i ∈ occupied N U, f i) = ∑ i ∈ Finset.range N, f i := by
    apply Finset.sum_subset (by intro i h; exact Finset.mem_range.mpr (occupied_iff.mp h).1)
    intro i hi h
    have hz : U i = 0 := by
      by_contra hn
      exact h (occupied_iff.mpr ⟨Finset.mem_range.mp hi,hn⟩)
    simp [f,hz]
  unfold General.C cross
  rw [Weyl.total_sum, ← Finset.sum_subtype (occupied N U) (fun _ => Iff.rfl) f, e]
  apply Finset.sum_congr rfl
  intro i _
  simp only [f, add_zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    SupportFourier.phase,zpow_natCast]

/-- A normalized word on exactly w sites with no moments at frequencies
1 through w−1 must have uniform masses on a regular w-gon. -/
theorem regular_word (U : ℤ → ℂ) (card : (occupied N U).card = w)
    (norm : General.C N U U 0 0 = 1)
    (zero : ∀ d : ℕ, 0 < d → d < w → General.C N U U 0 d = 0) :
    (∀ i ∈ occupied N U, ‖U i‖^2 = 1 / (w:ℝ)) ∧
    (∀ i ∈ occupied N U, ∀ j ∈ occupied N U, i ≠ j →
      root N ^ j / root N ^ i ≠ 1 ∧ (root N ^ j / root N ^ i)^w = 1) := by
  let p (i : ↥(occupied N U)) := ‖U i.val‖^2
  let z (i : ↥(occupied N U)) := root N ^ i.val
  have positive (i) : 0 < p i :=
    pow_pos (norm_pos_iff.mpr (occupied_iff.mp i.property).2) _
  have unit (i) : ‖z i‖ = 1 := by
    have e : ‖root N‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simp only [z,norm_pow,e,one_pow]
  have sum : ∑ i, p i = 1 := by
    have m := diagonal (N:=N) U 0
    simp only [Nat.cast_zero,pow_zero,mul_one,norm] at m
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    exact m.symm
  obtain ⟨mass,polygon⟩ := regular p z (by simpa using card) positive unit sum
    (fun d lo hi => (diagonal (N:=N) U d).symm.trans (zero d lo hi))
  exact ⟨fun i hi => mass ⟨i,hi⟩,fun i hi j hj ne =>
    polygon ⟨i,hi⟩ ⟨j,hj⟩ (fun e => ne (congrArg Subtype.val e))⟩

end QS.Polygon
