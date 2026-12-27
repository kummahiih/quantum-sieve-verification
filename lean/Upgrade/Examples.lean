import Upgrade.Endpoint
import Upgrade.Selection

/-! The two orthogonal constructions and the middle placement of §10. -/
noncomputable section
namespace QS

open SupportPrice SupportFourier Weyl
open scoped ComplexConjugate
variable {A B L : ℕ}

def factor (L : ℕ) : ℂ := ↑((Real.sqrt (L : ℝ))⁻¹)

theorem normalized (hL : 0 < L) :
    (L : ℂ) * (factor L * bar.map (factor L)) = 1 := by
  change _ * (factor L * conj (factor L)) = 1
  unfold factor
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  simp [hL.ne']

theorem signs : fixesSigns bar.map := by
  exact ⟨bar.zero, bar.one, by change conj (-1 : ℂ) = -1; simp⟩

theorem root_eq (hL : 0 < L) : (circle L hL).χ 1 ^ (30*L : ℕ) = 1 := by
  rw [frequency, ← (circle L hL).zero]
  apply ((circle L hL).primitive _ _).mpr
  simp

/-- Uniform rescaling preserves all vanishing tests. -/
theorem normalize_family (hL : 0 < L) (f : Bool → ℤ → ℂ)
    (per : ∀ j, Periodic L (f j))
    (u : ∀ i, f false i ≠ 0 → maskU i) (v : ∀ i, f true i ≠ 0 → maskV i)
    (g : ∀ (j k : Bool) (h d : ℤ), Window A B h d →
      C (circle L hL) (f j) (f k) h d =
      if j = k ∧ h = 0 ∧ d = 0 then (L : ℂ) else 0) :
    let U := fun i => f false i * factor L
    let V := fun i => f true i * factor L
    Tests (circle L hL) A B U V ∧ OrthogonalImages (family (circle L hL) A B U V) := by
  let z (j : Bool) (i : ℤ) := f j i * factor L
  have gram (j k : Bool) (h d : ℤ) (win : Window A B h d) :
      C (circle L hL) (z j) (z k) h d =
      if j = k ∧ h = 0 ∧ d = 0 then 1 else 0 := by
    have e : C (circle L hL) (z j) (z k) h d =
        C (circle L hL) (f j) (f k) h d * (factor L * bar.map (factor L)) := by
      unfold C cross z
      rw [← total_scale]
      apply total_congr
      intro i _
      rw [bar.mul]
      ring
    rw [e, g j k h d win]
    split
    · exact normalized hL
    · exact zero_mul _
  have p (j : Bool) : Periodic L (z j) := by
    intro x k
    unfold z
    rw [per j]
  have t : Tests (circle L hL) A B (z false) (z true) := by
    refine ⟨p false, p true, fun i h => u i (left_ne_zero_of_mul h),
      fun i h => v i (left_ne_zero_of_mul h), ?_, ?_, ?_⟩
    · exact gram false false 0 0 ⟨by omega,by omega,by omega,by omega⟩
    · intro h d l r lo hi
      simpa using gram false true h d ⟨l,r,lo,hi⟩
    · intro h d l r lo hi
      have e := gram false false h d ⟨l,r,lo,hi⟩
      have e' := gram true true h d ⟨l,r,lo,hi⟩
      simp only [true_and] at e e'
      exact e.trans e'.symm
  refine ⟨t, (original_iff _ (fun _ => rfl) _ _ t.rightPeriod
    (tests_recovery _ (fun _ => rfl) t)).mpr ?_⟩
  intro h d hd ne
  rw [gram _ _ h d hd, ite_eq_right]
  tauto

def small (B : ℕ) (j : Bool) (i : ℤ) := sparse j i * factor (2*B+1)
def large (B : ℕ) (j : Bool) (i : ℤ) := word j i * factor (2*(2*B+1))

theorem small_upper (ha : A ≤ 6) (B : ℕ) (hL : 0 < 2*B+1) :
    Tests (circle _ hL) A B (small B false) (small B true) ∧
    OrthogonalImages (family (circle _ hL) A B (small B false) (small B true)) := by
  apply normalize_family hL sparse
  · intro j x k
    unfold sparse
    rw [show (x+k*↑(30*(2*B+1) : ℕ))%30 = x%30 by
      push_cast; rw [← mul_assoc, mul_comm k, mul_assoc, Int.add_mul_emod_self_left]]
  · intro i h
    simp [sparse, sparseResidue] at h
    unfold maskU
    omega
  · intro i h
    simp [sparse, sparseResidue] at h
    exact .inl h
  · rintro j k h d ⟨l,r,lo,hi⟩
    exact sparse_orthogonal B _ _ j k h d signs (primitive_root _) (root_eq hL)
      (by omega) ⟨lo,hi⟩

theorem large_upper (ha : A ≤ 14) (B : ℕ) (hL : 0 < 2*(2*B+1)) :
    Tests (circle _ hL) A B (large B false) (large B true) ∧
    OrthogonalImages (family (circle _ hL) A B (large B false) (large B true)) := by
  apply normalize_family hL word
  · intro j x k
    have step : x + k*↑(30*(2*(2*B+1)) : ℕ) = x + 60*(k*(2*(B : ℤ)+1)) := by
      push_cast; ring
    rw [step]
    unfold word
    generalize k*(2*(B : ℤ)+1) = m
    rw [show (x+60*m)%30 = x%30 by omega, show ((x+60*m)/30)%2 = (x/30)%2 by omega]
  · intro i h
    have e := (word_support false i).mp h
    simp [residue] at e
    unfold maskU
    omega
  · intro i h
    exact .inl ((word_support true i).mp h)
  · rintro j k h d ⟨l,r,lo,hi⟩
    exact SupportFourier.orthogonal B _ _ j k h d signs (primitive_root _) (root_eq hL)
      (by omega) ⟨lo,hi⟩

theorem three_period_example :
    Tests (circle 3 (by decide)) 1 1 (small 1 false) (small 1 true) ∧
    OrthogonalImages (family (circle 3 (by decide)) 1 1 (small 1 false) (small 1 true)) :=
  small_upper (by decide) 1 (by decide)

theorem packing_upper (hL : 0 < L) (pack : Packing maskU maskV A B (30*L)) :
    ∃ U V, Tests (circle L hL) A B U V := by
  have pu : Invariant maskU 30 := by
    intro i j h
    obtain ⟨k,e⟩ := h
    unfold maskU
    omega
  have pv : Invariant maskV 30 := by
    intro i j h
    obtain ⟨k,e⟩ := h
    unfold maskV
    omega
  obtain ⟨U,V,t⟩ := alternating_sufficient (by omega) (pu.mul L) (pv.mul L)
    (by unfold maskU maskV; intro i; omega) pack
  have e : (circle L hL).χ 1 = Alternation.root (30*L) := by
    change chi L 1 = _
    simp [chi, Alternation.root]
  refine ⟨U,V,t.perU,t.perV,t.left,t.right,?_,?_,?_⟩
  · rw [e]; exact t.norm
  · rw [e]; exact t.mixed
  · rw [e]; exact t.matchDiag

end QS
