import Upgrade.Full

/-! A repeated integer row and an alternating second word attain the
first full-occupancy bound with rational amplitude ratios. -/
noncomputable section
namespace QS.Full
open SupportPrice SupportFourier
open scoped ComplexConjugate

variable {A B L : ℕ}

def intRow (x : ℤ) : ℤ :=
  if x%6 = 3 then (if x%30 = 3 then -3 else 2) else 0

def row (x : ℤ) : ℂ := intRow x

lemma row_support (x : ℤ) : row x ≠ 0 ↔ x%6 = 3 := by
  by_cases hx : x%6 = 3
  · by_cases hr : x%30 = 3 <;> simp [row, intRow, hr, hx]
  · simp [row, intRow, hx]

lemma row_period (x k : ℤ) : row (x+k*30) = row x := by
  unfold row intRow
  rw [show (x+k*30)%6 = x%6 by omega, show (x+k*30)%30 = x%30 by omega]

lemma row_step (x : ℤ) : row (x+30) = row x := by simpa using row_period x 1

lemma row_cycles : Periodic L row := by
  intro x k
  rw [show x+k*(↑(30*L : ℕ) : ℤ) = x+k*(L:ℤ)*30 by push_cast; ring, row_period]

lemma one_block (h : ℤ) (hh : h = -6 ∨ h = 6) :
    (∑ x ∈ Finset.range 30, row x * conj (row (x+h))) = 0 := by
  have e : (∑ x ∈ Finset.range 30, intRow x * intRow (x+h)) = 0 := by
    rcases hh with rfl | rfl <;> decide
  unfold row
  simp only [map_intCast]
  exact_mod_cast e

lemma all_blocks (h : ℤ) (hh : h = -6 ∨ h = 6) (L : ℕ) :
    total (30*L) (fun x => row x * conj (row (x+h))) = 0 := by
  induction L with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, total_add, ih, zero_add]
    refine Eq.trans (total_congr 30 _ (fun x => row x * conj (row (x+h))) ?_) ?_
    · intro x _
      rw [show (↑(30*k+x : ℕ) : ℤ) = x+k*30 by push_cast; ring,
        add_right_comm (x:ℤ) (k*30) h, row_period, row_period]
    · rw [Weyl.total_sum, one_block h hh]

lemma row_self (hL : 0 < L) (len : 2*(2*B+1) ≤ L)
    (h d : ℤ) (small : -8 ≤ h ∧ h ≤ 8) (dl : -2*B ≤ d) (dh : d ≤ 2*B)
    (off : h ≠ 0 ∨ d ≠ 0) : Weyl.C (circle L hL) row row h d = 0 := by
  by_cases hd : d = 0
  · subst d
    by_cases hm : h % 6 = 0
    · have h6 : h = -6 ∨ h = 6 := by omega
      unfold Weyl.C cross
      simp only [zero_mul, zpow_zero, mul_one]
      exact all_blocks h h6 L
    · apply total_zero
      intro x _
      by_cases hx : row x = 0
      · rw [hx, zero_mul, zero_mul]
      have hy : row (x+h) = 0 := by
        by_contra ne
        have := (row_support _).mp ne
        have := (row_support _).mp hx
        omega
      rw [hy, bar.zero, mul_zero, zero_mul]
  · apply cancel hL row_cycles row_cycles h d 30 _ (gap hL d (by omega) (by omega) hd)
    intro x
    unfold term
    rw [add_right_comm x 30 h, row_step, row_step, mul_add, mul_comm d 30, add_chi hL]
    ring

lemma integral_tone (ha : A ≤ 4) (hL : 0 < L) (len : L = 2*(2*B+1)) (x : ℤ) :
    ∃ n : ℤ, tone A B L x = n := by
  unfold tone
  split
  · have eq : freq A B x = 2*(B:ℤ)+1 := by simp [freq, ha]
    let m := 30*freq A B x*(x/30)
    have sq : (chi L m)^2 = 1 := by
      rw [sq, ← add_chi hL]
      apply Eq.trans _ (show chi L 0 = 1 from (circle L hL).zero)
      apply (chi_primitive hL _ _).mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨x/30, by unfold m; rw [eq, len]; push_cast; ring⟩
    rcases sq_eq_one_iff.mp sq with pos | neg
    · exact ⟨1, by rw [Int.cast_one]; exact pos⟩
    · exact ⟨-1, by rw [Int.cast_neg, Int.cast_one]; exact neg⟩
  · exact ⟨0, by simp⟩

def RationalRatios (U : ℤ → ℂ) : Prop :=
  ∀ x y, U y ≠ 0 → ∃ q : ℚ, U x / U y = (q : ℂ)

lemma ratios {U : ℤ → ℂ} {s : ℂ} (nz : s ≠ 0) (ints : ∀ x, ∃ n : ℤ, U x = n) :
    RationalRatios (scaled s U) := by
  intro x y _
  obtain ⟨n,hn⟩ := ints x
  obtain ⟨m,hm⟩ := ints y
  refine ⟨(n:ℚ)/m, ?_⟩
  unfold scaled
  rw [hn,hm,mul_div_mul_right _ _ nz]
  push_cast
  rfl

theorem rational_upper (hL : 0 < L) (ha : A ≤ 4) (len : L = 2*(2*B+1)) :
    ∃ U V : ℤ → ℂ, Tests (circle L hL) A B U V ∧
      (∀ x, x%6 = 3 → U x ≠ 0) ∧ (∀ x, x%30 = 5 ∨ x%30 = 25 → V x ≠ 0) ∧
      RationalRatios U ∧ RationalRatios V ∧
      Weyl.OrthogonalImages (Weyl.family (circle L hL) A B U V) := by
  obtain ⟨u,v,nu,nv,t,ho⟩ := build (A:=A) (B:=B) hL (by omega) (by omega)
    (by omega) row_cycles row_support row_step
    (fun h d l r => row_self hL (B:=B) (by omega) h d (by omega))
  exact ⟨_,_,t, fun x hx => mul_ne_zero ((row_support x).mpr hx) nu,
    fun x hx => mul_ne_zero ((tone_support x).mpr hx) nv,
    ratios nu (fun x => ⟨intRow x,rfl⟩), ratios nv (integral_tone ha hL len), ho⟩

end QS.Full
