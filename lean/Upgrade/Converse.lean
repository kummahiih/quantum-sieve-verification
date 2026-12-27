import Upgrade.Frequencies
import Upgrade.Full

/-! Sufficiency of the normal form for every allowed row, including both
assignments of the second word's two frequencies. -/
noncomputable section
namespace QS.Bands

open SupportPrice SupportFourier
open scoped ComplexConjugate

variable {L A B : ℕ} {U V : ℤ → ℂ} {f g : ℤ}

lemma remove_periodic (hL : 0 < L) (p : Periodic L U) (k : ℤ) :
    Periodic L (remove L k U) := by
  intro x n
  unfold remove
  rw [p]
  congr 1
  apply (chi_primitive hL _ _).mpr
  exact Int.emod_eq_zero_of_dvd ⟨-k*n, by push_cast; ring⟩

lemma normal_step (hL : 0 < L) (form : NormalForm L B U V f g)
    (x : ℤ) (hx : x%30 = 5 ∨ x%30 = 25) :
    V (x+30) = V x * tone L (if x%30 = 5 then f else g) := by
  have shift (r m : ℤ) (hr : x%30 = r)
      (shape : ∀ t : ℤ, V (30*t+r) = V r * chi L (30*m*t)) :
      V (x+30) = V x * tone L m := by
    have ex : V x = V r * chi L (30*m*(x/30)) := by
      exact (congrArg V (show x = 30*(x/30)+r by omega)).trans (shape _)
    rw [show x+30 = 30*(x/30+1)+r by omega, shape, ex, mul_add, mul_one, Full.add_chi hL, tone]
    ring
  rcases hx with h|h
  · rw [ite_eq_left h]
    exact shift 5 f h form.2.2.2.1
  · rw [ite_eq_right (by omega : x%30 ≠ 5)]
    exact shift 25 g h form.2.2.2.2

lemma normal_first (hL : 0 < L) (sat : L = 3*(2*B+1))
    (p : Periodic L U) (mask : ∀ x, U x ≠ 0 → x%6 = 3)
    (form : NormalForm L B U V f g)
    (h d : ℤ) (lo : -28 ≤ h) (hi : h ≤ 28) (dl : -2*B ≤ d) (dh : d ≤ 2*B)
    (off : h ≠ 0 ∨ d ≠ 0) : Weyl.C (circle L hL) U U h d = 0 := by
  by_cases hd : d = 0
  · subst d
    by_cases hm : h%6 = 0
    · have h5 : (h/6)%5 ≠ 0 := by omega
      generalize hj : h/6 = j at h5
      rw [show h = 6*j by omega, row_sum hL form.2.1 mask, form.2.2.1 _ h5, mul_zero]
    · apply total_zero
      intro i _
      by_cases hz : U i = 0
      · rw [hz,zero_mul,zero_mul]
      have h' : U (i+h) = 0 := by
        by_contra hn
        have := mask _ hz
        have := mask _ hn
        omega
      rw [h',bar.zero,mul_zero,zero_mul]
  · apply Full.cancel hL p p h d 30 _ (Full.gap hL d (by omega) (by omega) hd)
    intro x
    unfold Full.term
    rw [add_right_comm x 30 h, form.2.1, form.2.1, mul_add, mul_comm d 30, Full.add_chi hL]
    ring

lemma normal_second (hL : 0 < L) (sat : L = 3*(2*B+1))
    (p : Periodic L V) (mask : ∀ x, V x ≠ 0 → x%30 = 5 ∨ x%30 = 25)
    (form : NormalForm L B U V f g)
    (h d : ℤ) (lo : -28 ≤ h) (hi : h ≤ 28) (dl : -2*B ≤ d) (dh : d ≤ 2*B)
    (off : h ≠ 0 ∨ d ≠ 0) : Weyl.C (circle L hL) V V h d = 0 := by
  let m := if h = 0 then 0 else if h = -10 ∨ h = 20 then f-g else g-f
  have order := form.1
  have bound : -(L:ℤ) < d+m ∧ d+m < L ∧ d+m ≠ 0 := by
    unfold m
    split
    · omega
    · split <;> omega
  apply Full.cancel hL p p h d 30 _ (Full.gap hL (d+m) bound.1 bound.2.1 bound.2.2)
  intro x
  unfold Full.term
  rw [add_right_comm x 30 h]
  have z (y : ℤ) (hy : V y = 0) : V (y+30) = 0 := by
    by_cases hm : y%30 = 5 ∨ y%30 = 25
    · rw [normal_step hL form _ hm, hy, zero_mul]
    by_contra h'
    have := mask _ h'
    omega
  by_cases hx : V x = 0
  · rw [z _ hx,hx]
    ring
  by_cases hy : V (x+h) = 0
  · rw [z _ hy,hy,map_zero]
    ring
  let k := fun y : ℤ => if y%30 = 5 then f else g
  have mx := mask _ hx
  have my := mask _ hy
  have me : k x - k (x+h) = m := by
    unfold k m
    repeat' first | split | omega
  rw [normal_step hL form _ mx, normal_step hL form _ my, map_mul]
  change V x * tone L (k x) * (conj (V (x+h)) * conj (tone L (k (x+h)))) * _ = _
  unfold tone
  rw [Full.conj_chi hL, mul_add, Full.add_chi hL,
    show 30*(d+m) = (30*k x + -(30*k (x+h))) + d*30 by rw [← me]; ring,
    Full.add_chi hL, Full.add_chi hL]
  ring

lemma normal_mixed (hL : 0 < L) (sat : L = 3*(2*B+1))
    (pu : Periodic L U) (pv : Periodic L V)
    (um : ∀ x, U x ≠ 0 → x%6 = 3)
    (vm : ∀ x, V x ≠ 0 → x%30 = 5 ∨ x%30 = 25)
    (form : NormalForm L B U V f g)
    (h d : ℤ) (dl : -2*B ≤ d) (dh : d ≤ 2*B) :
    Weyl.C (circle L hL) U V h d = 0 := by
  let m := if (3+h)%6 = 5 then f else g
  have order := form.1
  have bound : -(L:ℤ) < d-m ∧ d-m < 0 := by unfold m; split <;> omega
  apply Full.cancel hL pu pv h d 30 _ (Full.gap hL (d-m) bound.1 (by omega) (by omega))
  intro x
  unfold Full.term
  rw [add_right_comm x 30 h, form.2.1]
  by_cases hu : U x = 0
  · simp [hu]
  by_cases hv : V (x+h) = 0
  · have z : V (x+h+30) = 0 := by
      by_cases hm : (x+h)%30 = 5 ∨ (x+h)%30 = 25
      · rw [normal_step hL form _ hm,hv,zero_mul]
      by_contra h'
      have := vm _ h'
      omega
    simp [hv,z]
  have hx := um _ hu
  have hy := vm _ hv
  have me : (if (x+h)%30 = 5 then f else g) = m := by unfold m; split <;> split <;> omega
  rw [normal_step hL form _ hy, me, map_mul, tone, Full.conj_chi hL,
    mul_add, Full.add_chi hL, show 30*(d-m) = -(30*m) + d*30 by ring, Full.add_chi hL]
  ring

/-- For normalized periodic words with exactly the two required masks,
the criterion is bidirectional. The forward direction determines the
frequencies and row correlations, and the reverse proves every comparison. -/
theorem classification (hL : 0 < L) (hA : 10 ≤ A) (hi : A ≤ 14)
    (sat : L = 3*(2*B+1))
    (pu : Periodic L U) (pv : Periodic L V)
    (um : ∀ x, U x ≠ 0 ↔ x%6 = 3)
    (vm : ∀ x, V x ≠ 0 ↔ x%30 = 5 ∨ x%30 = 25)
    (nu : Weyl.C (circle L hL) U U 0 0 = 1)
    (nv : Weyl.C (circle L hL) V V 0 0 = 1) :
    Tests (circle L hL) A B U V ↔
      ∃ k f g : ℤ, NormalForm L B (remove L k U) (remove L k V) f g := by
  constructor
  · intro t
    obtain ⟨k,f,g,form,_⟩ := normal_form hL hA sat t (fun x => (um x).mpr) (fun x => (vm x).mpr)
    exact ⟨k,f,g,form⟩
  rintro ⟨k,f,g,form⟩
  have p := remove_periodic hL pu k
  have q := remove_periodic hL pv k
  have u (x : ℤ) (hx : remove L k U x ≠ 0) := (um _).mp (left_ne_zero_of_mul hx)
  have v (x : ℤ) (hx : remove L k V x ≠ 0) := (vm _).mp (left_ne_zero_of_mul hx)
  refine ⟨pu,pv,fun x => (um x).mp,fun x => (vm x).mp,nu,?_,?_⟩
  · intro h d _ _ dl dh
    have e := normal_mixed hL sat p q u v form h d dl dh
    rw [remove_cross] at e
    exact (mul_eq_zero.mp e).resolve_right (chi_nonzero _ _)
  · intro h d lo up dl dh
    by_cases off : h ≠ 0 ∨ d ≠ 0
    · have a := normal_first hL sat p u form h d (by omega) (by omega) dl dh off
      have b := normal_second hL sat q v form h d (by omega) (by omega) dl dh off
      rw [remove_cross] at a b
      exact mul_right_cancel₀ (chi_nonzero _ _) (a.trans b.symm)
    simp only [not_or, not_not] at off
    rw [off.1,off.2]
    exact nu.trans nv.symm

end QS.Bands
end
