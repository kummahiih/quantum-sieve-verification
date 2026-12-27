import Upgrade.Primorial

/-! The crossing count in §6, with a bound for every phase radius. -/
noncomputable section
namespace QS.Primes

open scoped Classical
open Finset SupportFourier Alternation

/-- Sources of ordered crossings for a single fixed lag. The target
mask is evaluated on the lifted coordinate, so this includes wraparound. -/
def crossings (D E : ℤ → Prop) (N : ℕ) (h : ℤ) :=
  (range N).filter (fun x : ℕ => D x ∧ E (x+h))

/-- The nonzero crossing products need strictly more nodes than there are
consecutive phase comparisons. There is no assumption of uniform amplitudes. -/
theorem crossing_minimum {D E : ℤ → Prop} {A B N : ℕ} {h : ℤ} {U V : ℤ → ℂ}
    (hn : 0 < N) (t : Valid D E A B N U V)
    (u : ∀ i, D i → U i ≠ 0) (v : ∀ i, E i → V i ≠ 0)
    (lo : -2*A ≤ h) (hi : h ≤ 2*A) (live : (crossings D E N h).Nonempty) :
    4*B+2 ≤ (crossings D E N h).card := by
  let s := crossings D E N h
  let m := s.card
  let e : Fin m ≃ ↥s := s.equivFin.symm
  let a (i : ℕ) := if l : i < m then (e ⟨i,l⟩).val else 0
  let prod (x : ℕ) := U x * bar.map (V (x+h))
  let p (i : ℕ) := prod (a i)
  let z (i : ℕ) := root N ^ (a i)
  have at_i (i : Fin m) : a i = (e i).val := by simp [a,i.isLt]
  have mem (i : ℕ) (l : i < m) : a i ∈ s := by
    rw [show a i = (e ⟨i,l⟩).val from at_i ⟨i,l⟩]
    exact (e ⟨i,l⟩).property
  have ltN (i : ℕ) (l : i < m) : a i < N :=
    mem_range.mp (mem_filter.mp (mem i l)).1
  have nz (i : ℕ) (_ : i < m) : z i ≠ 0 := pow_ne_zero _ (root_distinct hn).1
  have sep (i j : ℕ) (lt : i < j) (lj : j < m) : z i ≠ z j := by
    have li := lt.trans lj
    have ne : a i ≠ a j := by
      intro eq
      have ee : e ⟨i,li⟩ = e ⟨j,lj⟩ :=
        Subtype.ext ((at_i ⟨i,li⟩).symm.trans (eq.trans (at_i ⟨j,lj⟩)))
      exact lt.ne (congrArg Fin.val (e.injective ee))
    rcases lt_or_gt_of_ne ne with l|l
    · exact powers_ne (root_distinct hn) _ _ l (ltN j lj)
    · exact (powers_ne (root_distinct hn) _ _ l (ltN i li)).symm
  change 4*B+2 ≤ m
  by_contra small
  have zero (d : ℤ) (dl : -2*B ≤ d) (dh : d < -2*B + m) : moment m z p d = 0 := by
    have all := t.mixed h d lo hi dl (by omega)
    rw [cross, Weyl.total_sum] at all
    let f (x : ℕ) := prod x * root N ^ (d*x)
    have short : ∑ x ∈ s, f x = 0 := by
      refine Eq.trans (sum_subset (filter_subset _ _) ?_) all
      intro x hx ne
      by_cases ux : U x = 0
      · simp [f,prod,ux]
      have vx : V (x+h) = 0 := by
        by_contra live'
        exact ne (mem_filter.mpr ⟨hx,t.left _ ux,t.right _ live'⟩)
      simp [f,prod,vx,bar.zero]
    rw [moment, Weyl.total_sum, ← Fin.sum_univ_eq_sum_range, ← short]
    refine Eq.trans ?_ ((e.sum_comp fun j => f j.val).trans (sum_attach s f))
    apply sum_congr rfl
    intro i _
    change prod (a i) * (root N ^ (a i)) ^ d = f (e i).val
    rw [at_i, ← SupportFourier.phase]
  have pos : 0 < m := card_pos.mpr live
  have dead := vandermonde m z p (-2*B) nz sep zero 0 pos
  obtain ⟨du,dv⟩ := (mem_filter.mp (mem 0 pos)).2
  exact (mul_ne_zero (u _ du) (fun g => v _ dv (SupportGram.conjugate_zero bar _ g))) dead

/-- The unit rectangle admits only the two directions ±2, and any
nonempty direction has at least six ordered crossings. -/
theorem six_crossings {q L : ℕ} {U V : ℤ → ℂ} {h : ℤ}
    (hp : q.Prime) (hq : 3 < q) (hl : 0 < L)
    (t : General.Correct P (Q q (preceding q)) 1 1 (q*preceding q*L) U V)
    (u : ∀ i, P i → U i ≠ 0) (v : ∀ i, Q q (preceding q) i → V i ≠ 0)
    (lo : -2 ≤ h) (hi : h ≤ 2)
    (live : (crossings P (Q q (preceding q)) (q*preceding q*L) h).Nonempty) :
    (h = -2 ∨ h = 2) ∧ 6 ≤ (crossings P (Q q (preceding q)) (q*preceding q*L) h).card := by
  have hn := Nat.mul_pos (Nat.mul_pos hp.pos (preceding_pos q)) hl
  refine ⟨?_, crossing_minimum hn ((General.valid_iff hn U V).mpr t) u v
    (by omega) (by omega) live⟩
  obtain ⟨x,hx⟩ := live
  obtain ⟨a,b⟩ := (mem_filter.mp hx).2
  have skip := ((mask_iff q _).mp b).2
  have two := skip 2 (by omega) Nat.prime_two
  have three := skip 3 hq Nat.prime_three
  unfold P at a
  omega

end QS.Primes
end
