import Upgrade.CosetCard

/-! Exact squared lengths for the one-direction integer kernel of §8. -/
namespace QS.Lattice
open Finset
variable {T a : ℕ} {c : ℕ → ℕ → ℤ}

def lengthSq (T a : ℕ) (c : ℕ → ℕ → ℤ) := ∑ t ∈ range 3, ∑ j ∈ J T a, (c t j)^2

def AllLive (T a : ℕ) (c : ℕ → ℕ → ℤ) := ∀ t ∈ range 3, ∀ j ∈ J T a, c t j ≠ 0

theorem repeated_length {v : ℕ → ℤ}
    (rep : ∀ t ∈ range 3, ∀ j ∈ J T a, c t j = v j) :
    lengthSq T a c = 3 * ∑ j ∈ J T a, (v j)^2 := by
  unfold lengthSq
  calc
    _ = ∑ _t ∈ range 3, ∑ j ∈ J T a, (v j)^2 :=
      sum_congr rfl fun t ht => sum_congr rfl fun j hj => by rw [rep t ht j hj]
    _ = _ := by simp

theorem length_lower (hT : 0 < T) (sf : Squarefree T) (hc : Nat.Coprime T 6)
    (hK : K T a 3 c) (hn : ¬ Zero T a 3 c) : 6 ≤ lengthSq T a c := by
  obtain ⟨v,hv,rep⟩ := (K_three a hT sf hc c).mp hK
  rw [repeated_length rep]
  obtain ⟨i,hi,vi⟩ : ∃ i ∈ J T a, v i ≠ 0 := by
    by_contra! h
    exact hn fun t ht j hj => (rep t ht j hj).trans (h j hj)
  obtain ⟨j,hj,hij,vj⟩ : ∃ j ∈ J T a, j ≠ i ∧ v j ≠ 0 := by
    by_contra! h
    exact vi ((sum_eq_single_of_mem i hi h).symm.trans hv)
  have ss : ({i,j} : Finset ℕ) ⊆ J T a := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have low := sum_le_sum_of_subset_of_nonneg (f := fun k => (v k)^2) ss
    (fun k _ _ => sq_nonneg (v k))
  simp only [sum_insert (show i ∉ ({j} : Finset ℕ) by simp [hij.symm]), sum_singleton] at low
  have pi := sq_pos_of_ne_zero vi
  have pj := sq_pos_of_ne_zero vj
  omega

theorem live_length_lower (hc : AllLive T a c) :
    3 * ((J T a).card : ℤ) ≤ lengthSq T a c := by
  calc
    _ = ∑ _t ∈ range 3, ∑ _j ∈ J T a, (1:ℤ) := by simp
    _ ≤ _ := sum_le_sum fun t ht => sum_le_sum fun j hj => by
      have := sq_pos_of_ne_zero (hc t ht j hj)
      omega

/-- Attainment by the repeated difference of any two distinct coordinates. -/
theorem difference (hT : 0 < T) (sf : Squarefree T) (hc : Nat.Coprime T 6)
    {i j : ℕ} (hi : i ∈ J T a) (hj : j ∈ J T a) (ne : i ≠ j) :
    let c := fun (_ k : ℕ) => (if i = k then (1:ℤ) else 0) - (if j = k then 1 else 0)
    K T a 3 c ∧ ¬ Zero T a 3 c ∧ lengthSq T a c = 6 := by
  intro c
  have rep : ∀ t ∈ range 3, ∀ j ∈ J T a, c t j = c 0 j := fun _ _ _ _ => rfl
  refine ⟨(K_three a hT sf hc c).mpr ⟨c 0,?_,rep⟩,?_,?_⟩
  · simp [c, sum_sub_distrib, hi, hj]
  · intro hn
    have := hn 0 (by decide) i hi
    simp [c, ne.symm] at this
  · have eq (k : ℕ) : (c 0 k)^2 = (if i = k then (1:ℤ) else 0) + (if j = k then 1 else 0) := by
      dsimp [c]
      split_ifs with h h' <;> norm_num
      omega
    rw [repeated_length rep]
    simp [eq, sum_add_distrib, hi, hj]

/-- Every partition of the row into two equally sized parts gives a minimizer. -/
theorem balanced (hT : 0 < T) (sf : Squarefree T) (hc : Nat.Coprime T 6)
    {s : Finset ℕ} (hs : s ⊆ J T a) (even : (J T a).card = s.card + s.card) :
    let c := fun (_ k : ℕ) => (if k ∈ s then (2:ℤ) else 0) - 1
    K T a 3 c ∧ AllLive T a c ∧ lengthSq T a c = 3 * ((J T a).card : ℤ) := by
  intro c
  have rep : ∀ t ∈ range 3, ∀ j ∈ J T a, c t j = c 0 j := fun _ _ _ _ => rfl
  refine ⟨(K_three a hT sf hc c).mpr ⟨c 0,?_,rep⟩,?_,?_⟩
  · dsimp [c]
    rw [sum_sub_distrib, sum_ite_mem (J T a) s (fun _ => (2:ℤ)), inter_eq_right.mpr hs]
    simp [even]
    omega
  · intro t _ j _
    dsimp [c]
    split <;> norm_num
  · have h (k : ℕ) : (c 0 k)^2 = 1 := by dsimp [c]; split <;> norm_num
    rw [repeated_length rep]
    simp [h]

theorem metric_minima (a : ℕ) (ht : 2 < T) (sf : Squarefree T) (hc : Nat.Coprime T 6) :
    IsLeast {d : ℤ | ∃ c, K T a 3 c ∧ ¬ Zero T a 3 c ∧ lengthSq T a c = d} 6 ∧
    IsLeast {d : ℤ | ∃ c, K T a 3 c ∧ AllLive T a c ∧ lengthSq T a c = d} (3*(T.totient:ℤ)) := by
  have hT : 0 < T := by omega
  have card := card_J a hT hc
  rw [← card]
  obtain ⟨m,hm⟩ := Nat.totient_even ht
  have pos := Nat.totient_pos.mpr hT
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < (J T a).card by omega)
  obtain ⟨s,hs,hsize⟩ := exists_subset_card_eq (show m ≤ (J T a).card by omega)
  refine ⟨⟨⟨_,difference hT sf hc hi hj ne⟩,?_⟩,⟨⟨_,balanced hT sf hc hs (by omega)⟩,?_⟩⟩
  · rintro _ ⟨c,hK,hn,rfl⟩
    exact length_lower hT sf hc hK hn
  · rintro _ ⟨c,_,hl,rfl⟩
    exact live_length_lower hl

end QS.Lattice
