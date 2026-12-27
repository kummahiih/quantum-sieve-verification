import Upgrade.Certificate
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Sort

/-! The independent finite enumeration of §14. Counts are of pairs passing
the stated support tests, before solving the amplitude equations. -/
namespace QS.Certificate

def sites : List ℕ := [5,25,35,55,65,85,95,115,125,145]

def subsets : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs => let ys := subsets xs; ys ++ ys.map (x :: ·)

def legs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => (x :: xs).zip (xs ++ [x+150])

def eligible (A : ℕ) (g : ℕ × ℕ) : List ℕ :=
  let lo := g.1+2*A+1
  let hi := g.2-2*A
  (List.range' lo (hi-lo)).filter fun i => i%6 == 3

def capacity (A : ℕ) (g : ℕ × ℕ) : ℕ := (eligible A g).length

/-- At each gap, leave it empty or choose a nonempty subset of its eligible sites.
The second argument tracks how many further occupied gaps are necessary. -/
def choices : List ℕ → ℕ → ℕ
  | [], r => if r = 0 then 1 else 0
  | m :: ms, r => choices ms r + (2^m - 1) * choices ms (r-1)

def countU (A : ℕ) (xs : List ℕ) := choices ((legs xs).map (capacity A)) 3

def allowed (xs : List ℕ) : Bool := xs.all (fun x => !xs.contains ((x+10)%150))

def survivors (A : ℕ) := (subsets sites).filter (fun xs => allowed xs && 0 < countU A xs)

def listed : List (List ℕ) :=
  [[55,95,145], [35,95,145], [35,85,145], [35,85,125], [35,85,125,145],
   [35,55,95,145], [25,85,125], [25,65,125], [25,65,115], [25,65,85,125],
   [5,65,115], [5,55,115], [5,55,95], [5,55,95,115], [5,25,65,115]]

set_option maxHeartbeats 1000000 in
theorem survivors_seven : survivors 7 = listed := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem survivors_eight : survivors 8 = listed := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem survivors_nine : survivors 9 = listed := by decide +kernel

theorem subsets_eq (xs : List ℕ) : subsets xs = xs.sublists' := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [subsets, ih, List.sublists'_cons]

theorem enumeration :
    (subsets sites).Nodup ∧ (subsets sites).length = 1024 := by
  rw [subsets_eq, List.nodup_sublists', List.length_sublists']
  decide

theorem mem_sites (i : ℕ) : i ∈ sites ↔ i < 150 ∧ (i%30 = 5 ∨ i%30 = 25) := by
  simp [sites]
  omega

theorem mem_subsets (xs : List ℕ) :
    xs ∈ subsets sites ↔ xs.Pairwise (· < ·) ∧
      ∀ i ∈ xs, i < 150 ∧ (i%30 = 5 ∨ i%30 = 25) := by
  rw [subsets_eq, List.mem_sublists']
  have order : sites.Pairwise (· < ·) := by decide
  constructor
  · intro h
    exact ⟨order.sublist h, fun i hi => (mem_sites i).mp (h.subset hi)⟩
  · rintro ⟨pair,mem⟩
    have sub : xs ⊆ sites := fun i hi => (mem_sites i).mpr (mem i hi)
    exact List.sublist_of_subperm_of_pairwise (pair.nodup.subperm sub)
      (pair.imp (fun h => le_of_lt h)) (order.imp (fun h => le_of_lt h))

theorem mem_survivors (xs : List ℕ) (A : ℕ) :
    xs ∈ survivors A ↔ (xs.Pairwise (· < ·) ∧
      ∀ i ∈ xs, i < 150 ∧ (i%30 = 5 ∨ i%30 = 25)) ∧
      (∀ i ∈ xs, (i+10)%150 ∉ xs) ∧ 0 < countU A xs := by
  simp [survivors, mem_subsets, allowed, List.all_eq_true]

def table := tri.map List.ofFn ++ quad.map List.ofFn

theorem listed_table (xs : List ℕ) : xs ∈ listed ↔ xs ∈ table := by
  have a : listed ⊆ table := by decide +kernel
  have b : table ⊆ listed := by decide +kernel
  exact ⟨fun h => a h, fun h => b h⟩

theorem survivors_eq {A : ℕ} (a : 7 ≤ A) (b : A ≤ 9) : survivors A = listed := by
  rcases (show A = 7 ∨ A = 8 ∨ A = 9 by omega) with rfl|rfl|rfl
  · exact survivors_seven
  · exact survivors_eight
  · exact survivors_nine

theorem table_counts :
    table.map (countU 7) = List.replicate 10 465 ++ List.replicate 5 15 ∧
    table.map (countU 8) = List.replicate 10 45 ++ List.replicate 5 3 ∧
    table.map (countU 9) = List.replicate 10 45 ++ List.replicate 5 3 := by decide +kernel

theorem totals :
    ((survivors 7).map (countU 7)).sum = 4725 ∧
    ((survivors 8).map (countU 8)).sum = 465 ∧
    ((survivors 9).map (countU 9)).sum = 465 := by
  rw [survivors_seven, survivors_eight, survivors_nine]
  decide +kernel

theorem survivor_excluded {z : ℂ} (hz : IsPrimitiveRoot z 150)
    {A : ℕ} (a : 7 ≤ A) (b : A ≤ 9) (xs : List ℕ) (h : xs ∈ survivors A) :
    ∃ (n : ℕ) (x : Fin n → ℕ), xs = List.ofFn x ∧ excluded z x := by
  rw [survivors_eq a b, listed_table, table, List.mem_append] at h
  rcases h with l|r
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp l
    exact ⟨3,x,rfl,(no_masses hz).1 x hx⟩
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp r
    exact ⟨4,x,rfl,(no_masses hz).2 x hx⟩

theorem mem_eligible {x A i j : ℕ} :
    x ∈ eligible A (i,j) ↔ i+2*A < x ∧ x+2*A < j ∧ x%6 = 3 := by
  simp [eligible, List.mem_range']
  constructor
  · rintro ⟨⟨k,hk,h⟩,e⟩
    omega
  · rintro ⟨lo,hi,e⟩
    exact ⟨⟨x-(i+2*A+1),by omega,by omega⟩,e⟩

private lemma first_empty (xs : List ℕ) : ∃ ys, subsets xs = [] :: ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    obtain ⟨ys,h⟩ := ih
    rw [subsets,h]
    exact ⟨_,rfl⟩

private lemma mem_tail {g y : List ℕ} (hg : g.Nodup) :
    y ∈ (subsets g).tail ↔ y ≠ [] ∧ y.Sublist g := by
  obtain ⟨ys, e⟩ := first_empty g
  have n : (subsets g).Nodup := by rw [subsets_eq]; exact List.nodup_sublists'.mpr hg
  rw [e, List.nodup_cons] at n
  have iff : y.Sublist g ↔ y ∈ [] :: ys := by
    rw [← e, subsets_eq, List.mem_sublists']
  rw [iff,e,List.tail_cons,List.mem_cons]
  by_cases ne : y = [] <;> simp [ne, n.1]

def gapTuples : List (List ℕ) → ℕ → List (List (List ℕ))
  | [], r => if r = 0 then [[]] else []
  | g :: gs, r =>
    ((gapTuples gs r).map ([] :: ·)) ++
    (((subsets g).tail ×ˢ gapTuples gs (r-1)).map fun p => p.1 :: p.2)

theorem tuple_count (gs : List (List ℕ)) (r : ℕ) :
    (gapTuples gs r).length = choices (gs.map List.length) r := by
  induction gs generalizing r with
  | nil => by_cases e : r = 0 <;> simp [gapTuples,choices,e]
  | cons g gs ih =>
    simp [gapTuples, List.length_product, choices, subsets_eq, ih]

theorem tuple_nodup (gs : List (List ℕ)) (hg : ∀ g ∈ gs, g.Nodup) (r : ℕ) :
    (gapTuples gs r).Nodup := by
  induction gs generalizing r with
  | nil => by_cases e : r = 0 <;> simp [gapTuples,e]
  | cons g gs ih =>
    have n := hg g (by simp)
    have nd : (subsets g).Nodup := by rw [subsets_eq]; exact List.nodup_sublists'.mpr n
    specialize ih (fun y hy => hg y (by simp [hy]))
    rw [gapTuples, List.nodup_append]
    refine ⟨(ih _).map (fun _ _ e => (List.cons.inj e).2),
      (nd.tail.product (ih _)).map ?_, ?_⟩
    · exact fun _ _ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2
    · intro a ha b hb
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨⟨p,q⟩,hp,rfl⟩ := List.mem_map.mp hb
      exact fun e => ((mem_tail n).mp (List.mem_product.mp hp).1).1 (List.cons.inj e).1.symm

theorem tuple_mem (gs : List (List ℕ)) (hg : ∀ g ∈ gs, g.Nodup) (r : ℕ)
    (ys : List (List ℕ)) :
    ys ∈ gapTuples gs r ↔ List.Forall₂ List.Sublist ys gs ∧
      r ≤ (ys.filter (fun y => !y.isEmpty)).length := by
  induction gs generalizing r ys with
  | nil => cases ys <;> by_cases e : r = 0 <;> simp [gapTuples,e]
  | cons g gs ih =>
    have n := hg g (by simp)
    specialize ih (fun y hy => hg y (by simp [hy]))
    cases ys with
    | nil => simp [gapTuples]
    | cons y ys =>
      cases y with
      | nil => simp [gapTuples,List.forall₂_cons,mem_tail n,ih]
      | cons x xs =>
        simp [gapTuples,List.forall₂_cons,mem_tail n,ih]
        rw [and_assoc]

/-- The gap algorithm counts each tuple of first-word subsets exactly once,
with at least three nonempty gaps. -/
theorem first_word_count (A : ℕ) (xs : List ℕ) :
    let gs := (legs xs).map (eligible A)
    let ts := gapTuples gs 3
    ts.length = countU A xs ∧ ts.Nodup ∧
      ∀ ys, ys ∈ ts ↔ List.Forall₂ List.Sublist ys gs ∧
        3 ≤ (ys.filter (fun y => !y.isEmpty)).length := by
  have n : ∀ g ∈ (legs xs).map (eligible A), g.Nodup := by
    intro g hg
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hg
    exact List.Nodup.filter _ (List.nodup_range' 1)
  exact ⟨by rw [tuple_count,List.map_map]; rfl,tuple_nodup _ n _,tuple_mem _ n _⟩

end QS.Certificate
