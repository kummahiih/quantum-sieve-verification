import Upgrade.Alternation

/-! A cyclic placement is a chain of V–U–V arcs closing one turn later.
The repeated endpoint is not a selected site. The masks are on integer lifts. -/
namespace QS
open SupportAlternation

inductive Arcs (P Q : ℤ → Prop) (A : ℕ) : ℕ → ℤ → ℤ → Prop
  | start (x : ℤ) : Arcs P Q A 0 x x
  | next {n : ℕ} {x u y z : ℤ} (q : Q x) (p : P u)
      (left : 2*(A : ℤ) < u-x) (right : 2*(A : ℤ) < y-u)
      (tail : Arcs P Q A n y z) : Arcs P Q A (n+1) x z

variable {P Q : ℤ → Prop} {A N B w : ℕ} {a z : ℤ}

def Packing (P Q : ℤ → Prop) (A B N : ℕ) : Prop :=
  ∃ x : ℤ, Arcs P Q A (2*B+1) x (x+N)

theorem Arcs.snoc {u y : ℤ} (h : Arcs P Q A w a z) (q : Q z) (p : P u)
    (left : 2*(A : ℤ) < u-z) (right : 2*(A : ℤ) < y-u) : Arcs P Q A (w+1) a y := by
  induction h with
  | start => exact .next q p left right (.start _)
  | next q' p' l r _ ih => exact .next q' p' l r (ih q left)

def maskU (x : ℤ) : Prop := x%6 = 3
def maskV (x : ℤ) : Prop := x%30 = 5 ∨ x%30 = 25

theorem of_chain {C : ℤ} (h : SubsetGaps.Chain C w a z) (le : (A : ℤ) ≤ C) :
    Arcs maskU maskV A w a z := by
  induction h with
  | start => exact .start _
  | extend _ edge ih =>
    obtain ⟨q,p,_,l,r⟩ := edge
    exact ih.snoc q p (by omega) (by omega)

theorem middle_packing (B : ℕ) (ha : A ≤ 9) :
    Packing maskU maskV A B (30*(3*B+2)) := by
  refine ⟨5, ?_⟩
  rw [show (5 : ℤ) + (↑(30*(3*B+2) : ℕ)) = 5+30*(3*(B : ℤ)+2) by omega]
  exact of_chain (SubsetGaps.middle_placement B) (by omega)

theorem arcs_of_alternation {s : ℤ → Bool} {ys : List ℤ}
    (masks : ∀ i ∈ a :: ys, (s i = true → P i) ∧ (s i = false → Q i))
    (start : s a = false) (len : ys.length+1 = 2*w)
    (alt : Alternates s false ys) (gaps : Gaps A a (ys ++ [z])) :
    Arcs P Q A w a z := by
  induction w generalizing a ys with
  | zero => omega
  | succ n ih =>
    cases ys with
    | nil => simp at len; omega
    | cons u us =>
      have q := (masks a (by simp)).2 start
      have hu := (Bool.not_eq_false _).mp alt.1
      have p := (masks u (by simp)).1 hu
      cases us with
      | nil =>
        simp at len
        obtain rfl : n = 0 := by omega
        exact .next q p gaps.1 gaps.2.1 (.start _)
      | cons y ys =>
        have hy : s y = false := (Bool.not_eq_true _).mp (by rw [← hu]; exact alt.2.1)
        simp only [List.length_cons] at len
        have rest : Alternates s false ys := hy ▸ alt.2.2
        exact .next q p gaps.1 gaps.2.1
          (ih (fun i hi => masks i (.tail _ (.tail _ hi))) hy (by omega) rest gaps.2.2)

/-- The parity of the number of remaining nodes determines the mask
of a node. Bounds at the right include the cyclic closing gap. -/
structure Placed (P Q : ℤ → Prop) (A w : ℕ) (a z : ℤ) (xs : List ℤ) : Prop where
  len : xs.length = 2*w
  bounds : ∀ i ∈ xs, a ≤ i ∧ i + 2*A < z
  gaps : xs.Pairwise (fun i j => 2*(A : ℤ) < j-i)
  labels : ∀ (l r : List ℤ) i, l ++ i :: r = xs →
    (r.length % 2 = 0 → P i) ∧ (r.length % 2 = 1 → Q i)

theorem Placed.prepend {x u y : ℤ} {n : ℕ} {xs : List ℤ}
    (h : Placed P Q A n y z xs) (hz : y ≤ z) (q : Q x) (p : P u)
    (l : 2*(A : ℤ) < u-x) (r : 2*(A : ℤ) < y-u) :
    Placed P Q A (n+1) x z (x :: u :: xs) := by
  refine ⟨by simp [h.len]; omega, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | rfl | hi
    · omega
    · omega
    · have := h.bounds _ hi
      omega
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, h.gaps⟩⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact l
      · have := h.bounds _ hi
        omega
    · intro i hi
      have := h.bounds _ hi
      omega
  · rintro (_|⟨j,(_|⟨k,t⟩)⟩) b i eq
    · simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      have := h.len
      exact ⟨by simp; omega, fun _ => q⟩
    · simp at eq
      obtain ⟨_,rfl,rfl⟩ := eq
      have := h.len
      exact ⟨fun _ => p, by omega⟩
    · simp at eq
      exact h.labels t b i eq.2.2


theorem Arcs.placed (h : Arcs P Q A w a z) : ∃ xs, Placed P Q A w a z xs ∧ a ≤ z := by
  induction h with
  | start x => exact ⟨[], ⟨rfl, by simp, by simp, by simp⟩, le_rfl⟩
  | @next n x u y z q p l r _ ih =>
    obtain ⟨xs,h,hz⟩ := ih
    exact ⟨x :: u :: xs,h.prepend hz q p l r,by omega⟩

end QS
