import Upgrade.Irregular

/-! The three cases for the original Weyl images at the exact minimum. -/
noncomputable section
namespace QS
open SupportPrice Alternation Weyl SupportFourier

variable {A B L : ℕ} {a : ℤ} {xs : List ℤ}

def overlapExample (A B L : ℕ) : Prop :=
  ∃ (hl : 0 < L) (U V : ℤ → ℂ), Code A B L hl U V ∧
    ¬OrthogonalImages (family (circle L hl) A B U V)

/-- A site off the common grid, in either of the two words. -/
theorem one_exception (hL : 0 < L) (hB : 0 < B) (ha : A ≤ 14)
    (p : Placed maskU maskV A (2*B+1) a (a+↑(30*L : ℕ)) xs)
    (D r j : ℤ) (size : 30*(L : ℤ) = D*(2*B+1))
    (hj : j ∈ xs) (out : j % D ≠ r % D)
    (ex : (maskU j ∧ ∀ i ∈ xs, maskU i → i ≠ j → i%D = r%D) ∨
          (maskV j ∧ ∀ i ∈ xs, maskV i → i ≠ j → i%D = r%D)) :
    overlapExample A B L := by
  have pu : Invariant maskU 30 := by
    rintro i k ⟨m,e⟩
    unfold maskU
    omega
  have pv : Invariant maskV 30 := by
    rintro i k ⟨m,e⟩
    unfold maskV
    omega
  have dis : ∀ i, maskU i → ¬maskV i := by unfold maskU maskV; intro i; omega
  obtain ⟨u,v,s,t⟩ := placed_valid (by omega) (pu.mul L) (pv.mul L) dis p
  let U := amp xs a (30*L) u
  let V := amp xs a (30*L) v
  have e : (circle L hL).χ 1 = root (30*L) := by change chi L 1 = _; simp [chi, root]
  have tests : Tests (circle L hL) A B U V := by
    refine ⟨t.perU,t.perV,t.left,t.right,?_,?_,?_⟩
    · rw [e]; exact t.norm
    · rw [e]; exact t.mixed
    · rw [e]; exact t.matchDiag
  refine ⟨hL,U,V,(code_iff _).mpr tests,?_⟩
  intro o
  have zero := (original_iff_phase _ (fun _ => rfl) ha tests).mp o
  unfold C at zero
  rw [e] at zero
  obtain ⟨_,_,mu,mv,live⟩ := s j hj
  rcases ex with ⟨h,others⟩ | ⟨h,others⟩
  · have uj := live.resolve_right (fun k => dis j h (mv k))
    apply irregular_moment hL hB D r j size p u (fun i hi => (s i hi).1) hj uj out
      (fun i hi pos => others i hi ((s i hi).2.2.1 pos))
    intro d lo hi nd
    exact (t.matchDiag 0 d (by omega) (by omega) lo hi).trans (zero d lo hi nd)
  · have vj := live.resolve_left (fun k => dis j (mu k) h)
    exact irregular_moment hL hB D r j size p v (fun i hi => (s i hi).2.1) hj vj out
      (fun i hi pos => others i hi ((s i hi).2.2.2.1 pos)) zero

theorem short_overlap (ha : A ≤ 4) (hB : 0 < B) : overlapExample A B (2*B+1) := by
  obtain ⟨ys,p,tail⟩ := regular_tail (A := A) (2*B-1) 65 30 (.inl ⟨rfl,ha⟩) (by decide)
  have q := p.prepend (x := 25) (u := 45) (by omega) (by simp [maskV]) (by simp [maskU])
    (by omega) (by omega)
  have r := q.prepend (x := 5) (u := 15) (by omega) (by simp [maskV]) (by simp [maskU])
    (by omega) (by omega)
  rw [show 2*B-1+1+1 = 2*B+1 by omega,
    show (65 : ℤ)+30*↑(2*B-1 : ℕ) = 5+↑(30*(2*B+1) : ℕ) by omega] at r
  refine one_exception (by omega) hB (by omega) r 30 5 25 (by omega) (by simp) (by decide)
    (.inr ⟨by simp [maskV],?_⟩)
  intro i hi hv ne
  simp only [List.mem_cons] at hi
  rcases hi with rfl | rfl | rfl | rfl | hi
  · decide
  · exact False.elim ((by simp [maskV] : ¬maskV 15) hv)
  · contradiction
  · exact False.elim ((by simp [maskV] : ¬maskV 45) hv)
  · exact (tail i hi).1 rfl hv

theorem long_overlap (ha : A ≤ 12) (hB : 0 < B) : overlapExample A B (4*B+2) := by
  obtain ⟨ys,p,tail⟩ := regular_tail (A := A) (2*B) 65 60 (.inr ⟨rfl,ha⟩) (by decide)
  have r := p.prepend (x := 5) (u := 39) (by omega) (by simp [maskV]) (by simp [maskU])
    (by omega) (by omega)
  rw [show (65 : ℤ)+60*↑(2*B : ℕ) = 5+↑(30*(4*B+2) : ℕ) by omega] at r
  refine one_exception (by omega) hB (by omega) r 60 33 39 (by omega) (by simp) (by decide)
    (.inl ⟨by simp [maskU],?_⟩)
  intro i hi hu ne
  simp only [List.mem_cons] at hi
  rcases hi with rfl | rfl | hi
  · exact False.elim ((by simp [maskU] : ¬maskU 5) hu)
  · contradiction
  · exact (tail i hi).2 rfl hu

/-- Theorem 8. The two existential statements classify all possibilities
at the recovery minimum. The B=0 clause covers every feasible length. -/
theorem overlap_classification (ha : 1 ≤ A) (hb : A ≤ 14) (B : ℕ) :
    IsLeast (possible A B) (optionalMin A B) ∧
    (optionalMin A B ∈ readable A B ↔ B = 0 ∨ A ≤ 6 ∨ 10 ≤ A) ∧
    (overlapExample A B (optionalMin A B) ↔ 0 < B ∧ (A ≤ 4 ∨ 7 ≤ A ∧ A ≤ 12)) ∧
    (B = 0 → ∀ (L : ℕ) (hl : 0 < L) (U V : ℤ → ℂ), Code A B L hl U V →
      OrthogonalImages (family (circle L hl) A B U V)) := by
  refine ⟨optional_periods ha hb B, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_⟩
  · intro h
    have le := (orthogonal_periods ha hb B).2 h
    unfold orthogonalMin optionalMin at le
    split_ifs at le <;> omega
  · intro e
    rw [show optionalMin A B = orthogonalMin A B by
      unfold optionalMin orthogonalMin; split_ifs <;> omega]
    exact orthogonal_upper hb B
  · rintro ⟨hl,U,V,c,ne⟩
    have t := (code_iff hl).mp c
    constructor
    · by_contra! h
      obtain rfl : B = 0 := by omega
      exact ne (zero_phase_images hl hb c)
    · by_contra! h
      apply ne
      by_cases sh : A ≤ 6
      · exact Forced.short_forced hl (by omega) sh (by unfold optionalMin; split_ifs; omega) t
      · exact Forced.long_forced hl (by omega) hb (by unfold optionalMin; split_ifs <;> omega) t
  · rintro ⟨b,small|⟨mid,top⟩⟩
    · rw [show optionalMin A B = 2*B+1 by unfold optionalMin; split_ifs <;> omega]
      exact short_overlap small b
    · by_cases h : A ≤ 9
      · obtain ⟨hl,U,V,c⟩ := (optional_periods ha hb B).1
        exact ⟨hl,U,V,c,compulsory_images hl mid b (by unfold optionalMin; split_ifs <;> omega) c⟩
      · rw [show optionalMin A B = 4*B+2 by unfold optionalMin; split_ifs <;> omega]
        exact long_overlap top b
  · rintro rfl l hl U V c
    exact zero_phase_images hl hb c

end QS
