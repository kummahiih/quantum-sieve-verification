import Upgrade.Examples
import Upgrade.Gram
import Upgrade.Full
import Upgrade.Bands

/-! Exact minima with positive period count and fixed original Weyl labels. -/
noncomputable section
namespace QS

open SupportPrice Weyl
variable {A B L : ℕ} {U V : ℤ → ℂ}

/-- Subset masks, separate normalization and coherent recovery on the
span of all corrupted words. No equation comparing the two logical words
is part of this definition. -/
def Code (A B L : ℕ) (hL : 0 < L) (U V : ℤ → ℂ) : Prop :=
  Periodic L U ∧ Periodic L V ∧ (∀ x, U x ≠ 0 → x%6 = 3) ∧
  (∀ x, V x ≠ 0 → x%30 = 5 ∨ x%30 = 25) ∧
  C (circle L hL) U U 0 0 = 1 ∧ C (circle L hL) V V 0 0 = 1 ∧
  Recovery (family (circle L hL) A B U V)

theorem code_iff (hL : 0 < L) : Code A B L hL U V ↔ Tests (circle L hL) A B U V :=
  (tests_iff _ (fun _ => rfl) _ _).symm

def possible (A B : ℕ) : Set ℕ :=
  {L | ∃ (hL : 0 < L) (U V : ℤ → ℂ), Code A B L hL U V}

def readable (A B : ℕ) : Set ℕ :=
  {L | ∃ (hL : 0 < L) (U V : ℤ → ℂ), Code A B L hL U V ∧
    OrthogonalImages (family (circle L hL) A B U V)}

def full (A B : ℕ) (flat : Bool) : Set ℕ :=
  {L | ∃ (hL : 0 < L) (U V : ℤ → ℂ), Code A B L hL U V ∧
    (∀ x, x%6 = 3 → U x ≠ 0) ∧ (∀ x, x%30 = 5 ∨ x%30 = 25 → V x ≠ 0) ∧
    (flat = true → Full.Flat U ∧ Full.Flat V)}

def fullMin (A B : ℕ) := if A ≤ 4 then 2*(2*B+1) else 3*(2*B+1)
def optionalMin (A B : ℕ) := if A ≤ 6 then 2*B+1 else if A ≤ 9 then 3*B+2 else 4*B+2
def orthogonalMin (A B : ℕ) := if A ≤ 6 then 2*B+1 else 4*B+2

/-- Theorem 1. Both the unrestricted-amplitude and flat cases. -/
theorem period_ranges (ha : 1 ≤ A) (hb : A ≤ 14) (B : ℕ) (flat : Bool) :
    IsLeast (full A B flat) (fullMin A B) := by
  constructor
  · have size : 0 < fullMin A B := by unfold fullMin; split <;> omega
    obtain ⟨U,V,t,u,v,fu,fv,_⟩ := Full.upper (B := B) size hb
      (by unfold fullMin; split <;> omega) (by unfold fullMin; split <;> omega)
    exact ⟨size,U,V,(code_iff size).mpr t,u,v,fun _ => ⟨fu,fv⟩⟩
  · rintro l ⟨hl,U,V,c,u,v,_⟩
    have t := (code_iff hl).mp c
    unfold fullMin
    split
    · have h := full_lower_bound hl ha t (u 3 (by decide)) (v 5 (by decide))
      omega
    · exact full_three_lower_bound hl (by omega) t u v

theorem readable_possible (p : L ∈ readable A B) : L ∈ possible A B := by
  obtain ⟨hl,U,V,c,_⟩ := p
  exact ⟨hl,U,V,c⟩

theorem orthogonal_upper (ha : A ≤ 14) (B : ℕ) : orthogonalMin A B ∈ readable A B := by
  unfold orthogonalMin
  split
  · rename_i h
    obtain ⟨t,o⟩ := small_upper h B (by omega)
    exact ⟨by omega,_,_,(code_iff _).mpr t,o⟩
  · rw [show 4*B+2 = 2*(2*B+1) by omega]
    obtain ⟨t,o⟩ := large_upper ha B (by omega)
    exact ⟨by omega,_,_,(code_iff _).mpr t,o⟩

/-- Theorem 6. Includes existence at the stated minimum. -/
theorem optional_periods (ha : 1 ≤ A) (hb : A ≤ 14) (B : ℕ) :
    IsLeast (possible A B) (optionalMin A B) := by
  constructor
  · have outer := readable_possible (orthogonal_upper hb B)
    by_cases mid : 7 ≤ A ∧ A ≤ 9
    · obtain ⟨U,V,t⟩ := packing_upper (by omega) (middle_packing B mid.2)
      rw [show optionalMin A B = 3*B+2 by unfold optionalMin; split_ifs <;> omega]
      exact ⟨by omega,U,V,(code_iff _).mpr t⟩
    · have e : optionalMin A B = orthogonalMin A B := by
        unfold optionalMin orthogonalMin
        split_ifs <;> omega
      exact e.symm ▸ outer
  · rintro l ⟨hl,U,V,c⟩
    obtain ⟨low,mid,high⟩ := Alternation.optional_lower hl U V ((code_iff hl).mp c)
    unfold optionalMin
    split_ifs <;> omega

/-- Theorem 7 uses the original (a,b) labels throughout. -/
theorem orthogonal_periods (ha : 1 ≤ A) (hb : A ≤ 14) (B : ℕ) :
    IsLeast (readable A B) (orthogonalMin A B) := by
  refine ⟨orthogonal_upper hb B, ?_⟩
  rintro l ⟨hl,U,V,c,o⟩
  have t := (code_iff hl).mp c
  unfold orthogonalMin
  split
  · exact (Alternation.optional_lower hl U V t).1 ha
  · exact orthogonal_lower_bound hl (by omega) t ((original_iff_phase _ (fun _ => rfl) hb t).mp o)

theorem orthogonal_price (ha : 1 ≤ A) (hb : A ≤ 14) (B : ℕ) :
    IsLeast (possible A B) (optionalMin A B) ∧
    IsLeast (readable A B) (optionalMin A B + if 7 ≤ A ∧ A ≤ 9 then B else 0) ∧
    ∀ (L : ℕ) (hl : 0 < L) (U V : ℤ → ℂ), Code A B L hl U V →
      (Matrix.gram ℂ (fun i : Label A B => error (circle L hl) U i)).rank = (2*A+1)*(2*B+1) := by
  refine ⟨optional_periods ha hb B, ?_, fun l hl _ _ c =>
    gram_rank _ (fun _ => rfl) hb ((code_iff hl).mp c)⟩
  rw [show optionalMin A B + (if 7 ≤ A ∧ A ≤ 9 then B else 0) = orthogonalMin A B by
    unfold optionalMin orthogonalMin; split_ifs <;> omega]
  exact orthogonal_periods ha hb B

theorem compulsory_images (hl : 0 < L) (ha : 7 ≤ A) (hb : 1 ≤ B)
    (short : L < 4*B+2) (c : Code A B L hl U V) :
    ¬OrthogonalImages (family (circle L hl) A B U V) := by
  have t := (code_iff hl).mp c
  obtain ⟨d,l,r,n,_,ne⟩ := compulsory_phase_overlap hl hb ha t short
  intro o
  have v := (original_iff _ (fun _ => rfl) U V t.rightPeriod
    (tests_recovery _ (fun _ => rfl) t)).mp o
  exact ne (v 0 d ⟨by omega,by omega,l,r⟩ (.inr n))

theorem zero_phase_images (hl : 0 < L) (ha : A ≤ 14) (c : Code A 0 L hl U V) :
    OrthogonalImages (family (circle L hl) A 0 U V) :=
  (original_iff_phase _ (fun _ => rfl) ha ((code_iff hl).mp c)).mpr
    (by intro d l r n; omega)

def levels (s : Set ℕ) : Set ℕ := {n | ∃ L ∈ s, n = 30*L}

lemma levels_minimum {s : Set ℕ} (h : IsLeast s L) : IsLeast (levels s) (30*L) := by
  refine ⟨⟨L,h.1,rfl⟩, ?_⟩
  rintro n ⟨l,m,rfl⟩
  exact Nat.mul_le_mul_left _ (h.2 m)

/-- The two exact minima count physical levels and quantify over all complex codes. -/
theorem levels_150_180 (ha : 7 ≤ A) (hb : A ≤ 9) :
    IsLeast (levels (possible A 1)) 150 ∧ IsLeast (levels (readable A 1)) 180 ∧
    (∀ (hl : 0 < 5) U V, Code A 1 5 hl U V →
      ¬OrthogonalImages (family (circle 5 hl) A 1 U V)) := by
  have r := levels_minimum (optional_periods (by omega : 1 ≤ A) (by omega) 1)
  have o := levels_minimum (orthogonal_periods (by omega : 1 ≤ A) (by omega) 1)
  rw [show optionalMin A 1 = 5 by unfold optionalMin; split_ifs <;> omega] at r
  rw [show orthogonalMin A 1 = 6 by unfold orthogonalMin; split_ifs <;> omega] at o
  exact ⟨r,o, fun hl _ _ c => compulsory_images hl ha (by decide) (by decide) c⟩

end QS
