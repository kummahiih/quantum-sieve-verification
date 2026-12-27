import Upgrade.CosetCard
import LatticeFiltration.SieveRadius
import Upgrade.UnitErrors
import Upgrade.Classification
import Upgrade.Converse
import Upgrade.Nonrational

/-! Single declaration targets for statements whose clauses were proved
in different modules. All word variables are complex-valued. -/
noncomputable section
namespace QS.Paper
open SupportPrice Weyl Finset
variable {A B L : ℕ}

/-- Theorem 1, including the two separate restrictions on the amplitudes. -/
theorem period_ranges (ha : 1 ≤ A) (hb : A ≤ 14) (B : ℕ) :
    (∀ flat, IsLeast (full A B flat) (fullMin A B)) ∧
    (A ≤ 4 → ∃ (hl : 0 < 2*(2*B+1)) (U V : ℤ → ℂ),
      Code A B _ hl U V ∧ (∀ x, x%6 = 3 → U x ≠ 0) ∧
      (∀ x, x%30 = 5 ∨ x%30 = 25 → V x ≠ 0) ∧
      Full.RationalRatios U ∧ Full.RationalRatios V) := by
  refine ⟨QS.period_ranges ha hb B, fun h => ?_⟩
  have pos : 0 < 2*(2*B+1) := by omega
  obtain ⟨U,V,t,u,v,ru,rv,_⟩ := Full.rational_upper (B:=B) pos h rfl
  exact ⟨pos,U,V,(code_iff pos).mpr t,u,v,ru,rv⟩

/-- Proposition 1, with no restriction to the one-parameter family. -/
theorem integer_minimum :
    IsLeast {n : ℤ | ∃ a b c d e : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 ∧
      a*b+b*c+c*d+d*e+e*a = 0 ∧ a*a+b*b+c*c+d*d+e*e = n} 11 := by
  refine ⟨⟨1,1,-1,-2,2,by decide,by decide,by decide,by decide,by decide,
    SieveRadius.row_attains⟩, ?_⟩
  rintro _ ⟨a,b,c,d,e,ha,hb,hc,hd,he,h,rfl⟩
  exact SieveRadius.row_minimum a b c d e ha hb hc hd he h

/-- Theorem 2 for normalized full words. The right side displays the
two frequency assignments up to common modulation. -/
theorem equality_cases {U V : ℤ → ℂ}
    (hl : 0 < L) (ha : 10 ≤ A) (sat : L = 3*(2*B+1))
    (pu : Periodic L U) (pv : Periodic L V)
    (um : ∀ x, U x ≠ 0 ↔ x%6 = 3)
    (vm : ∀ x, V x ≠ 0 ↔ x%30 = 5 ∨ x%30 = 25)
    (nu : C (circle L hl) U U 0 0 = 1) (nv : C (circle L hl) V V 0 0 = 1) :
    Recovery (family (circle L hl) A B U V) ↔
      A ≤ 14 ∧ ∃ k f g : ℤ, Bands.NormalForm L B (Bands.remove L k U) (Bands.remove L k V) f g := by
  have eq : Recovery (family (circle L hl) A B U V) ↔ Tests (circle L hl) A B U V :=
    ⟨fun r => (code_iff hl).mp ⟨pu,pv,fun x => (um x).mp,fun x => (vm x).mp,nu,nv,r⟩,
      tests_recovery _ (fun _ => rfl)⟩
  rw [eq]
  by_cases hi : A ≤ 14
  · rw [and_iff_right hi]
    exact Bands.classification hl ha hi sat pu pv um vm nu nv
  · exact ⟨fun t => (full_exclusion hl (by omega) sat t
        (fun x => (um x).mpr) (fun x => (vm x).mpr)).elim,
      fun h => (hi h.1).elim⟩

open Primes QS.Lattice in
/-- Theorem 4. In fact every translate a works, including both paper choices. -/
theorem crossing_lattice {q : ℕ} (hq : 7 ≤ q) (a : ℕ) (c : ℕ → ℕ → ℤ) :
    let T := preceding q / 6
    (K T a 1 c ↔ Lattice.Zero T a 1 c) ∧ (K T a 2 c ↔ Lattice.Zero T a 2 c) ∧
    (K T a 3 c ↔ ∃ v : ℕ → ℤ, (∑ j ∈ J T a, v j) = 0 ∧
      ∀ t ∈ range 3, ∀ j ∈ J T a, c t j = v j) := by
  exact (primorial_kernel hq a c).2

/-- Theorem 5. All lengths are allowed in the construction. Uniqueness
per tested displacement and shortness enter only in the converse. -/
theorem alternating_selection {P Q : ℤ → Prop} {M : ℕ} (hm : 0 < M) (hl : 0 < L)
    (hp : Invariant P M) (hq : Invariant Q M) (disjoint : ∀ i, P i → ¬Q i) :
    (Packing P Q A B (M*L) → ∃ U V, General.Correct P Q A B (M*L) U V) ∧
    (UniquePairs P Q A M → L < 2*(2*B+1) →
      ((∃ U V, General.Correct P Q A B (M*L) U V) ↔ Packing P Q A B (M*L))) :=
  ⟨General.sufficient (Nat.mul_pos hm hl) (hp.mul L) (hq.mul L) disjoint,
    General.criterion hm hl hp hq disjoint⟩

end QS.Paper
end
