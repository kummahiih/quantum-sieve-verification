import Upgrade.Primes
import Upgrade.Golden
import Upgrade.Rational

/-! The exact least-prime-factor masks and full-occupancy period sets of §6. -/
noncomputable section
namespace QS.Primes

open SupportPrice Alternation

/-- S is the product of all primes strictly less than q. -/
def preceding (q : ℕ) := ∏ p ∈ Finset.range q with p.Prime, p

theorem preceding_squarefree (q : ℕ) : Squarefree (preceding q) := by
  let s := (Finset.range q).filter Nat.Prime
  have hp (p : ℕ) (h : p ∈ s) : p.Prime := (Finset.mem_filter.mp h).2
  refine Finset.squarefree_prod_of_pairwise_isCoprime (s := s) (f := fun p => p)
    (fun p h q' h' ne => ?_) (fun p h => (hp p h).prime.squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp _ h) (hp _ h')).mpr ne)

theorem preceding_pos (q : ℕ) : 0 < preceding q :=
  Nat.pos_of_ne_zero (preceding_squarefree q).ne_zero

theorem preceding_coprime {q : ℕ} (hq : q.Prime) : q.Coprime (preceding q) := by
  unfold preceding
  apply Nat.Coprime.prod_right
  intro p h
  obtain ⟨hl, hp⟩ := Finset.mem_filter.mp h
  exact (Nat.coprime_primes hq hp).mpr (Finset.mem_range.mp hl).ne'

theorem preceding_dvd {p q : ℕ} (h : p ≤ q) : preceding p ∣ preceding q := by
  unfold preceding
  apply Finset.prod_dvd_prod_of_subset
  exact Finset.filter_subset_filter _ (Finset.range_mono h)

theorem preceding_three : preceding 3 = 2 := by decide
theorem preceding_five : preceding 5 = 6 := by decide
theorem preceding_seven : preceding 7 = 30 := by decide
theorem preceding_eleven : preceding 11 = 210 := by decide

theorem thirty_dvd {q : ℕ} (hq : 7 ≤ q) : 30 ∣ preceding q :=
  preceding_seven ▸ preceding_dvd hq

theorem two_ten_dvd {q : ℕ} (hq : 11 ≤ q) : 210 ∣ preceding q :=
  preceding_eleven ▸ preceding_dvd hq

theorem avoid_prime {p : ℕ} (hp : p.Prime) (x : ℤ) :
    x.natAbs.Coprime p ↔ x%p ≠ 0 := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, ← Int.natCast_dvd_natCast,
      Int.dvd_natAbs, Int.dvd_iff_emod_eq_zero]

/-- At a prime q this is precisely the least-prime-factor predicate,
including on the negative part of the periodic lift. -/
theorem mask_iff (q : ℕ) (x : ℤ) :
    Q q (preceding q) x ↔ (q : ℤ) ∣ x ∧ ∀ p : ℕ, p < q → p.Prime → ¬(p : ℤ) ∣ x := by
  rw [Q, preceding, Nat.coprime_prod_right_iff]
  apply and_congr_right
  intro _
  simp only [Finset.mem_filter, Finset.mem_range, and_imp]
  exact forall_congr' fun p => forall_congr' fun _ => forall_congr' fun hp => by
    rw [avoid_prime hp, Int.dvd_iff_emod_eq_zero]

theorem mask_three : Q 3 (preceding 3) = P := by
  funext x
  apply propext
  rw [Q, preceding_three, avoid_prime Nat.prime_two, Int.dvd_iff_emod_eq_zero]
  unfold P
  omega

theorem mask_five : Q 5 (preceding 5) = (fun x : ℤ => x%30 = 5 ∨ x%30 = 25) := by
  funext x
  apply propext
  rw [Q, preceding_five, show (6 : ℕ) = 2*3 by decide, Nat.coprime_mul_iff_right,
      avoid_prime Nat.prime_two, avoid_prime Nat.prime_three, Int.dvd_iff_emod_eq_zero]
  omega

theorem mask_seven : Q 7 (preceding 7) = Seven.Q := by
  funext x
  apply propext
  rw [Q, preceding_seven, show (30 : ℕ) = 2*(3*5) by decide, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right, avoid_prime Nat.prime_two, avoid_prime Nat.prime_three,
      avoid_prime Nat.prime_five, Int.dvd_iff_emod_eq_zero]
  unfold Seven.Q
  omega

/-- A column condition is imposed on each word separately. -/
def periods (q : ℕ) (R : (ℤ → ℂ) → Prop) : Set ℕ :=
  {L | 0 < L ∧ ∃ U V, General.Correct P (Q q (preceding q)) 1 1 (q*preceding q*L) U V ∧
    (∀ i, P i → U i ≠ 0) ∧ (∀ i, Q q (preceding q) i → V i ≠ 0) ∧ R U ∧ R V}

def unrestricted (_ : ℤ → ℂ) : Prop := True

theorem mem_periods {L q : ℕ} {R : (ℤ → ℂ) → Prop} (hq : 0 < q) (hl : 0 < L) :
    L ∈ periods q R ↔
      ∃ U V, Valid P (Q q (preceding q)) 1 1 (q*preceding q*L) U V ∧
        (∀ i, P i → U i ≠ 0) ∧ (∀ i, Q q (preceding q) i → V i ≠ 0) ∧ R U ∧ R V := by
  change (0 < L ∧ _) ↔ _
  rw [and_iff_right hl]
  simp_rw [General.valid_iff (Nat.mul_pos (Nat.mul_pos hq (preceding_pos q)) hl)]

theorem mem_five {L : ℕ} {R : (ℤ → ℂ) → Prop} (hl : 0 < L) :
    L ∈ periods 5 R ↔
      ∃ U V, Tests (circle L hl) 1 1 U V ∧ (∀ i, i%6 = 3 → U i ≠ 0) ∧
        (∀ i, (i%30 = 5 ∨ i%30 = 25) → V i ≠ 0) ∧ R U ∧ R V := by
  rw [mem_periods (by decide) hl, mask_five, preceding_five,
      show 5*6*L = 30*L by omega]
  have e : root (30*L) = (circle L hl).χ 1 := by
    change root _ = chi L 1
    unfold root chi
    push_cast
    rw [mul_one]
  refine exists_congr fun U => exists_congr fun V => and_congr_left fun _ => ?_
  constructor
  · intro t
    refine ⟨t.perU,t.perV,t.left,t.right,?_,?_,?_⟩
    · rw [← e]; exact t.norm
    · rw [← e]; exact t.mixed
    · rw [← e]; exact t.matchDiag
  · intro t
    refine ⟨t.leftPeriod,t.rightPeriod,t.leftMask,t.rightMask,?_,?_,?_⟩
    · rw [e]; exact t.norm
    · rw [e]; exact t.mixed
    · rw [e]; exact t.matchDiag

theorem five_minima : IsLeast (periods 5 unrestricted) 6 ∧
    IsLeast (periods 5 Full.Flat) 6 ∧ IsLeast (periods 5 Full.RationalRatios) 6 := by
  have lower {R : (ℤ → ℂ) → Prop} {L : ℕ} (h : L ∈ periods 5 R) : 6 ≤ L := by
    obtain ⟨U,V,t,u,v,_⟩ := (mem_five h.1).mp h
    exact full_lower_bound _ (by decide) t (u 3 (by decide)) (v 5 (by decide))
  obtain ⟨U,V,t,u,v,fu,fv,_⟩ := Full.upper (A:=1) (B:=1) (L:=6)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨X,Y,z,x,y,rx,ry,_⟩ := Full.rational_upper (A:=1) (B:=1) (L:=6)
    (by decide) (by decide) (by decide)
  exact ⟨⟨(mem_five (by decide)).mpr ⟨U,V,t,u,v,trivial,trivial⟩,fun _ => lower⟩,
    ⟨(mem_five (by decide)).mpr ⟨U,V,t,u,v,fu,fv⟩,fun _ => lower⟩,
    ⟨(mem_five (by decide)).mpr ⟨X,Y,z,x,y,rx,ry⟩,fun _ => lower⟩⟩

theorem seven_minimum : IsLeast (periods 7 unrestricted) 2 := by
  constructor
  · rw [mem_periods (by decide) (by decide), mask_seven, preceding_seven]
    obtain ⟨U,V,t,u,v⟩ := Seven.construction
    exact ⟨U,V,t,u,v,trivial,trivial⟩
  · intro L h
    by_contra hn
    have hl := h.1
    have e : L = 1 := by omega
    subst L
    rw [mem_periods (by decide) hl, mask_seven, preceding_seven] at h
    obtain ⟨U,V,t,u,v,_⟩ := h
    exact Seven.one_impossible t (u 75 (by unfold P; decide)) (v 77 (by unfold Seven.Q; decide))

end QS.Primes
end
