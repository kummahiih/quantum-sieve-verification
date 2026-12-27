import Upgrade.Amplitudes

/-! Theorem 5 for arbitrary disjoint periodic masks, expressed with the
complex cyclic comparison sums. The construction uses no uniqueness or
shortness. Both enter only in extracting a selection from the equations. -/
noncomputable section
namespace QS
open SupportFourier Alternation

def Invariant (P : ℤ → Prop) (N : ℕ) : Prop :=
  ∀ i j : ℤ, (N : ℤ) ∣ i-j → P i → P j

lemma Invariant.mul {M : ℕ} {P : ℤ → Prop} (p : Invariant P M) (L : ℕ) :
    Invariant P (M*L) := by
  intro i j h
  rw [Nat.cast_mul] at h
  exact p i j (dvd_trans (dvd_mul_right _ _) h)

structure Valid (P Q : ℤ → Prop) (A B N : ℕ) (U V : ℤ → ℂ) : Prop where
  perU : ∀ i k : ℤ, U (i+k*N) = U i
  perV : ∀ i k : ℤ, V (i+k*N) = V i
  left : ∀ i, U i ≠ 0 → P i
  right : ∀ i, V i ≠ 0 → Q i
  norm : cross N (root N) bar.map U U 0 0 = 1
  mixed : ∀ j d : ℤ, -2*A ≤ j → j ≤ 2*A → -2*B ≤ d → d ≤ 2*B →
    cross N (root N) bar.map U V j d = 0
  matchDiag : ∀ j d : ℤ, -2*A ≤ j → j ≤ 2*A → -2*B ≤ d → d ≤ 2*B →
    cross N (root N) bar.map U U j d = cross N (root N) bar.map V V j d

variable {P Q : ℤ → Prop} {A B N M L : ℕ} {a : ℤ} {xs : List ℤ}

lemma Placed.masses (hn : 0 < N) (p : Placed P Q A (2*B+1) a (a+N) xs) :
    ∃ u v : ℤ → ℝ, (∀ i ∈ xs, 0 ≤ u i ∧ 0 ≤ v i ∧ (0 < u i → P i) ∧ (0 < v i → Q i) ∧ (0 < u i ∨ 0 < v i)) ∧
    (∑ i ∈ xs.toFinset, (u i : ℂ)) = 1 ∧
    ∀ d : ℤ, -2*B ≤ d → d ≤ 2*B →
      (∑ i ∈ xs.toFinset, (u i : ℂ)*(root N ^ i)^d) =
      ∑ i ∈ xs.toFinset, (v i : ℂ)*(root N ^ i)^d := by
  have ord : xs.Pairwise (· < ·) := p.gaps.imp (by intro i j h; omega)
  obtain ⟨μ,mom,sign⟩ := circle_interpolation xs (fun x => root N ^ x)
    (fun x => Real.pi * x / N) p.len ord (by
      intro i
      rw [← half_square, half, ← phase_add]
      congr 1
      ring) (by
      intro i hi j hj lt
      have np : 0 < (N : ℝ) := by positivity
      have one : (j : ℝ) - i < N := by
        exact_mod_cast (show j-i < (N : ℤ) by have := p.bounds i hi; have := p.bounds j hj; omega)
      constructor
      · exact (div_lt_div_iff_of_pos_right np).mpr
          (mul_lt_mul_of_pos_left (Int.cast_lt.mpr lt) Real.pi_pos)
      · rw [← sub_div, ← mul_sub, div_lt_iff₀ np]
        exact mul_lt_mul_of_pos_left one Real.pi_pos)
  let m (i : ℤ) := max (μ i) 0
  let n (i : ℤ) := max (-μ i) 0
  let S := ∑ i ∈ xs.toFinset, m i
  have sp : 0 < S := by
    refine Finset.sum_pos' (fun i _ => le_max_right _ _) ?_
    have l := p.len
    match xs with
    | [] => simp at l
    | [_] => simp at l; omega
    | j :: i :: ys =>
      simp only [List.length_cons] at l
      exact ⟨i, List.mem_toFinset.mpr (by simp),
        lt_of_lt_of_le ((sign [j] ys i rfl).1 (by omega)) (le_max_left _ _)⟩
  refine ⟨fun i => m i / S, fun i => n i / S, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨t,b,e⟩ := List.mem_iff_append.mp hi
    have lab := p.labels t b i e.symm
    have s := sign t b i e.symm
    refine ⟨div_nonneg (le_max_right _ _) sp.le, div_nonneg (le_max_right _ _) sp.le, ?_, ?_, ?_⟩
    · intro pos
      apply lab.1
      by_contra h
      have z := s.2 (by omega)
      simp [m, max_eq_right z.le] at pos
    · intro pos
      apply lab.2
      by_contra h
      have z := s.1 (by omega)
      simp [n, max_eq_right (neg_nonpos.mpr z.le)] at pos
    · by_cases even : b.length % 2 = 0
      · exact .inl (div_pos (lt_of_lt_of_le (s.1 even) (le_max_left _ _)) sp)
      · exact .inr (div_pos (lt_of_lt_of_le (neg_pos.mpr (s.2 (by omega))) (le_max_left _ _)) sp)
  · simp only [Complex.ofReal_div, ← Finset.sum_div, ← Complex.ofReal_sum]
    exact div_self (Complex.ofReal_ne_zero.mpr sp.ne')
  · intro d lo hi
    have hz := mom d (by omega) (by omega)
    rw [← List.sum_toFinset _ ord.nodup] at hz
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans ?_ (show (∑ x ∈ xs.toFinset, (μ x : ℂ) * (root N ^ x)^d) /
      (S : ℂ) = 0 by rw [hz, zero_div])
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : μ i = m i - n i := by
      unfold m n
      rcases le_total (μ i) 0 with l | l
      · rw [max_eq_right l, max_eq_left (neg_nonneg.mpr l)]; ring
      · rw [max_eq_left l, max_eq_right (neg_nonpos.mpr l)]; ring
    rw [e, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div]
    ring

theorem placed_valid {x : ℤ} {ys : List ℤ} (hn : 0 < N)
    (hp : Invariant P N) (hq : Invariant Q N) (disjoint : ∀ i, P i → ¬Q i)
    (p : Placed P Q A (2*B+1) x (x+N) ys) :
    ∃ u v : ℤ → ℝ, (∀ i ∈ ys, 0 ≤ u i ∧ 0 ≤ v i ∧ (0 < u i → P i) ∧
      (0 < v i → Q i) ∧ (0 < u i ∨ 0 < v i)) ∧
      Valid P Q A B N (amp ys x N u) (amp ys x N v) := by
  obtain ⟨u,v,s,mass,mom⟩ := p.masses hn
  let U := amp ys x N u
  let V := amp ys x N v
  have pu (i : ℤ) (h : U i ≠ 0) : P i := by
    obtain ⟨mem,pos⟩ := amp_live h
    exact hp _ i (rep_diff x N i) ((s _ mem).2.2.1 pos)
  have pv (i : ℤ) (h : V i ≠ 0) : Q i := by
    obtain ⟨mem,pos⟩ := amp_live h
    exact hq _ i (rep_diff x N i) ((s _ mem).2.2.2.1 pos)
  have dU := amp_diagonal hn p u (fun i hi => (s i hi).1)
  have dV := amp_diagonal hn p v (fun i hi => (s i hi).2.1)
  refine ⟨u,v,s,amp_period _,amp_period _,pu,pv,?_,?_,?_⟩
  · simpa only [zpow_zero, mul_one, mass] using dU 0
  · intro j d l r _ _
    by_cases hj : j = 0
    · subst j
      apply total_zero
      intro i _
      by_cases h : U i = 0
      · unfold U at h; rw [h,zero_mul,zero_mul]
      have z : V i = 0 := by
        by_contra h'
        exact disjoint _ (pu i h) (pv i h')
      unfold V at z
      rw [add_zero,z,bar.zero,mul_zero,zero_mul]
    exact amp_lag p u v j d l r hj
  · intro j d l r lo hi
    by_cases hj : j = 0
    · subst j
      exact (dU d).trans ((mom d lo hi).trans (dV d).symm)
    exact (amp_lag p u u j d l r hj).trans (amp_lag p v v j d l r hj).symm

theorem alternating_sufficient (hn : 0 < N) (hp : Invariant P N) (hq : Invariant Q N)
    (disjoint : ∀ i, P i → ¬Q i) (pack : Packing P Q A B N) :
    ∃ U V, Valid P Q A B N U V := by
  obtain ⟨x,route⟩ := pack
  obtain ⟨ys,p,_⟩ := route.placed
  obtain ⟨_,_,_,valid⟩ := placed_valid hn hp hq disjoint p
  exact ⟨_,_,valid⟩

/-- Unique ordered crossings are required only on tested displacements. -/
def UniquePairs (P Q : ℤ → Prop) (A M : ℕ) : Prop :=
  ∀ j : ℤ, -2*A ≤ j → j ≤ 2*A → ∀ i k : ℤ,
    P i → Q (i+j) → P k → Q (k+j) → i%M = k%M

theorem alternating_selection (hm : 0 < M) (hl : 0 < L)
    (hp : Invariant P M) (hq : Invariant Q M) (disjoint : ∀ i, P i → ¬Q i)
    (unique : UniquePairs P Q A M) (short : L < 2*(2*B+1)) :
    (∃ U V, Valid P Q A B (M*L) U V) ↔ Packing P Q A B (M*L) := by
  classical
  refine ⟨?_, alternating_sufficient (Nat.mul_pos hm hl) (hp.mul L) (hq.mul L) disjoint⟩
  rintro ⟨U,V,t⟩
  let s (i : ℤ) := decide (P i)
  have labU (i : ℤ) (h : U i ≠ 0) : s i = true := decide_eq_true (t.left i h)
  have labV (i : ℤ) (h : V i ≠ 0) : s i = false :=
    decide_eq_false (fun p => disjoint i p (t.right i h))
  have pairs : ∀ j : ℤ, -2*A ≤ j → j ≤ 2*A → uniqueCross M U V j := by
    intro j l r i k u v u' v'
    exact unique j l r i k (t.left _ u) (t.right _ v) (t.left _ u') (t.right _ v')
  obtain ⟨x,ys,hx,mem,_,len,alt,gaps⟩ := alternating_necessary hm hl short U V s
    t.perU t.perV labU labV pairs t.norm t.mixed
    (fun d => t.matchDiag 0 d (by omega) (by omega))
  refine ⟨x, arcs_of_alternation (ys := ys) ?_ (labV x hx) len
    (SupportAlternation.alternating_prefix _ _ _ _ alt) gaps⟩
  intro i hi
  have live := mem i (by simp at hi ⊢; tauto)
  rcases live with u | v
  · exact ⟨fun _ => t.left _ u, by simp [labU _ u]⟩
  · exact ⟨by simp [labV _ v], fun _ => t.right _ v⟩

end QS
