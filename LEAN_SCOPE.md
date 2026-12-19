# What the Lean proofs establish about compulsory overlap

[Theorem 7 in the paper](paper/quantum-sieve.pdf) · [Lean source](lean/LatticeFiltration/SupportPrice.lean) · [All declaration names](DECLARATIONS.tsv) · [Claim map](CLAIM_MAP.md)

## Two implications for the prescribed supports

**Compulsory overlap.** Take $q=5$, integer radii $A\ge7$, $B\ge1$, and $L\ge1$ periods of 30 sites. On the cyclic register, let the two normalized words use subsets of the classes with least prime factors 3 and 5, respectively. Suppose they satisfy the Knill–Laflamme comparisons for all $X^a Z^b$ with $|a|\le A,\ |b|\le B$. If $L<4B+2$, some integer $d$ with $0<|d|\le2B$ satisfies

$$
 C_{UU}(0,d)=C_{VV}(0,d)\ne0.
$$

This is an overlap between two phase errors applied to the **same** logical word. The two logical words still have zero mixed comparisons.

**Orthogonal lower bound.** Take $q=5$, integer radii $A\ge7$, $B\ge1$, and $L\ge1$ periods of 30 sites. Suppose the normalized words obey the least-prime-factor masks 3 and 5, respectively, with vacancies allowed and satisfy the Knill–Laflamme comparisons for every $X^a Z^b$ with $|a|\le A,\ |b|\le B$. If $C_{VV}(0,d)=0$ for all integers $0<|d|\le2B$, then $L\ge4B+2$. Mutually orthogonal images of these original errors suffice for the vanishing assumption. A change of error basis is outside that assumption.

The paper proves attainability separately. For $7\le A\le9$, the shortest code uses $3B+2$ periods. The orthogonal construction uses $4B+2$. The two implications above also hold for larger $A$ by restriction to the smaller rectangle. They do not assert that a short code exists, or that the orthogonal bound is attained at every larger radius.

## Exact declaration types

These three outputs come from Lean 4.34.0 with `#check @`. The witness `d` in the first type is an integer. The notation `↑` indicates a cast. The source uses `l` for the period count $L$, `f,h` for the words $U,V$, and `j,d` for position and phase differences. The value $q=5$ and optional occupancy are encoded by the two masks inside `Tests`. The lower bound on $A$ appears explicitly. The condition on $B$ in the complex application enters through `Endpoint`.

### SupportPrice.raw_compulsory_overlap

```text
@SupportPrice.raw_compulsory_overlap : ∀ {F : Type} [inst : Lean.Grind.Field F] {r : SupportQuadrature.Ray F}
  {bar : SupportQuadrature.Conjugation r} {B l : Nat} (γ : SupportPrice.Circle bar ↑l) (e : SupportPrice.Endpoint γ B)
  (A : Nat),
  7 ≤ A →
    0 < l →
      l < 2 * (2 * B + 1) →
        ∀ (f h : Int → F),
          SupportPrice.Tests γ A B f h →
            ∃ d,
              -2 * ↑B ≤ d ∧
                d ≤ 2 * ↑B ∧
                  d ≠ 0 ∧
                    SupportFourier.cross (30 * l) (γ.χ 1) bar.map f f 0 d =
                        SupportFourier.cross (30 * l) (γ.χ 1) bar.map h h 0 d ∧
                      SupportFourier.cross (30 * l) (γ.χ 1) bar.map h h 0 d ≠ 0
```

### SupportPrice.raw_orthogonal_bound

```text
@SupportPrice.raw_orthogonal_bound : ∀ {F : Type} [inst : Lean.Grind.Field F] {r : SupportQuadrature.Ray F}
  {bar : SupportQuadrature.Conjugation r} {B l : Nat} (γ : SupportPrice.Circle bar ↑l) (e : SupportPrice.Endpoint γ B)
  (A : Nat),
  7 ≤ A →
    0 < l →
      ∀ (f h : Int → F),
        SupportPrice.Tests γ A B f h →
          (∀ (d : Int), -2 * ↑B ≤ d → d ≤ 2 * ↑B → d ≠ 0 → SupportFourier.cross (30 * l) (γ.χ 1) bar.map h h 0 d = 0) →
            2 * (2 * B + 1) ≤ l
```

### SupportPrice.zero_phase_bound

For $B=0$, the two complex endpoints coincide. The preceding application would fail the distinctness hypothesis. The separate theorem below proves $L\ge2$ directly from the masks and comparisons for $A\ge7$. The tested phase interval then contains only zero.

```text
@SupportPrice.zero_phase_bound : ∀ {F : Type} [inst : Lean.Grind.Field F] {r : SupportQuadrature.Ray F}
  {bar : SupportQuadrature.Conjugation r} {l : Nat} (γ : SupportPrice.Circle bar ↑l) (A : Nat),
  7 ≤ A → 0 < l → ∀ (f h : Int → F), SupportPrice.Tests γ A 0 f h → 2 ≤ l
```

## From the hypotheses to the complex circle

Set $N=30L$, $w=2B+1$ and $\delta=\pi/w$. The following choices and analytic verifications supply the inputs to the Lean declarations.

| Lean input | Choice for the paper | Reason and location |
| --- | --- | --- |
| `Lean.Grind.Field F`, `Ray F` | Scalars are complex. Membership in the ray means real and nonnegative. | The ray contains zero and is closed under addition and multiplication. Two members summing to zero both vanish. This supplies the positivity argument in §11. |
| `Conjugation r` | Ordinary complex conjugation | It preserves 0, 1, sums, differences and products. The product of a number and its conjugate is a squared modulus on the ray. See §§2 and 11. |
| `Circle bar L` | $\chi(j)=\exp(2\pi i j/N)$ | Addition multiplies characters, conjugation negates the index, and equality of characters means equality of indices modulo $N$. This is the phase convention in (2). |
| `Endpoint γ B` | $u=e^{i\delta},\ v=e^{-i\delta}$ | For $B\ge1$ they are distinct, inverse and conjugate, and $u^w=-1$. The remaining angular comparison is proved below. |
| `Periodic`, masks in `Tests` | Extend $U,V$ with period $N$. Nonzero $U_x$ requires $x\equiv3\pmod6$. Nonzero $V_x$ requires $x\equiv5,25\pmod{30}$. | The implications allow vacant sites, as in §§9–11. The periods, masks and disjointness fix the two allowed classes. |
| `norm`, `mixed`, `matchDiag` | Use (2) on every integer pair $-2A\le j\le2A$, $-2B\le d\le2B$. | The first word has squared norm one. The mixed sum from $U$ to $V$ vanishes and the two self sums coincide. At $(0,0)$ this gives the second norm. The full comparison condition in §2 supplies all of these equations. |

**Angular input.** In `Endpoint.outside`, $d$ denotes a site displacement. Its two strict inequalities are equivalent to

$$
 \delta < 2\pi d/N < 2\pi-\delta.
$$

Cosine decreases strictly on $[0,\pi]$ and is symmetric about $\pi$. Therefore

$$
 u+v-\chi(d)-\chi(-d)
 =2\bigl(\cos\delta-\cos(2\pi d/N)\bigr)>0.
$$

This proves both ray membership and inequality of the two sums. This local comparison is the only angular ordering required by the two raw declarations.

**Where the gap enters.** Lean derives the separation and the forbidden lag 10 in `SupportPrice.layout_of_tests`. If an open interval of length 60 with integer endpoints contains no occupied point of one word, centering it gives displacements with $d\ge30$ and $N-d\ge30$ modulo $N$. For $L<2w$, these imply $N<2wd$ and $N<2w(N-d)$. The theorem `SupportPrice.mesh` uses this implication with the covering argument in [SupportQuadrature.lean](lean/LatticeFiltration/SupportQuadrature.lean). If both words have only shorter gaps, [SupportObstruction.lean](lean/LatticeFiltration/SupportObstruction.lean) forces the periodic pattern and a nonvanishing tested moment. The raw declarations require neither a gap bound nor an assumed pattern.

The formal covering proof uses the endpoint angle $\delta$ and an algebraic recurrence for the scaled sine coefficients. The paper also treats an enlarged angle to obtain the explicit quantitative estimate. The numerical size bound, the verification of the complex inputs above and the quantum recovery argument remain written mathematics.

## Definitions used by the declarations

The following source excerpts expand the structured assumptions. See [SupportQuadrature.lean](lean/LatticeFiltration/SupportQuadrature.lean) for `Ray` and `Conjugation`, [SupportFourier.lean](lean/LatticeFiltration/SupportFourier.lean) for `total` and `cross`, and [SupportPrice.lean](lean/LatticeFiltration/SupportPrice.lean) for the rest. The ambient field and other implicit parameters are those in the displayed declaration types.

```lean
structure Ray (F : Type) [Field F] where
  mem : F → Prop
  zero : mem 0
  add : ∀ {x y}, mem x → mem y → mem (x+y)
  mul : ∀ {x y}, mem x → mem y → mem (x*y)
  pointed : ∀ {x y}, mem x → mem y → x+y = 0 → x = 0 ∧ y = 0

structure Conjugation (r : Ray F) where
  map : F → F
  zero : map 0 = 0
  one : map 1 = 1
  add : ∀ x y, map (x+y) = map x + map y
  sub : ∀ x y, map (x-y) = map x - map y
  mul : ∀ x y, map (x*y) = map x * map y
  norm : ∀ x, r.mem (x * map x)

structure Circle (bar : Conjugation r) (L : Int) where
  χ : Int → F
  zero : χ 0 = 1
  add : ∀ i j, χ (i+j) = χ i * χ j
  conj : ∀ i, bar.map (χ i) = χ (-i)
  primitive : ∀ i j, χ i = χ j ↔ (i-j) % (30*L) = 0

structure Endpoint (g : Circle bar L) (B : Nat) where
  u : F
  v : F
  inv : u*v = 1
  distinct : u ≠ v
  root : u^(2*B+1) = -1
  forward : bar.map u = v
  backward : bar.map v = u
  outside : ∀ d : Int, 30*L < 2*(2*(B : Int)+1)*d →
    30*L < 2*(2*(B : Int)+1)*(30*L-d) →
    r.mem (u+v - (g.χ d + g.χ (-d))) ∧ g.χ d + g.χ (-d) ≠ u+v

def total (n : Nat) (f : Nat → F) : F :=
  match n with
  | 0 => 0
  | k+1 => total k f + f k

def cross (N : Nat) (ω : F) (star : F → F) (U V : Int → F) (h d : Int) : F :=
  total N (fun x => U x * star (V (x+h)) * ω ^ (d*x))

def Periodic (l : Nat) (f : Int → F) : Prop :=
  ∀ x k : Int, f (x + k * (30*l : Nat)) = f x

structure Tests (γ : Circle bar (l : Int)) (A B : Nat) (f h : Int → F) : Prop where
  leftPeriod : Periodic l f
  rightPeriod : Periodic l h
  leftMask : ∀ x, f x ≠ 0 → x%6 = 3
  rightMask : ∀ x, h x ≠ 0 → x%30 = 5 ∨ x%30 = 25
  norm : cross (30*l) (γ.χ 1) bar.map f f 0 0 = 1
  mixed : ∀ j d : Int, -2*A ≤ j → j ≤ 2*A → -2*B ≤ d → d ≤ 2*B →
    cross (30*l) (γ.χ 1) bar.map f h j d = 0
  matchDiag : ∀ j d : Int, -2*A ≤ j → j ≤ 2*A → -2*B ≤ d → d ≤ 2*B →
    cross (30*l) (γ.χ 1) bar.map f f j d = cross (30*l) (γ.χ 1) bar.map h h j d
```

## Inspecting the compiled statements

Run `bash check-lean.sh` from the repository root with the pinned toolchain to build and check the modules. To display the types and logical dependencies after the build, pass this input to `lake env lean --stdin`.

```lean
import LatticeFiltration.SupportPrice
#check @SupportPrice.raw_compulsory_overlap
#check @SupportPrice.raw_orthogonal_bound
#check @SupportPrice.zero_phase_bound
#print axioms SupportPrice.raw_compulsory_overlap
#print axioms SupportPrice.raw_orthogonal_bound
```

### Dependencies reported by Lean

```text
'SupportPrice.raw_compulsory_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
'SupportPrice.raw_orthogonal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```


## Corollaries for the range where the minima differ

[SupportScope.lean](lean/LatticeFiltration/SupportScope.lean) specializes the raw declarations to 7 ≤ A ≤ 9, B ≥ 1 and L > 0. The statements `SupportScope.compulsory_phase_overlap` and `SupportScope.orthogonal_lower_bound` explicitly include those inequalities. They use the same `Circle`, `Endpoint` and `Tests` data as the respective general statements. These are corollaries of the existing proof.

For `SupportScope.three_period_example`, use the character on 90 sites and a common scale with $3c\bar c=1$. The Lean statement checks the comparison equations and every original orthogonality test for $A=B=1,L=3$. The choice $c=1/\sqrt{3}$ gives the complex example. This proof requires no endpoint hypothesis.
