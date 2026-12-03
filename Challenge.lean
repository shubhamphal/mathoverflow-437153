module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

namespace Mathoverflow437153

def minkowskiInner (x y : Fin 5 → ℝ) : ℝ :=
  -x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4

def H4 : Set (Fin 5 → ℝ) := {x | minkowskiInner x x = -1 ∧ 0 < x 0}

noncomputable def hypDist (x y : Fin 5 → ℝ) : ℝ := Real.arcosh (-minkowskiInner x y)

def IsHypIsometry (g : (Fin 5 → ℝ) → (Fin 5 → ℝ)) : Prop := (∀ x, x ∈ H4 → g x ∈ H4) ∧
  (∀ y ∈ H4, ∃ x ∈ H4, g x = y) ∧
  ∀ x y, x ∈ H4 → y ∈ H4 → hypDist (g x) (g y) = hypDist x y

def hypHull (P : Finset (Fin 5 → ℝ)) : Set (Fin 5 → ℝ) :=
  {x | x ∈ H4 ∧ ∃ w : (Fin 5 → ℝ) → ℝ, (∀ v ∈ P, 0 ≤ w v) ∧ x = ∑ v ∈ P, w v • v}

def hypInterior (S : Set (Fin 5 → ℝ)) : Set (Fin 5 → ℝ) :=
  {x | x ∈ H4 ∧ ∃ r > 0, ∀ y ∈ H4, hypDist x y < r → y ∈ S}

def IsSupportingFace (P F : Finset (Fin 5 → ℝ)) : Prop :=
  F ⊆ P ∧ ∃ n : Fin 5 → ℝ, minkowskiInner n n = 1 ∧ (∀ v ∈ P, 0 ≤ minkowskiInner n v) ∧
    ∀ v ∈ P, v ∈ F ↔ minkowskiInner n v = 0

def IsPolytopeEdge (P : Finset (Fin 5 → ℝ)) (u v : Fin 5 → ℝ) : Prop :=
  u ∈ P ∧ v ∈ P ∧ u ≠ v ∧ ∃ n : Fin 5 → ℝ, minkowskiInner n n = 1 ∧
    (∀ w ∈ P, 0 ≤ minkowskiInner n w) ∧
    ∀ w ∈ P, (w = u ∨ w = v) ↔ minkowskiInner n w = 0

def honeycombVertices (T : Set (Finset (Fin 5 → ℝ))) : Set (Fin 5 → ℝ) := {v | ∃ P ∈ T, v ∈ P}

def IsConvexHoneycomb (T : Set (Finset (Fin 5 → ℝ))) : Prop := T.Nonempty ∧
  (∀ P ∈ T, (↑P : Set (Fin 5 → ℝ)) ⊆ H4 ∧ (hypInterior (hypHull P)).Nonempty ∧
    ∀ v ∈ P, ∃ n : Fin 5 → ℝ, minkowskiInner n n = 1 ∧ (∀ w ∈ P, 0 ≤ minkowskiInner n w) ∧
      ∀ w ∈ P, w = v ↔ minkowskiInner n w = 0) ∧
  (∀ x ∈ H4, ∃ P ∈ T, x ∈ hypHull P) ∧
  (∀ P₁ ∈ T, ∀ P₂ ∈ T, P₁ ≠ P₂ → Disjoint (hypInterior (hypHull P₁)) (hypInterior (hypHull P₂))) ∧
  (∀ x ∈ H4, ∃ r > 0, {P ∈ T | ∃ y ∈ hypHull P, hypDist x y < r}.Finite) ∧
  ∀ P₁ ∈ T, ∀ P₂ ∈ T, P₁ ≠ P₂ → ∃ F : Finset (Fin 5 → ℝ), (∀ v, v ∈ F ↔ v ∈ P₁ ∧ v ∈ P₂) ∧
      hypHull P₁ ∩ hypHull P₂ = hypHull F ∧
      (F.Nonempty → IsSupportingFace P₁ F ∧ IsSupportingFace P₂ F)

def IsConvexUniformHoneycomb (T : Set (Finset (Fin 5 → ℝ))) : Prop := IsConvexHoneycomb T ∧
  ∀ u ∈ honeycombVertices T, ∀ v ∈ honeycombVertices T,
    ∃ g : (Fin 5 → ℝ) → (Fin 5 → ℝ), IsHypIsometry g ∧ g u = v ∧ ∀ P : Finset (Fin 5 → ℝ), P ∈ T ↔
        ∃ Q ∈ T, g '' (↑Q : Set (Fin 5 → ℝ)) = (↑P : Set (Fin 5 → ℝ))

def IsOrthonormalTangentFrame (o : Fin 5 → ℝ) (e : Fin 4 → Fin 5 → ℝ) : Prop := o ∈ H4 ∧
  (∀ i : Fin 4, minkowskiInner o (e i) = 0) ∧
  (∀ i : Fin 4, minkowskiInner (e i) (e i) = 1) ∧
  ∀ i j : Fin 4, i ≠ j → minkowskiInner (e i) (e j) = 0

noncomputable def sphereLift (o : Fin 5 → ℝ) (e : Fin 4 → Fin 5 → ℝ)
    (R : ℝ) (u : Fin 4 → ℝ) : Fin 5 → ℝ :=
  fun k => Real.cosh R * o k + Real.sinh R * (u 0 * e 0 k + u 1 * e 1 k + u 2 * e 2 k + u 3 * e 3 k)

def IsRegularFiveCell (s : ℝ) (P : Finset (Fin 5 → ℝ)) : Prop :=
  0 < s ∧ P.card = 5 ∧ (↑P : Set (Fin 5 → ℝ)) ⊆ H4 ∧
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → hypDist x y = s

def IsTwentyFourCellDir (u : Fin 4 → ℝ) : Prop :=
  (∃ i : Fin 4, |u i| = 1 ∧ ∀ j : Fin 4, j ≠ i → u j = 0) ∨
  ∀ i : Fin 4, |u i| = 1 / 2

def IsSnub24CellDir (u : Fin 4 → ℝ) : Prop := ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 ∧
    |u (σ 0)| = (1 + Real.sqrt 5) / 4 ∧
    |u (σ 1)| = (Real.sqrt 5 - 1) / 4 ∧
    |u (σ 2)| = 1 / 2 ∧
    u (σ 3) = 0

def IsSixHundredCellDir (u : Fin 4 → ℝ) : Prop := IsTwentyFourCellDir u ∨ IsSnub24CellDir u

def IsRegularSixHundredCell (s : ℝ) (P : Finset (Fin 5 → ℝ)) : Prop :=
  0 < s ∧ ∃ (o : Fin 5 → ℝ) (e : Fin 4 → Fin 5 → ℝ) (R : ℝ), 0 < R ∧ IsOrthonormalTangentFrame o e ∧
    (↑P : Set (Fin 5 → ℝ)) = sphereLift o e R '' {u | IsSixHundredCellDir u} ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → s ≤ hypDist x y) ∧
    ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ hypDist x y = s

def HasVertexFigure (U : Set (Fin 4 → ℝ)) (T : Set (Finset (Fin 5 → ℝ)))
    (v : Fin 5 → ℝ) : Prop :=
  ∃ (e : Fin 4 → Fin 5 → ℝ) (R : ℝ), 0 < R ∧ IsOrthonormalTangentFrame v e ∧
    {y | ∃ P ∈ T, IsPolytopeEdge P v y} = sphereLift v e R '' U

def euclidDot (u v : Fin 4 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

noncomputable def fiveCellDihedral (s : ℝ) : ℝ := Real.arccos (Real.cosh s / (3 * Real.cosh s + 1))

noncomputable def sixHundredCellDihedral (s : ℝ) : ℝ :=
  Real.arccos (-(Real.sqrt 5 * Real.cosh s + (1 + Real.sqrt 5) / 2) / (3 * Real.cosh s + 1))

def IsInscribed24Cell (C : Set (Fin 4 → ℝ)) : Prop := C ⊆ {u | IsSixHundredCellDir u} ∧
  ∃ f : (Fin 4 → ℝ) → (Fin 4 → ℝ), (∀ u v, euclidDot (f u) (f v) = euclidDot u v) ∧
    C = f '' {u | IsTwentyFourCellDir u}

def IsDisjoint24CellUnion (m : ℕ) (U : Set (Fin 4 → ℝ)) : Prop := ∃ C : Fin m → Set (Fin 4 → ℝ),
    (∀ i, IsInscribed24Cell (C i)) ∧
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    U = ⋃ i, C i

def IsPartialDiminishing3335 (T : Set (Finset (Fin 5 → ℝ))) (k : ℕ)
    (S : Set (Fin 5 → ℝ)) : Prop :=
  S ⊆ honeycombVertices T ∧
  (∀ v ∈ honeycombVertices T, v ∉ S →
    ∃ (e : Fin 4 → Fin 5 → ℝ) (R : ℝ), 0 < R ∧ IsOrthonormalTangentFrame v e ∧
      {y | ∃ P ∈ T, IsPolytopeEdge P v y} = sphereLift v e R '' {u | IsSixHundredCellDir u} ∧
      IsDisjoint24CellUnion k
        {u | IsSixHundredCellDir u ∧ sphereLift v e R u ∈ S}) ∧
  ∀ v ∈ S, ∃ (e : Fin 4 → Fin 5 → ℝ) (R : ℝ), 0 < R ∧ IsOrthonormalTangentFrame v e ∧
      {y | ∃ P ∈ T, IsPolytopeEdge P v y} = sphereLift v e R '' {u | IsSixHundredCellDir u} ∧
      IsDisjoint24CellUnion (k - 1)
        {u | IsSixHundredCellDir u ∧ sphereLift v e R u ∈ S}

def IsSixColoring3335 (T : Set (Finset (Fin 5 → ℝ)))
    (c : (Fin 5 → ℝ) → Fin 6) : Prop :=
  ∀ v ∈ honeycombVertices T,
    ∃ (e : Fin 4 → Fin 5 → ℝ) (R : ℝ), 0 < R ∧ IsOrthonormalTangentFrame v e ∧
      {y | ∃ P ∈ T, IsPolytopeEdge P v y} = sphereLift v e R '' {u | IsSixHundredCellDir u} ∧
      ∀ a : Fin 6, a ≠ c v →
        IsInscribed24Cell {u | IsSixHundredCellDir u ∧ c (sphereLift v e R u) = a}

def IsTet600 (K : Finset (Fin 4 → ℝ)) : Prop := K.card = 4 ∧ (∀ u ∈ K, IsSixHundredCellDir u) ∧
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → euclidDot u v = (1 + Real.sqrt 5) / 4

noncomputable def tetDual (v : Fin 4 → ℝ) (K : Finset (Fin 4 → ℝ)) : Fin 4 → ℝ :=
  fun k => ((Real.sqrt 5 - 1) / 2) * (∑ w ∈ K.erase v, w k) - v k

theorem fiveCellDihedral_strictAnti : StrictAntiOn fiveCellDihedral (Set.Ioi 0) := by
  sorry

theorem sixHundredCellDihedral_strictAnti :
    StrictAntiOn sixHundredCellDihedral (Set.Ioi 0) := by
  sorry

theorem snub24_holonomy_unique_edgeLength :
    fiveCellDihedral (Real.arcosh (2 + Real.sqrt 5)) = 2 * Real.pi / 5 ∧
    sixHundredCellDihedral (Real.arcosh (2 + Real.sqrt 5)) = 4 * Real.pi / 5 ∧
    (∀ s : ℝ, 0 < s → (2 * sixHundredCellDihedral s + fiveCellDihedral s = 2 * Real.pi ↔
        s = Real.arcosh (2 + Real.sqrt 5))) ∧
    (∀ s : ℝ, 0 < s → (sixHundredCellDihedral s + 3 * fiveCellDihedral s = 2 * Real.pi ↔
        s = Real.arcosh (2 + Real.sqrt 5))) ∧
    (∀ s : ℝ, 0 < s → (5 * fiveCellDihedral s = 2 * Real.pi ↔
        s = Real.arcosh (2 + Real.sqrt 5))) := by
  sorry

theorem sixHundredCell_five_colorings :
    Set.ncard {u | IsSixHundredCellDir u} = 120 ∧
    Set.ncard {u | IsTwentyFourCellDir u} = 24 ∧
    Set.ncard {u | IsSnub24CellDir u} = 96 ∧
    Set.ncard {C : Set (Fin 4 → ℝ) | IsInscribed24Cell C} = 25 ∧
    Set.ncard {P : Set (Set (Fin 4 → ℝ)) |
      (∀ C ∈ P, IsInscribed24Cell C) ∧
      (∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
      ⋃₀ P = {u | IsSixHundredCellDir u}} = 10 ∧
    (∀ k ≤ 5, ∃ U : Set (Fin 4 → ℝ), IsDisjoint24CellUnion k U ∧
      Set.ncard {u | IsSixHundredCellDir u ∧ u ∉ U} = 120 - 24 * k) ∧
    ∃ c : (Fin 4 → ℝ) → Fin 4, (∀ u v, IsSixHundredCellDir u → IsSixHundredCellDir v →
        u 0 = (1 + Real.sqrt 5) / 4 →
        v 0 = (1 + Real.sqrt 5) / 4 →
        euclidDot u v = (1 + Real.sqrt 5) / 4 → c u ≠ c v) ∧
      ∀ a : Fin 4, Set.ncard {u | IsSixHundredCellDir u ∧
        u 0 = (1 + Real.sqrt 5) / 4 ∧ c u = a} = 3 := by
  sorry

theorem sixHundredCell_corona_threshold :
    (∀ v, IsSixHundredCellDir v →
      Set.ncard {C : Set (Fin 4 → ℝ) | IsInscribed24Cell C ∧ v ∈ C} = 5) ∧
    (∀ v₀ v₁, IsSixHundredCellDir v₀ → IsSixHundredCellDir v₁ →
      euclidDot v₀ v₁ = (1 + Real.sqrt 5) / 4 →
      Set.ncard {p : Set (Fin 4 → ℝ) × Set (Fin 4 → ℝ) |
        IsInscribed24Cell p.1 ∧ v₀ ∈ p.1 ∧ IsInscribed24Cell p.2 ∧ v₁ ∈ p.2 ∧
        ∀ K : Finset (Fin 4 → ℝ), IsTet600 K → v₀ ∈ K → v₁ ∈ K →
          (tetDual v₀ K ∈ p.1 ↔ tetDual v₁ K ∈ p.2)} = 5) ∧
    (∀ K₀ : Finset (Fin 4 → ℝ), IsTet600 K₀ → ∀ v₃ ∈ K₀,
      Set.ncard {f : (Fin 4 → ℝ) → Set (Fin 4 → ℝ) |
        (∀ v, v ∉ K₀.erase v₃ → f v = ∅) ∧
        (∀ v ∈ K₀.erase v₃, IsInscribed24Cell (f v) ∧ v ∈ f v) ∧
        ∀ u ∈ K₀.erase v₃, ∀ v ∈ K₀.erase v₃, ∀ K : Finset (Fin 4 → ℝ),
          IsTet600 K → u ∈ K → v ∈ K → (tetDual u K ∈ f u ↔ tetDual v K ∈ f v)} = 1) ∧
    ∀ (K₀ : Finset (Fin 4 → ℝ)), IsTet600 K₀ →
      ¬ ∃ (X : Finset (Fin 4 → ℝ) → Prop) (C : (Fin 4 → ℝ) → Set (Fin 4 → ℝ)),
        (∀ v ∈ K₀, IsInscribed24Cell (C v) ∧ v ∈ C v) ∧
        ∀ v ∈ K₀, ∀ K : Finset (Fin 4 → ℝ), IsTet600 K → v ∈ K → (X K ↔ tetDual v K ∈ C v) := by
  sorry

theorem not_exists_fiveCell_sixHundredCell_honeycomb :
    ¬ ∃ T : Set (Finset (Fin 5 → ℝ)), IsConvexHoneycomb T ∧
      (∀ P ∈ T, (∃ s, IsRegularFiveCell s P) ∨ (∃ s, IsRegularSixHundredCell s P)) ∧
      ∀ v ∈ honeycombVertices T, HasVertexFigure {u | IsSnub24CellDir u} T v := by
  sorry

theorem not_mathoverflow_437153 :
    ¬ ∃ T : Set (Finset (Fin 5 → ℝ)), IsConvexUniformHoneycomb T ∧
      (∀ P ∈ T, (∃ s, IsRegularFiveCell s P) ∨ (∃ s, IsRegularSixHundredCell s P)) ∧
      ∀ v ∈ honeycombVertices T, HasVertexFigure {u | IsSnub24CellDir u} T v := by
  sorry

theorem exists_order_five_five_cell_honeycomb :
    ∃ T : Set (Finset (Fin 5 → ℝ)), IsConvexUniformHoneycomb T ∧
      (∀ P ∈ T, IsRegularFiveCell (Real.arcosh (2 + Real.sqrt 5)) P) ∧
      ∀ v ∈ honeycombVertices T, HasVertexFigure {u | IsSixHundredCellDir u} T v := by
  sorry

theorem partial_diminishing_3335_iff (T : Set (Finset (Fin 5 → ℝ)))
    (hT : IsConvexHoneycomb T)
    (hcells : ∀ P ∈ T, ∃ s, IsRegularFiveCell s P)
    (hvf : ∀ v ∈ honeycombVertices T, HasVertexFigure {u | IsSixHundredCellDir u} T v)
    (k : ℕ) (hk : k ≤ 6) :
    (∃ S : Set (Fin 5 → ℝ), IsPartialDiminishing3335 T k S) ↔ k = 0 ∨ k = 6 := by
  sorry

theorem not_exists_six_coloring_3335 (T : Set (Finset (Fin 5 → ℝ)))
    (hT : IsConvexHoneycomb T)
    (hcells : ∀ P ∈ T, ∃ s, IsRegularFiveCell s P)
    (hvf : ∀ v ∈ honeycombVertices T, HasVertexFigure {u | IsSixHundredCellDir u} T v) :
    ¬ ∃ c : (Fin 5 → ℝ) → Fin 6, IsSixColoring3335 T c := by
  sorry

theorem regular_polytope_dihedral_realization (s : ℝ) (hs : 0 < s) :
    (∀ (P : Finset (Fin 5 → ℝ)), IsRegularFiveCell s P → ∀ v₁ ∈ P, ∀ v₂ ∈ P, v₁ ≠ v₂ →
        ∃ n₁ n₂ : Fin 5 → ℝ, minkowskiInner n₁ n₁ = 1 ∧ minkowskiInner n₂ n₂ = 1 ∧
          (∀ w ∈ P, 0 ≤ minkowskiInner n₁ w ∧ (w ∈ P.erase v₁ ↔ minkowskiInner n₁ w = 0)) ∧
          (∀ w ∈ P, 0 ≤ minkowskiInner n₂ w ∧ (w ∈ P.erase v₂ ↔ minkowskiInner n₂ w = 0)) ∧
          Real.arccos (-minkowskiInner n₁ n₂) = fiveCellDihedral s) ∧
    ∃ P : Finset (Fin 5 → ℝ), IsRegularSixHundredCell s P ∧
      ∃ (F₁ F₂ : Finset (Fin 5 → ℝ)) (n₁ n₂ : Fin 5 → ℝ),
        F₁ ⊆ P ∧ F₂ ⊆ P ∧ F₁.card = 4 ∧ F₂.card = 4 ∧ (F₁ ∩ F₂).card = 3 ∧
        minkowskiInner n₁ n₁ = 1 ∧ minkowskiInner n₂ n₂ = 1 ∧
        (∀ w ∈ P, 0 ≤ minkowskiInner n₁ w ∧ (w ∈ F₁ ↔ minkowskiInner n₁ w = 0)) ∧
        (∀ w ∈ P, 0 ≤ minkowskiInner n₂ w ∧ (w ∈ F₂ ↔ minkowskiInner n₂ w = 0)) ∧
        Real.arccos (-minkowskiInner n₁ n₂) = sixHundredCellDihedral s := by
  sorry

end Mathoverflow437153

end
