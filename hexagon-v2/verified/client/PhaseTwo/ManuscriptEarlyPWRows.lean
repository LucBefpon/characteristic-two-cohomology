import PhaseTwo.ManuscriptEarlyPWCentral

/-!
# The full direct sum for the summed-height filtration in Proposition 3.3

For a group with a central torus the printed rows may be infinite.
For each individual vector the auxiliary filtration gives a finite
bound on its central weights. This proves finite support of the top
projections, which are defined using the uncorrected height.
-/

namespace PhaseTwo.Manuscript.PeterWeyl
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.Symbol
open scoped DirectSum TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (q : d.SectionData)

abbrev Label (d : F.Data) (m : ℕ) := {i : F.P // d.Dominant i ∧ d.height i = (m : ℤ)}

abbrev label {m : ℕ} (i : Label d m) : F.P × F.P := (-d.w₀ i.val, i.val)

abbrev Factor {m : ℕ} (i : Label d m) := BigCell.Factor (G := G) d.weights (label i)

abbrev Target (d : F.Data) (m : ℕ) := ⨁ i : Label d m, Factor i

/-- P_m = W_{2m}^{G × G} in the notation of Proposition 3.3. -/
abbrev P (d : F.Data) (m : ℤ) : Submodule K A :=
  (bi_split d.regular_split d.unitLaws).level (2*m)

theorem label_height {m : ℕ} (i : Label d m) :
    q.big.weights.ht (label i) = 2 * (m : ℤ) := by
  change d.height (-d.w₀ i.val) + d.height i.val = _
  rw [opposite_height q, i.property.2, two_mul]

theorem stage_eq (m : ℕ) : (q.big.stages m).space = P d ((m : ℤ) - 1) := by
  change q.big.decomposition.level (heightCut m) = q.big.decomposition.level _
  rw [heightCut, mul_sub, mul_one]

theorem stage_succ (m : ℕ) : (q.big.stages (m + 1)).space = P d m := by
  rw [stage_eq]
  simp

theorem P_mem (m : ℤ) (a : A) :
    a ∈ P d m ↔ ∀ g i, 2*m < d.height i.1 + d.height i.2 →
      q.big.decomposition.proj i (G.biaction g a) = 0 := Iff.rfl

variable [Algebra.FiniteType K A]

def component {m : ℕ} (i : Label d m) : ↥(P d m) →ₗ[K] Factor i :=
  let : Module.Finite K (G.Induced d.weights (label i).1) := q.finite _
  (q.big.component _ (label_height q i)).comp
    (Submodule.inclusion (stage_succ q m).ge)

theorem component_apply {m : ℕ} (i : Label d m) (x : P d m) :
    BigCell.asFunction d.weights (label i) (component q i x) =
      q.big.decomposition.matrix q.big.test (label i) x.val := by
  let : Module.Finite K (G.Induced d.weights (label i).1) := q.finite _
  exact q.big.component_apply _ (label_height q i) ⟨x.val,(stage_succ q m).ge x.property⟩

theorem component_zero {m : ℕ} (i : Label d m) (x : P d m) :
    component q i x = 0 ↔ q.big.decomposition.matrix q.big.test (label i) x.val = 0 := by
  let : Module.Finite K (G.Induced d.weights (label i).1) := q.finite _
  rw [← component_apply, ← map_zero (BigCell.asFunction d.weights (label i)),
    (BigCell.asFunction_injective (label i)).eq_iff]

theorem finite_components {m : ℕ} (x : P d m) :
    {i : Label d m | component q i x ≠ 0}.Finite := by
  obtain ⟨n,hn⟩ := (q.cell.tower q.covers).exhaust x.val
  have hf : {i : Label d m | d.Dominant i.val ∧ d.properHeight i.val ≤ n}.Finite :=
    (d.finite_proper n).preimage (f := fun i : Label d m => i.val) Subtype.val_injective.injOn
  apply hf.subset
  intro i hi
  refine ⟨i.property.1, ?_⟩
  by_contra! hh
  apply hi
  rw [component_zero]
  funext g
  rw [Weights.Split.matrix_apply, ← same_projection]
  have h : heightCut n < q.cell.weights.ht (label i) := by
    change heightCut n < d.properHeight (-d.w₀ i.val) + d.properHeight i.val
    rw [q.expansion.proper_star (q.opposes.reverses q.representative), heightCut]
    omega
  change x.val ∈ q.cell.decomposition.level (heightCut n) at hn
  rw [hn g⁻¹ _ h, map_zero]
  rfl

/-- Top projections into the direct sum, even if the row has infinitely many labels. -/
def rows (m : ℕ) : ↥(P d m) →ₗ[K] Target d m where
  toFun x := ⟨fun i => component q i x, Trunc.mk
    ⟨(finite_components q x).toFinset.val, fun i => by
      by_cases h : component q i x = 0
      · exact Or.inr h
      exact Or.inl (Finset.mem_val.mpr ((Set.Finite.mem_toFinset _).mpr h))⟩⟩
  map_add' x y := DFinsupp.ext fun i => map_add (component q i) x y
  map_smul' c x := DFinsupp.ext fun i => map_smul (component q i) c x

theorem rows_apply {m : ℕ} (i : Label d m) (x : P d m) :
    rows q m x i = component q i x := rfl

theorem rows_action {m : ℕ} (i : Label d m) (g : G.Point K × G.Point K) (x y : P d m)
    (he : G.biaction g x.val = y.val) :
    TensorProduct.map (inducedAct d.weights (-d.w₀ i.val) g.1)
      (inducedAct d.weights i.val g.2) (rows q m x i) = rows q m y i := by
  let : Module.Finite K (G.Induced d.weights (label i).1) := q.finite _
  exact q.big.component_act _ (label_height q i) g
    ⟨x.val,(stage_succ q m).ge x.property⟩ ⟨y.val,(stage_succ q m).ge y.property⟩ he

/-- Tensor transposition with the equality of the two indexing pairs made explicit. -/
def flip {i j : F.P × F.P} (h : j = i.swap) :
    BigCell.Factor (G := G) d.weights j ≃ₗ[K] BigCell.Factor (G := G) d.weights i := by
  subst j
  exact TensorProduct.comm K _ _

omit [Algebra.FiniteType K A] in
theorem flip_apply {i j : F.P × F.P} (h : j = i.swap)
    (z : BigCell.Factor (G := G) d.weights j) (g : G.Point K × G.Point K) :
    BigCell.asFunction d.weights i (flip (d := d) h z) g =
      BigCell.asFunction d.weights j z g.swap := by
  subst j
  exact BigCell.asFunction_comm i.swap z g

/-- Inversion exchanges the two opposition labels by the literal tensor flip. -/
theorem rows_inversion {m : ℕ} (i : Label d m) (x y : P d m) (he : G.σ x.val = y.val) :
    ∃ (j : Label d m) (hj : label j = (label i).swap),
      j.val = -d.w₀ i.val ∧ rows q m y i = flip (d := d) hj (rows q m x j) := by
  let j : Label d m := ⟨-d.w₀ i.val, q.opposes.dominant q.representative i.property.1,
    (opposite_height q _).trans i.property.2⟩
  have hj : label j = (label i).swap := Prod.ext (by
    change -d.w₀ (-d.w₀ i.val) = i.val
    rw [map_neg, q.representative.involution, neg_neg]) rfl
  let : Module.Finite K (G.Induced d.weights (label i).1) := q.finite _
  refine ⟨j,hj,rfl,BigCell.asFunction_injective (label i) ?_⟩
  funext g
  rw [flip_apply, rows_apply, rows_apply, component_apply, component_apply, hj, ← he]
  exact q.big.matrix_inv (label i) x.val g

end
end PhaseTwo.Manuscript.PeterWeyl
