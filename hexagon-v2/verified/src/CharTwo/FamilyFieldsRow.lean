import CharTwo.SymbolBiOrderGood
import CharTwo.DegreeTableA

/-!
# Order cutoff inside each height layer (`eq:row`) and the `SL₄` height-12 illustration

Over an algebraically closed field of characteristic two, inside the height
quotient `M_m / M_{m-1}` (with `M_m = W_m (T_G^{(-1)})`), the image of
`F^q ∩ M_m` corresponds under any Theorem B height isomorphism
`gr_W(T_G^{(-1)}) ≃ C_G` to the exact direct sum of costandard modules
`⨁_{λ ∈ Λ, h(λ) = m, d(λ) ≥ q} ∇(λ)` (`family.tex` lines 128–132).

We also verify the explicit `SL₄` (`A₃`) height-12 illustration (`family.tex`
lines 134–135): requiring order at least `5` inside the height-12 layer retains
`(0, 3, 0)` (degree `6`) and removes `(2, 0, 2)` (degree `4`), identifying the
filtered layer `G`-equivariantly with `∇(3ω₂)`.
-/
namespace CharTwo.FamilyFields
noncomputable section
open AffineGroup AffineGroup.Flag AffineGroup.Flag.Data DegreeTable
set_option autoImplicit false
set_option maxHeartbeats 750000

section RowEquation
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  (red : G.Reductive)

/-- Equation `eq:row` in `d.SectionSum`: under any Theorem B height isomorphism
`e : d.HeightIso (G.tateUntwist red.smooth)`, the image of `F^q ∩ M_m` in `M_m / M_{m-1}`
maps onto `⨁_{λ ∈ Λ, h(λ) = m, d(λ) ≥ q} ∇(λ)`. -/
theorem rowOrder_support (e : d.HeightIso (G.tateUntwist red.smooth)) (m q : ℤ) :
    (d.orderPiece red m q).map (e.sectionsAt m) =
      d.sectionSupport ((d.orderLabels red).aboveRow m q) :=
  d.orderPiece_support red m q e

/-- Coordinate characterization of `eq:row` in `d.SectionSum`. -/
theorem rowOrder_mem_iff (e : d.HeightIso (G.tateUntwist red.smooth)) (m q : ℤ)
    (z : d.SectionSum) :
    z ∈ (d.orderPiece red m q).map (e.sectionsAt m) ↔
      ∀ i : d.Λ, ¬ (d.height i.val = m ∧ q ≤ d.degree i.val) → z i = 0 := by
  rw [rowOrder_support red e m q, d.mem_sectionSupport]
  refine ⟨fun h i hi => h i (fun hm => hi ((d.orderLabels red).mem_aboveRow.mp hm)),
    fun h i hi => h i (fun hm => hi ((d.orderLabels red).mem_aboveRow.mpr hm))⟩

/-- Equation `eq:row` directly inside `d.Cartan` via `e.equiv : gr_W(T_G^{(-1)}) ≃ₐ[K] C_G`. -/
theorem rowOrder_cartan_iff (e : d.HeightIso (G.tateUntwist red.smooth)) (m q : ℤ)
    (c : d.Cartan) :
    (∃ (x : Untwist K G.T) (hx : x ∈ d.W (G.tateUntwist red.smooth).rep m),
      x ∈ G.uOrder q.toNat ∧ e.equiv (d.leading (G.tateUntwist red.smooth) m x hx) = c) ↔
      ∀ i : d.Λ, c.val.coeff i ≠ 0 → d.height i.val = m ∧ q ≤ d.degree i.val := by
  have hiff := rowOrder_mem_iff red e m q (d.sectionEquiv.symm c)
  constructor
  · rintro ⟨x, hx, hxo, rfl⟩ i hi
    have hmem : e.sectionsAt m ((d.tateChain red).stepClass m ⟨x, hx⟩) ∈
        (d.orderPiece red m q).map (e.sectionsAt m) :=
      ⟨(d.tateChain red).stepClass m ⟨x, hx⟩, ⟨⟨x, hx⟩, hxo, rfl⟩, rfl⟩
    have heq : e.sectionsAt m ((d.tateChain red).stepClass m ⟨x, hx⟩) =
        d.sectionEquiv.symm (e.equiv (d.leading (G.tateUntwist red.smooth) m x hx)) := by
      apply d.sectionEquiv.injective
      rw [AlgEquiv.apply_symm_apply]
      exact e.direct_term m x hx
    rw [heq] at hmem
    by_contra hnot
    have hz := (hiff.mp hmem) i hnot
    apply hi
    have hv := congrArg Subtype.val hz
    rw [← d.sectionEquiv_coeff, AlgEquiv.apply_symm_apply] at hv
    exact hv
  · intro hc
    have hmem : d.sectionEquiv.symm c ∈ (d.orderPiece red m q).map (e.sectionsAt m) := by
      rw [hiff]
      intro i hi
      apply Subtype.ext
      rw [← d.sectionEquiv_coeff, AlgEquiv.apply_symm_apply]
      by_contra hne
      exact hi (hc i hne)
    obtain ⟨_, ⟨x, hxo, rfl⟩, he⟩ := hmem
    refine ⟨x.val, x.property, hxo, ?_⟩
    have h1 := congrArg d.sectionEquiv he
    rw [AlgEquiv.apply_symm_apply] at h1
    exact (e.direct_term m x.val x.property).symm.trans h1

/-- Explicit linear identification of `F^q (M_m / M_{m-1})` with
`⨁_{λ ∈ Λ, h(λ) = m, d(λ) ≥ q} ∇(λ)` for any height isomorphism `e`. -/
def rowOrderEquiv (e : d.HeightIso (G.tateUntwist red.smooth)) (m q : ℤ) :
    d.orderPiece red m q ≃ₗ[K]
      (∀ i : (d.orderLabels red).aboveRow m q, d.nabla i.val.val) :=
  ((Submodule.equivMapOfInjective _ (e.sectionsAt_injective m) (d.orderPiece red m q)).trans
    (LinearEquiv.ofEq _ _ (rowOrder_support red e m q))).trans (d.sectionReadEquiv _)

theorem rowOrderEquiv_apply (e : d.HeightIso (G.tateUntwist red.smooth)) (m q : ℤ)
    (x : d.orderPiece red m q) (i : (d.orderLabels red).aboveRow m q) :
    rowOrderEquiv red e m q x i = e.sectionsAt m x.val i.val := rfl

theorem rowOrder_stable (m q : ℤ) :
    Symbol.Weights.Stable (d.tateHeightRep red m).onPoints (d.orderPiece red m q) :=
  (d.tateHeight_action red m).image_stable (red.uOrder_stable q.toNat)

/-- `G`-equivariance of `rowOrderEquiv`: on every point `g : G.Point K`, each
costandard summand transforms by ordinary left translation. -/
theorem rowOrderEquiv_action (e : d.HeightIso (G.tateUntwist red.smooth)) (m q : ℤ)
    (g : G.Point K) (x : d.orderPiece red m q) (i : (d.orderLabels red).aboveRow m q) :
    rowOrderEquiv red e m q
        ⟨(d.tateHeightRep red m).onPoints g x.val, rowOrder_stable red m q g x.val x.property⟩ i =
      inducedAct d.weights i.val.val g (rowOrderEquiv red e m q x i) :=
  (d.tateHeight_action red m).sections e g x.val i.val

end RowEquation

section SL4Illustration

/-- Pure `A₃` (`SL₄`) Cartan-system cutoff (`family.tex` lines 134–135):
among self-dual dominant weights of height `12`, requiring degree `≥ 5`
uniquely selects `(0, 3, 0)`. -/
theorem sl4_height12_cutoff_five (c : Fin 3 → ℕ) (hsd : (typeA 3).DomSelfDual c) :
    ((typeA 3).weightHeight (fun i => (c i : ℤ)) = 12 ∧
      5 ≤ (typeA 3).weightDegree (fun i => (c i : ℤ))) ↔
      (c 0 = 0 ∧ c 1 = 3 ∧ c 2 = 0) := by
  obtain ⟨h20, hht, hdeg⟩ := sl4_selfDual_height_degree c hsd
  rw [hht, hdeg]
  omega

/-- Concrete coordinates for the retained weight `(0, 3, 0)` (height `12`, degree `6`)
and removed weight `(2, 0, 2)` (height `12`, degree `4`) in `typeA 3`. -/
theorem sl4_height12_retained_and_removed :
    let w030 : Fin 3 → ℕ := ![0, 3, 0]
    let w202 : Fin 3 → ℕ := ![2, 0, 2]
    ((typeA 3).DomSelfDual w030 ∧
      (typeA 3).weightHeight (fun i => (w030 i : ℤ)) = 12 ∧
      (typeA 3).weightDegree (fun i => (w030 i : ℤ)) = 6 ∧
      5 ≤ (typeA 3).weightDegree (fun i => (w030 i : ℤ))) ∧
    ((typeA 3).DomSelfDual w202 ∧
      (typeA 3).weightHeight (fun i => (w202 i : ℤ)) = 12 ∧
      (typeA 3).weightDegree (fun i => (w202 i : ℤ)) = 4 ∧
      ¬ (5 ≤ (typeA 3).weightDegree (fun i => (w202 i : ℤ)))) := by
  have hsd1 : (typeA 3).DomSelfDual ![0, 3, 0] := by
    intro i; fin_cases i <;> rfl
  have hsd2 : (typeA 3).DomSelfDual ![2, 0, 2] := by
    intro i; fin_cases i <;> rfl
  obtain ⟨_, h1, d1⟩ := sl4_selfDual_height_degree ![0, 3, 0] hsd1
  obtain ⟨_, h2, d2⟩ := sl4_selfDual_height_degree ![2, 0, 2] hsd2
  refine ⟨⟨hsd1, ?_, ?_, ?_⟩, ⟨hsd2, ?_, ?_, ?_⟩⟩
  · simpa using h1
  · simpa using d1
  · simp [d1]
  · simpa using h2
  · simpa using d2
  · simp [d2]

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive) {F : G.Flag} {d : F.Data}

/-- Bridged to any simply connected reductive group `G` of type `A₃` (`SL₄`):
the labels in `aboveRow 12 5` consist solely of `3 ω₂` (`(0, 3, 0)`). -/
theorem sl4_aboveRow_twelve_five (ht : HasType d (typeA 3)) (sc : SimplyConnected ht) (x : d.Λ) :
    x ∈ (d.orderLabels red).aboveRow 12 5 ↔ x.val = (3 : ℤ) • sc.omega 1 := by
  rw [(d.orderLabels red).mem_aboveRow]
  constructor
  · rintro ⟨hht, hdeg⟩
    rcases (sl4_group_height_twelve red ht sc x).mp hht with ⟨_, hd⟩ | ⟨heq, _⟩
    · omega
    · exact heq
  · intro hx
    have h12 : d.height x.val = 12 :=
      (sl4_group_height_twelve red ht sc x).mpr (Or.inr ⟨hx, by
        have hsd : (typeA 3).DomSelfDual ![0, 3, 0] := by intro i; fin_cases i <;> rfl
        have hwx : sc.weightEquiv x.val = fun i => ((![0, 3, 0] : Fin 3 → ℕ) i : ℤ) := by
          rw [hx, map_smul, sc.weightEquiv_omega]
          funext i; fin_cases i <;> simp [unitVec]
        rw [sc.degree_eq_weightDegree red, hwx]
        obtain ⟨_, _, d1⟩ := sl4_selfDual_height_degree ![0, 3, 0] hsd
        simpa using d1⟩)
    rcases (sl4_group_height_twelve red ht sc x).mp h12 with ⟨heq, hd⟩ | ⟨_, hd⟩
    · exfalso
      have hc := congrArg sc.weightEquiv (hx.symm.trans heq)
      rw [map_add, map_smul, map_smul, map_smul, sc.weightEquiv_omega, sc.weightEquiv_omega,
        sc.weightEquiv_omega] at hc
      have h1 := congrFun hc 1
      simp [unitVec] at h1
    · exact ⟨h12, by omega⟩

/-- Inside any simply connected group of type `A₃` (`SL₄`), `(0, 3, 0)` is retained
at height `12` with order `≥ 5`, while `(2, 0, 2)` is present in the height-12 layer
and removed by the order-`≥ 5` cutoff. -/
theorem sl4_twelve_retained_and_removed (ht : HasType d (typeA 3)) (sc : SimplyConnected ht) :
    (∃ x : d.Λ, x.val = (3 : ℤ) • sc.omega 1 ∧ d.height x.val = 12 ∧ d.degree x.val = 6 ∧
      x ∈ (d.orderLabels red).aboveRow 12 5) ∧
    (∃ y : d.Λ, y.val = (2 : ℤ) • sc.omega 0 + (2 : ℤ) • sc.omega 2 ∧
      d.height y.val = 12 ∧ d.degree y.val = 4 ∧
      y ∈ (d.orderLabels red).row 12 ∧ y ∉ (d.orderLabels red).aboveRow 12 5) := by
  have hsd1 : (typeA 3).DomSelfDual ![0, 3, 0] := by intro i; fin_cases i <;> rfl
  have hsd2 : (typeA 3).DomSelfDual ![2, 0, 2] := by intro i; fin_cases i <;> rfl
  let x : d.Λ := (sc.ΛEquiv red).symm ⟨![0, 3, 0], hsd1⟩
  let y : d.Λ := (sc.ΛEquiv red).symm ⟨![2, 0, 2], hsd2⟩
  have hx_w : sc.weightEquiv x.val = fun i => ((![0, 3, 0] : Fin 3 → ℕ) i : ℤ) := by
    have h := congrArg Subtype.val ((sc.ΛEquiv red).apply_symm_apply ⟨![0, 3, 0], hsd1⟩)
    funext i
    have hi := congrFun h i
    exact (Int.toNat_of_nonneg (((sc.mem_Λ_iff red x.val).mp x.property).2 i)).symm.trans
      (congrArg Nat.cast hi)
  have hy_w : sc.weightEquiv y.val = fun i => ((![2, 0, 2] : Fin 3 → ℕ) i : ℤ) := by
    have h := congrArg Subtype.val ((sc.ΛEquiv red).apply_symm_apply ⟨![2, 0, 2], hsd2⟩)
    funext i
    have hi := congrFun h i
    exact (Int.toNat_of_nonneg (((sc.mem_Λ_iff red y.val).mp y.property).2 i)).symm.trans
      (congrArg Nat.cast hi)
  have hx_val : x.val = (3 : ℤ) • sc.omega 1 := by
    have := sc.weightEquiv.symm_apply_apply x.val
    rw [hx_w, sc.weightEquiv_symm_apply, Fin.sum_univ_three] at this
    simpa using this.symm
  have hy_val : y.val = (2 : ℤ) • sc.omega 0 + (2 : ℤ) • sc.omega 2 := by
    have := sc.weightEquiv.symm_apply_apply y.val
    rw [hy_w, sc.weightEquiv_symm_apply, Fin.sum_univ_three] at this
    simpa using this.symm
  obtain ⟨_, h1, d1⟩ := sl4_selfDual_height_degree ![0, 3, 0] hsd1
  obtain ⟨_, h2, d2⟩ := sl4_selfDual_height_degree ![2, 0, 2] hsd2
  have hx_h : d.height x.val = 12 := by rw [sc.height_eq_weightHeight red, hx_w]; simpa using h1
  have hx_d : d.degree x.val = 6 := by rw [sc.degree_eq_weightDegree red, hx_w]; simpa using d1
  have hy_h : d.height y.val = 12 := by rw [sc.height_eq_weightHeight red, hy_w]; simpa using h2
  have hy_d : d.degree y.val = 4 := by rw [sc.degree_eq_weightDegree red, hy_w]; simpa using d2
  refine ⟨⟨x, hx_val, hx_h, hx_d, (d.orderLabels red).mem_aboveRow.mpr ⟨hx_h, by omega⟩⟩,
    ⟨y, hy_val, hy_h, hy_d, (d.orderLabels red).mem_row.mpr hy_h, ?_⟩⟩
  rw [(d.orderLabels red).mem_aboveRow]
  omega

/-- Inside any simply connected group of type `A₃` (`SL₄`), the order-`≥ 5` piece of
the height-12 layer is `G`-equivariantly linearly isomorphic to the single costandard
module `∇(3 ω₂)`. -/
theorem sl4_orderPiece_twelve_five (ht : HasType d (typeA 3)) (sc : SimplyConnected ht)
    (e : d.HeightIso (G.tateUntwist red.smooth)) :
    ∃ φ : d.orderPiece red 12 5 ≃ₗ[K] d.nabla ((3 : ℤ) • sc.omega 1),
      ∀ (g : G.Point K) (x : d.orderPiece red 12 5),
        φ ⟨(d.tateHeightRep red 12).onPoints g x.val,
            rowOrder_stable red 12 5 g x.val x.property⟩ =
          inducedAct d.weights ((3 : ℤ) • sc.omega 1) g (φ x) := by
  obtain ⟨⟨x₀, hx₀_val, _, _, hx₀_mem⟩, _⟩ := sl4_twelve_retained_and_removed red ht sc
  have huniq : ∀ i : (d.orderLabels red).aboveRow 12 5, i = ⟨x₀, hx₀_mem⟩ := fun i => by
    apply Subtype.ext
    apply Subtype.ext
    rw [(sl4_aboveRow_twelve_five red ht sc i.val).mp i.property, hx₀_val]
  let evalAt : (∀ i : (d.orderLabels red).aboveRow 12 5, d.nabla i.val.val) ≃ₗ[K]
      d.nabla x₀.val :=
    { toFun := fun f => f ⟨x₀, hx₀_mem⟩
      invFun := fun v i => (huniq i).symm ▸ v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => funext fun i => by
        cases huniq i; rfl
      right_inv := fun v => rfl }
  let castEquiv : d.nabla x₀.val ≃ₗ[K] d.nabla ((3 : ℤ) • sc.omega 1) :=
    LinearEquiv.ofEq _ _ (congrArg d.nabla hx₀_val)
  let φ := ((rowOrderEquiv red e 12 5).trans evalAt).trans castEquiv
  refine ⟨φ, fun g x => ?_⟩
  apply Subtype.ext
  have hact := rowOrderEquiv_action red e 12 5 g x ⟨x₀, hx₀_mem⟩
  change (rowOrderEquiv red e 12 5
    ⟨(d.tateHeightRep red 12).onPoints g x.val, rowOrder_stable red 12 5 g x.val x.property⟩
    ⟨x₀, hx₀_mem⟩).val = _
  rw [hact]
  rfl

end SL4Illustration

end
end CharTwo.FamilyFields
