import Extension.OrbitGeometry
import Extension.FaceData
import Extension.WeylInvolutions
import CharTwo.SymbolAdjunction
import CharTwo.SymbolHighest
import CharTwo.SymbolInducedOrder
import CharTwo.DominantGenerators

/-!
# Orbit Closures, Ordinary Functions, and Generators (`a204c0d0` Sections 8–10)

This module closes the remaining orbit-closure hypotheses and formalizes the new unconditional
Section 8–10 results from `cohomology.tex` (`a204c0d0`):

1. **`lem:hull` new clause & discharging `HaboushPowerLift` from `GoodKer`** (`a204c0d0` L599–600,
   L612–622, L1666–1680):
   - `good_extension_splits_of_height_le`: any `G`-equivariant embedding `∇(λ) ↪ E` into a
     rational `G`-representation all of whose weights have height `≤ h(λ)` splits equivariantly.
   - `lem_hull_lift_highest_of_good_ker`: if `p : M →ₗ[K] Q` is `G`-equivariant and `ker p`
     admits a good filtration, then every highest vector of `Q` in `range p` lifts to a highest
     vector of `M` of the same weight.
   - `squares_in_range_of_ambient_surj`, `haboushPowerLift_of_squares_and_good_ker`, and
     `prop_restriction_of_good_ker`: discharging `HaboushPowerLift` (with `e = 1`) and obtaining
     `RestrictionResult` unconditionally from `GoodKer` and ambient surjectivity.
2. **`cor:interval` root-system & middle-root invariance** (`a204c0d0` L2158–2208):
   - `cor_interval_w_comp_u`, `cor_interval_dim_add`, and `cor_interval_middle_root_pm`.
3. **`eq:canonical-orbit` determinant-exponent identities** (`a204c0d0` L2264, L2314–2337):
   - `deltaFace_eq_one_sub_w_rho`, `cascade_pair_eta_L`, `cascade_card_eq_r_w`,
     `deltaFace_mem_span_cascade`, and `canonical_orbit_exponent`.
4. **`cor:ordinary` lattice criterion** (`a204c0d0` L2344, L2371–2382):
   - `oneSubW_le_oneSubW0_iff_mod2`, `oneSubWOppFace_le_oneSubW0_iff_mod2`,
     `oneSubW_generated_by_dominant`, and `oneSubW_le_of_dominant_le`.
5. **`cor:picard` canonical character identity** (`a204c0d0` L2444–2450):
   - `cor_picard_canonical_character_ring` and `cor_picard_canonical_character`.
6. **`cor:generators` filtration lifting & monoid indecomposables** (`a204c0d0` L2832–2839):
   - `cor_generators_lift_filtration`, `cor_generators_of_gr_adjoin`,
     `cor_generators_of_gr_degrees`, `addSubmonoid_eq_closure_indecomposables`,
     `face_indecomposables_generate`, `face_indecomposables_finite`, and
     `cor_generators_monoid_graded`.
-/

namespace CharTwo.ExtensionA204.OrbitAndOrdinary
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ### Section 1: `lem:hull` New Clause & Discharging `HaboushPowerLift` (`a204c0d0` L599–622, L1666–1680) -/

section HullAndGoodKer

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [CharP K 2] [IsAlgClosed K] in
/-- Pointwise evaluation of a natural character's 1-dimensional representation on `K`-points. -/
private theorem naturalCharacter_line_onPoints {C : Type} [CommRing C] [Algebra K C]
    {D : AffineGroup K C} (χ : D.NaturalCharacter) (b : D.Point K) (c : K) :
    χ.line.onPoints b c = (χ.hom K b : K) * c := by
  have htest := χ.line_test (S := K) b (1 ⊗ₜ[K] c)
  rw [Representation.onTest_tmul, one_smul] at htest
  have hrid1 : TensorProduct.rid K K (1 ⊗ₜ[K] c) = c := by
    rw [TensorProduct.rid_tmul, smul_eq_mul, mul_one]
  rw [hrid1] at htest
  have hrid2 : ∀ t : K ⊗[K] C,
      TensorProduct.rid K K (Representation.specialize b.eval.toLinearMap t) =
        Bar.FiniteGroup.slice b.eval.toLinearMap t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul x y =>
      rw [Representation.specialize_tmul, TensorProduct.rid_tmul, Bar.FiniteGroup.slice_simple,
        AlgHom.toLinearMap_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [hrid2] at htest
  exact htest

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
/-- Pullback representation acts on `K`-points via `j.point`. -/
private theorem pullAlong_onPoints {C M : Type} [CommRing C] [Algebra K C]
    [AddCommGroup M] [Module K M] {D : AffineGroup K C}
    (j : D.Hom G) (V : G.Representation M) (b : D.Point K) (x : M) :
    (V.pullAlong j).onPoints b x = V.onPoints (j.point b) x := by
  have h := congrArg (fun f => f (1 ⊗ₜ[K] x)) (V.pull_test j (S := K) b)
  have hlid : ∀ (W : D.Representation M) (y : M),
      TensorProduct.lid K M (W.onTest K b (1 ⊗ₜ[K] y)) = W.onPoints b y := by
    intro W y
    rw [Representation.onTest_tmul, one_smul]
    change TensorProduct.lid K M (Representation.specialize b.eval.toLinearMap (W.coact y)) =
      Bar.FiniteGroup.slice b.eval.toLinearMap (W.coact y)
    generalize W.coact y = t
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | tmul m c =>
      rw [Representation.specialize_tmul, TensorProduct.lid_tmul, Bar.FiniteGroup.slice_simple,
        AlgHom.toLinearMap_apply]
  have hlidG : ∀ (g : G.Point K) (y : M),
      TensorProduct.lid K M (V.onTest K g (1 ⊗ₜ[K] y)) = V.onPoints g y := by
    intro g y
    rw [Representation.onTest_tmul, one_smul]
    change TensorProduct.lid K M (Representation.specialize g.eval.toLinearMap (V.coact y)) =
      Bar.FiniteGroup.slice g.eval.toLinearMap (V.coact y)
    generalize V.coact y = t
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | tmul m a =>
      rw [Representation.specialize_tmul, TensorProduct.lid_tmul, Bar.FiniteGroup.slice_simple,
        AlgHom.toLinearMap_apply]
  rw [← hlid, h, hlidG]

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Every `G`-equivariant linear map commutes with weight projections. -/
private theorem split_proj_intertwines {M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (hd : G.separating)
    {V : G.Representation M} {W : G.Representation N} {f : M →ₗ[K] N}
    (hf : V.Intertwines W f) (μ : F.P) (x : M) :
    f ((d.split V).proj μ x) = (d.split W).proj μ (f x) :=
  (d.split V).natural (d.split W) f
    (fun t _ y => ((Representation.intertwines_points hd V W f).mp hf t y).symm) μ x

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Every `G`-equivariant linear map maps weight spaces into weight spaces. -/
private theorem weight_map_intertwines {M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (hd : G.separating)
    {V : G.Representation M} {W : G.Representation N} {f : M →ₗ[K] N}
    (hf : V.Intertwines W f) {μ : F.P} {x : M} (hx : x ∈ d.weight V μ) :
    f x ∈ d.weight W μ := by
  rw [d.eig_iff W]
  intro t
  rw [(Representation.intertwines_points hd V W f).mp hf (F.T.τ t) x,
    (d.eig_iff V).mp hx t, map_smul]

omit [CharP K 2] [IsAlgClosed K] in
/-- Extending a linear functional from a submodule of a `K`-vector space to the ambient space. -/
private theorem exists_linearMap_extend {M : Type} [AddCommGroup M] [Module K M]
    (S : Submodule K M) (φ : S →ₗ[K] K) :
    ∃ ψ : M →ₗ[K] K, ∀ x : S, ψ x.val = φ x := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  let e : (S × T) ≃ₗ[K] M := Submodule.prodEquivOfIsCompl S T hT
  refine ⟨(φ.comp (LinearMap.fst K S T)).comp e.symm.toLinearMap, fun x => ?_⟩
  have hx : e (x, 0) = x.val := by
    change x.val + (0 : T).val = x.val
    simp
  rw [← hx, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
    LinearMap.comp_apply, LinearMap.fst_apply]

/-- For a reductive group `G`, all weights of `∇(λ)` have height `≤ h(λ)`. -/
private theorem nabla_weight_height_le (red : G.Reductive) (lam μ : F.P)
    {f : d.nabla lam} (hf : f ∈ d.weight (d.costandard red lam) μ) (hne : f ≠ 0) :
    d.height μ ≤ d.height lam := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let ord := rank.ordinary red hr
  let sd := rank.sectionData hr red
  have hcon : d.ContractsBoth := ord.parameters.contracts ord.positive
  have hsep : G.separating := G.separating_of_smooth red.smooth
  let a : A := d.sectionCoordinate red lam f
  have ha_mem : a ∈ d.inducedSpace lam := by
    rw [d.mem_inducedSpace]
    have hreg : G.regular a = f.val := Induced.regular_coordinate hsep d.weights lam f
    rw [hreg]
    exact f.property
  have ha_ne : a ≠ 0 := fun hz =>
    hne (Induced.inj hsep d.weights lam (hz.trans (map_zero _).symm))
  have ha_wt : a ∈ d.weights.eig G.regularL μ := by
    rintro _ ⟨t, rfl⟩
    have h1 := (Representation.intertwines_points hsep _ _ _).mp
      (Induced.intertwines hsep d.weights lam) (F.T.τ t) f
    rw [G.leftRegular_points] at h1
    change G.regularL (F.T.τ t) (Induced.coordinate hsep d.weights lam f) =
      d.weights.χ μ (F.T.τ t) • Induced.coordinate hsep d.weights lam f
    rw [h1]
    have h2 : (d.costandard red lam).onPoints (F.T.τ t) f = (character μ t : K) • f :=
      (d.eig_iff (d.costandard red lam)).mp hf t
    change Induced.coordinate hsep d.weights lam ((d.costandard red lam).onPoints (F.T.τ t) f) =
      F.T.χ μ (F.T.τ t) • Induced.coordinate hsep d.weights lam f
    rw [h2, map_smul, F.T.χ_apply]
  exact inducedSpace_height sd.big hcon ha_mem ha_wt ha_ne

/-- Every highest vector of weight `μ` in a rational `G`-representation lies in `W_{h(μ)}`. -/
private theorem highest_mem_W (red : G.Reductive) {M : Type} [AddCommGroup M] [Module K M]
    (V : G.Representation M) {μ : F.P} {v : M}
    (hwt : v ∈ d.weight V μ) (hup : ∀ u ∈ F.U, V.onPoints u v = v) :
    v ∈ d.W V (d.height μ) := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let ord := rank.ordinary red hr
  let sd := rank.sectionData hr red
  have hcon : d.ContractsBoth := ord.parameters.contracts ord.positive
  have hdown : (d.split V).Lowers := (hcon.rational V).2
  intro g ν hν
  by_contra hne
  let lspan : K →ₗ[K] M := LinearMap.toSpanSingleton K M ((d.split V).proj ν (V.onPoints g v))
  have hlspan_inj : Function.Injective lspan := fun a b hab => smul_left_injective K hne hab
  let eqSpan : K ≃ₗ[K] lspan.range := LinearEquiv.ofInjective lspan hlspan_inj
  let inclSpan : Submodule.span K {(d.split V).proj ν (V.onPoints g v)} →ₗ[K] lspan.range :=
    Submodule.inclusion (by
      intro x hx
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c, rfl⟩)
  obtain ⟨ψ, hψ⟩ := exists_linearMap_extend
    (Submodule.span K {(d.split V).proj ν (V.onPoints g v)})
    (eqSpan.symm.toLinearMap.comp inclSpan)
  have hψ_val : ψ ((d.split V).proj ν (V.onPoints g v)) = 1 := by
    have hmem : (d.split V).proj ν (V.onPoints g v) ∈
        Submodule.span K {(d.split V).proj ν (V.onPoints g v)} :=
      Submodule.subset_span (Set.mem_singleton _)
    have h1 := hψ ⟨_, hmem⟩
    rw [h1]
    change eqSpan.symm ⟨(d.split V).proj ν (V.onPoints g v), ⟨1, one_smul K _⟩⟩ = 1
    apply eqSpan.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    exact (one_smul K ((d.split V).proj ν (V.onPoints g v))).symm
  let φ : M →ₗ[K] K := ψ.comp ((d.split V).proj ν)
  have hcoeff_zero : V.inverseCoeff φ v = 0 := by
    apply sd.big.opposite_dense
    intro u hu t ht w hw
    change (u⁻¹ * t⁻¹ * w⁻¹).eval (V.inverseCoeff φ v) = 0
    rw [V.inverseCoeff_ground]
    have hinv : (u⁻¹ * t⁻¹ * w⁻¹)⁻¹ = w * t * u := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, inv_inv, mul_assoc]
    rw [hinv, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hup u hu]
    obtain ⟨s, rfl⟩ := ht
    rw [(d.eig_iff V).mp hwt s, map_smul, map_smul]
    have hproj0 : (d.split V).proj ν (V.onPoints w v) = 0 := by
      have hlow := hdown w hw μ v hwt ν (le_of_lt hν)
      rw [map_sub, sub_eq_zero] at hlow
      have hne_μν : ν ≠ μ := fun he => by subst he; exact lt_irrefl _ hν
      rw [hlow, (d.split V).proj_other hne_μν hwt]
    change (character μ s : K) • ψ ((d.split V).proj ν (V.onPoints w v)) = 0
    rw [hproj0, map_zero, smul_zero]
  have h0 : φ (V.onPoints g v) = 0 := by
    have he := V.inverseCoeff_ground φ g⁻¹ v
    rw [inv_inv, hcoeff_zero, map_zero] at he
    exact he.symm
  exact one_ne_zero (hψ_val.symm.trans h0)

/-- **Height-splitting lemma (`lem:hull`, `a204c0d0` L612–614)**:
over an algebraically closed field of characteristic 2 with `G.Reductive`, if `V` is a rational
`G`-representation all of whose weights have height `≤ d.height λ`, then every injective
`G`-equivariant linear map `i : ∇(λ) →ₗ[K] E` splits `G`-equivariantly. -/
theorem good_extension_splits_of_height_le (red : G.Reductive)
    {E : Type} [AddCommGroup E] [Module K E] (V : G.Representation E)
    (lam : F.P) (hwt : ∀ μ : F.P, d.weight V μ ≠ ⊥ → d.height μ ≤ d.height lam)
    (i : d.nabla lam →ₗ[K] E) (hi_inj : Function.Injective i)
    (hi_int : (Induced.rep (G.separating_of_smooth red.smooth) d.weights lam).Intertwines V i) :
    ∃ r : E →ₗ[K] d.nabla lam,
      V.Intertwines (Induced.rep (G.separating_of_smooth red.smooth) d.weights lam) r ∧
      r.comp i = LinearMap.id := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let ord := rank.ordinary red hr
  have hcon : d.ContractsBoth := ord.parameters.contracts ord.positive
  have hdown : (d.split V).Lowers := (hcon.rational V).2
  have hsep : G.separating := G.separating_of_smooth red.smooth
  -- Every vector of E has weight bound d.height lam.
  have hbound : ∀ x : E, (d.split V).Bound (d.height lam) x := by
    intro x μ hμ
    by_contra hne
    have hbot : d.weight V μ ≠ ⊥ := fun hb =>
      hne ((Submodule.mem_bot K).mp (hb ▸ (d.split V).weight_proj μ x))
    exact not_le_of_gt hμ (hwt μ hbot)
  -- The canonical F.minus-equivariant functional `f ↦ f.val 1` on `d.nabla lam`.
  let e1 : ((d.costandard red lam).pullAlong (Hull.incl F.minus)).homSpace
      (d.lowerCharacter red lam).line :=
    d.adjunction red lam (d.costandard red lam) (Representation.HomSpace.id _)
  have he1_val : ∀ f : d.nabla lam, e1.val f = f.val 1 := fun f =>
    d.adjunction_apply red lam (d.costandard red lam) (Representation.HomSpace.id _) f
  -- `e1.val` vanishes on all weight spaces of `d.nabla lam` with weight `μ ≠ lam`.
  have he1_other : ∀ {μ : F.P}, μ ≠ lam → ∀ f ∈ d.weight (d.costandard red lam) μ,
      e1.val f = 0 := by
    intro μ hμ f hf
    obtain ⟨t, ht⟩ := Lattice.separate (K := K) hμ
    have hmem : F.T.τ t ∈ F.minus := F.torus_minus ⟨t, rfl⟩
    let b : (Hull.scheme F.minus).Point K := Hull.member F.minus hmem
    have h1 := (Representation.intertwines_points (Hull.separating F.minus) _ _ _).mp e1.property b f
    rw [pullAlong_onPoints, Hull.incl_member, naturalCharacter_line_onPoints] at h1
    have h2 : (d.costandard red lam).onPoints (F.T.τ t) f = (character μ t : K) • f :=
      (d.eig_iff (d.costandard red lam)).mp hf t
    have hchar : ((d.lowerCharacter red lam).hom K b : K) = (character lam t : K) := by
      change ((d.borelCharacter_groupLike red lam).character K b : K) = _
      rw [GroupLike.value, d.borelCharacter_eval red lam ⟨F.T.τ t, hmem⟩]
      exact congrArg Units.val (d.oppositeCharacter_torus red lam t)
    rw [h2, map_smul, smul_eq_mul, hchar] at h1
    have hsub : ((character μ t : K) - (character lam t : K)) * e1.val f = 0 := by
      rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h => ht (Units.ext h))
  -- Define `φ0` on the image of `d.weight (d.costandard red lam) lam` inside `d.weight V lam`.
  let iW : d.weight (d.costandard red lam) lam →ₗ[K] d.weight V lam :=
    (i.domRestrict (d.weight (d.costandard red lam) lam)).codRestrict (d.weight V lam)
      (fun x => weight_map_intertwines hsep hi_int x.property)
  have hiW_inj : Function.Injective iW := fun x y hxy =>
    Subtype.ext (hi_inj (congrArg Subtype.val hxy))
  let eqW : d.weight (d.costandard red lam) lam ≃ₗ[K] iW.range :=
    LinearEquiv.ofInjective iW hiW_inj
  let φ0 : iW.range →ₗ[K] K := (e1.val.domRestrict _).comp eqW.symm.toLinearMap
  obtain ⟨φ, hφ⟩ := exists_linearMap_extend iW.range φ0
  -- Build the linear functional `ψ : E →ₗ[K] K` supported on `d.weight V lam`.
  let projLam : E →ₗ[K] d.weight V lam :=
    ((d.split V).proj lam).codRestrict (d.weight V lam) (fun x => (d.split V).weight_proj lam x)
  let ψ : E →ₗ[K] K := φ.comp projLam
  -- Check `ψ (i f) = f.val 1` for all `f : d.nabla lam`.
  have hψ_i : ∀ f : d.nabla lam, ψ (i f) = f.val 1 := by
    intro f
    let fLam : d.weight (d.costandard red lam) lam :=
      ⟨(d.split (d.costandard red lam)).proj lam f,
        (d.split (d.costandard red lam)).weight_proj lam f⟩
    have hproj : projLam (i f) = iW fLam := by
      apply Subtype.ext
      exact (split_proj_intertwines hsep hi_int lam f).symm
    have hval1 : ψ (i f) = e1.val fLam.val := by
      change φ (projLam (i f)) = _
      rw [hproj]
      have hmem : iW fLam ∈ iW.range := ⟨fLam, rfl⟩
      have h2 := hφ ⟨iW fLam, hmem⟩
      change φ (iW fLam) = e1.val (eqW.symm ⟨iW fLam, hmem⟩).val at h2
      have h3 : eqW.symm ⟨iW fLam, hmem⟩ = fLam := eqW.symm_apply_apply fLam
      rw [h3] at h2
      exact h2
    rw [hval1, ← he1_val]
    conv_rhs => rw [← (d.split (d.costandard red lam)).sum_proj f]
    rw [map_sum]
    by_cases hmemS : lam ∈ (d.split (d.costandard red lam)).support f
    · rw [Finset.sum_eq_single lam]
      · intro μ _ hμ
        exact he1_other hμ _ ((d.split (d.costandard red lam)).weight_proj μ f)
      · intro h; exact (h hmemS).elim
    · have hzero : fLam.val = 0 := (d.split (d.costandard red lam)).zero_outside hmemS
      rw [hzero, map_zero]
      symm
      refine Finset.sum_eq_zero fun μ hμ => ?_
      have hne : μ ≠ lam := fun he => hmemS (he ▸ hμ)
      exact he1_other hne _ ((d.split (d.costandard red lam)).weight_proj μ f)
  -- Check `ψ` is `Hull.incl F.minus`-equivariant to `(d.lowerCharacter red lam).line`.
  have hψ_mem : ψ ∈ (V.pullAlong (Hull.incl F.minus)).homSpace (d.lowerCharacter red lam).line := by
    rw [Representation.mem_homSpace, Representation.intertwines_points (Hull.separating F.minus)]
    intro b x
    obtain ⟨g, hg, rfl⟩ := Hull.member_onto F.minus F.negative.1.1 b
    rw [pullAlong_onPoints, Hull.incl_member, naturalCharacter_line_onPoints]
    let bm : F.minus := ⟨g, hg⟩
    have hchar : ((d.lowerCharacter red lam).hom K (Hull.member F.minus hg) : K) =
        (d.oppositeCharacter red lam bm : K) := by
      change ((d.borelCharacter_groupLike red lam).character K (Hull.member F.minus hg) : K) = _
      rw [GroupLike.value, d.borelCharacter_eval red lam bm]
    rw [hchar]
    obtain ⟨u, hu, htu⟩ := Torus.projection_spec (d.halves red).2 bm
    let t : TorusPoints K F.rank := Torus.projection (d.halves red).2 bm
    have hu_minus : u ∈ F.Uminus := by rw [(d.radicals red).2]; exact hu
    have hbg : g = F.T.τ t * u := htu.symm
    have hproj_eq : projLam (V.onPoints g x) = (character lam t : K) • projLam x := by
      apply Subtype.ext
      change (d.split V).proj lam (V.onPoints g x) = (character lam t : K) • (d.split V).proj lam x
      rw [hbg, map_mul, mul_apply_eq_comp]
      have htorus := (d.split V).torus_proj (show F.T.τ t ∈ d.weights.torus from ⟨t, rfl⟩)
        lam (V.onPoints u x)
      change (d.split V).proj lam (V.onPoints (F.T.τ t) (V.onPoints u x)) =
        F.T.χ lam (F.T.τ t) • (d.split V).proj lam (V.onPoints u x) at htorus
      rw [F.T.χ_apply] at htorus
      rw [htorus, (d.split V).lower_proj hdown (hbound x) hu_minus rfl]
    symm
    change φ (projLam (V.onPoints g x)) = (d.oppositeCharacter red lam bm : K) * φ (projLam x)
    rw [hproj_eq, map_smul, smul_eq_mul]
    rfl
  -- Apply Frobenius reciprocity `d.adjunction` to obtain the equivariant retraction `r`.
  let rHom : V.homSpace (d.costandard red lam) :=
    (d.adjunction red lam V).symm ⟨ψ, hψ_mem⟩
  let iHom : (d.costandard red lam).homSpace V := ⟨i, hi_int⟩
  have hcomp_adj :
      d.adjunction red lam (d.costandard red lam) (Representation.HomSpace.comp rHom iHom) =
      d.adjunction red lam (d.costandard red lam) (Representation.HomSpace.id _) := by
    rw [d.adjunction_natural red lam V iHom rHom]
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    have hrf : d.adjunction red lam V rHom = ⟨ψ, hψ_mem⟩ :=
      (d.adjunction red lam V).apply_symm_apply ⟨ψ, hψ_mem⟩
    change (d.adjunction red lam V rHom).val (i f) = e1.val f
    rw [hrf, hψ_i, he1_val]
  have hcomp_eq : Representation.HomSpace.comp rHom iHom = Representation.HomSpace.id _ :=
    (d.adjunction red lam (d.costandard red lam)).injective hcomp_adj
  exact ⟨rHom.val, rHom.property, congrArg Subtype.val hcomp_eq⟩

/-- Equivalent version of `good_extension_splits_of_height_le` stated via `d.W V (d.height lam) = ⊤`. -/
theorem good_extension_splits_of_W_eq_top (red : G.Reductive)
    {E : Type} [AddCommGroup E] [Module K E] (V : G.Representation E)
    (lam : F.P) (hW : d.W V (d.height lam) = ⊤)
    (i : d.nabla lam →ₗ[K] E) (hi_inj : Function.Injective i)
    (hi_int : (Induced.rep (G.separating_of_smooth red.smooth) d.weights lam).Intertwines V i) :
    ∃ r : E →ₗ[K] d.nabla lam,
      V.Intertwines (Induced.rep (G.separating_of_smooth red.smooth) d.weights lam) r ∧
      r.comp i = LinearMap.id := by
  refine good_extension_splits_of_height_le red V lam ?_ i hi_inj hi_int
  intro μ hμ
  have hex : ∃ x : E, x ∈ d.weight V μ ∧ x ≠ 0 := by
    by_contra! hall
    apply hμ
    rw [Submodule.eq_bot_iff]
    exact hall
  obtain ⟨x, hx, hne⟩ := hex
  have hxW : x ∈ d.W V (d.height lam) := hW.symm ▸ Submodule.mem_top
  exact d.W_weight V hxW hx hne

/-- A rational subrepresentation on any `G(K)`-stable submodule (when `G` is separating). -/
private def repSubmodule (hd : G.separating) {M : Type} [AddCommGroup M] [Module K M]
    (V : G.Representation M) (S : Submodule K M)
    (hs : ∀ (g : G.Point K), ∀ x ∈ S, V.onPoints g x ∈ S) :
    { W : G.Representation S // W.Intertwines V S.subtype } := by
  have hact : ∀ (u : G.Dual) (x : S), V.action u (S.subtype x) ∈ S.subtype.range := fun u x => by
    rw [Submodule.range_subtype]
    exact Representation.stable_of_points hd V S hs x.property u
  exact ⟨(Representation.induce V S.subtype S.subtype_injective hact).choose,
    (Representation.induce V S.subtype S.subtype_injective hact).choose_spec⟩

/-- A rational quotient representation on `M ⧸ S` for any `G(K)`-stable submodule `S`. -/
private def repQuotient (hd : G.separating) {M : Type} [AddCommGroup M] [Module K M]
    (V : G.Representation M) (S : Submodule K M)
    (hs : ∀ (g : G.Point K), ∀ x ∈ S, V.onPoints g x ∈ S) :
    { W : G.Representation (M ⧸ S) // V.Intertwines W S.mkQ } := by
  have hker : S ≤ LinearMap.ker ((TensorProduct.map S.mkQ LinearMap.id).comp V.coact) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    apply hd.tensor
    intro g
    rw [Bar.FiniteGroup.slice_map, map_zero]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hs g x hx)
  let ρ : (M ⧸ S) →ₗ[K] (M ⧸ S) ⊗[K] A :=
    Submodule.liftQ S ((TensorProduct.map S.mkQ LinearMap.id).comp V.coact) hker
  have hρ_mk : ∀ x : M, ρ (S.mkQ x) = TensorProduct.map S.mkQ LinearMap.id (V.coact x) :=
    fun _ => rfl
  have hcounit : ∀ z : M ⧸ S, Bar.FiniteGroup.slice G.ε.toLinearMap (ρ z) = z := by
    intro z
    obtain ⟨x, rfl⟩ := S.mkQ_surjective z
    rw [hρ_mk, Bar.FiniteGroup.slice_map, V.counit]
  have hcoassoc : ∀ z : M ⧸ S,
      TensorProduct.map ρ LinearMap.id (ρ z) =
        (TensorProduct.assoc K (M ⧸ S) A A).symm
          (TensorProduct.map LinearMap.id G.Δ.toLinearMap (ρ z)) := by
    intro z
    obtain ⟨x, rfl⟩ := S.mkQ_surjective z
    rw [hρ_mk]
    have h1 : TensorProduct.map ρ LinearMap.id (TensorProduct.map S.mkQ LinearMap.id (V.coact x)) =
        TensorProduct.map (TensorProduct.map S.mkQ LinearMap.id) LinearMap.id
          (TensorProduct.map V.coact LinearMap.id (V.coact x)) := by
      generalize V.coact x = t
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul m a => simp only [TensorProduct.map_tmul, LinearMap.id_apply, hρ_mk]
    have h2 : TensorProduct.map (TensorProduct.map S.mkQ LinearMap.id) LinearMap.id
        ((TensorProduct.assoc K M A A).symm
          (TensorProduct.map LinearMap.id G.Δ.toLinearMap (V.coact x))) =
        (TensorProduct.assoc K (M ⧸ S) A A).symm
          (TensorProduct.map LinearMap.id G.Δ.toLinearMap
            (TensorProduct.map S.mkQ LinearMap.id (V.coact x))) := by
      generalize V.coact x = t
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul m a =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply]
        generalize G.Δ.toLinearMap a = u
        induction u using TensorProduct.inductionOn with
        | add c d hc hd' =>
          rw [TensorProduct.tmul_add, map_add, map_add, TensorProduct.tmul_add, map_add, hc, hd']
        | tmul a₁ a₂ =>
          rfl
    rw [h1, V.coassoc, h2]
  let W : G.Representation (M ⧸ S) := ⟨ρ, hcounit, hcoassoc⟩
  refine ⟨W, (Representation.intertwines_points hd V W S.mkQ).mpr fun g x => ?_⟩
  change Bar.FiniteGroup.slice g.eval.toLinearMap (ρ (S.mkQ x)) = S.mkQ (V.onPoints g x)
  rw [hρ_mk, Bar.FiniteGroup.slice_map]
  rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
/-- Local finiteness of rational `G`-representations: every element generates a finite-dimensional
`G(K)`-stable submodule. -/
private theorem local_finite_orbit_span {M : Type} [AddCommGroup M] [Module K M]
    (V : G.Representation M) (m₀ : M) :
    let M₀ : Submodule K M := Submodule.span K (Set.range (fun g : G.Point K => V.onPoints g m₀))
    m₀ ∈ M₀ ∧
    (∀ g : G.Point K, ∀ x ∈ M₀, V.onPoints g x ∈ M₀) ∧
    Module.Finite K M₀ := by
  intro M₀
  have hm₀ : m₀ ∈ M₀ := by
    have h1 : V.onPoints 1 m₀ = m₀ := by rw [map_one, one_apply_eq_self]
    exact h1 ▸ Submodule.subset_span ⟨1, rfl⟩
  have hstab : ∀ g : G.Point K, ∀ x ∈ M₀, V.onPoints g x ∈ M₀ := by
    intro g x hx
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact M₀.zero_mem)
      (fun a b _ _ ha hb => by rw [map_add]; exact M₀.add_mem ha hb)
      (fun c a _ ha => by rw [map_smul]; exact M₀.smul_mem c ha) hx
    rintro _ ⟨h, rfl⟩
    rw [← mul_apply_eq_comp, ← map_mul]
    exact Submodule.subset_span ⟨g * h, rfl⟩
  classical
  let e := Module.Basis.ofVectorSpace K A
  obtain ⟨S, hS⟩ := Bar.FiniteGroup.slices_finite e (V.coact m₀)
  let T : Finset M := S.image (fun i => Bar.FiniteGroup.slice (e.coord i) (V.coact m₀))
  have hle : M₀ ≤ Submodule.span K (T : Set M) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    change Bar.FiniteGroup.slice g.eval.toLinearMap (V.coact m₀) ∈ Submodule.span K (T : Set M)
    rw [← hS S (Finset.Subset.refl S), map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [Bar.FiniteGroup.slice_simple]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨i, hi, rfl⟩)))
  have hfinT : Module.Finite K (Submodule.span K (T : Set M)) :=
    Module.Finite.span_of_finite K T.finite_toSet
  have hfinM₀ : Module.Finite K M₀ :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact ⟨hm₀, hstab, hfinM₀⟩

/-- A good filtration on a `G`-stable submodule `S` of a rational `G`-representation `V`. -/
structure GoodFiltrationSub (d : F.Data) {M : Type} [AddCommGroup M] [Module K M]
    (V : G.Representation M) (S : Submodule K M) where
  stage : ℕ → Submodule K M
  zero : stage 0 = ⊥
  mono : Monotone stage
  le : ∀ n, stage n ≤ S
  exhaustive : ∀ x ∈ S, ∃ n, x ∈ stage n
  stable : ∀ n (g : G.Point K), ∀ x ∈ stage n, V.onPoints g x ∈ stage n
  factor : ∀ n, stage n = stage (n + 1) ∨
    ∃ a : F.P, d.Dominant a ∧ ∃ q : stage (n + 1) →ₗ[K] d.nabla a,
      Function.Surjective q ∧
      (∀ x : stage (n + 1), q x = 0 ↔ x.val ∈ stage n) ∧
      ∀ (g : G.Point K) (x : stage (n + 1)),
        q ⟨V.onPoints g x.val, stable (n + 1) g x.val x.property⟩ =
          inducedAct d.weights a g (q x)

/-- Single-step highest-vector lifting across an exact sequence `0 → ∇(a) → E → Q' → 0`
where `v ∈ Q'` is a highest vector of weight `μ` (`lem:hull`, `a204c0d0` L621–622). -/
private theorem lift_highest_single_step (red : G.Reductive)
    {E Q' : Type} [AddCommGroup E] [Module K E] [AddCommGroup Q'] [Module K Q']
    (V_E : G.Representation E) (V_Q : G.Representation Q')
    (a : F.P) (i : d.nabla a →ₗ[K] E) (π : E →ₗ[K] Q')
    (hi_inj : Function.Injective i)
    (hi_int : (d.costandard red a).Intertwines V_E i)
    (hπ_surj : Function.Surjective π)
    (hπ_int : V_E.Intertwines V_Q π)
    (hexact : LinearMap.range i = LinearMap.ker π)
    {μ : F.P} {v : Q'} (hv_wt : v ∈ d.weight V_Q μ)
    (hv_up : ∀ u ∈ F.U, V_Q.onPoints u v = v) :
    ∃ u : E, u ∈ d.weight V_E μ ∧ (∀ g ∈ F.U, V_E.onPoints g u = u) ∧ π u = v := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let ord := rank.ordinary red hr
  have hcon : d.ContractsBoth := ord.parameters.contracts ord.positive
  have hsep : G.separating := G.separating_of_smooth red.smooth
  -- Replace `Q'` by the cyclic `G`-submodule `Q₀ = span_K {g • v}` and `E` by `E₀ = π⁻¹(Q₀)`.
  let Q₀ : Submodule K Q' := Submodule.span K (Set.range (fun g : G.Point K => V_Q.onPoints g v))
  have hQ₀_le_W : Q₀ ≤ d.W V_Q (d.height μ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact (d.split V_Q).level_stable (d.height μ) g v (highest_mem_W red V_Q hv_wt hv_up)
  have hQ₀_stab : ∀ g : G.Point K, ∀ x ∈ Q₀, V_Q.onPoints g x ∈ Q₀ :=
    (local_finite_orbit_span V_Q v).2.1
  have hv_mem_Q₀ : v ∈ Q₀ := (local_finite_orbit_span V_Q v).1
  let E₀ : Submodule K E := Q₀.comap π
  have hE₀_stab : ∀ g : G.Point K, ∀ x ∈ E₀, V_E.onPoints g x ∈ E₀ := by
    intro g x hx
    change π (V_E.onPoints g x) ∈ Q₀
    rw [← (Representation.intertwines_points hsep V_E V_Q π).mp hπ_int g x]
    exact hQ₀_stab g (π x) hx
  obtain ⟨V_E₀, hVE₀_int⟩ := repSubmodule hsep V_E E₀ hE₀_stab
  have hVE₀_pts : ∀ (g : G.Point K) (x : E₀),
      (V_E₀.onPoints g x).val = V_E.onPoints g x.val := fun g x =>
    ((Representation.intertwines_points hsep V_E₀ V_E E₀.subtype).mp hVE₀_int g x).symm
  have hi_mem : ∀ w : d.nabla a, i w ∈ E₀ := by
    intro w
    change π (i w) ∈ Q₀
    have h0 : π (i w) = 0 := by
      have : i w ∈ LinearMap.ker π := hexact ▸ ⟨w, rfl⟩
      exact LinearMap.mem_ker.mp this
    rw [h0]
    exact Q₀.zero_mem
  let i₀ : d.nabla a →ₗ[K] E₀ := i.codRestrict E₀ hi_mem
  have hi₀_inj : Function.Injective i₀ := fun x y hxy =>
    hi_inj (congrArg Subtype.val hxy)
  have hi₀_int : (d.costandard red a).Intertwines V_E₀ i₀ := by
    rw [Representation.intertwines_points hsep]
    intro g w
    apply Subtype.ext
    rw [hVE₀_pts]
    exact (Representation.intertwines_points hsep _ _ _).mp hi_int g w
  obtain ⟨y, hy⟩ := hπ_surj v
  have hy_mem : y ∈ E₀ := by change π y ∈ Q₀; rw [hy]; exact hv_mem_Q₀
  -- Branch on `d.height a < d.height μ` vs `d.height μ ≤ d.height a`.
  rcases lt_or_ge (d.height a) (d.height μ) with hlt | hge
  · -- Case 1: `h(a) < h(μ)`: weight-`μ` projection of any lift is automatically `U`-fixed.
    let u : E := (d.split V_E).proj μ y
    have hu_wt : u ∈ d.weight V_E μ := (d.split V_E).weight_proj μ y
    have hπu : π u = v := by
      change π ((d.split V_E).proj μ y) = v
      rw [split_proj_intertwines hsep hπ_int μ y, hy, (d.split V_Q).proj_same hv_wt]
    have hupE : (d.split V_E).Raises := (hcon.rational V_E).1
    have hu_up : ∀ g ∈ F.U, V_E.onPoints g u = u := by
      intro g hg
      apply sub_eq_zero.mp
      apply (d.split V_E).zero_of_proj
      intro ν
      rcases le_or_gt (d.height ν) (d.height μ) with hle | hgt
      · exact hupE g hg μ u hu_wt ν hle
      · have hz_ker : V_E.onPoints g u - u ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub,
            ← (Representation.intertwines_points hsep V_E V_Q π).mp hπ_int g u,
            hπu, hv_up g hg, sub_self]
        rw [← hexact] at hz_ker
        obtain ⟨w, hw⟩ := hz_ker
        rw [← hw, ← split_proj_intertwines hsep hi_int ν w]
        have hw0 : (d.split (d.costandard red a)).proj ν w = 0 := by
          by_contra hwne
          have hle_a := nabla_weight_height_le red a ν
            ((d.split (d.costandard red a)).weight_proj ν w) hwne
          omega
        rw [hw0, map_zero]
    exact ⟨u, hu_wt, hu_up, hπu⟩
  · -- Case 2: `h(μ) ≤ h(a)`: all weights of `E₀` have height `≤ h(a)`, so `i₀` splits!
    have hE₀_wt : ∀ ν : F.P, d.weight V_E₀ ν ≠ ⊥ → d.height ν ≤ d.height a := by
      intro ν hν
      have hex : ∃ x : E₀, x ∈ d.weight V_E₀ ν ∧ x ≠ 0 := by
        by_contra! hall
        exact hν ((Submodule.eq_bot_iff _).mpr hall)
      obtain ⟨x, hx_wt, hx_ne⟩ := hex
      have hxval_wt : x.val ∈ d.weight V_E ν := weight_map_intertwines hsep hVE₀_int hx_wt
      by_cases hπ0 : π x.val = 0
      · have hxker : x.val ∈ LinearMap.ker π := LinearMap.mem_ker.mpr hπ0
        rw [← hexact] at hxker
        obtain ⟨w, hw⟩ := hxker
        have hw_ne : w ≠ 0 := fun hz =>
          hx_ne (Subtype.ext (by rw [← hw, hz, map_zero]; rfl))
        have hw_wt : w ∈ d.weight (d.costandard red a) ν := by
          rw [d.eig_iff]
          intro t
          apply hi_inj
          rw [map_smul, ← (Representation.intertwines_points hsep _ _ _).mp hi_int (F.T.τ t) w,
            hw, (d.eig_iff V_E).mp hxval_wt t]
        exact nabla_weight_height_le red a ν hw_wt hw_ne
      · have hπx_wt : π x.val ∈ d.weight V_Q ν := weight_map_intertwines hsep hπ_int hxval_wt
        have hπx_W : π x.val ∈ d.W V_Q (d.height μ) := hQ₀_le_W x.property
        have hle_μ := d.W_weight V_Q hπx_W hπx_wt hπ0
        omega
    obtain ⟨r, hr_int, hr_comp⟩ :=
      good_extension_splits_of_height_le red V_E₀ a hE₀_wt i₀ hi₀_inj hi₀_int
    let y₀ : E₀ := ⟨y, hy_mem⟩
    let u₀ : E₀ := y₀ - i₀ (r y₀)
    have hru₀ : r u₀ = 0 := by
      change r (y₀ - i₀ (r y₀)) = 0
      rw [map_sub, ← LinearMap.comp_apply, hr_comp, LinearMap.id_apply, sub_self]
    have hπu₀ : π u₀.val = v := by
      change π (y - i (r y₀)) = v
      have hi0 : π (i (r y₀)) = 0 := LinearMap.mem_ker.mp (hexact ▸ ⟨r y₀, rfl⟩)
      rw [map_sub, hy, hi0, sub_zero]
    -- `π ∘ subtype` is injective on `ker r`.
    have hker_inj : ∀ z : E₀, r z = 0 → π z.val = 0 → z = 0 := by
      intro z hrz hπz
      have hzker : z.val ∈ LinearMap.ker π := LinearMap.mem_ker.mpr hπz
      rw [← hexact] at hzker
      obtain ⟨w, hw⟩ := hzker
      have hz_eq : z = i₀ w := Subtype.ext hw.symm
      have hw0 : w = 0 := by
        have := congrArg r hz_eq
        rw [hrz, ← LinearMap.comp_apply, hr_comp, LinearMap.id_apply] at this
        exact this.symm
      rw [hz_eq, hw0, map_zero]
    have hu_wt : u₀.val ∈ d.weight V_E μ := by
      rw [d.eig_iff]
      intro t
      have hdiff0 : V_E₀.onPoints (F.T.τ t) u₀ - (character μ t : K) • u₀ = 0 := by
        apply hker_inj
        · rw [map_sub, map_smul,
            ← (Representation.intertwines_points hsep _ _ _).mp hr_int (F.T.τ t) u₀,
            hru₀, map_zero, smul_zero, sub_self]
        · change π ((V_E₀.onPoints (F.T.τ t) u₀).val - (character μ t : K) • u₀.val) = 0
          rw [map_sub, map_smul, hVE₀_pts,
            ← (Representation.intertwines_points hsep V_E V_Q π).mp hπ_int (F.T.τ t) u₀.val,
            hπu₀, (d.eig_iff V_Q).mp hv_wt t, sub_self]
      have h1 := congrArg Subtype.val (sub_eq_zero.mp hdiff0)
      simpa only [hVE₀_pts, Submodule.coe_smul] using h1
    have hu_up : ∀ g ∈ F.U, V_E.onPoints g u₀.val = u₀.val := by
      intro g hg
      have hdiff0 : V_E₀.onPoints g u₀ - u₀ = 0 := by
        apply hker_inj
        · rw [map_sub,
            ← (Representation.intertwines_points hsep _ _ _).mp hr_int g u₀,
            hru₀, map_zero, sub_self]
        · change π ((V_E₀.onPoints g u₀).val - u₀.val) = 0
          rw [map_sub, hVE₀_pts,
            ← (Representation.intertwines_points hsep V_E V_Q π).mp hπ_int g u₀.val,
            hπu₀, hv_up g hg, sub_self]
      have h1 := congrArg Subtype.val (sub_eq_zero.mp hdiff0)
      simpa only [hVE₀_pts] using h1
    exact ⟨u₀.val, hu_wt, hu_up, hπu₀⟩

/-- **Highest-vector lifting across a good-filtration kernel (`lem:hull`, `a204c0d0` L599–600,
L619–622)**: if `p : M →ₗ[K] Q` is `G`-equivariant and `ker p` has a good filtration, then every
highest vector `v ∈ range p` of weight `μ` lifts to a highest vector `u ∈ M` of weight `μ` with
`p u = v`. -/
theorem lem_hull_lift_highest_of_good_ker (red : G.Reductive)
    {M Q : Type} [AddCommGroup M] [Module K M] [AddCommGroup Q] [Module K Q]
    (V_M : G.Representation M) (V_Q : G.Representation Q)
    (p : M →ₗ[K] Q) (hp_int : V_M.Intertwines V_Q p)
    (hgood : GoodFiltrationSub d V_M (LinearMap.ker p))
    {μ : F.P} {v : Q} (hv_wt : v ∈ d.weight V_Q μ)
    (hv_up : ∀ u ∈ F.U, V_Q.onPoints u v = v) (hv_mem : v ∈ LinearMap.range p) :
    ∃ u : M, u ∈ d.weight V_M μ ∧ (∀ g ∈ F.U, V_M.onPoints g u = u) ∧ p u = v := by
  have hsep : G.separating := G.separating_of_smooth red.smooth
  obtain ⟨m₀, hm₀⟩ := hv_mem
  -- Take a finite-dimensional `G`-stable submodule `M₀` containing `m₀`.
  let M₀ : Submodule K M := Submodule.span K (Set.range (fun g : G.Point K => V_M.onPoints g m₀))
  obtain ⟨hm₀_mem, hM₀_stab, hM₀_fin⟩ := local_finite_orbit_span V_M m₀
  -- Since `M₀ ⊓ ker p` is finite-dimensional, it lies in `hgood.stage N` for some `N`.
  have hfin_ker : Module.Finite K ↥(M₀ ⊓ LinearMap.ker p) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := K) (M := ↥(M₀ ⊓ LinearMap.ker p))
  have hS_stage : ∀ x : S, ∃ n, x.val.val ∈ hgood.stage n := fun x =>
    hgood.exhaustive x.val.val x.val.property.2
  choose fN hfN using hS_stage
  let N : ℕ := S.attach.sup fN
  have hker_le_N : M₀ ⊓ LinearMap.ker p ≤ hgood.stage N := by
    intro x hx
    have hmem : (⟨x, hx⟩ : ↥(M₀ ⊓ LinearMap.ker p)) ∈ Submodule.span K (S : Set _) := by
      rw [hS]; trivial
    have hval : ∀ y : ↥(M₀ ⊓ LinearMap.ker p), y ∈ Submodule.span K (S : Set _) →
        y.val ∈ hgood.stage N := by
      intro y hy
      refine Submodule.span_induction ?_ (hgood.stage N).zero_mem
        (fun a b _ _ ha hb => (hgood.stage N).add_mem ha hb)
        (fun c a _ ha => (hgood.stage N).smul_mem c ha) hy
      intro s hs
      have hle : fN ⟨s, hs⟩ ≤ N := Finset.le_sup (f := fN) (Finset.mem_attach S ⟨s, hs⟩)
      exact hgood.mono hle (hfN ⟨s, hs⟩)
    exact hval ⟨x, hx⟩ hmem
  -- Define `E := M₀ ⊔ stage N` and submodules `S_n := (stage n).comap E.subtype` for `n ≤ N`.
  let E : Submodule K M := M₀ ⊔ hgood.stage N
  have hE_stab : ∀ g : G.Point K, ∀ x ∈ E, V_M.onPoints g x ∈ E := by
    intro g x hx
    rw [Submodule.mem_sup] at hx ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨V_M.onPoints g a, hM₀_stab g a ha, V_M.onPoints g b, hgood.stable N g b hb,
      (map_add _ _ _).symm⟩
  obtain ⟨V_E, hVE_int⟩ := repSubmodule hsep V_M E hE_stab
  have hVE_pts : ∀ (g : G.Point K) (x : E), (V_E.onPoints g x).val = V_M.onPoints g x.val :=
    fun g x => ((Representation.intertwines_points hsep V_E V_M E.subtype).mp hVE_int g x).symm
  let St (n : ℕ) : Submodule K E := (hgood.stage n).comap E.subtype
  have hSt_stab : ∀ n (g : G.Point K), ∀ x ∈ St n, V_E.onPoints g x ∈ St n := by
    intro n g x hx
    change (V_E.onPoints g x).val ∈ hgood.stage n
    rw [hVE_pts]
    exact hgood.stable n g x.val hx
  -- Quotient representations `Q_n := E ⧸ St n`.
  let repQ (n : ℕ) := repQuotient hsep V_E (St n) (hSt_stab n)
  let pE : E →ₗ[K] Q := p.comp E.subtype
  have hpE_int : V_E.Intertwines V_Q pE :=
    (Representation.intertwines_points hsep _ _ _).mpr fun g x => by
      change V_Q.onPoints g (p x.val) = p (V_E.onPoints g x).val
      rw [hVE_pts]
      exact (Representation.intertwines_points hsep V_M V_Q p).mp hp_int g x.val
  have hSt_le_ker : ∀ n, St n ≤ LinearMap.ker pE := fun n x hx =>
    LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (hgood.le n hx))
  let pQ (n : ℕ) : (E ⧸ St n) →ₗ[K] Q := Submodule.liftQ (St n) pE (hSt_le_ker n)
  have hpQ_int : ∀ n, (repQ n).1.Intertwines V_Q (pQ n) := by
    intro n
    rw [Representation.intertwines_points hsep]
    intro g z
    obtain ⟨x, rfl⟩ := (St n).mkQ_surjective z
    rw [(Representation.intertwines_points hsep _ _ _).mp (repQ n).2 g x]
    exact (Representation.intertwines_points hsep V_E V_Q pE).mp hpE_int g x
  -- Induction downward from `N` to `0` (`n + k = N`):
  -- at each `n ≤ N`, there is a highest vector `w ∈ E ⧸ St n` of weight `μ` with `pQ n w = v`.
  have hdown_ind : ∀ (k n : ℕ), n + k = N →
      ∃ w : E ⧸ St n,
        w ∈ d.weight (repQ n).1 μ ∧
        (∀ g ∈ F.U, (repQ n).1.onPoints g w = w) ∧
        pQ n w = v := by
    intro k
    induction k with
    | zero =>
      intro n hn
      have hnN : n = N := by omega
      subst hnN
      -- At `n = N`, `pQ N` is injective because `E ⊓ ker p = stage N`!
      have hpQN_inj : Function.Injective (pQ N) := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨x, rfl⟩ := (St N).mkQ_surjective z
        apply (Submodule.Quotient.mk_eq_zero (St N)).mpr
        change x.val ∈ hgood.stage N
        have hxE := x.property
        rw [Submodule.mem_sup] at hxE
        obtain ⟨a, ha, b, hb, hab⟩ := hxE
        have hpa : p a = 0 := by
          have hp0 : p x.val = 0 := hz
          have hpb : p b = 0 := LinearMap.mem_ker.mp (hgood.le N hb)
          rw [← hab, map_add, hpb, add_zero] at hp0
          exact hp0
        have haN : a ∈ hgood.stage N := hker_le_N ⟨ha, LinearMap.mem_ker.mpr hpa⟩
        rw [← hab]
        exact (hgood.stage N).add_mem haN hb
      let x₀ : E := ⟨m₀, Submodule.mem_sup_left hm₀_mem⟩
      refine ⟨(St N).mkQ x₀, ?_, ?_, hm₀⟩
      · rw [d.eig_iff]
        intro t
        apply hpQN_inj
        rw [map_smul, ← (Representation.intertwines_points hsep _ _ _).mp (hpQ_int N) (F.T.τ t)]
        change V_Q.onPoints (F.T.τ t) (p m₀) = (character μ t : K) • p m₀
        rw [hm₀, (d.eig_iff V_Q).mp hv_wt t]
      · intro g hg
        apply hpQN_inj
        rw [← (Representation.intertwines_points hsep _ _ _).mp (hpQ_int N) g]
        change V_Q.onPoints g (p m₀) = p m₀
        rw [hm₀, hv_up g hg]
    | succ k ih =>
      intro n hn
      have hle_n1 : n + 1 ≤ N := by omega
      obtain ⟨w, hw_wt, hw_up, hw_p⟩ := ih (n + 1) (by omega)
      -- Build the canonical quotient map `π : E ⧸ St n →ₗ[K] E ⧸ St (n + 1)`.
      have hSt_le : St n ≤ St (n + 1) := fun x hx => hgood.mono (Nat.le_succ n) hx
      let π : (E ⧸ St n) →ₗ[K] (E ⧸ St (n + 1)) :=
        Submodule.mapQ (St n) (St (n + 1)) LinearMap.id hSt_le
      have hπ_surj : Function.Surjective π := by
        intro z
        obtain ⟨x, rfl⟩ := (St (n + 1)).mkQ_surjective z
        exact ⟨(St n).mkQ x, rfl⟩
      have hπ_int : (repQ n).1.Intertwines (repQ (n + 1)).1 π := by
        rw [Representation.intertwines_points hsep]
        intro g z
        obtain ⟨x, rfl⟩ := (St n).mkQ_surjective z
        rw [(Representation.intertwines_points hsep _ _ _).mp (repQ n).2 g x]
        exact (Representation.intertwines_points hsep _ _ _).mp (repQ (n + 1)).2 g x
      have hπ_p : ∀ z : E ⧸ St n, pQ (n + 1) (π z) = pQ n z := by
        intro z
        obtain ⟨x, rfl⟩ := (St n).mkQ_surjective z
        rfl
      -- Split on the `n`-th factor of `hgood`.
      rcases hgood.factor n with heq | ⟨a, _, q, hq_surj, hq_ker, hq_eq⟩
      · -- Trivial step: `stage n = stage (n + 1)`, so `π` is an isomorphism.
        have hπ_inj : Function.Injective π := by
          rw [injective_iff_map_eq_zero]
          intro z hz
          obtain ⟨x, rfl⟩ := (St n).mkQ_surjective z
          apply (Submodule.Quotient.mk_eq_zero (St n)).mpr
          have hx1 : x ∈ St (n + 1) := (Submodule.Quotient.mk_eq_zero (St (n + 1))).mp hz
          change x.val ∈ hgood.stage n
          rw [heq]
          exact hx1
        obtain ⟨u, hu⟩ := hπ_surj w
        refine ⟨u, ?_, ?_, by rw [← hπ_p, hu, hw_p]⟩
        · rw [d.eig_iff]
          intro t
          apply hπ_inj
          rw [map_smul, ← (Representation.intertwines_points hsep _ _ _).mp hπ_int (F.T.τ t) u,
            hu, (d.eig_iff (repQ (n + 1)).1).mp hw_wt t]
        · intro g hg
          apply hπ_inj
          rw [← (Representation.intertwines_points hsep _ _ _).mp hπ_int g u, hu, hw_up g hg]
      · -- Nontrivial step: `ker π ≃ d.nabla a`!
        have hstage_le_E : hgood.stage (n + 1) ≤ E :=
          (hgood.mono hle_n1).trans le_sup_right
        let incl : hgood.stage (n + 1) →ₗ[K] (E ⧸ St n) :=
          (St n).mkQ.comp (Submodule.inclusion hstage_le_E)
        have hker_incl : LinearMap.ker q ≤ LinearMap.ker incl := by
          intro x hx
          rw [LinearMap.mem_ker] at hx ⊢
          apply (Submodule.Quotient.mk_eq_zero (St n)).mpr
          exact (hq_ker x).mp hx
        -- Factor `incl` through `q : stage (n + 1) →ₗ[K] d.nabla a` to get `i : d.nabla a →ₗ[K] E ⧸ St n`.
        let qEquiv : (hgood.stage (n + 1) ⧸ LinearMap.ker q) ≃ₗ[K] d.nabla a :=
          LinearMap.quotKerEquivOfSurjective q hq_surj
        let i : d.nabla a →ₗ[K] (E ⧸ St n) :=
          (Submodule.liftQ (LinearMap.ker q) incl hker_incl).comp qEquiv.symm.toLinearMap
        have hi_apply : ∀ x : hgood.stage (n + 1), i (q x) = incl x := by
          intro x
          change Submodule.liftQ (LinearMap.ker q) incl hker_incl
            (qEquiv.symm (qEquiv ((LinearMap.ker q).mkQ x))) = incl x
          rw [qEquiv.symm_apply_apply]
          rfl
        have hi_inj : Function.Injective i := by
          rw [injective_iff_map_eq_zero]
          intro y hy
          obtain ⟨x, rfl⟩ := hq_surj y
          rw [hi_apply] at hy
          have hmem : x.val ∈ hgood.stage n :=
            (Submodule.Quotient.mk_eq_zero (St n)).mp hy
          exact (hq_ker x).mpr hmem
        have hi_int : (d.costandard red a).Intertwines (repQ n).1 i := by
          rw [Representation.intertwines_points hsep]
          intro g y
          obtain ⟨x, rfl⟩ := hq_surj y
          have hact : (d.costandard red a).onPoints g (q x) =
              q ⟨V_M.onPoints g x.val, hgood.stable (n + 1) g x.val x.property⟩ := by
            rw [Induced.onPoints]
            exact (hq_eq g x).symm
          rw [hact, hi_apply, hi_apply]
          let xE : E := Submodule.inclusion hstage_le_E x
          change (repQ n).1.onPoints g ((St n).mkQ xE) =
            (St n).mkQ (Submodule.inclusion hstage_le_E
              ⟨V_M.onPoints g x.val, hgood.stable (n + 1) g x.val x.property⟩)
          rw [(Representation.intertwines_points hsep _ _ _).mp (repQ n).2 g xE]
          congr 1
          apply Subtype.ext
          exact hVE_pts g xE
        have hexact : LinearMap.range i = LinearMap.ker π := by
          ext z
          rw [LinearMap.mem_range, LinearMap.mem_ker]
          constructor
          · rintro ⟨y, rfl⟩
            obtain ⟨x, rfl⟩ := hq_surj y
            rw [hi_apply]
            apply (Submodule.Quotient.mk_eq_zero (St (n + 1))).mpr
            exact x.property
          · intro hz
            obtain ⟨x, rfl⟩ := (St n).mkQ_surjective z
            have hx1 : x.val ∈ hgood.stage (n + 1) :=
              (Submodule.Quotient.mk_eq_zero (St (n + 1))).mp hz
            refine ⟨q ⟨x.val, hx1⟩, ?_⟩
            rw [hi_apply]
            rfl
        obtain ⟨u, hu_wt, hu_up, hu_π⟩ :=
          lift_highest_single_step red (repQ n).1 (repQ (n + 1)).1 a i π
            hi_inj hi_int hπ_surj hπ_int hexact hw_wt hw_up
        exact ⟨u, hu_wt, hu_up, by rw [← hπ_p, hu_π, hw_p]⟩
  -- Specialize at `n = 0, k = N` (`0 + N = N`), where `St 0 = ⊥`.
  obtain ⟨w0, hw0_wt, hw0_up, hw0_p⟩ := hdown_ind N 0 (Nat.zero_add N)
  obtain ⟨uE, huE⟩ := (St 0).mkQ_surjective w0
  have hSt0_bot : St 0 = ⊥ := by
    ext x
    change x.val ∈ hgood.stage 0 ↔ x = 0
    rw [hgood.zero, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
  have hmk0_inj : Function.Injective (St 0).mkQ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact (Submodule.mem_bot K).mp (hSt0_bot ▸ (Submodule.Quotient.mk_eq_zero (St 0)).mp hx)
  refine ⟨uE.val, ?_, ?_, ?_⟩
  · rw [d.eig_iff V_M]
    intro t
    have h1 : V_E.onPoints (F.T.τ t) uE = (character μ t : K) • uE := by
      apply hmk0_inj
      rw [map_smul, ← (Representation.intertwines_points hsep _ _ _).mp (repQ 0).2 (F.T.τ t) uE,
        huE, (d.eig_iff (repQ 0).1).mp hw0_wt t]
    have h2 := congrArg Subtype.val h1
    simpa only [hVE_pts, Submodule.coe_smul] using h2
  · intro g hg
    have h1 : V_E.onPoints g uE = uE := by
      apply hmk0_inj
      rw [← (Representation.intertwines_points hsep _ _ _).mp (repQ 0).2 g uE, huE, hw0_up g hg]
    have h2 := congrArg Subtype.val h1
    simpa only [hVE_pts] using h2
  · rw [← huE] at hw0_p
    exact hw0_p

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
/-- **Ambient surjectivity hits squares on `G₁`-invariants** (`a204c0d0` L1673):
in characteristic 2, if `q : R_V →ₐ[K] R_Z` is surjective and `G`-equivariant, then every square
`v^2` of an element `v ∈ (R_Z)^{G₁}` lies in the image of `(R_V)^{G₁} → (R_Z)^{G₁}`. -/
theorem squares_in_range_of_ambient_surj {R_V R_Z : Type}
    [CommRing R_V] [Algebra K R_V] [CommRing R_Z] [Algebra K R_Z]
    {X_V : G.AlgebraAction R_V} {X_Z : G.AlgebraAction R_Z}
    (q : R_V →ₐ[K] R_Z) (hq_surj : Function.Surjective q) (hq_eq : X_V.Equivariant X_Z q) :
    let resFirst : X_V.firstInvariants →ₐ[K] X_Z.firstInvariants :=
      (q.comp X_V.firstInvariants.val).codRestrict X_Z.firstInvariants
        (fun x => hq_eq.on_first x.property)
    ∀ v : X_Z.firstInvariants, ∃ x : X_V.firstInvariants, resFirst x = v ^ 2 := by
  intro resFirst v
  obtain ⟨b, hb⟩ := hq_surj v.val
  have hb2 : b ^ 2 ∈ X_V.firstInvariants :=
    X_V.squares_le (Algebra.subset_adjoin ⟨b, rfl⟩)
  refine ⟨⟨b ^ 2, hb2⟩, Subtype.ext ?_⟩
  change q (b ^ 2) = v.val ^ 2
  rw [map_pow, hb]

/-- **Discharging `HaboushPowerLift` from `GoodKer` (`a204c0d0` L1673–1679)**:
if `res : B_V →ₐ[K] B_Z` is `PointEquivariant`, hits every square `v^2` of `B_Z`, and `ker res`
admits a good filtration, then `HaboushPowerLift d X_V X_Z res` holds unconditionally with `e = 1`. -/
theorem haboushPowerLift_of_squares_and_good_ker {B_V B_Z : Type}
    [CommRing B_V] [Algebra K B_V] [CommRing B_Z] [Algebra K B_Z]
    (red : G.Reductive) {X_V : G.AlgebraAction B_V} {X_Z : G.AlgebraAction B_Z}
    {res : B_V →ₐ[K] B_Z} (heq : PointEquivariant X_V X_Z res)
    (hsq : ∀ v : B_Z, ∃ x : B_V, res x = v ^ 2)
    (hgood : GoodFiltrationSub d X_V.rep (LinearMap.ker res.toLinearMap)) :
    HaboushPowerLift d X_V X_Z res := by
  have hsep : G.separating := G.separating_of_smooth red.smooth
  have hint : X_V.rep.Intertwines X_Z.rep res.toLinearMap := by
    rw [Representation.intertwines_points hsep]
    intro g x
    rw [X_V.act_rep, X_Z.act_rep]
    exact (heq g x).symm
  intro a v hv
  have hv2_wt : v.val ^ 2 ∈ d.weight X_Z.rep ((2 ^ 1 : ℕ) • a) := by
    have hmul : v.val * v.val ∈ d.weight X_Z.rep (a + a) := d.weight_mul X_Z hv hv
    have h2 : (2 ^ 1 : ℕ) • a = a + a := by rw [pow_one, two_nsmul]
    rw [pow_two, h2]
    exact hmul
  have hv2_up : ∀ g ∈ F.U, X_Z.rep.onPoints g (v.val ^ 2) = v.val ^ 2 := by
    intro g hg
    rw [X_Z.act_rep, map_pow, v.property g hg]
  have hv2_mem : v.val ^ 2 ∈ LinearMap.range res.toLinearMap := hsq v.val
  obtain ⟨u, hu_wt, hu_up, hu_res⟩ :=
    lem_hull_lift_highest_of_good_ker red X_V.rep X_Z.rep res.toLinearMap hint hgood
      hv2_wt hv2_up hv2_mem
  have hu_up' : u ∈ X_V.upperFixed F := fun g hg => by
    rw [← X_V.act_rep]
    exact hu_up g hg
  exact ⟨1, ⟨u, hu_up'⟩, hu_wt, by simpa [pow_one] using hu_res⟩

/-- **Unconditional `prop:restriction` from `GoodKer` (`a204c0d0` L1657–1680)**:
`OrbitGeometry.prop_restriction_general` (`RestrictionResult`) holds WITHOUT assuming Haboush,
given only `squares_in_range` and a good filtration on `ker res`. -/
theorem prop_restriction_of_good_ker {B_V B_Z : Type}
    [CommRing B_V] [Algebra K B_V] [CommRing B_Z] [Algebra K B_Z] [IsReduced B_Z]
    (red : G.Reductive) {X_V : G.AlgebraAction B_V} {X_Z : G.AlgebraAction B_Z}
    (uV : d.UpperIso X_V) (hV : d.HeightIso X_V)
    {res : B_V →ₐ[K] B_Z} (heq : PointEquivariant X_V X_Z res)
    (hsq : ∀ v : B_Z, ∃ x : B_V, res x = v ^ 2)
    (hgood : GoodFiltrationSub d X_V.rep (LinearMap.ker res.toLinearMap)) :
    RestrictionResult d X_V X_Z uV hV res :=
  prop_restriction_general red uV hV heq
    (haboushPowerLift_of_squares_and_good_ker red heq hsq hgood)

end HullAndGoodKer

/-! ### Section 2: `cor:interval` (`a204c0d0` L2158–2208) — Root-System & Middle-Root Invariance -/

section CorInterval

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- The relative involution `u = w_J ∘ w_I` for an inclusion `I ⊆ J` of opposition-stable
subsets (`cor:interval`, `a204c0d0` L2163). -/
def uInterval (hsupp : d.RootSupport) {I J : Finset F.P}
    (hI : OppositionStable d I) (hJ : OppositionStable d J) : F.P ≃ₗ[ℤ] F.P :=
  (w_J hsupp hI.1).trans (w_J hsupp hJ.1)

theorem uInterval_apply (hsupp : d.RootSupport) {I J : Finset F.P}
    (hI : OppositionStable d I) (hJ : OppositionStable d J) (x : F.P) :
    uInterval hsupp hI hJ x = w_J hsupp hJ.1 (w_J hsupp hI.1 x) := rfl

/-- The obstruction set of `u` inside the fixed root subsystem `Φ_J = fixedRoots d w`. -/
def OmegaSub (d : F.Data) (w u : F.P ≃ₗ[ℤ] F.P) : Finset F.P := by
  classical
  exact (fixedRoots d w).filter (fun ξ =>
    u ξ = ξ ∧ ∃ γ ∈ fixedRoots d w, ξ = γ + u γ ∧ d.metric γ γ = d.metric ξ ξ ∧
      γ - u γ ∉ d.signedRoots)

/-- The number of two-element orbits of `u` inside `Φ_J = fixedRoots d w`. -/
def p_w_sub (d : F.Data) (w u : F.P ≃ₗ[ℤ] F.P) : ℕ := by
  classical
  exact ((fixedRoots d w).filter (fun α => u α ≠ α)).card / 2

/-- The relative orbit dimension `D_{Φ_J}(I) = (N_J - N_I) + (r_I - r_J)` in the smaller group `M`
(`cor:interval`, `a204c0d0` L2169). -/
def D_J_sub (d : F.Data) (J I : Finset F.P) : ℕ :=
  (N_J d J - N_J d I) + (r_J d I - r_J d J)

/-- **`cor:interval` structural identities (`a204c0d0` L2167–2168)**:
for opposition-stable `I ⊆ J` with `w = w₀ w_J` fixing `J`, `w' = w₀ w_I` fixing `I`, and
`u = w_J w_I`:
1. `w' = w ∘ u = u ∘ w` and `u ∘ u = id`,
2. `u` is a `WeylInvolution`,
3. `u` fixes `I` pointwise,
4. `u` preserves `fixedRoots d w` (`± subsystem d J`) and acts as `w'` on `fixedRoots d w`,
5. if `Omega d w' = ∅`, then `OmegaSub d w u = ∅` (empty obstruction set inside `Φ_J`). -/
theorem cor_interval_w_comp_u (hsupp : d.RootSupport) (o : d.Opposes) (hex : d.Expansion)
    (wrep : d.Representative) {I J : Finset F.P}
    (hI : OppositionStable d I) (hJ : OppositionStable d J) (hIJ : I ⊆ J)
    (hwJ : ∀ α ∈ J, wOppFace hsupp hJ α = α)
    (hw'I : ∀ α ∈ I, wOppFace hsupp hI α = α) :
    let w := wOppFace hsupp hJ
    let w' := wOppFace hsupp hI
    let u := uInterval hsupp hI hJ
    (∀ x, w (u x) = w' x) ∧
    (∀ x, u (w x) = w' x) ∧
    Function.Involutive u ∧
    WeylInvolution d u ∧
    (∀ α ∈ I, u α = α) ∧
    (∀ α ∈ fixedRoots d w, u α ∈ fixedRoots d w ∧ u α = w' α) ∧
    (Omega d w' = ∅ → OmegaSub d w u = ∅) := by
  intro w w' u
  have hw := wOppFace_weylInvolution hsupp o hex wrep hJ
  have hw' := wOppFace_weylInvolution hsupp o hex wrep hI
  -- First: `w (u x) = w' x` immediately from `w_J² = id`.
  have hwu : ∀ x, w (u x) = w' x := fun x => by
    change d.w₀ (w_J hsupp hJ.1 (w_J hsupp hJ.1 (w_J hsupp hI.1 x))) = d.w₀ (w_J hsupp hI.1 x)
    rw [w_J_involutive]
  -- Second: `w` fixes `subsystem d I ⊆ subsystem d J`, hence commutes with `w_I`.
  have hsubIJ : subsystem d I ⊆ subsystem d J := by
    intro α hα
    rw [mem_subsystem] at hα ⊢
    exact ⟨hα.1, AddSubmonoid.closure_mono (Finset.coe_subset.mpr hIJ) hα.2⟩
  have hw_comm_wI : ∀ x, w (w_J hsupp hI.1 x) = w_J hsupp hI.1 (w x) := by
    intro x
    rw [w_J_apply, w_J_apply, reflectSum, reflectSum, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcSub : c ∈ subsystem d J := hsubIJ (faceCascade_subset hsupp hI.1 hc)
    have hcr : c ∈ d.roots := subsystem_subset d J hcSub
    have hcFix : c ∈ fixedRoots d w :=
      Finset.mem_filter.mpr ⟨(d.mem_signedRoots c).mpr (.inl hcr), wOppFace_fix_subsystem hsupp hJ hwJ hcSub⟩
    have hpair : Lattice.pair (w x) (d.coroot c) = Lattice.pair x (d.coroot c) := by
      have hp := hw.pair_coroot_fixed hsupp.signed hcFix x
      rwa [signedCoroot_of_mem_roots d hcr] at hp
    rw [map_smul, wOppFace_fix_subsystem hsupp hJ hwJ hcSub, hpair]
  -- Third: `w` commutes with `w'` and `u = w ∘ w'`.
  have hw_comm_w₀ : ∀ y, w (d.w₀ y) = d.w₀ (w y) := fun y => by
    rw [wOppFace_comm hsupp o wrep hJ, wOppFace_apply, wrep.involutive, wrep.involutive]
  have hw_comm_w' : ∀ x, w (w' x) = w' (w x) := by
    intro x
    calc w (w' x) = w (d.w₀ (w_J hsupp hI.1 x)) := rfl
      _ = d.w₀ (w (w_J hsupp hI.1 x)) := hw_comm_w₀ _
      _ = d.w₀ (w_J hsupp hI.1 (w x)) := by rw [hw_comm_wI]
      _ = w' (w x) := rfl
  have hu_eq_ww' : ∀ x, u x = w (w' x) := fun x => by
    rw [← hwu x, hw.involutive]
  have huw : ∀ x, u (w x) = w' x := fun x => by
    rw [hu_eq_ww', ← hw_comm_w', hw.involutive]
  have hu_inv : Function.Involutive u := fun x => by
    rw [hu_eq_ww', hu_eq_ww', ← hw_comm_w' (w' x), hw'.involutive, hw.involutive]
  have hu_mem_refl : u.toLinearMap ∈ d.reflections := by
    have hcomp : u.toLinearMap = (w_J hsupp hJ.1).toLinearMap * (w_J hsupp hI.1).toLinearMap :=
      LinearMap.ext fun _ => rfl
    rw [hcomp]
    exact d.reflections.mul_mem (w_J_mem_reflections hsupp hJ.1) (w_J_mem_reflections hsupp hI.1)
  have hu_weyl : WeylInvolution d u :=
    WeylInvolution.of_reflections hsupp.signed hu_inv hu_mem_refl
  have hu_fixI : ∀ α ∈ I, u α = α := fun α hα => by
    rw [hu_eq_ww', hw'I α hα, hwJ α (hIJ hα)]
  have hu_fixedRoots : ∀ α ∈ fixedRoots d w, u α ∈ fixedRoots d w ∧ u α = w' α := by
    intro α hα
    obtain ⟨hαs, hwα⟩ := Finset.mem_filter.mp hα
    have heq : u α = w' α := by rw [← hwα, huw, hwα]
    refine ⟨Finset.mem_filter.mpr ⟨hu_weyl.signed_mem hαs, ?_⟩, heq⟩
    rw [hwu, ← heq]
  have hOmegaSub : Omega d w' = ∅ → OmegaSub d w u = ∅ := by
    intro hEmpty
    classical
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ξ hξ
    obtain ⟨hξfix, _, γ, hγfix, hsum, hmet, hdiff⟩ := Finset.mem_filter.mp hξ
    have hγs : γ ∈ d.signedRoots := (Finset.mem_filter.mp hγfix).1
    have huγ : u γ = w' γ := (hu_fixedRoots γ hγfix).2
    have hξw' : ξ ∈ Omega d w' := by
      rw [mem_Omega]
      refine ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hξfix).1, ?_⟩,
        γ, hγs, huγ ▸ hsum, hmet, huγ ▸ hdiff⟩
      rw [hsum, huγ, map_add, hw'.involutive, add_comm]
    rw [hEmpty] at hξw'
    exact Finset.notMem_empty ξ hξw'
  exact ⟨hwu, huw, hu_inv, hu_weyl, hu_fixI, hu_fixedRoots, hOmegaSub⟩

omit [Infinite K] in
/-- Helper: if `N ≤ M` are submodules of `F.P` with `∀ x ∈ M, (2 : ℤ) • x ∈ N`, then
`finrank ℤ N = finrank ℤ M`. -/
private theorem finrank_eq_of_two_smul_le {M N : Submodule ℤ F.P} (hle : N ≤ M)
    (h2 : ∀ x ∈ M, (2 : ℤ) • x ∈ N) :
    Module.finrank ℤ N = Module.finrank ℤ M := by
  have h1 : Module.finrank ℤ N ≤ Module.finrank ℤ M := Submodule.finrank_mono hle
  let f : M →ₗ[ℤ] N :=
    ((2 : ℤ) • (LinearMap.id : F.P →ₗ[ℤ] F.P)).domRestrict M |>.codRestrict N
      (fun x => h2 x.val x.property)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hi := congrFun (congrArg Subtype.val hxy) i
    change 2 * x.val i = 2 * y.val i at hi
    omega
  have h2le : Module.finrank ℤ M ≤ Module.finrank ℤ N := LinearMap.finrank_le_finrank_of_injective hf_inj
  exact le_antisymm h1 h2le

/-- **`cor:interval` exact dimension additivity (`a204c0d0` L2169)**:
for opposition-stable `I ⊆ J` with `w = w₀ w_J` fixing `J`, `w' = w₀ w_I` fixing `I`, and
`u = w_J w_I`:
- `r_w w' = r_w w + r_w u` (so `r_w u = r_J d I - r_J d J`),
- `p_w d w' = p_w d w + p_w_sub d w u` (with `p_w_sub d w u = N_J d J - N_J d I`),
- `D_J d I = p_w d w + r_w w + D_J_sub d J I` and `D_J_sub d J I = p_w_sub d w u + r_w u`. -/
theorem cor_interval_dim_add (hsupp : d.RootSupport) (o : d.Opposes) (hex : d.Expansion)
    (wrep : d.Representative) {I J : Finset F.P}
    (hI : OppositionStable d I) (hJ : OppositionStable d J) (hIJ : I ⊆ J)
    (hwJ : ∀ α ∈ J, wOppFace hsupp hJ α = α)
    (hw'I : ∀ α ∈ I, wOppFace hsupp hI α = α) :
    let w := wOppFace hsupp hJ
    let w' := wOppFace hsupp hI
    let u := uInterval hsupp hI hJ
    r_w w' = r_w w + r_w u ∧
    p_w_sub d w u = N_J d J - N_J d I ∧
    D_J_sub d J I = p_w_sub d w u + r_w u ∧
    D_J d I = p_w d w + r_w w + D_J_sub d J I := by
  intro w w' u
  obtain ⟨hwu, huw, hu_inv, hu_weyl, _, hu_fix, _⟩ :=
    cor_interval_w_comp_u hsupp o hex wrep hI hJ hIJ hwJ hw'I
  have hw := wOppFace_weylInvolution hsupp o hex wrep hJ
  have hw' := wOppFace_weylInvolution hsupp o hex wrep hI
  -- 1. Show `antiFixed u ≤ fixedLattice w` and `antiFixed u ≤ antiFixed w'`.
  have hu_le_fixw : antiFixed u ≤ fixedLattice w := by
    intro x hx
    rw [mem_antiFixed] at hx
    rw [mem_fixedLattice]
    -- `x - u x = 2 • x` lies in `span_ℤ (subsystem d J)`, which `w` fixes pointwise.
    have hspan : x - u x ∈ Submodule.span ℤ (subsystem d J : Set F.P) := by
      have hJ_sub : (J : Set F.P) ⊆ (subsystem d J : Set F.P) := fun α hα =>
        Finset.mem_coe.mpr (mem_subsystem.mpr
          ⟨(mem_simpleRoots.mp (hJ.1 (Finset.mem_coe.mp hα))).1,
            AddSubmonoid.subset_closure hα⟩)
      have hI_sub : (I : Set F.P) ⊆ (subsystem d J : Set F.P) :=
        (Finset.coe_subset.mpr hIJ).trans hJ_sub
      have h1 : x - w_J hsupp hI.1 x ∈ Submodule.span ℤ (subsystem d J : Set F.P) := by
        have h1' : w_J hsupp hI.1 x - x ∈ Submodule.span ℤ (subsystem d J : Set F.P) :=
          Submodule.span_mono hI_sub (w_J_sub_mem_span hsupp hI.1 x)
        simpa [neg_sub] using (Submodule.span ℤ (subsystem d J : Set F.P)).neg_mem h1'
      have h2 : w_J hsupp hI.1 x - w_J hsupp hJ.1 (w_J hsupp hI.1 x) ∈
          Submodule.span ℤ (subsystem d J : Set F.P) := by
        have h2' : w_J hsupp hJ.1 (w_J hsupp hI.1 x) - w_J hsupp hI.1 x ∈
            Submodule.span ℤ (subsystem d J : Set F.P) :=
          Submodule.span_mono hJ_sub (w_J_sub_mem_span hsupp hJ.1 (w_J hsupp hI.1 x))
        simpa [neg_sub] using (Submodule.span ℤ (subsystem d J : Set F.P)).neg_mem h2'
      have hadd := Submodule.add_mem _ h1 h2
      have hsubeq : (x - w_J hsupp hI.1 x) +
          (w_J hsupp hI.1 x - w_J hsupp hJ.1 (w_J hsupp hI.1 x)) = x - u x := by
        change (x - w_J hsupp hI.1 x) +
          (w_J hsupp hI.1 x - w_J hsupp hJ.1 (w_J hsupp hI.1 x)) =
          x - w_J hsupp hJ.1 (w_J hsupp hI.1 x)
        abel
      rwa [hsubeq] at hadd
    have hw_fix_span : ∀ z ∈ Submodule.span ℤ (subsystem d J : Set F.P), w z = z := by
      intro z hz
      refine Submodule.span_induction ?_ (map_zero w)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb])
        (fun c a _ ha => by rw [map_smul, ha]) hz
      intro α hα
      exact wOppFace_fix_subsystem hsupp hJ hwJ (Finset.mem_coe.mp hα)
    have h2eq : w ((2 : ℤ) • x) = (2 : ℤ) • x := by
      have hx2 : (2 : ℤ) • x = x - u x := by rw [hx, sub_neg_eq_add, two_zsmul]
      rw [hx2]
      exact hw_fix_span _ hspan
    funext i
    have hi := congrFun h2eq i
    simp only [map_zsmul, Pi.smul_apply, smul_eq_mul] at hi
    omega
  have hu_le_w' : antiFixed u ≤ antiFixed w' := by
    intro x hx
    have hfixx : w x = x := (mem_fixedLattice w x).mp (hu_le_fixw hx)
    rw [mem_antiFixed] at hx ⊢
    rw [← hwu, hx, map_neg, hfixx]
  have hw_le_w' : antiFixed w ≤ antiFixed w' := by
    rw [antiFixed_wOppFace hsupp o hex wrep hJ hwJ, antiFixed_wOppFace hsupp o hex wrep hI hw'I]
    intro x hx
    rw [mem_faceLattice] at hx ⊢
    exact ⟨hx.1, fun α hα => hx.2 α (hIJ hα)⟩
  have hdisj : Disjoint (antiFixed w) (antiFixed u) := by
    rw [Submodule.disjoint_def]
    intro x hxw hxu
    have h1 : w x = -x := (mem_antiFixed w x).mp hxw
    have h2 : w x = x := (mem_fixedLattice w x).mp (hu_le_fixw hxu)
    funext i
    have hi := congrFun (h2.symm.trans h1) i
    simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
    omega
  have h2_mem : ∀ x ∈ antiFixed w', (2 : ℤ) • x ∈ antiFixed w ⊔ antiFixed u := by
    intro x hx
    rw [mem_antiFixed] at hx
    have hxw : x - w x ∈ antiFixed w := sub_apply_mem_antiFixed w hw.involutive x
    have hxu : x + w x ∈ antiFixed u := by
      rw [mem_antiFixed, map_add, huw, hx]
      have hux : u x = -w x := by
        have h1 : w (u x) = w' x := hwu x
        rw [hx] at h1
        have h2 := congrArg w h1
        rw [hw.involutive, map_neg] at h2
        exact h2
      rw [hux]
      abel
    have hsum : (2 : ℤ) • x = (x - w x) + (x + w x) := by rw [two_zsmul]; abel
    rw [hsum]
    exact Submodule.add_mem_sup hxw hxu
  have hr_add : r_w w' = r_w w + r_w u := by
    unfold r_w
    rw [← finrank_eq_of_two_smul_le (sup_le hw_le_w' hu_le_w') h2_mem]
    let cop : (antiFixed w × antiFixed u) →ₗ[ℤ] ↥(antiFixed w ⊔ antiFixed u) :=
      (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)
    have hcop_bij : Function.Bijective cop := by
      constructor
      · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        have hval : a₁.val + b₁.val = a₂.val + b₂.val := congrArg Subtype.val h
        have hdiff : a₁.val - a₂.val = b₂.val - b₁.val := by
          rw [sub_eq_iff_eq_add, sub_add_eq_add_sub, add_comm b₂.val a₂.val, ← hval]
          abel
        have ha0 : a₁.val - a₂.val = 0 :=
          Submodule.disjoint_def.mp hdisj _ ((antiFixed w).sub_mem a₁.property a₂.property)
            (hdiff ▸ (antiFixed u).sub_mem b₂.property b₁.property)
        have hb0 : b₂.val - b₁.val = 0 := hdiff.symm.trans ha0
        exact Prod.ext (Subtype.ext (sub_eq_zero.mp ha0)) (Subtype.ext (sub_eq_zero.mp hb0).symm)
      · intro ⟨z, hz⟩
        rw [Submodule.mem_sup] at hz
        obtain ⟨a, ha, b, hb, rfl⟩ := hz
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext rfl⟩
    let eqSup : (antiFixed w × antiFixed u) ≃ₗ[ℤ] ↥(antiFixed w ⊔ antiFixed u) :=
      LinearEquiv.ofBijective cop hcop_bij
    rw [← eqSup.finrank_eq, Module.finrank_prod]
  -- 2. Compute `p_w_sub d w u = N_J d J - N_J d I`.
  have hfixed_filter : (fixedRoots d w).filter (fun α => u α = α) = fixedRoots d w' := by
    ext α
    simp only [Finset.mem_filter, fixedRoots]
    constructor
    · rintro ⟨⟨hαs, hwα⟩, huα⟩
      refine ⟨hαs, ?_⟩
      rw [← hwu, huα, hwα]
    · rintro ⟨hαs, hw'α⟩
      have hα_sub : α ∈ subsystem d I ∪ (subsystem d I).image (fun β => -β) := by
        rw [← wOppFace_fixedRoots hsupp o wrep hI hw'I]
        exact Finset.mem_filter.mpr ⟨hαs, hw'α⟩
      have hsubIJ : subsystem d I ⊆ subsystem d J := by
        intro β hβ
        rw [mem_subsystem] at hβ ⊢
        exact ⟨hβ.1, AddSubmonoid.closure_mono (Finset.coe_subset.mpr hIJ) hβ.2⟩
      have hα_fixw : α ∈ fixedRoots d w := by
        rw [wOppFace_fixedRoots hsupp o wrep hJ hwJ]
        rcases Finset.mem_union.mp hα_sub with hpos | hneg
        · exact Finset.mem_union_left _ (hsubIJ hpos)
        · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hneg
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨β, hsubIJ hβ, rfl⟩)
      have hpair := Finset.mem_filter.mp hα_fixw
      exact ⟨⟨hpair.1, hpair.2⟩, (hu_fix α hα_fixw).2.trans hw'α⟩
  have hcard_split :
      ((fixedRoots d w).filter (fun α => u α ≠ α)).card +
        ((fixedRoots d w).filter (fun α => u α = α)).card = (fixedRoots d w).card := by
    classical
    simpa [not_ne_iff] using
      Finset.card_filter_add_card_filter_not (s := fixedRoots d w) (p := fun α => u α ≠ α)
  have hcard_w : (fixedRoots d w).card = 2 * N_J d J := by
    rw [fixedRoots_card_eq_two_mul_pos hsupp.signed w, wOppFace_pos_fixedRoots hsupp o wrep hJ hwJ]
    rfl
  have hcard_w' : (fixedRoots d w').card = 2 * N_J d I := by
    rw [fixedRoots_card_eq_two_mul_pos hsupp.signed w', wOppFace_pos_fixedRoots hsupp o wrep hI hw'I]
    rfl
  have hNI_le_NJ : N_J d I ≤ N_J d J := by
    apply Finset.card_le_card
    intro β hβ
    rw [mem_subsystem] at hβ ⊢
    exact ⟨hβ.1, AddSubmonoid.closure_mono (Finset.coe_subset.mpr hIJ) hβ.2⟩
  have hp_sub : p_w_sub d w u = N_J d J - N_J d I := by
    unfold p_w_sub
    rw [hfixed_filter, hcard_w, hcard_w'] at hcard_split
    omega
  -- 3. Combine into `D_J` additivity.
  have hr_w_eq : r_w w = r_J d J := r_w_wOppFace hsupp o hex wrep hJ hwJ
  have hr_w'_eq : r_w w' = r_J d I := r_w_wOppFace hsupp o hex wrep hI hw'I
  have hp_w_eq : p_w d w = d.N - N_J d J := p_w_wOppFace hsupp o hex wrep hJ hwJ
  have hNJ_le_N : N_J d J ≤ d.N := Finset.card_le_card (subsystem_subset d J)
  have hDsub : D_J_sub d J I = p_w_sub d w u + r_w u := by
    unfold D_J_sub
    rw [hp_sub]
    omega
  have hDadd : D_J d I = p_w d w + r_w w + D_J_sub d J I := by
    unfold D_J D_J_sub
    rw [hp_w_eq, hr_w_eq]
    omega
  exact ⟨hr_add, hp_sub, hDsub, hDadd⟩

/-- **`cor:interval` middle-root invariance (`a204c0d0` L2185–2189)**:
if `ξ ∈ fixedRoots d w` is a middle root with negated partner `β ∈ negatedRoots d w` (i.e.
`ξ + β ∈ d.signedRoots`), and `Omega d w' = ∅`, then `u ξ = ξ ∨ u ξ = -ξ`. -/
theorem cor_interval_middle_root_pm (hsupp : d.RootSupport) (hd : d.NoDouble)
    (o : d.Opposes) (hex : d.Expansion) (wrep : d.Representative)
    {I J : Finset F.P} (hI : OppositionStable d I) (hJ : OppositionStable d J) (hIJ : I ⊆ J)
    (hwJ : ∀ α ∈ J, wOppFace hsupp hJ α = α)
    (hw'I : ∀ α ∈ I, wOppFace hsupp hI α = α)
    (hOmega' : Omega d (wOppFace hsupp hI) = ∅)
    {ξ β : F.P} (hξ : ξ ∈ fixedRoots d (wOppFace hsupp hJ))
    (hβ : β ∈ negatedRoots d (wOppFace hsupp hJ))
    (hsum : ξ + β ∈ d.signedRoots) :
    uInterval hsupp hI hJ ξ = ξ ∨ uInterval hsupp hI hJ ξ = -ξ := by
  let w := wOppFace hsupp hJ
  let w' := wOppFace hsupp hI
  let u := uInterval hsupp hI hJ
  obtain ⟨hwu, huw, hu_inv, hu_weyl, _, hu_fix, _⟩ :=
    cor_interval_w_comp_u hsupp o hex wrep hI hJ hIJ hwJ hw'I
  have hw := wOppFace_weylInvolution hsupp o hex wrep hJ
  have hw' := wOppFace_weylInvolution hsupp o hex wrep hI
  have hs := hsupp.signed
  obtain ⟨hξs, hwξ⟩ := Finset.mem_filter.mp hξ
  obtain ⟨hβs, hwβ⟩ := Finset.mem_filter.mp hβ
  -- Step 1: `u β = β` (since `β ∈ antiFixed w = faceLattice d J ≤ faceLattice d I`), so `w' β = -β`.
  have hβ_faceJ : β ∈ faceLattice d J := by
    rw [← antiFixed_wOppFace hsupp o hex wrep hJ hwJ, mem_antiFixed]
    exact hwβ
  have hβ_faceI : β ∈ faceLattice d I :=
    ⟨hβ_faceJ.1, fun α hα => hβ_faceJ.2 α (hIJ hα)⟩
  have huβ : u β = β := by
    change w_J hsupp hJ.1 (w_J hsupp hI.1 β) = β
    rw [w_J_fix_faceLattice hsupp hI.1 hβ_faceI, w_J_fix_faceLattice hsupp hJ.1 hβ_faceJ]
  have hw'β : w' β = -β := by rw [← hwu, huβ, hwβ]
  -- Step 2: `ξ ⊥ β`, `u ξ ⊥ β`, and `|ξ|² = |β|²`, `|ξ + β|² = 2 |ξ|²`.
  have huξ_fix : u ξ ∈ fixedRoots d w := (hu_fix ξ hξ).1
  have huξs : u ξ ∈ d.signedRoots := (Finset.mem_filter.mp huξ_fix).1
  have hwuξ : w (u ξ) = u ξ := (Finset.mem_filter.mp huξ_fix).2
  have hmξβ : d.metric ξ β = 0 := by
    have h := hw.metric_eq ξ β
    rw [hwξ, hwβ, metric_neg_right] at h
    omega
  have hmuξβ : d.metric (u ξ) β = 0 := by
    have h := hw.metric_eq (u ξ) β
    rw [hwuξ, hwβ, metric_neg_right] at h
    omega
  have hpξβ : Lattice.pair ξ (signedCoroot d β) = 0 := by
    have h := metric_pair_signed hs hβs ξ
    rw [hmξβ, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (signedRoot_metric_pos hβs).ne'
  have hpuξβ : Lattice.pair (u ξ) (signedCoroot d β) = 0 := by
    have h := metric_pair_signed hs hβs (u ξ)
    rw [hmuξβ, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (signedRoot_metric_pos hβs).ne'
  have hpβξ : Lattice.pair β (signedCoroot d ξ) = 0 := by
    have h := metric_pair_signed hs hξs β
    rw [d.metric_symm β ξ, hmξβ, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (signedRoot_metric_pos hξs).ne'
  have hne_sum_β : ξ + β ≠ β := fun h => d.signedRoot_ne ⟨ξ, hξs⟩ (add_eq_right.mp h)
  have hneg_sum_β : ξ + β ≠ -β := fun h => by
    have hp := congrArg (fun x => Lattice.pair x (signedCoroot d β)) h
    rw [add_pair, hpξβ, pair_signedCoroot_self hs hβs, neg_pair, pair_signedCoroot_self hs hβs] at hp
    omega
  have hne_sum_ξ : ξ + β ≠ ξ := fun h => d.signedRoot_ne ⟨β, hβs⟩ (add_eq_left.mp h)
  have hneg_sum_ξ : ξ + β ≠ -ξ := fun h => by
    have hp := congrArg (fun x => Lattice.pair x (signedCoroot d ξ)) h
    rw [add_pair, pair_signedCoroot_self hs hξs, hpβξ, neg_pair, pair_signedCoroot_self hs hξs] at hp
    omega
  have hp_sum_β : Lattice.pair (ξ + β) (signedCoroot d β) = 2 := by
    rw [add_pair, hpξβ, pair_signedCoroot_self hs hβs, zero_add]
  have hp_sum_ξ : Lattice.pair (ξ + β) (signedCoroot d ξ) = 2 := by
    rw [add_pair, pair_signedCoroot_self hs hξs, hpβξ, add_zero]
  have hp_β_sum : Lattice.pair β (signedCoroot d (ξ + β)) = 1 := by
    have hb := pair_mul_pair_bounds hs hd hsum hβs hne_sum_β hneg_sum_β
    have hne0 : Lattice.pair β (signedCoroot d (ξ + β)) ≠ 0 :=
      mt (pair_zero_iff_signed hs hsum hβs).mpr (by rw [hp_sum_β]; decide)
    rw [hp_sum_β] at hb; omega
  have hp_ξ_sum : Lattice.pair ξ (signedCoroot d (ξ + β)) = 1 := by
    have hb := pair_mul_pair_bounds hs hd hsum hξs hne_sum_ξ hneg_sum_ξ
    have hne0 : Lattice.pair ξ (signedCoroot d (ξ + β)) ≠ 0 :=
      mt (pair_zero_iff_signed hs hsum hξs).mpr (by rw [hp_sum_ξ]; decide)
    rw [hp_sum_ξ] at hb; omega
  have hm_sum_β : d.metric (ξ + β) (ξ + β) = 2 * d.metric β β := by
    have h1 := metric_pair_signed hs hβs (ξ + β)
    have h2 := metric_pair_signed hs hsum β
    rw [d.metric_symm β (ξ + β)] at h2
    rw [hp_sum_β] at h1; rw [hp_β_sum, one_mul] at h2; linarith
  have hm_sum_ξ : d.metric (ξ + β) (ξ + β) = 2 * d.metric ξ ξ := by
    have h1 := metric_pair_signed hs hξs (ξ + β)
    have h2 := metric_pair_signed hs hsum ξ
    rw [d.metric_symm ξ (ξ + β)] at h2
    rw [hp_sum_ξ] at h1; rw [hp_ξ_sum, one_mul] at h2; linarith
  have hm_β_ξ : d.metric β β = d.metric ξ ξ := by omega
  -- Step 3: Assume `u ξ ≠ ξ` and `u ξ ≠ -ξ`, and derive `γ + w' γ ∈ Omega d w'`.
  by_contra hnot
  push Not at hnot
  obtain ⟨hne_u, hneg_u⟩ := hnot
  let γ : F.P := ξ + β
  have hγs : γ ∈ d.signedRoots := hsum
  have hw'γ : w' γ = u ξ - β := by
    change w' (ξ + β) = u ξ - β
    rw [map_add, (hu_fix ξ hξ).2.symm, hw'β, sub_eq_add_neg]
  have hm_uξ : d.metric (u ξ) (u ξ) = d.metric ξ ξ := hu_weyl.metric_eq ξ ξ
  set k : ℤ := Lattice.pair (u ξ) (signedCoroot d ξ)
  have hk_symm : Lattice.pair ξ (signedCoroot d (u ξ)) = k := by
    have h := hu_weyl.pair_coroot hs hξs (u ξ)
    rwa [hu_inv ξ] at h
  have hk_sq : 0 ≤ k * k ∧ k * k ≤ 3 := by
    have hb := pair_mul_pair_bounds hs hd huξs hξs hne_u hneg_u
    simpa only [k, hk_symm] using hb
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
    have hlt : -2 < k ∧ k < 2 := ⟨by nlinarith, by nlinarith⟩
    omega
  have h2m_ξuξ : 2 * d.metric (u ξ) ξ = k * d.metric ξ ξ :=
    (metric_pair_signed hs hξs (u ξ)).symm
  -- Compute `2 * d.metric γ (w' γ) = (k - 2) * d.metric ξ ξ`.
  have hdot : d.metric γ (w' γ) = d.metric (u ξ) ξ - d.metric ξ ξ := by
    change d.metric (ξ + β) (w' γ) = _
    rw [hw'γ, d.index_metric_add, metric_sub_right, metric_sub_right,
      hmξβ, d.metric_symm β (u ξ), hmuξβ, hm_β_ξ, d.metric_symm ξ (u ξ)]
    omega
  have hpair_eq : 2 * Lattice.pair (w' γ) (signedCoroot d γ) = k - 2 := by
    have h1 := metric_pair_signed hs hγs (w' γ)
    rw [d.metric_symm (w' γ) γ, hdot, hm_sum_ξ] at h1
    have h2 : 2 * Lattice.pair (w' γ) (signedCoroot d γ) * d.metric ξ ξ =
        (k - 2) * d.metric ξ ξ := by linarith
    exact mul_right_cancel₀ (signedRoot_metric_pos hξs).ne' h2
  have hk0 : k = 0 := by omega
  have hpair_m1 : Lattice.pair (w' γ) (signedCoroot d γ) = -1 := by omega
  -- Therefore `γ + w' γ = signedReflection d γ (w' γ) ∈ d.signedRoots` and `γ + w' γ ∈ Omega d w'`.
  have hrefl : signedReflection d γ (w' γ) = γ + w' γ := by
    rw [signedReflection_apply, hpair_m1, neg_one_smul, sub_neg_eq_add, add_comm]
  have hsum_root : γ + w' γ ∈ d.signedRoots :=
    hrefl ▸ signedReflection_mem_signedRoots hs hγs (hw'.signed_mem hγs)
  have hsum_fix : γ + w' γ ∈ fixedRoots d w' :=
    Finset.mem_filter.mpr ⟨hsum_root, by rw [map_add, hw'.involutive, add_comm]⟩
  have hsum_met : d.metric γ γ = d.metric (γ + w' γ) (γ + w' γ) := by
    have hm1 := signedReflection_metric hs hγs (w' γ) (w' γ)
    rw [hrefl, hw'.metric_eq] at hm1
    exact hm1.symm
  have hdiff_not : γ - w' γ ∉ d.signedRoots := by
    intro hmem
    have hb := abs_pair_le_three hs hd hmem hβs
    have hdiff_eq : γ - w' γ = ξ - u ξ + (2 : ℤ) • β := by
      change (ξ + β) - w' γ = _
      rw [hw'γ]
      module
    have hp4 : Lattice.pair (γ - w' γ) (signedCoroot d β) = 4 := by
      rw [hdiff_eq, add_pair, sub_pair, hpξβ, hpuξβ, smul_pair, pair_signedCoroot_self hs hβs]
      omega
    rw [hp4] at hb
    omega
  have hmemOm : γ + w' γ ∈ Omega d w' :=
    (mem_Omega d).mpr ⟨hsum_fix, γ, hγs, rfl, hsum_met, hdiff_not⟩
  rw [hOmega'] at hmemOm
  exact Finset.notMem_empty _ hmemOm

end CorInterval

/-! ### Section 3: `eq:canonical-orbit` (`a204c0d0` L2264 & L2314–2337) -/

section CanonicalOrbit

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- **`eq:canonical-orbit` half-sum formula (`a204c0d0` L2327)**:
for any opposition-stable `J`, `(2 : ℤ) • deltaFace d J = (2ρ) - w (2ρ)` where `2ρ = ∑ α ∈ d.roots, α`
and `w = wOppFace hsupp hJ`; and when `2ρ = 2 • ρ` for `ρ : F.P`, `deltaFace d J = ρ - w ρ`. -/
theorem deltaFace_eq_one_sub_w_rho (hsupp : d.RootSupport) (o : d.Opposes)
    (wrep : d.Representative) {J : Finset F.P} (hJ : OppositionStable d J) :
    let twoRho : F.P := ∑ α ∈ d.roots, α
    let w := wOppFace hsupp hJ
    (2 : ℤ) • deltaFace d J = twoRho - w twoRho ∧
    (∀ ρ : F.P, (2 : ℤ) • ρ = twoRho → deltaFace d J = ρ - w ρ) := by
  intro twoRho w
  have hw₀_inv : d.InvolutiveLongest := wrep.involutive
  have hw₀_twoRho : d.w₀ twoRho = -twoRho := by
    change d.w₀ (∑ α ∈ d.roots, α) = -(∑ α ∈ d.roots, α)
    rw [map_sum]
    apply neg_eq_iff_eq_neg.mp
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_bij (fun α _ => -d.w₀ α) (fun α hα => o α hα)
      (fun _ _ _ _ he => d.w₀.injective (neg_injective he))
      (fun β hβ => ⟨-d.w₀ β, o β hβ, by rw [map_neg, hw₀_inv, neg_neg]⟩)
      (fun _ _ => rfl)
  have hw₀_delta : d.w₀ (deltaFace d J) = -deltaFace d J := by
    rw [deltaFace_eq_sum_sdiff, map_sum]
    apply neg_eq_iff_eq_neg.mp
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_bij (fun α _ => -d.w₀ α)
      (fun α hα => sdiff_opp_stable o hw₀_inv hJ hα)
      (fun _ _ _ _ he => d.w₀.injective (neg_injective he))
      (fun β hβ => ⟨-d.w₀ β, sdiff_opp_stable o hw₀_inv hJ hβ, by rw [map_neg, hw₀_inv, neg_neg]⟩)
      (fun _ _ => rfl)
  have h2δ : (2 : ℤ) • deltaFace d J = twoRho - w twoRho := by
    have h1 : w twoRho = d.w₀ (w_J hsupp hJ.1 twoRho) := rfl
    rw [w_J_twoRho hsupp hJ.1, map_sub, map_zsmul, hw₀_delta, hw₀_twoRho] at h1
    rw [h1]
    abel
  refine ⟨h2δ, fun ρ hρ => ?_⟩
  have h2eq : (2 : ℤ) • deltaFace d J = (2 : ℤ) • (ρ - w ρ) := by
    rw [h2δ, ← hρ, map_zsmul, smul_sub]
  funext i
  have hi := congrFun h2eq i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  omega

omit [Infinite K] in
/-- Every root in an `InvolutionCascade d w K_L` pairs to `2` with `η_L = ∑ γ ∈ K_L, γ^∨`. -/
theorem cascade_pair_eta_L {w : F.P ≃ₗ[ℤ] F.P} {K_L : Finset F.P}
    (hc : InvolutionCascade d w K_L) {β : F.P} (hβ : β ∈ K_L) :
    Lattice.pair β (∑ γ ∈ K_L, d.coroot γ) = 2 := by
  have hsum : ∀ (S : Finset F.P) (x : F.P),
      Lattice.pair x (∑ γ ∈ S, d.coroot γ) = ∑ γ ∈ S, Lattice.pair x (d.coroot γ) := by
    classical
    intro S x
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, pair_add, Finset.sum_insert ha, ih]
  rw [hsum, Finset.sum_eq_single β]
  · exact (d.reflection β (hc.sub hβ)).1
  · intro γ hγ hne
    exact hc.orth β hβ γ hγ hne.symm
  · intro h; exact (h hβ).elim

omit [Infinite K] in
/-- The cardinality of an `InvolutionCascade d w K_L` equals `r_w w = rk_ℤ P_w`. -/
theorem cascade_card_eq_r_w {w : F.P ≃ₗ[ℤ] F.P} {K_L : Finset F.P}
    (hc : InvolutionCascade d w K_L) : K_L.card = r_w w := by
  let S : Submodule ℤ F.P := Submodule.span ℤ (K_L : Set F.P)
  -- `K_L ⊆ antiFixed w`, so `S ≤ antiFixed w`.
  have hS_le : S ≤ antiFixed w := by
    refine Submodule.span_le.mpr ?_
    intro β hβ
    have hβ' : β ∈ K_L := Finset.mem_coe.mp hβ
    rw [SetLike.mem_coe, mem_antiFixed]
    have h1 := hc.expand β
    rw [Finset.sum_eq_single β] at h1
    · rw [(d.reflection β (hc.sub hβ')).1, two_zsmul] at h1
      have : w β = β - (β + β) := by rw [← h1]; abel
      rw [this]; abel
    · intro γ hγ hne
      rw [hc.orth β hβ' γ hγ hne.symm, zero_smul]
    · intro h; exact (h hβ').elim
  -- `2 • x ∈ S` for every `x ∈ antiFixed w`.
  have h2_mem : ∀ x ∈ antiFixed w, (2 : ℤ) • x ∈ S := by
    intro x hx
    have h1 := hc.expand x
    rw [(mem_antiFixed w x).mp hx, sub_neg_eq_add, ← two_zsmul] at h1
    rw [h1]
    exact Submodule.sum_mem S fun β hβ =>
      Submodule.smul_mem S _ (Submodule.subset_span (Finset.mem_coe.mpr hβ))
  -- `K_L` is `ℤ`-linearly independent by pairwise orthogonality.
  have hind : LinearIndependent ℤ (fun β : K_L => (β : F.P)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0 β
    have hp := congrArg (fun x => Lattice.pair x (d.coroot β.val)) hc0
    rw [zero_pair, sum_pair, Finset.sum_eq_single β] at hp
    · rw [smul_pair, (d.reflection β.val (hc.sub β.property)).1] at hp
      omega
    · intro γ _ hne
      rw [smul_pair, hc.orth γ.val γ.property β.val β.property (fun h => hne (Subtype.ext h)),
        mul_zero]
    · intro h; exact (h (Finset.mem_univ β)).elim
  have hfinS : Module.finrank ℤ S = K_L.card := by
    have hrange : S = Submodule.span ℤ (Set.range (fun β : K_L => (β : F.P))) := by
      change Submodule.span ℤ (K_L : Set F.P) = _
      congr 1; ext x; simp
    rw [hrange, finrank_span_eq_card hind, Fintype.card_coe]
  rw [← hfinS]
  exact finrank_eq_of_two_smul_le hS_le h2_mem

/-- When `2 • ρ = 2ρ`, `deltaFace d J = ρ - w ρ` lies in `ℤ K_L` (`a204c0d0` L2327). -/
theorem deltaFace_mem_span_cascade (hsupp : d.RootSupport) (o : d.Opposes)
    (wrep : d.Representative) {J K_L : Finset F.P} (hJ : OppositionStable d J)
    (hc : InvolutionCascade d (wOppFace hsupp hJ) K_L)
    {ρ : F.P} (hρ : (2 : ℤ) • ρ = ∑ α ∈ d.roots, α) :
    deltaFace d J ∈ Submodule.span ℤ (K_L : Set F.P) := by
  have hδ := (deltaFace_eq_one_sub_w_rho hsupp o wrep hJ).2 ρ hρ
  rw [hδ, hc.expand ρ]
  exact Submodule.sum_mem _ fun β hβ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr hβ))

omit [Infinite K] in
/-- **`eq:canonical-orbit` determinant-exponent identity (`a204c0d0` L2334)**:
for `χ = deltaFace d J - ∑ β ∈ K_L, β` with `∀ β ∈ K_L, pair β η_L = 2`, `K_L.card = r_J`,
and `a ≤ r_J`:
`pair χ η_L + 2 * (r_J - a) + 4 * a = pair (deltaFace d J) η_L + 2 * a`. -/
theorem canonical_orbit_exponent (d : F.Data) (J K_L : Finset F.P) (η_L : F.Y)
    (hdeg : ∀ β ∈ K_L, Lattice.pair β η_L = 2) (r_J a : ℕ) (hcard : K_L.card = r_J) :
    let χ : F.P := deltaFace d J - ∑ β ∈ K_L, β
    Lattice.pair χ η_L + 2 * ((r_J : ℤ) - (a : ℤ)) + 4 * (a : ℤ) =
      Lattice.pair (deltaFace d J) η_L + 2 * (a : ℤ) := by
  intro χ
  have hsum : Lattice.pair (∑ β ∈ K_L, β) η_L = 2 * (r_J : ℤ) := by
    rw [sum_pair, Finset.sum_congr rfl fun β hβ => hdeg β hβ, Finset.sum_const, nsmul_eq_mul,
      hcard, mul_comm]
  change Lattice.pair (deltaFace d J - ∑ β ∈ K_L, β) η_L +
    2 * ((r_J : ℤ) - (a : ℤ)) + 4 * (a : ℤ) = _
  rw [sub_pair, hsum]
  ring

end CanonicalOrbit

/-! ### Section 4: `cor:ordinary` Lattice Criterion (`a204c0d0` L2344 & L2371–2382) -/

section CorOrdinary

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [Infinite K] in
/-- **`cor:ordinary` mod-2 lattice inclusion criterion (`a204c0d0` L2344)**:
for any involution `w` on `F.P` with `antiFixed w ≤ d.Γ`, the integral inclusion
`(1 - w) P ⊆ (1 - w₀) P` is equivalent to its mod-2 reduction. -/
theorem oneSubW_le_oneSubW0_iff_mod2 (hw₀ : d.InvolutiveLongest)
    {w : F.P ≃ₗ[ℤ] F.P} (hw : Function.Involutive w) (hle : antiFixed w ≤ d.Γ) :
    (∀ x : F.P, ∃ y : F.P, x - w x = y - d.w₀ y) ↔
    (∀ x : F.P, ∃ y : F.P,
      OrbitLattice.reduce (x - w x) = OrbitLattice.reduce (y - d.w₀ y)) := by
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, congrArg OrbitLattice.reduce hy⟩
  · intro h x
    obtain ⟨y, hy⟩ := h x
    have hdiff0 : OrbitLattice.reduce ((x - w x) - (y - d.w₀ y)) = 0 := by
      funext i
      change (((x - w x) i - (y - d.w₀ y) i : ℤ) : ZMod 2) = 0
      rw [Int.cast_sub, sub_eq_zero]
      exact congrFun hy i
    obtain ⟨z, hz⟩ := (OrbitLattice.reduce_zero _).mp hdiff0
    -- Both `x - w x` and `y - w₀ y` lie in `d.Γ`, so `2 z ∈ d.Γ`, hence `z ∈ d.Γ` by saturation.
    have hxw_Γ : x - w x ∈ d.Γ := hle (sub_apply_mem_antiFixed w hw x)
    have hyw_Γ : y - d.w₀ y ∈ d.Γ := by
      rw [d.mem_Γ, map_sub, hw₀ y]
      abel
    have h2z_Γ : z + z ∈ d.Γ := hz ▸ d.Γ.sub_mem hxw_Γ hyw_Γ
    have hz_Γ : z ∈ d.Γ := by
      rw [d.mem_Γ] at h2z_Γ ⊢
      funext i
      have hi := congrFun h2z_Γ i
      simp only [map_add, Pi.add_apply, Pi.neg_apply] at hi ⊢
      omega
    have hz_eq : z - d.w₀ z = z + z := by
      have hwz : d.w₀ z = -z := neg_eq_iff_eq_neg.mp ((d.mem_Γ z).mp hz_Γ).symm
      rw [hwz, sub_neg_eq_add]
    refine ⟨y + z, ?_⟩
    rw [map_add]
    have hrec : x - w x = (y - d.w₀ y) + (z + z) := eq_add_of_sub_eq' hz
    rw [hrec, ← hz_eq]
    abel

/-- Specialization of `oneSubW_le_oneSubW0_iff_mod2` to `w = wOppFace hsupp hJ`. -/
theorem oneSubWOppFace_le_oneSubW0_iff_mod2 (hsupp : d.RootSupport) (o : d.Opposes)
    (hex : d.Expansion) (wrep : d.Representative) {J : Finset F.P}
    (hJ : OppositionStable d J) (hwJ : ∀ α ∈ J, wOppFace hsupp hJ α = α) :
    let w := wOppFace hsupp hJ
    (∀ x : F.P, ∃ y : F.P, x - w x = y - d.w₀ y) ↔
    (∀ x : F.P, ∃ y : F.P,
      OrbitLattice.reduce (x - w x) = OrbitLattice.reduce (y - d.w₀ y)) := by
  intro w
  refine oneSubW_le_oneSubW0_iff_mod2 wrep.involutive
    (wOppFace_involutive hsupp o wrep hJ) ?_
  rw [antiFixed_wOppFace hsupp o hex wrep hJ hwJ]
  exact fun _ hx => hx.1

/-- **`cor:ordinary` dominant-generation lemma (`a204c0d0` L2380–2381)**:
for opposition-stable `J` with `w = wOppFace hsupp hJ` fixing `J`, every `v ∈ im(1 - w)` is a
difference `v = μ₁ - μ₂` of two dominant weights `μ₁, μ₂ ∈ im(1 - w)` (in fact in `face d J`),
obtained by adding a sufficiently large multiple of `2 • deltaFace d J = (1 - w)(2ρ)`. -/
theorem oneSubW_generated_by_dominant (hsupp : d.RootSupport) (hd : d.NoDouble)
    (o : d.Opposes) (hex : d.Expansion) (wrep : d.Representative)
    {J : Finset F.P} (hJ : OppositionStable d J)
    (hwJ : ∀ α ∈ J, wOppFace hsupp hJ α = α) (x : F.P) :
    let w := wOppFace hsupp hJ
    ∃ μ₁ μ₂ : F.P,
      (∃ x₁ : F.P, μ₁ = x₁ - w x₁) ∧
      (∃ x₂ : F.P, μ₂ = x₂ - w x₂) ∧
      d.Dominant μ₁ ∧ d.Dominant μ₂ ∧
      μ₁ ∈ face d J ∧ μ₂ ∈ face d J ∧
      x - w x = μ₁ - μ₂ := by
  intro w
  let v : F.P := x - w x
  let twoRho : F.P := ∑ α ∈ d.roots, α
  have h2δ : (2 : ℤ) • deltaFace d J = twoRho - w twoRho :=
    (deltaFace_eq_one_sub_w_rho hsupp o wrep hJ).1
  have hv_face : v ∈ faceLattice d J := by
    rw [← antiFixed_wOppFace hsupp o hex wrep hJ hwJ]
    exact sub_apply_mem_antiFixed w (wOppFace_involutive hsupp o wrep hJ) x
  have hδ_face : deltaFace d J ∈ face d J :=
    (deltaFace_mem_face hsupp hd o hJ).1
  let k : ℕ := ∑ α ∈ d.roots, (Lattice.pair v (d.coroot α)).natAbs
  let μ₂ : F.P := (k : ℤ) • ((2 : ℤ) • deltaFace d J)
  let μ₁ : F.P := v + μ₂
  have hμ₂_im : ∃ x₂ : F.P, μ₂ = x₂ - w x₂ :=
    ⟨(k : ℤ) • twoRho, by rw [map_zsmul, ← smul_sub, ← h2δ]⟩
  have hμ₁_im : ∃ x₁ : F.P, μ₁ = x₁ - w x₁ :=
    ⟨x + (k : ℤ) • twoRho, by
      rw [map_add, map_zsmul]
      change x - w x + (k : ℤ) • ((2 : ℤ) • deltaFace d J) = _
      rw [h2δ, smul_sub]
      abel⟩
  have hμ₂_face : μ₂ ∈ face d J := by
    have h2 : (2 : ℤ) • deltaFace d J = (2 : ℕ) • deltaFace d J := by norm_cast
    have hk : μ₂ = (2 * k : ℕ) • deltaFace d J := by
      change (k : ℤ) • ((2 : ℤ) • deltaFace d J) = _
      rw [smul_smul, mul_comm (k : ℤ) 2]
      norm_cast
    rw [hk]
    exact (face d J).nsmul_mem hδ_face (2 * k)
  have hμ₂_dom : d.Dominant μ₂ := (face_le_Λ d J hμ₂_face).2
  have hμ₁_dom : d.Dominant μ₁ := by
    intro α hα
    by_cases hsub : α ∈ subsystem d J
    · have hpair_v : Lattice.pair v (d.coroot α) = 0 :=
        faceLattice_pair_zero (hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1) hv_face hsub
      have hpair_δ : Lattice.pair (deltaFace d J) (d.coroot α) = 0 :=
        faceLattice_pair_zero (hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1)
          (face_subset_faceLattice d J hδ_face) hsub
      change 0 ≤ Lattice.pair (v + (k : ℤ) • ((2 : ℤ) • deltaFace d J)) (d.coroot α)
      rw [add_pair, smul_pair, smul_pair, hpair_v, hpair_δ]
      omega
    · have hpos : 0 < Lattice.pair (deltaFace d J) (d.coroot α) :=
        deltaFace_pair_pos hsupp hd o hJ (Finset.mem_sdiff.mpr ⟨hα, hsub⟩)
      have hle_k : (Lattice.pair v (d.coroot α)).natAbs ≤ k :=
        Finset.single_le_sum (f := fun β => (Lattice.pair v (d.coroot β)).natAbs)
          (fun _ _ => Nat.zero_le _) hα
      change 0 ≤ Lattice.pair (v + (k : ℤ) • ((2 : ℤ) • deltaFace d J)) (d.coroot α)
      rw [add_pair, smul_pair, smul_pair]
      have hnat : -(Lattice.pair v (d.coroot α)).natAbs ≤ Lattice.pair v (d.coroot α) :=
        neg_le.mp (by rw [← Int.abs_eq_natAbs]; exact neg_le_abs _)
      have h1 : ((Lattice.pair v (d.coroot α)).natAbs : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr hle_k
      nlinarith
  have hμ₁_face : μ₁ ∈ face d J := by
    rw [mem_face_iff_faceLattice_dominant]
    exact ⟨(faceLattice d J).add_mem hv_face (face_subset_faceLattice d J hμ₂_face), hμ₁_dom⟩
  exact ⟨μ₁, μ₂, hμ₁_im, hμ₂_im, hμ₁_dom, hμ₂_dom, hμ₁_face, hμ₂_face, (add_sub_cancel_right v μ₂).symm⟩

/-- Corollary: `(1 - w) P ⊆ (1 - w₀) P` follows as soon as every dominant element of `(1 - w) P`
lies in `(1 - w₀) P` (`cor:ordinary`, `a204c0d0` L2377–2381). -/
theorem oneSubW_le_of_dominant_le (hsupp : d.RootSupport) (hd : d.NoDouble)
    (o : d.Opposes) (hex : d.Expansion) (wrep : d.Representative)
    {J : Finset F.P} (hJ : OppositionStable d J)
    (hwJ : ∀ α ∈ J, wOppFace hsupp hJ α = α)
    (hdom : ∀ x : F.P, d.Dominant (x - wOppFace hsupp hJ x) →
      ∃ y : F.P, x - wOppFace hsupp hJ x = y - d.w₀ y) :
    ∀ x : F.P, ∃ y : F.P, x - wOppFace hsupp hJ x = y - d.w₀ y := by
  intro x
  obtain ⟨μ₁, μ₂, ⟨x₁, hμ₁⟩, ⟨x₂, hμ₂⟩, hdom₁, hdom₂, _, _, hsub⟩ :=
    oneSubW_generated_by_dominant hsupp hd o hex wrep hJ hwJ x
  obtain ⟨y₁, hy₁⟩ := hdom x₁ (hμ₁ ▸ hdom₁)
  obtain ⟨y₂, hy₂⟩ := hdom x₂ (hμ₂ ▸ hdom₂)
  refine ⟨y₁ - y₂, ?_⟩
  rw [hsub, hμ₁, hμ₂, hy₁, hy₂, map_sub]
  abel

end CorOrdinary

/-! ### Section 5: `cor:picard` Canonical Character Identity (`a204c0d0` L2444–2450) -/

section CorPicard

/-- Character evaluation on `R`-points of a split torus `Fin r → Rˣ`, for any commutative ring `R`. -/
def charRing {R : Type} [CommRing R] {r : ℕ} (a : Lattice r) (t : Fin r → Rˣ) : Rˣ :=
  ∏ i, t i ^ a i

theorem charRing_add {R : Type} [CommRing R] {r : ℕ} (a b : Lattice r) (t : Fin r → Rˣ) :
    charRing (a + b) t = charRing a t * charRing b t := by
  simp only [charRing, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem charRing_neg {R : Type} [CommRing R] {r : ℕ} (a : Lattice r) (t : Fin r → Rˣ) :
    charRing (-a) t = (charRing a t)⁻¹ := by
  simp [charRing, zpow_neg]

theorem charRing_mul {R : Type} [CommRing R] {r : ℕ} (a : Lattice r) (x y : Fin r → Rˣ) :
    charRing a (x * y) = charRing a x * charRing a y := by
  simp only [charRing, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

theorem charRing_inv {R : Type} [CommRing R] {r : ℕ} (a : Lattice r) (t : Fin r → Rˣ) :
    charRing a t⁻¹ = (charRing a t)⁻¹ := by
  simp [charRing]

theorem charRing_one {R : Type} [CommRing R] {r : ℕ} (a : Lattice r) :
    charRing a (1 : Fin r → Rˣ) = 1 := by
  simp [charRing]

theorem charRing_zsmul {R : Type} [CommRing R] {r : ℕ} (c : ℤ) (a : Lattice r) (t : Fin r → Rˣ) :
    charRing (c • a) t = (charRing a t) ^ c := by
  simp only [charRing, Pi.smul_apply, smul_eq_mul, mul_comm c, zpow_mul, Finset.prod_zpow]

theorem charRing_sum {R : Type} [CommRing R] {r : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Lattice r) (t : Fin r → Rˣ) :
    charRing (∑ i ∈ S, f i) t = ∏ i ∈ S, charRing (f i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [charRing]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, charRing_add, Finset.prod_insert hi, ih]

/-- The dual torus action `w_torus : (Fin r → Rˣ) →* (Fin r → Rˣ)` attached to a lattice
automorphism `w : Lattice r ≃ₗ[ℤ] Lattice r`, uniquely characterized by
`charRing (w a) t = charRing a (w_torus t)`. -/
def torusDualAct {R : Type} [CommRing R] {r : ℕ} (w : Lattice r ≃ₗ[ℤ] Lattice r) :
    (Fin r → Rˣ) →* (Fin r → Rˣ) where
  toFun t i := charRing (w (Pi.single i 1)) t
  map_one' := funext fun _ => charRing_one _
  map_mul' x y := funext fun _ => charRing_mul _ x y

theorem charRing_torusDualAct {R : Type} [CommRing R] {r : ℕ}
    (w : Lattice r ≃ₗ[ℤ] Lattice r) (a : Lattice r) (t : Fin r → Rˣ) :
    charRing a (torusDualAct w t) = charRing (w a) t := by
  have ha : a = ∑ i : Fin r, a i • Pi.single i (1 : ℤ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [ha, map_sum]
  rw [charRing_sum]
  change ∏ i : Fin r, (charRing (w (Pi.single i 1)) t) ^ (a i) =
    ∏ i : Fin r, charRing (w (a i • Pi.single i 1)) t
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zsmul, charRing_zsmul]

theorem torusDualAct_involutive {R : Type} [CommRing R] {r : ℕ}
    (w : Lattice r ≃ₗ[ℤ] Lattice r) (hw : Function.Involutive w) (t : Fin r → Rˣ) :
    torusDualAct w (torusDualAct w t) = t := by
  funext i
  change charRing (w (Pi.single i 1)) (torusDualAct w t) = t i
  rw [charRing_torusDualAct, hw]
  unfold charRing
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- **`cor:picard` canonical character identity over any commutative ring `R` (`a204c0d0` L2447)**:
for any `w` with `w² = 1`, `ρ : Lattice r`, `δ := ρ - w ρ`, and `t : Fin r → Rˣ` with
`z := t * (torusDualAct w t)⁻¹` satisfying `z ^ 2 = 1` (i.e. `z ∈ C[2]`):
`charRing (-δ) t = charRing (-ρ) z ∧ charRing (-ρ) z = charRing ρ z`. -/
theorem cor_picard_canonical_character_ring {R : Type} [CommRing R] {r : ℕ}
    (w : Lattice r ≃ₗ[ℤ] Lattice r) (ρ : Lattice r) (t : Fin r → Rˣ)
    (hz : (t * (torusDualAct w t)⁻¹) ^ 2 = 1) :
    let δ : Lattice r := ρ - w ρ
    let z : Fin r → Rˣ := t * (torusDualAct w t)⁻¹
    charRing (-δ) t = charRing (-ρ) z ∧ charRing (-ρ) z = charRing ρ z := by
  intro δ z
  have h1 : charRing (-δ) t = charRing (-ρ) z := by
    have hnegδ : -δ = -ρ + w ρ := by change -(ρ - w ρ) = -ρ + w ρ; abel
    rw [hnegδ, charRing_add, ← charRing_torusDualAct w ρ t]
    change charRing (-ρ) t * charRing ρ (torusDualAct w t) =
      charRing (-ρ) (t * (torusDualAct w t)⁻¹)
    rw [charRing_mul, charRing_inv]
    congr 1
    rw [charRing_neg, inv_inv]
  have h2 : charRing (-ρ) z = charRing ρ z := by
    have hsq : (charRing ρ z) ^ 2 = 1 := by
      rw [pow_two, ← charRing_mul, ← pow_two, hz, charRing_one]
    rw [charRing_neg]
    exact inv_eq_of_mul_eq_one_right (by rwa [← pow_two])
  exact ⟨h1, h2⟩

/-- **`cor:picard` canonical character identity on `TorusPoints K F.rank` (`a204c0d0` L2447)**:
stated directly with `Lattice.character`. -/
theorem cor_picard_canonical_character {K : Type} [Field K] {r : ℕ}
    (w : Lattice r ≃ₗ[ℤ] Lattice r) (ρ : Lattice r) (t : TorusPoints K r)
    (hz : (t * (torusDualAct w t)⁻¹) ^ 2 = 1) :
    let δ : Lattice r := ρ - w ρ
    let z : TorusPoints K r := t * (torusDualAct w t)⁻¹
    Lattice.character (-δ) t = Lattice.character (-ρ) z ∧
      Lattice.character (-ρ) z = Lattice.character ρ z :=
  cor_picard_canonical_character_ring w ρ t hz

end CorPicard

/-! ### Section 6: `cor:generators` (`a204c0d0` L2832–2839) -/

section CorGenerators

/-- **Direct strong-induction generator lifting across a compatible filtration (`cor:generators`,
`a204c0d0` L2832–2846)**:
given an exhaustive increasing filtration `W : ℕ → Submodule K A` with `W 0 ≤ K` compatible with
an `ℕ`-grading `part : ℕ → Submodule K A`, if for every `m > 0` and every `x ∈ W m ∩ part q` with
`q ∉ E`, `x` lies in `W (m - 1) + Algebra.adjoin K {y | ∃ r ∈ E, y ∈ part r}`, then
`Algebra.adjoin K {y | ∃ q ∈ E, y ∈ part q} = ⊤`. -/
theorem cor_generators_lift_filtration {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (W : ℕ → Submodule K A) (hW0 : ∀ x ∈ W 0, ∃ c : K, x = algebraMap K A c)
    (hW_exh : ∀ x : A, ∃ m : ℕ, x ∈ W m)
    (part : ℕ → Submodule K A)
    (hcompat : ∀ (m : ℕ) (x : A), x ∈ W m →
      ∃ (S : Finset ℕ) (f : ℕ → A), (∀ q ∈ S, f q ∈ W m ∧ f q ∈ part q) ∧ ∑ q ∈ S, f q = x)
    (E : Set ℕ)
    (hstep : ∀ (m : ℕ), 0 < m → ∀ (q : ℕ), q ∉ E → ∀ x : A, x ∈ W m → x ∈ part q →
      ∃ y ∈ W (m - 1), ∃ z ∈ Algebra.adjoin K {a : A | ∃ r ∈ E, a ∈ part r}, x = y + z) :
    Algebra.adjoin K {a : A | ∃ q ∈ E, a ∈ part q} = ⊤ := by
  let S_E : Subalgebra K A := Algebra.adjoin K {a : A | ∃ q ∈ E, a ∈ part q}
  have hmem_W : ∀ m : ℕ, ∀ x ∈ W m, x ∈ S_E := by
    intro m
    induction m with
    | zero =>
      intro x hx
      obtain ⟨c, rfl⟩ := hW0 x hx
      exact S_E.algebraMap_mem c
    | succ m ih =>
      intro x hx
      obtain ⟨S, f, hf, hsum⟩ := hcompat (m + 1) x hx
      rw [← hsum]
      refine S_E.sum_mem fun q hq => ?_
      obtain ⟨hfW, hfP⟩ := hf q hq
      by_cases hqE : q ∈ E
      · exact Algebra.subset_adjoin ⟨q, hqE, hfP⟩
      · obtain ⟨y, hyW, z, hzS, hxyz⟩ := hstep (m + 1) (Nat.succ_pos m) q hqE (f q) hfW hfP
        rw [Nat.add_sub_cancel] at hyW
        rw [hxyz]
        exact S_E.add_mem (ih y hyW) hzS
  rw [eq_top_iff]
  intro x _
  obtain ⟨m, hm⟩ := hW_exh x
  exact hmem_W m x hm

/-- **Associated-graded generator lifting for any `Increasing K A` filtration (`cor:generators`,
`a204c0d0` L2846)**:
if `J : Increasing K A` satisfies `J.space m = ⊥` for `m < 0` and `J.space 0 ≤ K`, and `J.Gr` is
generated as a `K`-algebra by leading terms `{J.term m x | x.val ∈ gen}`, then `A` itself is
generated as a `K`-algebra by `gen`. -/
theorem cor_generators_of_gr_adjoin {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (J : Increasing K A)
    (hneg : ∀ m : ℤ, m < 0 → J.space m = ⊥)
    (hzero : ∀ x ∈ J.space 0, ∃ c : K, x = algebraMap K A c)
    (gen : Set A)
    (hgr : Algebra.adjoin K
      {z : J.Gr | ∃ (m : ℤ) (x : J.space m), x.val ∈ gen ∧ z = J.term m x} = ⊤) :
    Algebra.adjoin K gen = ⊤ := by
  let S : Subalgebra K A := Algebra.adjoin K gen
  -- Subalgebra `T ≤ J.Gr` of elements whose graded components all lift into `S`.
  let T : Subalgebra K J.Gr :=
    { carrier := {z | ∀ m : ℤ, ∃ a : J.space m, a.val ∈ S ∧ J.component m z = J.term m a}
      zero_mem' := fun m => ⟨0, S.zero_mem, by rw [map_zero, map_zero]⟩
      one_mem' := fun m => by
        by_cases hm : m = 0
        · subst hm
          exact ⟨⟨1, J.one⟩, S.one_mem, by rw [← J.term_one, J.component_term]⟩
        · exact ⟨0, S.zero_mem, by rw [← J.term_one, J.component_other hm, map_zero]⟩
      add_mem' := fun {z₁ z₂} h₁ h₂ m => by
        obtain ⟨a₁, ha₁, he₁⟩ := h₁ m
        obtain ⟨a₂, ha₂, he₂⟩ := h₂ m
        exact ⟨a₁ + a₂, S.add_mem ha₁ ha₂, by rw [map_add, he₁, he₂, map_add]⟩
      algebraMap_mem' := fun c m => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul]
        by_cases hm : m = 0
        · subst hm
          refine ⟨c • ⟨1, J.one⟩, S.smul_mem S.one_mem c, ?_⟩
          rw [← J.term_one, J.component_term, map_smul]
        · exact ⟨0, S.zero_mem, by rw [← J.term_one, J.component_other hm, smul_zero, map_zero]⟩
      mul_mem' := fun {z₁ z₂} h₁ h₂ m => by
        classical
        obtain ⟨b₁, rfl⟩ := J.proj_surjective z₁
        obtain ⟨b₂, rfl⟩ := J.proj_surjective z₂
        let I₁ := b₁.val.coeff.support
        let I₂ := b₂.val.coeff.support
        have hdecomp : ∀ (b : J.rees),
            J.proj b = ∑ i ∈ b.val.coeff.support, J.component i (J.proj b) := fun b => by
          conv_lhs => rw [← J.toIndexedAlgebra.total b, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change J.term i (J.toIndexedAlgebra.component i b) =
            J.component i (J.proj b)
          have h1 : J.component i (J.proj b) = J.term i (J.toIndexedAlgebra.component i b) := rfl
          exact h1.symm
        choose a₁ ha₁ he₁ using h₁
        choose a₂ ha₂ he₂ using h₂
        have hmul : J.proj b₁ * J.proj b₂ =
            ∑ i ∈ I₁, ∑ j ∈ I₂,
              J.term (i + j) ⟨(a₁ i).val * (a₂ j).val, J.mul (a₁ i).property (a₂ j).property⟩ := by
          conv_lhs => rw [hdecomp b₁, hdecomp b₂, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [he₁ i, he₂ j, J.term_mul]
        have hcomp : J.component m (J.proj b₁ * J.proj b₂) =
            ∑ i ∈ I₁, ∑ j ∈ I₂,
              if h : m = i + j then
                J.term m ⟨(a₁ i).val * (a₂ j).val, h ▸ J.mul (a₁ i).property (a₂ j).property⟩
              else 0 := by
          rw [hmul, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with h
          · subst h; rw [J.component_term]
          · rw [J.component_other h]
        let termSpace (i j : ℤ) : J.space m :=
          if h : m = i + j then
            ⟨(a₁ i).val * (a₂ j).val, h ▸ J.mul (a₁ i).property (a₂ j).property⟩
          else 0
        refine ⟨∑ i ∈ I₁, ∑ j ∈ I₂, termSpace i j, ?_, ?_⟩
        · have hcoe : (∑ i ∈ I₁, ∑ j ∈ I₂, termSpace i j : J.space m).val =
              ∑ i ∈ I₁, ∑ j ∈ I₂, (termSpace i j).val := by
            simp only [Submodule.coe_sum]
          rw [hcoe]
          refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
          dsimp only [termSpace]
          split_ifs
          · exact S.mul_mem (ha₁ i) (ha₂ j)
          · exact S.zero_mem
        · rw [hcomp, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [termSpace]
          split_ifs
          · rfl
          · rw [map_zero] }
  have hT_top : T = ⊤ := by
    rw [eq_top_iff, ← hgr, Algebra.adjoin_le_iff]
    rintro _ ⟨k, x, hxgen, rfl⟩ m
    by_cases hm : m = k
    · subst hm
      exact ⟨x, Algebra.subset_adjoin hxgen, J.component_term m x⟩
    · exact ⟨0, S.zero_mem, by rw [J.component_other hm, map_zero]⟩
  -- Strong induction on `n : ℕ` shows `J.space n ≤ S`.
  have hnat : ∀ n : ℕ, ∀ x ∈ J.space (n : ℤ), x ∈ S := by
    intro n
    induction n with
    | zero =>
      intro x hx
      obtain ⟨c, rfl⟩ := hzero x hx
      exact S.algebraMap_mem c
    | succ n ih =>
      intro x hx
      have hTmem : J.term ((n + 1 : ℕ) : ℤ) ⟨x, hx⟩ ∈ T := by rw [hT_top]; trivial
      obtain ⟨a, haS, heq⟩ := hTmem ((n + 1 : ℕ) : ℤ)
      rw [J.component_term] at heq
      have hdiff : x - a.val ∈ J.space ((n : ℤ)) := by
        have h1 := (J.term_eq_iff ⟨x, hx⟩ a).mp heq
        have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
        rwa [hsub] at h1
      have hdiffS : x - a.val ∈ S := ih (x - a.val) hdiff
      have hx_eq : x = (x - a.val) + a.val := (sub_add_cancel x a.val).symm
      rw [hx_eq]
      exact S.add_mem hdiffS haS
  rw [eq_top_iff]
  intro x _
  obtain ⟨m, hm⟩ := J.exhaustive x
  rcases lt_or_ge m 0 with hlt | hge
  · rw [hneg m hlt, Submodule.mem_bot] at hm
    exact hm ▸ S.zero_mem
  · have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hge
    exact hnat m.toNat x (hm_eq.symm ▸ hm)

/-- Graded specialization of `cor_generators_of_gr_adjoin`: if `J.Gr` is generated by leading terms
of homogeneous elements of degrees in `E`, then `A = Algebra.adjoin K {x | ∃ q ∈ E, x ∈ part q}`. -/
theorem cor_generators_of_gr_degrees {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (J : Increasing K A)
    (hneg : ∀ m : ℤ, m < 0 → J.space m = ⊥)
    (hzero : ∀ x ∈ J.space 0, ∃ c : K, x = algebraMap K A c)
    (part : ℕ → Submodule K A) (E : Set ℕ)
    (hgr : Algebra.adjoin K
      {z : J.Gr | ∃ (m : ℤ) (x : J.space m) (q : ℕ),
        q ∈ E ∧ x.val ∈ part q ∧ z = J.term m x} = ⊤) :
    Algebra.adjoin K {x : A | ∃ q ∈ E, x ∈ part q} = ⊤ := by
  refine cor_generators_of_gr_adjoin J hneg hzero {x : A | ∃ q ∈ E, x ∈ part q} ?_
  rw [eq_top_iff, ← hgr]
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨m, x, q, hqE, hxp, rfl⟩
  exact ⟨m, x, ⟨q, hqE, hxp⟩, rfl⟩

/-- Indecomposable elements of an additive submonoid `S ≤ M`. -/
def Indecomposable {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M) (m : M) : Prop :=
  m ∈ S ∧ m ≠ 0 ∧ ∀ a ∈ S, ∀ b ∈ S, a + b = m → a = 0 ∨ b = 0

/-- **Monoid indecomposables lemma (`cor:generators`, `a204c0d0` L2833–2834)**:
any additive submonoid `S` equipped with an additive strictly-positive degree `deg : M → ℕ`
(`deg (a + b) = deg a + deg b` and `deg m = 0 ↔ m = 0` on `S`) is generated as an `AddSubmonoid`
by its indecomposable elements. -/
theorem addSubmonoid_eq_closure_indecomposables {M : Type*} [AddCommMonoid M]
    (S : AddSubmonoid M) (deg : M → ℕ)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, deg (a + b) = deg a + deg b)
    (hpos : ∀ m ∈ S, deg m = 0 ↔ m = 0) :
    S = AddSubmonoid.closure {m : M | Indecomposable S m} := by
  apply le_antisymm
  · suffices ∀ n : ℕ, ∀ m ∈ S, deg m < n →
        m ∈ AddSubmonoid.closure {x : M | Indecomposable S x} from
      fun m hm => this (deg m + 1) m hm (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => intro _ _ h; exact (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro m hm hlt
      by_cases hm0 : m = 0
      · exact hm0 ▸ AddSubmonoid.zero_mem _
      by_cases hind : Indecomposable S m
      · exact AddSubmonoid.subset_closure hind
      have hsplit : ¬ ∀ a ∈ S, ∀ b ∈ S, a + b = m → a = 0 ∨ b = 0 := fun h => hind ⟨hm, hm0, h⟩
      push Not at hsplit
      obtain ⟨a, haS, b, hbS, hab, ha0, hb0⟩ := hsplit
      have hda : 0 < deg a := Nat.pos_of_ne_zero (mt (hpos a haS).mp ha0)
      have hdb : 0 < deg b := Nat.pos_of_ne_zero (mt (hpos b hbS).mp hb0)
      have hdm : deg m = deg a + deg b := by rw [← hab, hadd a haS b hbS]
      rw [← hab]
      exact AddSubmonoid.add_mem _ (ih a haS (by omega)) (ih b hbS (by omega))
  · exact AddSubmonoid.closure_le.mpr fun _ hm => hm.1

/-- Instantiation to any additive submonoid `M ≤ d.Λ` (in particular any face `face d J`):
using `d.degree` (with `e : d.Expansion`), `M` is generated by its indecomposables! -/
theorem submonoid_of_Λ_eq_closure_indecomposables {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    (e : d.Expansion) (M : AddSubmonoid F.P) (hM : M ≤ d.Λ) :
    M = AddSubmonoid.closure {m : F.P | Indecomposable M m} := by
  refine addSubmonoid_eq_closure_indecomposables M (fun m => (d.degree m).toNat) ?_ ?_
  · intro a ha b hb
    have hda : 0 ≤ d.degree a := d.degree_nonneg ⟨a, hM ha⟩
    have hdb : 0 ≤ d.degree b := d.degree_nonneg ⟨b, hM hb⟩
    rw [d.degree_add]
    omega
  · intro m hm
    have hdm : 0 ≤ d.degree m := d.degree_nonneg ⟨m, hM hm⟩
    constructor
    · intro h0
      have hd0 : d.degree m = 0 := by omega
      exact congrArg Subtype.val (e.degree_eq_zero (i := ⟨m, hM hm⟩).mp hd0)
    · rintro rfl
      have hd0 : d.degree 0 = 0 := e.degree_eq_zero (i := (0 : d.Λ)).mpr rfl
      rw [hd0]; rfl

/-- For any opposition-stable face `J`, `face d J` is generated by its indecomposables, and
every indecomposable of `face d J` is an atom of `d.Λ` — hence `face d J` has finitely many
indecomposables (`cor:generators`, `a204c0d0` L2833–2834). -/
theorem face_indecomposables_generate_and_finite {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    (e : d.Expansion) {J : Finset F.P} (hJ : OppositionStable d J) :
    face d J = AddSubmonoid.closure {m : F.P | Indecomposable (face d J) m} ∧
    {m : F.P | Indecomposable (face d J) m}.Finite := by
  refine ⟨submonoid_of_Λ_eq_closure_indecomposables e (face d J) (face_le_Λ d J), ?_⟩
  have hsub : {m : F.P | Indecomposable (face d J) m} ⊆ Subtype.val '' d.atoms := by
    intro m hm
    refine ⟨⟨m, face_le_Λ d J hm.1⟩, ⟨fun h0 => hm.2.1 (congrArg Subtype.val h0), ?_⟩, rfl⟩
    intro a b hab
    have hsum : a.val + b.val ∈ face d J := by
      have h := congrArg Subtype.val hab
      change a.val + b.val = m at h
      rw [h]
      exact hm.1
    obtain ⟨haF, hbF⟩ := (face_add_iff_of_opp hJ a.property b.property).mp hsum
    rcases hm.2.2 a.val haF b.val hbF (congrArg Subtype.val hab) with ha0 | hb0
    · exact Or.inl (Subtype.ext ha0)
    · exact Or.inr (Subtype.ext hb0)
  exact (d.atoms_finite.image Subtype.val).subset hsub

/-- **`cor:generators` for a monoid-graded algebra (`a204c0d0` L2833–2846)**:
let `E : IndexedAlgebra K B M` be graded by an additive monoid `M` with positive additive degree
`deg : M → ℕ` (`deg (a + b) = deg a + deg b`, `deg m = 0 ↔ m = 0`) and `E.space 0 ≤ K`.
If multiplication of graded pieces is surjective
(`∀ a b, E.space (a + b) ≤ Submodule.span K {x * y | x ∈ E.space a ∧ y ∈ E.space b}`),
then `E.sums` is generated as a `K`-algebra by homogeneous elements of indecomposable weights
(hence in degrees `{deg m | Indecomposable ⊤ m}`). -/
theorem cor_generators_monoid_graded {K B M : Type} [Field K] [CommRing B] [Algebra K B]
    [AddCommMonoid M] (E : IndexedAlgebra K B M)
    (deg : M → ℕ)
    (hadd : ∀ a b : M, deg (a + b) = deg a + deg b)
    (hpos : ∀ m : M, deg m = 0 ↔ m = 0)
    (hzero : ∀ x ∈ E.space 0, ∃ c : K, x = algebraMap K B c)
    (hmul_surj : ∀ a b : M,
      E.space (a + b) ≤ Submodule.span K {z : B | ∃ x ∈ E.space a, ∃ y ∈ E.space b, x * y = z}) :
    Algebra.adjoin K
      {z : E.sums | ∃ (m : M) (x : E.space m),
        Indecomposable (⊤ : AddSubmonoid M) m ∧ z = E.incl m x} = ⊤ := by
  let S : Subalgebra K E.sums :=
    Algebra.adjoin K
      {z : E.sums | ∃ (m : M) (x : E.space m),
        Indecomposable (⊤ : AddSubmonoid M) m ∧ z = E.incl m x}
  -- Prove by induction on `m ∈ ⊤ = closure indecomposables` that `∀ x : E.space m, E.incl m x ∈ S`.
  have hgen : (⊤ : AddSubmonoid M) = AddSubmonoid.closure {m : M | Indecomposable ⊤ m} :=
    addSubmonoid_eq_closure_indecomposables ⊤ deg (fun a _ b _ => hadd a b) (fun m _ => hpos m)
  have hpiece : ∀ m : M, ∀ x : E.space m, E.incl m x ∈ S := by
    intro m
    have hm : m ∈ AddSubmonoid.closure {k : M | Indecomposable ⊤ k} := by
      rw [← hgen]; trivial
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hm
    · intro k hk x
      exact Algebra.subset_adjoin ⟨k, x, hk, rfl⟩
    · intro x
      obtain ⟨c, hc⟩ := hzero x.val x.property
      have hx_eq : E.incl 0 x = algebraMap K E.sums c := by
        rw [Algebra.algebraMap_eq_smul_one, ← E.incl_unit, ← map_smul]
        congr 1
        apply Subtype.ext
        rw [hc, Algebra.algebraMap_eq_smul_one]
        rfl
      rw [hx_eq]
      exact S.algebraMap_mem c
    · intro a b _ _ iha ihb x
      have hxspan : x.val ∈ Submodule.span K {z : B | ∃ u ∈ E.space a, ∃ v ∈ E.space b, u * v = z} :=
        hmul_surj a b x.property
      have hlift : ∀ z : B,
          z ∈ Submodule.span K {w : B | ∃ u ∈ E.space a, ∃ v ∈ E.space b, u * v = w} →
          ∀ hz : z ∈ E.space (a + b), E.incl (a + b) ⟨z, hz⟩ ∈ S := by
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨u, hu, v, hv, rfl⟩ huv
          have heq : E.incl (a + b) ⟨u * v, huv⟩ = E.incl a ⟨u, hu⟩ * E.incl b ⟨v, hv⟩ :=
            (E.incl_mul ⟨u, hu⟩ ⟨v, hv⟩).symm
          rw [heq]
          exact S.mul_mem (iha ⟨u, hu⟩) (ihb ⟨v, hv⟩)
        · intro h0
          have heq : (⟨0, h0⟩ : E.space (a + b)) = 0 := Subtype.ext rfl
          rw [heq, map_zero]
          exact S.zero_mem
        · intro z₁ z₂ hz₁ hz₂ ih₁ ih₂ hsum
          have hz₁' : z₁ ∈ E.space (a + b) := by
            have hle : Submodule.span K {w : B | ∃ u ∈ E.space a, ∃ v ∈ E.space b, u * v = w} ≤
                E.space (a + b) :=
              Submodule.span_le.mpr (by rintro _ ⟨u, hu, v, hv, rfl⟩; exact E.mul hu hv)
            exact hle hz₁
          have hz₂' : z₂ ∈ E.space (a + b) := by
            have hle : Submodule.span K {w : B | ∃ u ∈ E.space a, ∃ v ∈ E.space b, u * v = w} ≤
                E.space (a + b) :=
              Submodule.span_le.mpr (by rintro _ ⟨u, hu, v, hv, rfl⟩; exact E.mul hu hv)
            exact hle hz₂
          have heq : (⟨z₁ + z₂, hsum⟩ : E.space (a + b)) = ⟨z₁, hz₁'⟩ + ⟨z₂, hz₂'⟩ :=
            Subtype.ext rfl
          rw [heq, map_add]
          exact S.add_mem (ih₁ hz₁') (ih₂ hz₂')
        · intro c z₁ hz₁ ih₁ hsmul
          have hz₁' : z₁ ∈ E.space (a + b) := by
            have hle : Submodule.span K {w : B | ∃ u ∈ E.space a, ∃ v ∈ E.space b, u * v = w} ≤
                E.space (a + b) :=
              Submodule.span_le.mpr (by rintro _ ⟨u, hu, v, hv, rfl⟩; exact E.mul hu hv)
            exact hle hz₁
          have heq : (⟨c • z₁, hsmul⟩ : E.space (a + b)) = c • ⟨z₁, hz₁'⟩ := Subtype.ext rfl
          rw [heq, map_smul]
          exact S.smul_mem (ih₁ hz₁') c
      exact hlift x.val hxspan x.property
  rw [eq_top_iff]
  intro z _
  clear ‹z ∈ ⊤›
  induction z using E.induction with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | hom m x => exact hpiece m x

end CorGenerators

end
end CharTwo.ExtensionA204.OrbitAndOrdinary

/-! ### Axiom audit for every public theorem -/
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.good_extension_splits_of_height_le
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.good_extension_splits_of_W_eq_top
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.lem_hull_lift_highest_of_good_ker
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.squares_in_range_of_ambient_surj
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.haboushPowerLift_of_squares_and_good_ker
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.prop_restriction_of_good_ker
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.uInterval_apply
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_interval_w_comp_u
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_interval_dim_add
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_interval_middle_root_pm
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.deltaFace_eq_one_sub_w_rho
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cascade_pair_eta_L
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cascade_card_eq_r_w
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.deltaFace_mem_span_cascade
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.canonical_orbit_exponent
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.oneSubW_le_oneSubW0_iff_mod2
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.oneSubWOppFace_le_oneSubW0_iff_mod2
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.oneSubW_generated_by_dominant
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.oneSubW_le_of_dominant_le
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.charRing_add
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.charRing_neg
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.charRing_mul
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.charRing_inv
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.charRing_one
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.charRing_zsmul
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.charRing_sum
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.charRing_torusDualAct
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.torusDualAct_involutive
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_picard_canonical_character_ring
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_picard_canonical_character
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_generators_lift_filtration
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_generators_of_gr_adjoin
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_generators_of_gr_degrees
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.addSubmonoid_eq_closure_indecomposables
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.submonoid_of_Λ_eq_closure_indecomposables
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.face_indecomposables_generate_and_finite
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_generators_monoid_graded
