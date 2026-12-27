import ExtensionA204.SplittingUpgrades
import CharTwo.HighestCoefficients
import CharTwo.SymbolIndexRoots
import CharTwo.SymbolBiOrderMonomials
import CharTwo.LocalPerpGroup
import CharTwo.VertexClosedImmersion
import CharTwo.CentralRoots

/-!
# Highest lines under restriction to a Levi

The coefficient argument in the public v1 proof of Theorems A and B.
All actions and pullbacks below are those on the existing affine groups.
-/

namespace CharTwo.AstraSprint.Levi
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol CharTwo.Highest
open CharTwo.Extension.ConstantRees CharTwo.Extension.Splitting
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.SplittingUpgrades
open Frontier.Tate
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}
  {FL : L.Flag} {FG : G.Flag} {dL : FL.Data} {dG : FG.Data}

/-- The normalizer need only preserve the specified character. Translating the
minor on the left then leaves it at the top of its induced module. -/
theorem minor_nonzero (red : G.Reductive) {μ : FG.P} (hμ : dG.Dominant μ)
    (y : G.Point K) (hy : ∀ t, ∃ u,
      y * FG.T.τ t * y⁻¹ = FG.T.τ u ∧ character μ u = character μ t) :
    y.eval (principalMinor red FG dG μ hμ) ≠ 0 := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red FG dG
  let ord := rank.ordinary red hr
  have hcon := ord.parameters.contracts ord.positive
  let cell : BigCell dG.weights := ord.representative.bigCell hcon ord.dense
  let a := principalMinor red FG dG μ hμ
  have ha : FG.Minor μ a := principalMinor_spec red FG dG μ hμ
  let b := G.regularL y⁻¹ a
  have hb : b ∈ dG.inducedSpace μ :=
    dG.inducedSpace_stable μ y⁻¹ _ (ha.induced (G.separating_of_smooth red.smooth))
  have he : b ∈ dG.weights.eig G.regularL μ := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨u,hu,he⟩ := hy t
    have htu : FG.T.τ t * y⁻¹ = y⁻¹ * FG.T.τ u := by
      rw [← hu, ← mul_assoc, inv_mul_cancel_left]
    change G.regularL (FG.T.τ t) (G.regularL y⁻¹ a) = FG.T.χ μ (FG.T.τ t) • b
    rw [← mul_apply_eq_comp, ← map_mul, htu, map_mul, mul_apply_eq_comp,
      show G.regularL (FG.T.τ u) a = (character μ u : K) • a from
        principalMinor_left_torus red FG dG hμ u, map_smul, he, FG.T.χ_apply]
  have ht : dG.weights.Highest G.regularL μ b := by
    have h := dG.regular_split.proj_highest cell.up (inducedSpace_level cell hcon μ hb)
      (i := μ) rfl
    rwa [dG.regular_split.proj_same he] at h
  let f : dG.nabla μ := ⟨G.regular b, dG.mem_inducedSpace.mp hb⟩
  have hf : ∀ u ∈ dG.weights.upper, inducedAct dG.weights μ u f = f := by
    intro u hu
    apply Subtype.ext
    funext g
    exact (G.regular_left b u g).symm.trans (congrFun (congrArg G.regular (ht.2 u hu)) g)
  intro hz
  have h0 : f.val 1 = 0 := by
    change G.regular (G.regularL y⁻¹ a) 1 = 0
    rw [G.regular_left, inv_inv, mul_one, G.regular_apply]
    exact hz
  have hb0 : b = 0 := cell.regular_injective
    ((congrArg Subtype.val (cell.oppositeCell.zero f hf h0)).trans (map_zero _).symm)
  have h1 := congrArg (G.regularL y) hb0
  dsimp only [b] at h1
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, map_zero] at h1
  exact ha.nonzero h1

private theorem inverse_char (red : G.Reductive) (r : dG.CascadeParameters) (μ : dG.Λ)
    (t : TorusPoints K FG.rank) : ∃ u,
      r.n * FG.T.τ t * r.n⁻¹ = FG.T.τ u ∧ character μ.val u = (character μ.val t)⁻¹ := by
  obtain ⟨hn, _⟩ := r.manuscript red
  have hni : r.n⁻¹ = r.n := inv_eq_of_mul_eq_one_right (by simpa [sq] using hn)
  obtain ⟨u,hu,he⟩ := (r.formulas red).representative t
  have hw : dG.w₀ μ.val = -μ.val := by
    simpa only [neg_neg] using congrArg Neg.neg ((dG.mem_Λ _).mp μ.property).1.symm
  refine ⟨u, by rw [hni] at hu ⊢; assumption, ?_⟩
  rw [← he μ.val, LinearEquiv.coe_coe, hw, character_neg]

/-- Conjugation by the embedded longest element reverses the chosen
character. This suffices for nonvanishing, even on a singular weight. -/
theorem extremal_nonzero (red : G.Reductive) (r : dG.CascadeParameters) (μ : dG.Λ)
    (m : G.Point K) (hm : ∀ t, ∃ u,
      m * FG.T.τ t * m⁻¹ = FG.T.τ u ∧ character μ.val u = (character μ.val t)⁻¹) :
    m.eval (extremalCoeff red FG dG r μ.val μ.property.2) ≠ 0 := by
  rw [extremalCoeff_eval]
  apply minor_nonzero
  intro t
  obtain ⟨u,hu,he⟩ := inverse_char red r μ t
  obtain ⟨v,hv,hv'⟩ := hm u
  refine ⟨v, ?_, by rw [hv', he, inv_inv]⟩
  rw [mul_inv_rev, ← hv, ← hu]
  simp only [mul_assoc]

/-- The chosen conjugate of the ambient Borel contains the positive
unipotents of L and uses the same torus with matching characters. -/
structure Positioned (ι : L.Hom G) (lam : FL.P) (μ : FG.P) (z : G.Point K) where
  τ : TorusPoints K FL.rank → TorusPoints K FG.rank
  onto : Function.Surjective τ
  torus : ∀ t, z⁻¹ * ι.point (FL.T.τ t) * z = FG.T.τ (τ t)
  weight : ∀ t, character μ (τ t) = character lam t
  upper : ∀ u ∈ FL.U, z⁻¹ * ι.point u * z ∈ FG.U

/-- Concrete simultaneous lift in the coordinate ring: fixed by inversion,
highest for L with doubled weight, and nonzero at the Levi involution. -/
theorem regular_lift (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (lam : dL.Λ) (μ : dG.Λ) (z : G.Point K)
    (h : Positioned ι lam.val μ.val z) (rL : dL.CascadeParameters) :
    ∃ a : fixedRing G.σ.toRingHom,
      (∀ u ∈ FL.U, G.conjugation.act (ι.point u) a.val = a.val) ∧
      (∀ t, G.conjugation.act (ι.point (FL.T.τ t)) a.val =
        (character lam.val t : K)^2 • a.val) ∧
      (ι.point rL.n).eval a.val ≠ 0 := by
  obtain ⟨r⟩ := dG.cascadeParameters_exist redG
  let b := extremalCoeff redG FG dG r μ.val μ.property.2
  have hb : G.σ b = b := extremalCoeff_fixed_of_Γ redG FG dG r μ.property.1 μ.property.2
  have ha : G.σ (G.conjugation.act z b) = G.conjugation.act z b := by
    rw [G.conjugation_act]
    exact ((conjugate z).inv b).symm.trans (congrArg (conjugate z).pull hb)
  refine ⟨⟨G.conjugation.act z b,ha⟩, ?_, ?_, ?_⟩
  · intro u hu
    change G.conjugation.act (ι.point u) (G.conjugation.act z b) = G.conjugation.act z b
    rw [← AlgHom.comp_apply, ← AlgebraAction.act_mul,
      show ι.point u * z = z * (z⁻¹ * ι.point u * z) by group,
      AlgebraAction.act_mul, AlgHom.comp_apply]
    exact congrArg (G.conjugation.act z)
      (extremalCoeff_conjugation_upper redG FG dG r μ.property.2 (h.upper u hu))
  · intro t
    change G.conjugation.act (ι.point (FL.T.τ t)) (G.conjugation.act z b) =
      (character lam.val t : K)^2 • G.conjugation.act z b
    have htz : ι.point (FL.T.τ t) * z = z * FG.T.τ (h.τ t) := by rw [← h.torus]; group
    have he : G.conjugation.act (FG.T.τ (h.τ t)) b = (character lam.val t : K)^2 • b := by
      dsimp only [b]
      rw [extremalCoeff_conjugation_torus, ← ((dG.mem_Λ _).mp μ.property).1,
        character_add, h.weight, Units.val_mul, sq]
    rw [← AlgHom.comp_apply, ← AlgebraAction.act_mul, htz, AlgebraAction.act_mul,
      AlgHom.comp_apply, he, map_smul]
  · change (ι.point rL.n).eval (G.conjugation.act z b) ≠ 0
    rw [G.conjugation_act, ← Hom.point_eval, conjugate_at]
    apply extremal_nonzero redG r μ
    intro t
    obtain ⟨s,rfl⟩ := h.onto t
    obtain ⟨u,hu,he⟩ := inverse_char redL rL lam s
    refine ⟨h.τ u, ?_, by rw [h.weight, h.weight, he]⟩
    rw [← h.torus, ← h.torus, ← hu, map_mul, map_mul, map_inv]
    group

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B] in
private theorem cls_act (a : fixedRing G.σ.toRingHom) (g : G.Point K) (c : K)
    (ha : G.conjugation.act g a.val = c • a.val) :
    G.tateAction.act g (Symbol.cls _ a) = c • Symbol.cls _ a := by
  have he : G.fixedAction.act g a = c • a := by
    apply Subtype.ext
    change Inversion.fixedIncl G.σ (G.fixedAction.act g a) =
      Inversion.fixedIncl G.σ (c • a)
    rw [← AlgebraAction.Equivariant.on_act G.fixed_action_equivariant, map_smul]
    exact ha
  change G.tateAction.act g (clsAlg K G.σ.toRingHom a) = c • clsAlg K G.σ.toRingHom a
  rw [AlgebraAction.Equivariant.on_act G.tate_action_equivariant, he, map_smul]

omit [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
private theorem cls_pull_ne (ι : L.Hom G) (a : fixedRing G.σ.toRingHom) (n : L.Point K)
    (hn : n ^ 2 = 1) (ha : (ι.point n).eval a.val ≠ 0) :
    ι.pullT (Symbol.cls _ a) ≠ 0 := by
  have hni : n⁻¹ = n := inv_eq_of_mul_eq_one_right (by simpa [sq] using hn)
  intro hz
  obtain ⟨b,hb⟩ := (Symbol.cls_eq_zero_iff (mapFixed ι.pull.toRingHom ι.inv a)).mp hz
  change b + L.σ b = ι.pull a.val at hb
  apply ha
  rw [Hom.point_eval, ← hb, map_add, ← Point.inv_eval, hni, CharTwo.add_self_eq_zero]

omit [Algebra.FiniteType K A] in
private theorem alongExt_act (redG : G.Reductive) (ι : L.Hom G) (g : L.Point K)
    (x : G.FirstExt) :
    ((G.extUntwist redG.smooth).alongHom ι).act g (Untwist.of K G.FirstExt x) =
      Untwist.of K G.FirstExt (G.extAction.act (ι.point g) x) := by
  have he : ((G.extUntwist redG.smooth).alongHom ι).act g =
      (G.extUntwist redG.smooth).act (ι.point g) := by
    apply AlgHom.ext
    intro a
    rw [AlgebraAction.act, AlgebraAction.alongHom_point, AlgebraAction.act]
    have hb : ι.point (base (Untwist K G.FirstExt) g) =
        base (Untwist K G.FirstExt) (ι.point g) := Point.ext (AlgHom.ext fun _ => rfl)
    rw [hb]
  rw [he]
  unfold AffineGroup.extUntwist
  rw [AlgebraAction.untwist_act, Untwist.val_of]

private theorem pullExt_act (redL : L.Reductive) (redG : G.Reductive) (ι : L.Hom G)
    (g : L.Point K) (x : G.FirstExt) :
    (L.extUntwist redL.smooth).act g (Untwist.extend ι.pullExt (Untwist.of K G.FirstExt x)) =
      Untwist.extend ι.pullExt
        (((G.extUntwist redG.smooth).alongHom ι).act g (Untwist.of K G.FirstExt x)) := by
  rw [alongExt_act redG]
  unfold AffineGroup.extUntwist
  rw [AlgebraAction.untwist_act]
  apply congrArg (Untwist.of K L.FirstExt)
  change L.extAction.act g (ι.pullExt x) = ι.pullExt (G.extAction.act (ι.point g) x)
  rw [← AlgebraAction.act_rep, ← AlgebraAction.act_rep]
  have hdual : ι.dual (L.pointDual g) = G.pointDual (ι.point g) := by
    apply Dual.ext
    intro b
    exact (Hom.point_eval ι g b).symm
  have he := AlgebraAction.over_action.mp ι.ext_over (L.pointDual g) x
  rw [hdual] at he
  exact he

/-- Transport the coefficient through the actual Tate quotient and splitting.
Only nonvanishing needs compatibility of restriction with the splitting. -/
theorem upper_line_lift (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (lam : dL.Λ) (μ : dG.Λ) (z : G.Point K)
    (h : Positioned ι lam.val μ.val z)
    (hcomm : ∀ x, ι.pullT (canonicalSplittingAlgClosed redG x) =
      canonicalSplittingAlgClosed redL (ι.pullExt x)) :
    ∃ x ∈ ((G.extUntwist redG.smooth).alongHom ι).upperFixed FL,
      Untwist.extend ι.pullExt x ≠ 0 ∧
      Untwist.extend ι.pullExt x ∈ (L.extUntwist redL.smooth).upperFixed FL ∧
      Untwist.extend ι.pullExt x ∈ dL.weight (L.extUntwist redL.smooth).rep lam.val := by
  obtain ⟨rL⟩ := dL.cascadeParameters_exist redL
  obtain ⟨hn, _⟩ := rL.manuscript redL
  obtain ⟨a,hu,ht,ha⟩ := regular_lift redL redG ι lam μ z h rL
  let x := (canonicalSplittingAlgClosed redG).symm (Symbol.cls _ a)
  have hsymm (g : L.Point K) (c : K) (hg : G.conjugation.act (ι.point g) a.val = c^2 • a.val) :
      ((G.extUntwist redG.smooth).alongHom ι).act g (Untwist.of K G.FirstExt x) =
        c • Untwist.of K G.FirstExt x := by
    rw [alongExt_act redG, Untwist.smul_of]
    apply congrArg (Untwist.of K G.FirstExt)
    have he := AlgebraAction.Equivariant.on_act
      (canonicalSplittingAlgClosed_spec redG).equivariant.backward (ι.point g) (Symbol.cls _ a)
    rw [cls_act a _ _ hg, map_smul] at he
    exact he
  have hx : Untwist.of K G.FirstExt x ∈ ((G.extUntwist redG.smooth).alongHom ι).upperFixed FL := by
    intro u hU
    simpa using hsymm u 1 (by simpa using hu u hU)
  refine ⟨_,hx,?_,?_,?_⟩
  · intro hz
    have hzero : ι.pullExt x = 0 := (Untwist.of K L.FirstExt).injective
      (hz.trans (map_zero _).symm)
    apply cls_pull_ne ι a rL.n hn ha
    have he := hcomm x
    rw [hzero, map_zero] at he
    dsimp only [x] at he
    rw [AlgEquiv.apply_symm_apply] at he
    exact he
  · intro u hU
    rw [pullExt_act redL redG, hx u hU]
  · apply (dL.eig_iff _).mpr
    intro t
    rw [AlgebraAction.act_rep, pullExt_act redL redG, hsymm _ _ (ht t), map_smul]

section Upper
variable {C D : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem upper_surj (X : L.AlgebraAction C) (Y : L.AlgebraAction D)
    (e : dL.UpperIso Y) (res : C →ₐ[K] D)
    (h : ∀ i : dL.Λ, ∃ x ∈ X.upperFixed FL, res x ≠ 0 ∧
      res x ∈ Y.upperFixed FL ∧ res x ∈ dL.weight Y.rep i.val) :
    ∀ y ∈ Y.upperFixed FL, ∃ x ∈ X.upperFixed FL, res x = y := by
  intro y hy
  let y' : Y.upperFixed FL := ⟨y,hy⟩
  have hlift (i : dL.Λ) (c : K) : ∃ x ∈ X.upperFixed FL, res x = (e.monomial i c).val := by
    obtain ⟨x,hx,hn,hY,hw⟩ := h i
    let v : Y.upperFixed FL := ⟨res x,hY⟩
    let k := (e.equiv v).coeff i
    have hv : res x = k • (e.monomial i 1).val := by
      rw [← Subalgebra.coe_smul, e.monomial_smul]
      exact ((dL.split Y.rep).proj_same hw).symm.trans (e.projected v i)
    have hk : k ≠ 0 := fun h0 => hn (by rw [hv, h0, zero_smul])
    refine ⟨(c/k) • x, (X.upperFixed FL).toSubmodule.smul_mem _ hx, ?_⟩
    rw [map_smul, hv, smul_smul, div_mul_cancel₀ _ hk, ← Subalgebra.coe_smul, e.monomial_smul]
  choose f hf hf' using hlift
  refine ⟨∑ i ∈ (e.equiv y').coeff.support, f i ((e.equiv y').coeff i),
    (X.upperFixed FL).toSubmodule.sum_mem (fun i _ => hf _ _), ?_⟩
  rw [map_sum]
  simp only [hf']
  have he := congrArg (Y.upperFixed FL).val (e.monomial_total y')
  rw [map_sum] at he
  exact he

end Upper

/-! ## From a closed torus centralizer to the hypotheses of splitting -/

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem tangent_lift {ι : L.Hom G} (hι : ι.ClosedImmersion)
    {v : G.lie} (hv : v ∈ subgroupLie (ι.point (R := K)).range) :
    ∃ w : L.lie, ι.tangent w = v := by
  obtain ⟨s,hs⟩ := ι.pull.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hι)
  let w := Dual.ofLin L (v.val.lin.comp s)
  have hw (b : B) : w.lin (ι.pull b) = v.val.lin b := by
    have h0 : v.val.lin (s (ι.pull b) - b) = 0 := by
      apply hv
      rintro _ ⟨x,rfl⟩
      rw [Hom.point_eval, map_sub, show ι.pull (s (ι.pull b)) = ι.pull b from
          LinearMap.congr_fun hs (ι.pull b), sub_self, map_zero]
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hw' : w ∈ L.lie := by
    intro a b
    obtain ⟨x,rfl⟩ := hι a
    obtain ⟨y,rfl⟩ := hι b
    rw [← map_mul, hw, hw, hw, Hom.counit, Hom.counit]
    exact v.property x y
  exact ⟨⟨w,hw'⟩,Subtype.ext (Dual.ext hw)⟩

/-- A closed immersion with image the connected centralizer of a torus.
The torus can have rank zero. No differential condition is assumed. -/
def IsLevi (ι : L.Hom G) : Prop :=
  ι.ClosedImmersion ∧ ∃ (r : ℕ) (T : G.Torus r),
    (ι.point (R := K)).range = T.central ⊤

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
/-- Reformulation using the full centralizer. Connectedness of L makes
the given image lie in the identity component. -/
theorem isLevi_of_centralizer (redL : L.Reductive) {ι : L.Hom G} (hι : ι.ClosedImmersion)
    {r : ℕ} (T : G.Torus r) (hT : (ι.point (R := K)).range =
      Subgroup.centralizer (T.τ.range : Set (G.Point K))) : IsLevi ι := by
  refine ⟨hι,r,T,le_antisymm ?_ ?_⟩
  · apply subset_neutral _ (ι.image_connected (redL.connected K)) (Subgroup.one_mem _)
    intro x hx
    exact ⟨Subgroup.mem_top _, hT ▸ hx⟩
  · rw [hT]
    exact T.central_commutes _

omit [Algebra.FiniteType K A] in
theorem levi_fixed_space (redG : G.Reductive) {ι : L.Hom G} (hι : IsLevi ι) :
    ∃ S : Set (L.Point K), (∀ s ∈ S, ∀ x : L.Point K, s * x = x * s) ∧
      ∀ v : G.lie, (∀ s ∈ S, localAd (ι.point s) v = v) →
        ∃ w : L.lie, ι.tangent w = v := by
  obtain ⟨hc,r,T,hT⟩ := hι
  let S : Set (L.Point K) := {s | ι.point s ∈ T.τ.range}
  refine ⟨S, ?_, ?_⟩
  · intro s hs x
    apply hc.injective (S := K)
    rw [map_mul, map_mul]
    have hx : ι.point x ∈ T.central ⊤ := hT ▸ (show ι.point x ∈ (ι.point (R := K)).range from ⟨x,rfl⟩)
    exact Subgroup.mem_centralizer_iff.mp (T.central_commutes _ hx) _ hs
  · intro v hv
    apply tangent_lift hc
    rw [hT]
    have hcl : G.Closed ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) :=
      fun _ h => (h (Subgroup.mem_top _)).elim
    apply (T.central_lie hcl (redG.connected K) le_top).mpr
    constructor
    · intro a ha
      have he : a = 0 := G.separating_of_smooth redG.smooth fun g => by
        rw [ha g (Subgroup.mem_top _), map_zero]
      rw [he, map_zero]
    · intro t
      rw [character_zero, Units.val_one, one_smul]
      have hm : T.τ t ∈ (ι.point (R := K)).range := by
        rw [hT]
        exact T.le_central (H := ⊤) le_top ⟨t,rfl⟩
      obtain ⟨s,hs⟩ := hm
      rw [← hs]
      exact hv s (by change ι.point s ∈ T.τ.range; rw [hs]; exact ⟨t,rfl⟩)

/-- Splitting compatibility for a genuine connected torus centralizer. -/
theorem splitting_levi (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι)
    {φL : L.FirstExt ≃ₐ[K] L.T} {φG : G.FirstExt ≃ₐ[K] G.T}
    (hφL : IsSplitting L redL φL) (hφG : IsSplitting G redG φG) (x : G.FirstExt) :
    ι.pullT (φG x) = φL (ι.pullExt x) := by
  obtain ⟨S,hc,hv⟩ := levi_fixed_space redG hι
  exact splitting_commutes_levi redL redG ι (ι.inj_tangent hι.1) S hc hv hφL hφG x

/-! ## A common maximal torus, with no condition on the two Borels -/

private def imageTorus {ι : L.Hom G} (hι : ι.ClosedImmersion)
    {r : ℕ} (T : L.Torus r) : G.Torus r :=
  Torus.ofCoordinates (ι.point.comp T.τ) (fun b => T.regular (ι.pull b)) (by
    intro i
    obtain ⟨a,ha⟩ := T.coordinates i
    obtain ⟨b,rfl⟩ := hι a
    exact ⟨b,ha⟩)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
private theorem torus_from_range {ι : L.Hom G} (hι : ι.ClosedImmersion)
    {r : ℕ} (T : G.Torus r) (hT : T.τ.range ≤ (ι.point (R := K)).range) :
    ∃ S : L.Torus r, ∀ t, ι.point (S.τ t) = T.τ t := by
  choose f hf using fun t => hT (show T.τ t ∈ T.τ.range from ⟨t,rfl⟩)
  let τ : TorusPoints K r →* L.Point K := {
    toFun := f
    map_one' := hι.injective (S := K) (by rw [hf, map_one, map_one])
    map_mul' := fun x y => hι.injective (S := K) (by rw [hf, map_mul, map_mul, hf, hf]) }
  have reg : Torus.LaurentFamily τ := by
    intro a
    obtain ⟨b,rfl⟩ := hι a
    obtain ⟨S,c,hc⟩ := T.regular b
    refine ⟨S,c,fun t => ?_⟩
    change (f t).eval (ι.pull b) = _
    rw [← Hom.point_eval,hf,hc]
  have coord (i : Fin r) : ∃ a : A, ∀ t, (τ t).eval a = (t i : K) := by
    obtain ⟨b,hb⟩ := T.coordinates i
    refine ⟨ι.pull b,fun t => ?_⟩
    change (f t).eval (ι.pull b) = _
    rw [← Hom.point_eval,hf,hb]
  exact ⟨Torus.ofCoordinates τ reg coord,hf⟩

omit [Algebra.FiniteType K B] in
private theorem imageTorus_maximal (redL : L.Reductive) {ι : L.Hom G}
    (hι : IsLevi ι) (F : L.Flag) : (imageTorus hι.1 F.T).Maximal := by
  obtain ⟨r,T,hT⟩ := hι.2
  have hle : T.τ.range ≤ (imageTorus hι.1 F.T).τ.range := by
    intro t ht
    have htr : t ∈ (ι.point (R := K)).range := by
      rw [hT]
      exact T.le_central (H := ⊤) le_top ht
    obtain ⟨s,rfl⟩ := htr
    have hs : s ∈ Subgroup.center (L.Point K) := by
      apply Subgroup.mem_center_iff.mpr
      intro x
      apply hι.1.injective (S := K)
      rw [map_mul,map_mul]
      have hx : ι.point x ∈ T.central ⊤ := by rw [← hT]; exact ⟨x,rfl⟩
      exact (Subgroup.mem_centralizer_iff.mp (T.central_commutes _ hx) _ ht).symm
    obtain ⟨u,rfl⟩ := center_le_torus redL F.T F.maximal hs
    exact ⟨u,rfl⟩
  intro n V hV
  have hTV := hle.trans hV
  have hVι : V.τ.range ≤ (ι.point (R := K)).range := by
    rw [hT]
    apply subset_neutral _ V.connected_points V.τ.range.one_mem
    rintro _ ⟨s,rfl⟩
    refine ⟨Subgroup.mem_top _,Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro t ht
    obtain ⟨u,rfl⟩ := hTV ht
    rw [← map_mul,mul_comm,map_mul]
  obtain ⟨S,hS⟩ := torus_from_range hι.1 V hVι
  have hs : S.τ.range = F.T.τ.range := by
    apply F.maximal
    rintro _ ⟨t,rfl⟩
    obtain ⟨u,hu⟩ := hV (show ι.point (F.T.τ t) ∈ (imageTorus hι.1 F.T).τ.range from ⟨t,rfl⟩)
    exact ⟨u,hι.1.injective (S := K) ((hS u).trans hu)⟩
  refine le_antisymm ?_ hV
  rintro _ ⟨u,rfl⟩
  obtain ⟨t,ht⟩ := show S.τ u ∈ F.T.τ.range by rw [← hs]; exact ⟨u,rfl⟩
  exact ⟨t,(congrArg ι.point ht).trans (hS u)⟩

/-- The given morphism identifies the two torus charts. -/
def Matches (ι : L.Hom G) (e : FL.P ≃ₗ[ℤ] FG.P) : Prop :=
  ∀ t, ι.point (FL.T.τ t) = FG.T.τ (pullPoints K e.symm.toLinearMap t)

/-- Construct the ambient maximal torus with the same chart. -/
theorem common_torus (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) (F : L.Flag) :
    ∃ (J : G.Flag) (e : F.P ≃ₗ[ℤ] J.P), Matches ι e := by
  let V := imageTorus hι.1 F.T
  have hv : V.Maximal := imageTorus_maximal redL hι F
  obtain ⟨P,N,hP,hN,h⟩ := V.opposite_pair (V.structureCriteria redG hv) redG
  let J : G.Flag := ⟨F.rank,V,hv,P,N,hP,hN,h⟩
  refine ⟨J,LinearEquiv.refl ℤ F.P,fun t => ?_⟩
  have ht : pullPoints K (LinearEquiv.refl ℤ F.P).symm.toLinearMap t = t :=
    funext fun i => character_unit t i
  rw [ht]
  rfl

namespace Matches
variable {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] FG.P}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem onto (e : FL.P ≃ₗ[ℤ] FG.P) :
    Function.Surjective (pullPoints K e.symm.toLinearMap) := by
  intro u
  refine ⟨pullPoints K e.toLinearMap u, ?_⟩
  apply character_separates_points
  intro b
  rw [character_pull, character_pull, LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.apply_symm_apply]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem push (h : Matches ι e) {w : FL.P ≃ₗ[ℤ] FL.P} {n : L.Point K}
    (hn : FL.Implements n w.toLinearMap) :
    FG.Implements (ι.point n) (e.symm.trans (w.trans e)).toLinearMap := by
  intro t
  obtain ⟨s,rfl⟩ := onto e t
  obtain ⟨u,hu,he⟩ := hn s
  refine ⟨pullPoints K e.symm.toLinearMap u, ?_, fun b => ?_⟩
  · rw [← h, ← h, ← map_inv, ← map_mul, ← map_mul, hu]
  · rw [character_pull, character_pull]
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, e.symm_apply_apply]
    exact he (e.symm b)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem move (h : Matches ι e) {w : FG.P ≃ₗ[ℤ] FG.P} {z : G.Point K}
    (hz : FG.Implements z w.toLinearMap) :
    Matches ((conjugate z⁻¹).comp ι) (e.trans w) := by
  intro t
  change (conjugate z⁻¹).point (ι.point (FL.T.τ t)) = _
  rw [conjugate_at,h]
  obtain ⟨u,hu,he⟩ := hz.inv_equiv (pullPoints K e.symm.toLinearMap t)
  rw [hu]
  apply congrArg FG.T.τ
  apply character_separates_points
  intro a
  rw [← he, character_pull, character_pull]
  rfl

end Matches

/-! ## Chamber choice by maximizing two integral heights

For a dominant L-weight, first maximize its G-height on the normalizer
orbit. Among the maximizers, maximize the G-height of the image of the
sum of the positive L-roots. The latter test retains the original positive
L-roots even on a wall. This works without first conjugating to a
standard Levi or identifying a simple subsystem.
-/

private abbrev Movers (F : G.Flag) := {u : F.P ≃ₗ[ℤ] F.P // u.toLinearMap ∈ F.normalizerMaps}

omit [CharP K 2] [Algebra.FiniteType K B] in
private theorem maximize (FG : G.Flag) (f g : Movers FG → ℤ) :
    ∃ w, (∀ u, f u ≤ f w) ∧ ∀ u, f w ≤ f u → g u ≤ g w := by
  classical
  let := FG.normalizer_finite
  let m : Movers FG → FG.normalizerMaps := fun w => ⟨w.val.toLinearMap,w.property⟩
  have hm : Function.Injective m := fun x y he =>
    Subtype.ext (LinearEquiv.ext fun a => DFunLike.congr_fun (congrArg Subtype.val he) a)
  let := Fintype.ofFinite FG.normalizerMaps
  let := Fintype.ofInjective m hm
  let id : Movers FG := ⟨LinearEquiv.refl ℤ _,FG.normalizerMaps.one_mem⟩
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ f ⟨id, Finset.mem_univ _⟩
  let S := Finset.univ.filter fun w => f u ≤ f w
  obtain ⟨w,hw,hw'⟩ := Finset.exists_max_image S g ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩⟩
  have h := (Finset.mem_filter.mp hw).2
  exact ⟨w,fun v => (hu v (Finset.mem_univ _)).trans h,fun v hv =>
    hw' v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans hv⟩)⟩

private def reflect (d : FG.Data) (a : FG.P) (ha : a ∈ d.roots) : FG.P ≃ₗ[ℤ] FG.P :=
  LinearEquiv.ofInvolutive (d.rootReflection a) (fun x =>
    DFunLike.congr_fun (d.reflection_involution a ha) x)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
private theorem height_reflect (dL : FL.Data) (dG : FG.Data) (e : FL.P ≃ₗ[ℤ] FG.P)
    (a : FL.P) (ha : a ∈ dL.roots) (x : FL.P) :
    dG.height (e (reflect dL a ha x)) =
      dG.height (e x) - Lattice.pair x (dL.coroot a) * dG.height (e a) := by
  change dG.height (e (dL.rootReflection a x)) = _
  simp only [dL.reflection_apply, map_sub, map_smul, Data.height, sub_pair, smul_pair]

omit [Algebra.FiniteType K A] in
private theorem signs (redG : G.Reductive) (dG : FG.Data)
    {ι : L.Hom G} (hι : ι.ClosedImmersion) {e : FL.P ≃ₗ[ℤ] FG.P} (h : Matches ι e)
    (dL : FL.Data) (a : FL.P) (ha : a ∈ dL.roots) : e a ∈ dG.signedRoots := by
  obtain ⟨ha0,v,_,hv,hw⟩ := (dL.positive _).mp ha
  apply (dG.signed_roots redG _).mpr
  refine ⟨fun he => ha0 (e.injective (he.trans (map_zero e).symm)),ι.tangent v,
    fun he => hv (ι.inj_tangent hι (he.trans (map_zero _).symm)), ?_⟩
  intro u
  obtain ⟨t,rfl⟩ := Matches.onto e u
  rw [← h, ← Hom.adjoint_map, localAd, hw, map_smul,
    character_pull, LinearEquiv.coe_coe, e.symm_apply_apply]

private theorem chamber (redL : L.Reductive) (redG : G.Reductive)
    {ι : L.Hom G} (hι : ι.ClosedImmersion) {e : FL.P ≃ₗ[ℤ] FG.P} (h : Matches ι e)
    (dL : FL.Data) (dG : FG.Data) (lam : dL.Λ) :
    ∃ (z : G.Point K) (q : FL.P ≃ₗ[ℤ] FG.P),
      Matches ((conjugate z).comp ι) q ∧ dG.Dominant (q lam.val) ∧
      ∀ a ∈ dL.roots, 0 < dG.height (q a) := by
  let f (u : Movers FG) := dG.height (u.val (e lam.val))
  let g (u : Movers FG) := dG.height (u.val (e dL.rootSum))
  obtain ⟨u,hf,hg⟩ := maximize FG f g
  let w := u.val
  let q := e.trans w
  obtain ⟨z,hz⟩ := u.property
  have hz' : FG.Implements z w.toLinearMap := hz
  have hq : Matches ((conjugate z⁻¹).comp ι) q := h.move hz'
  refine ⟨z⁻¹,q,hq,?_,?_⟩
  · intro b hb
    let v : Movers FG := ⟨w.trans (reflect dG b hb),
      FG.normalizerMaps.mul_mem (dG.reflection_normalizes b hb) u.property⟩
    have hm := hf v
    change dG.height (reflect dG b hb (q lam.val)) ≤ dG.height (q lam.val) at hm
    have hh := height_reflect dG dG (LinearEquiv.refl ℤ FG.P) b hb (q lam.val)
    simp only [LinearEquiv.refl_apply] at hh
    rw [hh] at hm
    have hp := (dG.index_geometry redG).1.positive b hb
    nlinarith
  · intro a ha
    have hc : ((conjugate z⁻¹).comp ι).ClosedImmersion := by
      intro x
      obtain ⟨b,rfl⟩ := hι x
      refine ⟨(conjugate z).pull b, ?_⟩
      rw [Hom.comp_pull]
      change ι.pull (((conjugate z⁻¹).pull.comp (conjugate z).pull) b) = _
      rw [← conjugate_mul, inv_mul_cancel, conjugate_one]
      rfl
    have hs := signs redG dG hc hq dL a ha
    have hne : dG.height (q a) ≠ 0 := by
      rcases (dG.mem_signedRoots _).mp hs with hp|hn
      · exact ((dG.index_geometry redG).1.positive _ hp).ne'
      have hm := (dG.index_geometry redG).1.positive _ hn
      rw [Data.height, neg_pair] at hm
      unfold Data.height
      omega
    by_contra hp
    have hneg : dG.height (q a) < 0 := by omega
    let s := reflect dL a ha
    have he : (e.symm.trans (s.trans e)).toLinearMap ∈ FG.normalizerMaps := by
      obtain ⟨n,hn⟩ := dL.reflection_normalizes a ha
      exact ⟨ι.point n,h.push (w := s) (n := n) hn⟩
    let v : Movers FG := ⟨(e.symm.trans (s.trans e)).trans w,
      FG.normalizerMaps.mul_mem u.property he⟩
    have hv (x : FL.P) : v.val (e x) = q (s x) := by
      change w (e (s (e.symm (e x)))) = _
      rw [e.symm_apply_apply]
      rfl
    have hm : f u ≤ f v := by
      change dG.height (q lam.val) ≤ dG.height (v.val (e lam.val))
      rw [hv, height_reflect dL dG q a ha]
      have hdom := lam.property.2 a ha
      nlinarith
    have hm' := hg v hm
    change dG.height (v.val (e dL.rootSum)) ≤ dG.height (q dL.rootSum) at hm'
    rw [hv, height_reflect dL dG q a ha] at hm'
    have hr : 0 < Lattice.pair dL.rootSum (dL.coroot a) := by
      rw [rootSum, sum_pair]
      exact (dL.index_geometry redL).1.signed.strictly_dominant ha
    nlinarith

/-- A normalizer translate at the original height has the same character.
Indeed its vanishing order at the identity is at most zero. -/
private theorem top_unique (red : G.Reductive) {μ : FG.P} (hμ : dG.Dominant μ)
    {n : G.Point K} {w : Module.End ℤ FG.P}
    (hn : FG.Implements n w) (hh : dG.height (w μ) = dG.height μ) :
    w μ = μ := by
  let p := dG.orderSectionData red
  let a := principalMinor red FG dG μ hμ
  have ha : FG.Minor μ a := principalMinor_spec red FG dG μ hμ
  have hwt : a ∈ dG.weights.eig G.regularL μ := by
    rintro _ ⟨t,rfl⟩
    change _ = FG.T.χ μ (FG.T.τ t) • a
    rw [FG.T.χ_apply]
    exact principalMinor_left_torus red FG dG hμ t
  let b := G.regularL n a
  have hw : b ∈ dG.weights.eig G.regularL (w μ) := hn.weight hwt
  have hb : b ∈ dG.inducedSpace μ :=
    dG.inducedSpace_stable μ n _ (ha.induced p.separates)
  have hb' : b ≠ 0 := by
    intro hz
    have h := congrArg (G.regularL n⁻¹) hz
    dsimp only [b] at h
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_zero] at h
    exact ha.nonzero h
  have h1 : G.regular b 1 ≠ 0 := by
    intro hz
    rw [G.regular_one] at hz
    have h := inducedSpace_eig_order p.big (p.parameters.contracts p.positive)
      hb hw hb' (n := 1) (by rw [pow_one, G.mem_m]; exact hz)
    omega
  let f : dG.nabla μ := ⟨G.regular b,dG.mem_inducedSpace.mp hb⟩
  apply section_at_identity (d := dG) (f := f) _ h1
  intro t ht
  apply Subtype.ext
  funext g
  change G.regular b (t⁻¹*g) = dG.weights.χ (w μ) t • G.regular b g
  rw [← G.regular_left, hw t ht, map_smul, Pi.smul_apply]

omit [Algebra.FiniteType K A] in
private theorem self_dual (redG : G.Reductive)
    {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] FG.P} (h : Matches ι e)
    (lam : dL.Λ) (hdom : dG.Dominant (e lam.val)) :
    e lam.val ∈ dG.Λ := by
  obtain ⟨nL,_,hnL⟩ := dL.longest
  obtain ⟨nG,_,hnG⟩ := dG.longest
  let w := dG.w₀.toLinearMap * (e.symm.trans (dL.w₀.trans e)).toLinearMap
  have hn : FG.Implements (nG * ι.point nL) w :=
    Implements.mul hnG (h.push (w := dL.w₀) (n := nL) hnL)
  have he : w (e lam.val) = -dG.w₀ (e lam.val) := by
    have hneg : dL.w₀ lam.val = -lam.val := by
      simpa only [neg_neg] using congrArg Neg.neg ((dL.mem_Λ _).mp lam.property).1.symm
    change dG.w₀ (e (dL.w₀ (e.symm (e lam.val)))) = _
    rw [e.symm_apply_apply,hneg,map_neg,map_neg]
  let p := dG.orderSectionData redG
  have hh : dG.height (w (e lam.val)) = dG.height (e lam.val) := by
    rw [he, show dG.height (-dG.w₀ (e lam.val)) = -dG.height (dG.w₀ (e lam.val))
      from neg_pair _ _, p.opposes.reverses p.representative, neg_neg]
  exact (dG.mem_Λ _).mpr ⟨(top_unique redG hdom hn hh).symm.trans he,hdom⟩

private def pushParam {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] FG.P} (h : Matches ι e)
    {a : FL.P} (p : FL.Parameter a) : FG.Parameter (e a) where
  u x := ι.point (p.u x)
  zero := by rw [p.zero,map_one]
  add x y := by rw [p.add,map_mul]
  regular b := p.regular (ι.pull b)
  scales t x := by
    obtain ⟨s,rfl⟩ := Matches.onto e t
    rw [← h,← map_inv,← map_mul,← map_mul,p.scales,character_pull,
      LinearEquiv.coe_coe,e.symm_apply_apply]

private theorem upper_map (redL : L.Reductive) (redG : G.Reductive)
    {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] FG.P} (h : Matches ι e)
    (hp : ∀ a ∈ dL.roots, 0 < dG.height (e a)) :
    ∀ u ∈ FL.U, ι.point u ∈ FG.U := by
  let p := (dL.orderSectionData redL).parameters
  intro u hu
  rw [(dG.radicals redG).1]
  let M := (FG.T.rising dG.twiceRho).toSubmonoid.comap (ι.point (R := K))
  change u ∈ M
  refine (Submonoid.closure_le.mpr ?_ : _ ≤ M) (p.upper hu)
  rintro _ ⟨a,ha,x,rfl⟩
  exact ((pushParam h (p.root a ha).plus).contracted _ (hp a ha) x).rising

/-- The chamber, genuine regular representation, and group with common
torus required to lift any chosen dominant self-dual L-weight. -/
theorem position_exists (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) (lam : dL.Λ) :
    ∃ (F : G.Flag) (d : F.Data) (μ : d.Λ) (z : G.Point K),
      Nonempty (Positioned ι lam.val μ.val z) := by
  obtain ⟨F,e,h⟩ := common_torus redL redG ι hι FL
  obtain ⟨d⟩ := F.data_exists redG
  obtain ⟨z,q,hq,hdom,hp⟩ := chamber redL redG hι.1 h dL d lam
  refine ⟨F,d,⟨q lam.val,self_dual redG hq lam hdom⟩,z,
    ⟨⟨pullPoints K q.symm.toLinearMap, Matches.onto q, ?_, ?_, ?_⟩⟩⟩
  · intro t
    rw [← conjugate_at]
    exact hq t
  · intro t
    change character (q lam.val) _ = _
    rw [character_pull, LinearEquiv.coe_coe, q.symm_apply_apply]
  · intro u hu
    rw [← conjugate_at]
    exact upper_map redL redG hq hp u hu

/-- Highest-vector surjectivity for the actual restriction on untwisted
self-Ext for every Levi inclusion, with no good-filtration assumption. -/
theorem highest_surjective (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) (F : L.Flag) :
    LeviHighestSurjective redL redG ι F := by
  obtain ⟨d⟩ := F.data_exists redL
  obtain ⟨e⟩ := ((d.schemeWeights_iff redL (L.extUntwist redL.smooth)).mp
    (d.weights_and_degrees redL).ext).upper
  apply upper_surj ((G.extUntwist redG.smooth).alongHom ι) (L.extUntwist redL.smooth)
    e (Untwist.extend ι.pullExt)
  intro lam
  obtain ⟨J,dG',μ,z,⟨h⟩⟩ := position_exists redL redG ι hι lam
  exact upper_line_lift redL redG ι lam μ z h (splitting_levi redL redG ι hι
    (canonicalSplittingAlgClosed_spec redL) (canonicalSplittingAlgClosed_spec redG))

/-- Donkin–Mathieu good restriction suffices for both restrictions and
order strictness. No separate highest-vector lifting hypothesis remains. -/
theorem surjective_of_good (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) (dL : FL.Data)
    (hgood : LeviGoodRestriction redG ι dL) :
    Function.Surjective ι.pullExt ∧ Function.Surjective ι.pullT ∧
    (∀ q, ∀ y ∈ L.F q, ∃ x ∈ G.F q, ι.pullT x = y) := by
  obtain ⟨S,hc,hv⟩ := levi_fixed_space redG hι
  exact levi_surjective_of_good_and_highest redL redG ι (ι.inj_tangent hι.1)
    S hc hv dL hgood (highest_surjective redL redG ι hι FL)

/-! ## Functoriality and descent -/

open CharTwo.Extension.Integration CharTwo.Extension.Rigidity

omit [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
private theorem tangent_rsq_zero (ι : L.Hom G) {v : L.lie} (hv : L.rsq v = 0) :
    G.rsq (ι.tangent v) = 0 :=
  (ι.tangent_sq v).symm.trans (by change ι.tangent (L.rsq v) = 0; rw [hv, map_zero])

/-- Integration commutes with an actual Levi inclusion. -/
theorem expPoint_levi (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) (x : {v : L.lie // L.rsq v = 0}) :
    (expPoint redG ⟨ι.tangent x.1, tangent_rsq_zero ι x.2⟩).1 =
      ι.point (expPoint redL x).1 :=
  expPoint_commutes_of_splitting_commutes redL redG ι
    (splitting_levi redL redG ι hι
      (canonicalSplittingAlgClosed_spec redL) (canonicalSplittingAlgClosed_spec redG)) x

omit [IsAlgClosed K] in
/-- Over any field, provided the two splittings exist. -/
theorem splitting_levi_field (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    {φL : L.FirstExt ≃ₐ[K] L.T} {φG : G.FirstExt ≃ₐ[K] G.T}
    (hφL : IsSplitting L redL φL) (hφG : IsSplitting G redG φG) (x : G.FirstExt) :
    ι.pullT (φG x) = φL (ι.pullExt x) := by
  obtain ⟨S,hc,hv⟩ := levi_fixed_space (redG.extendField (AlgebraicClosure K)) hι
  exact splitting_commutes_levi_general redL redG ι
    ((ι.scalarExtension (AlgebraicClosure K)).inj_tangent hι.1) S hc hv hφL hφG x

omit [IsAlgClosed K] in
theorem splitting_levi_perfect [PerfectField K] (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (x : G.FirstExt) :
    ι.pullT (canonicalSplittingPerfect redG x) = canonicalSplittingPerfect redL (ι.pullExt x) :=
  splitting_levi_field redL redG ι hι (canonicalSplittingPerfect_spec redL)
    (canonicalSplittingPerfect_spec redG) x

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
/-- Order strictness descends separately, even if no rational splitting has been given. -/
theorem strict_descend (E : Type) [Field E] [CharP E 2] [Algebra K E]
    (ι : L.Hom G) (h : ∀ q, ∀ y ∈ (L.extendField E).F q,
      ∃ x ∈ (G.extendField E).F q, (ι.scalarExtension E).pullT x = y) :
    ∀ q, ∀ y ∈ L.F q, ∃ x ∈ G.F q, ι.pullT x = y := by
  obtain ⟨u, hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : E) ≠ 0)
  intro q y hy
  have hy' : L.scalarT E y ∈ (L.extendField E).F q := by
    rw [← L.scalarT_F E q]
    exact Ideal.mem_map_of_mem _ hy
  obtain ⟨x,hx,hxy⟩ := h q _ hy'
  refine ⟨(G.scalarT_extends E).part u x,
    (G.scalarT_extends E).part_mem _ (by rw [G.scalarT_F E q]; exact hx),?_⟩
  have hnat : ∀ a : G.T,
      (ι.scalarExtension E).pullT (G.scalarT E a) = L.scalarT E (ι.pullT a) := by
    intro a
    obtain ⟨b,rfl⟩ := Symbol.cls_surjective G.σ.toRingHom a
    rfl
  have hp := (G.scalarT_extends E).part_natural (L.scalarT_extends E)
    ι.pullT (ι.scalarExtension E).pullT hnat u x
  rw [← hp,hxy,← one_smul E (L.scalarT E y),(L.scalarT_extends E).part_smul u 1 y,hu,one_smul]

omit [IsAlgClosed K] in
/-- Good restriction after algebraic closure suffices for surjectivity on both rings
and order strictness over an arbitrary ground field. -/
theorem surjective_field_of_good (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    {F : (L.extendField (AlgebraicClosure K)).Flag} (d : F.Data)
    (hgood : LeviGoodRestriction (redG.extendField (AlgebraicClosure K))
      (ι.scalarExtension (AlgebraicClosure K)) d) :
    Function.Surjective ι.pullExt ∧ Function.Surjective ι.pullT ∧
    (∀ q, ∀ y ∈ L.F q, ∃ x ∈ G.F q, ι.pullT x = y) := by
  let E := AlgebraicClosure K
  obtain ⟨he,ht,hf⟩ := surjective_of_good (redL.extendField E) (redG.extendField E)
    (ι.scalarExtension E) hι d hgood
  exact ⟨(levi_surj_descend_field E ι).1 he,(levi_surj_descend_field E ι).2 ht,
    strict_descend E ι hf⟩

-- end results
#print axioms minor_nonzero
#print axioms extremal_nonzero
#print axioms regular_lift
#print axioms upper_line_lift
#print axioms tangent_lift
#print axioms isLevi_of_centralizer
#print axioms levi_fixed_space
#print axioms splitting_levi
#print axioms common_torus
#print axioms Matches.onto
#print axioms Matches.push
#print axioms Matches.move
#print axioms position_exists
#print axioms highest_surjective
#print axioms surjective_of_good
#print axioms expPoint_levi
#print axioms splitting_levi_field
#print axioms splitting_levi_perfect
#print axioms strict_descend
#print axioms surjective_field_of_good

end
end CharTwo.AstraSprint.Levi
