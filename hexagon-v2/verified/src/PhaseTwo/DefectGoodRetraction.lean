import PhaseTwo.DefectGoodNormalization
import PhaseTwo.DefectGoodSquare
import PhaseTwo.DefectGoodSummand
import CharTwo.StrongRings

/-!
# An equivariant module retraction on the normalization

The inclusion is an algebra map. The projection is linear over the
normalization itself. Besides the good filtration this gives strong
F-regularity by descent from the untwisted Tate algebra.
-/

namespace PhaseTwo.DefectGood
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Splitting CharTwo.Extension.FixedVector
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {F : G.Flag} {d : F.Data}

structure SplitAlgebra (X : G.AlgebraAction B) (Y : G.AlgebraAction C) where
  incl : C →ₐ[K] B
  proj : B →ₗ[K] C
  left_inv : Function.LeftInverse proj incl
  linear : ∀ y x, proj (incl y * x) = y * proj x
  incl_act : ∀ g y, incl (Y.act g y) = X.act g (incl y)
  proj_act : ∀ g x, proj (X.act g x) = Y.act g (proj x)

namespace SplitAlgebra
variable (r : SplitAlgebra X Y)

def retract (r : SplitAlgebra X Y) : Retract X Y where
  incl := r.incl.toLinearMap
  proj := r.proj
  left_inv := r.left_inv
  incl_act g y := by rw [act_rep,act_rep]; exact r.incl_act g y
  proj_act g x := by rw [act_rep,act_rep]; exact r.proj_act g x

theorem equivariant (sep : G.separating) : Y.Equivariant X r.incl :=
  equivariant_iff.mpr ((Representation.intertwines_points sep _ _ _).mpr
    fun g y => (r.retract.incl_act g y).symm)

theorem intertwines (sep : G.separating) : X.rep.Intertwines Y.rep r.proj :=
  (Representation.intertwines_points sep _ _ _).mpr fun g x => (r.retract.proj_act g x).symm

include r in
theorem strong (h : Vertex.FRegular.Strong B) : Vertex.FRegular.Strong C :=
  h.retract r.incl.toRingHom r.proj.toAddMonoidHom r.linear
    ((congrArg r.proj (map_one r.incl).symm).trans (r.left_inv 1))

end SplitAlgebra

/-- Properties of a projection on the ambient ring of the group. -/
structure FieldProjection (J : Subgroup (G.Point K)) (L : Submodule K G.lie) where
  Q : Module.End K A
  maps : ∀ a ∈ G.rightInvariants J, Q a ∈ stationary J L
  fixes : ∀ a ∈ stationary J L, Q a = a
  linear : ∀ a ∈ stationary J L, ∀ b, Q (a*b) = a * Q b
  commute : ∀ g a, Q (G.regularL g a) = G.regularL g (Q a)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

def FieldProjection.asSplit {J : Subgroup (G.Point K)} {L : Submodule K G.lie}
    (q : FieldProjection J L) (s : G.Smooth) (e : B ≃ₐ[K] G.rightInvariants J)
    (he : ∀ g x, (e (X.act g x)).val = G.regularL g (e x).val) :
    SplitAlgebra X (stationaryAction s J L) := by
  let i := Subalgebra.inclusion (show stationary J L ≤ G.rightInvariants J from fun _ h => h.1)
  let j := e.symm.toAlgHom.comp i
  let P := (q.Q.comp ((G.rightInvariants J).val.toLinearMap.comp e.toLinearMap)).codRestrict
    (stationary J L).toSubmodule (fun x => q.maps _ (e x).property)
  have hj (y : stationary J L) : (e (j y)).val = y.val :=
    congrArg Subtype.val (e.apply_symm_apply (i y))
  have hP (x : B) : (P x).val = q.Q (e x).val := rfl
  refine ⟨j,P,fun y => Subtype.ext ?_,fun y x => Subtype.ext ?_,
    fun g y => e.injective (Subtype.ext ?_),fun g x => Subtype.ext ?_⟩
  · rw [hP,hj,q.fixes _ y.property]
  · rw [hP,map_mul,Subalgebra.coe_mul,hj,q.linear _ y.property,Subalgebra.coe_mul,hP]
  · rw [hj,stationary_act,he,hj]
  · rw [hP,he,q.commute,stationary_act,hP]

omit [IsAlgClosed K] in
theorem involution_kernel (s : G.Smooth) {n : G.Point K} (hn : n^2 = 1) (v : G.lie) :
    v ∈ ((G.involutionAction s).orbitDifferential (involutionEval n hn)).ker ↔ localAd n v = v := by
  rw [involutionDifferential_ker,LinearMap.mem_ker,LinearMap.add_apply,LinearMap.id_apply]
  exact ⟨fun h => add_left_cancel (h.trans (lie_add_self v).symm),
    fun h => by rw [h,lie_add_self]⟩

omit [IsAlgClosed K] in
theorem involution_invariant (s : G.Smooth) {n : G.Point K} (hn : n^2 = 1) (a : A) :
    a ∈ G.rightInvariants ((G.involutionAction s).stabilizer (involutionEval n hn)) ↔
      RightFixed n a := by
  have hn' : n * n = 1 := (pow_two _).symm.trans hn
  exact ⟨fun h g hg => h g ((mem_involution_stabilizer_iff s hn g).mpr
    ((centralizer_iff hn' g).mpr hg)),fun h g hg => h g ((centralizer_iff hn' g).mp
    ((mem_involution_stabilizer_iff s hn g).mp hg))⟩

variable {p : d.RootGroups}

def involutionProjection (s : G.Smooth) (hn : p.n^2 = 1) (hs : p.RootSpaces)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion) (hw : d.InvolutiveLongest)
    (himp : F.Implements p.n d.w₀.toLinearMap) :
    FieldProjection ((G.involutionAction s).stabilizer (involutionEval p.n hn))
      ((G.involutionAction s).orbitDifferential (involutionEval p.n hn)).ker := by
  let sep := G.separating_of_smooth s
  let D := toralDiagonal sep d p.n
  let S := model (G.involutionAction s) (involutionEval p.n hn)
  have he (a : A) (ha : a ∈ S) (i : toralFixed F p.n) :
      toralOp F p.n i a = 0 :=
    ha.2 i.val ((involution_kernel s hn _).mpr i.property.2)
  refine ⟨D.proj 0,fun a ha => ?_,fun a ha => ?_,fun a ha b => ?_,fun g a => ?_⟩
  · obtain ⟨hf,hk⟩ := proj_fixed sep hs hnod hrank hex hw himp ((involution_invariant s hn a).mp ha)
    exact ⟨(involution_invariant s hn _).mpr hf,fun v hv => hk v ((involution_kernel s hn v).mp hv)⟩
  · exact D.proj_same fun i => by rw [he a ha i,Pi.zero_apply,zero_smul]
  · have hm (i : toralFixed F p.n) (x : A) :
        toralOp F p.n i (a*x) = a * toralOp F p.n i x := by
      have hi : Cartier.field G i.val a = 0 := he _ ha i
      change Cartier.field G i.val (a*x) = _
      rw [Cartier.field_product,hi,mul_zero,add_zero]
      rfl
    exact (D.commute (LinearMap.mul K A a) hm 0 b).symm
  · exact (D.commute (G.regularL g) (fun i => Cartier.commute sep g i.val) 0 a).symm

def involutionSplit (red : G.Reductive) {hn : p.n^2 = 1}
    (h : (G.involutionAction red.smooth).OrbitBounds (involutionEval p.n hn)
      red.tateEvaluation.toAlgHom)
    (hs : p.RootSpaces) (hnod : d.NoDouble) (hrank : d.RootRank)
    (hex : d.Expansion) (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap) :
    SplitAlgebra (G.tateUntwist red.smooth)
      (modelAction (G.involutionAction red.smooth) (involutionEval p.n hn) red.smooth) :=
  (involutionProjection red.smooth hn hs hnod hrank hex hw himp).asSplit
    red.smooth (h.rootEquiv red.smooth)
    ((G.involutionAction red.smooth).orbitRoot_act _ red.tateEvaluation.toAlgHom red.smooth
      G.tateAction (G.tate_factors red.smooth) (G.evalT_rational red.smooth))

theorem tate_summand_good (red : G.Reductive)
    (r : SplitAlgebra (G.tateUntwist red.smooth) Y) (d : F.Data) :
    ∃ J : d.GoodFiltration Y, J.Rational (G.separating_of_smooth red.smooth) := by
  obtain ⟨e,_⟩ := (d.weights_and_degrees red).tate.height
  obtain ⟨u⟩ := (d.weights_and_degrees red).tate.upper
  obtain ⟨h,_⟩ := d.orbit_expansion red
  obtain ⟨J⟩ := r.retract.good (d.orderSectionData red) e (u.upper red) h
  exact ⟨J,J.rational _⟩

theorem tate_summand_strong (red : G.Reductive) [IsDomain C] [Algebra.FiniteType K C]
    (r : SplitAlgebra (G.tateUntwist red.smooth) Y) : StronglyFRegular C := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨e,_⟩ := (d.weights_and_degrees red).tate.height
  exact StronglyFRegular.of_affine K (r.strong (e.strong d red))

end
end PhaseTwo.DefectGood
