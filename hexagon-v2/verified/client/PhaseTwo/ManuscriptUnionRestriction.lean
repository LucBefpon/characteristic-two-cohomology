import PhaseTwo.ManuscriptUnionHighest

/-!
# Restriction on the untwisted algebras of reduced invariant subsets

The source is identified with the cup algebra by evaluation in the Lie
case and by the splitting and evaluation in the group case. The two
maps below are restrictions of regular functions. The kernels are
intersections of the corresponding kernels on orbit closures.
-/
namespace PhaseTwo.ManuscriptUnion
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.TangentAndRees
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.ManuscriptOrbit
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 1100000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {I : Ideal B} {Y : G.AlgebraAction (B ⧸ I)}

structure Evaluation (red : G.Reductive) (X : G.AlgebraAction B) where
  equiv : G.H ≃ₐ[K] X.firstInvariants
  translate : ∀ (g : G.Point K) a, (equiv (G.cupAction.act g a)).val = X.act g (equiv a).val

def lieEvaluation (red : G.Reductive) : Evaluation red (G.coneAction red.smooth) where
  equiv := G.barExt.trans red.extEvaluation
  translate g a := by
    simp only [AlgEquiv.trans_apply,red.extEvaluation_bar]
    exact (Equivariant.on_act (G.evalH_rational red.smooth) g a).symm

def groupEvaluation (red : G.Reductive) : Evaluation red (G.involutionAction red.smooth) where
  equiv := (G.barExt.trans (splitting red)).trans red.tateEvaluation
  translate g a := by
    change G.evalT (splitting red (G.barExt (G.cupAction.act g a))) =
      (G.involutionAction red.smooth).act g (G.evalT (splitting red (G.barExt a)))
    have h (v : G.FirstExt) :
        G.tateAction.act g (splitting red v) = splitting red (G.extAction.act g v) :=
      Equivariant.on_act (splitting_spec red).equivariant.1 _ _
    have hb : G.extAction.act g (G.barExt a) = G.barExt (G.cupAction.act g a) :=
      Equivariant.on_act G.bar_to_ext _ _
    rw [Equivariant.on_act (G.evalT_rational red.smooth),h,hb]

variable {red : G.Reductive}
    (e : Evaluation red X) (he : X.Equivariant Y (Ideal.Quotient.mkₐ K I))

def quotientMap : X.firstInvariants →ₐ[K] Y.firstInvariants :=
  ((Ideal.Quotient.mkₐ K I).comp X.firstInvariants.val).codRestrict _
    (fun a => Equivariant.on_first he a.property)

def row : Untwist K G.H →ₐ[K] Untwist K Y.firstInvariants :=
  mapU ((quotientMap he).comp e.equiv.toAlgHom)

omit [IsAlgClosed K] in
theorem row_zero (v : Untwist K G.H) :
    row e he v = 0 ↔ (e.equiv v.val).val ∈ I := by
  change quotientMap he (e.equiv v.val) = 0 ↔ _
  rw [← Subtype.val_inj]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem row_equivariant : PointEquivariant (G.cupUntwist red.smooth)
    (firstUntwist Y red.smooth) (row e he) := by
  intro g v
  unfold AffineGroup.cupUntwist firstUntwist
  rw [AlgebraAction.untwist_act,AlgebraAction.untwist_act]
  apply congrArg (Untwist.of K _)
  apply Subtype.ext
  change Ideal.Quotient.mkₐ K I (e.equiv (G.cupAction.act g v.val)).val =
    Y.firstInvariants.val ((firstAction Y red.smooth).act g (quotientMap he (e.equiv v.val)))
  rw [← Equivariant.on_act (first_equivariant Y red.smooth)]
  change _ = Y.act g (Ideal.Quotient.mkₐ K I (e.equiv v.val).val)
  rw [Equivariant.on_act he,e.translate]

omit [IsAlgClosed K] in
theorem row_surj (hs : X.lieInvariants.map (Ideal.Quotient.mkₐ K I) = Y.lieInvariants) :
    Function.Surjective (row e he) := by
  rw [← X.first_eq_lie,← Y.first_eq_lie] at hs
  intro v
  have hv := hs.ge v.val.property
  obtain ⟨b,hb,h⟩ := Subalgebra.mem_map.mp hv
  obtain ⟨a,ha⟩ := e.equiv.surjective ⟨b,hb⟩
  refine ⟨Untwist.of K _ a,?_⟩
  change quotientMap he (e.equiv a) = v.val
  rw [ha]
  exact Subtype.ext h

theorem detected {J : Ideal G.Cone}
    (hJ : J.IsRadical) (hj : ∀ g : G.Point K, ∀ a ∈ J, (G.coneAction red.smooth).act g a ∈ J)
    (hk : ∀ a, (e.equiv a).val ∈ I ↔ G.evalH a ∈ J) (b : Untwist K G.H) :
    row e he b = 0 ↔ ∀ x : Null G, J ≤ coneIdeal x → lieU red x b = 0 := by
  rw [row_zero,hk]
  conv_lhs => rw [cone_inter red hJ hj]
  simp only [Submodule.mem_iInf,lie_zero]

theorem restriction_of_common {u : d.UpperIso (G.cupUntwist red.smooth)}
    (hc : Common red u) (hI : I.IsRadical)
    (hs : X.lieInvariants.map (Ideal.Quotient.mkₐ K I) = Y.lieInvariants)
    {J : Ideal G.Cone} (hJ : J.IsRadical)
    (hj : ∀ g : G.Point K, ∀ a ∈ J, (G.coneAction red.smooth).act g a ∈ J)
    (hk : ∀ a, (e.equiv a).val ∈ I ↔ G.evalH a ∈ J)
    (v : d.HeightIso (G.cupUntwist red.smooth)) :
    RestrictionResult d (G.cupUntwist red.smooth) (firstUntwist Y red.smooth) u v (row e he) := by
  let := (Ideal.isRadical_iff_quotient_reduced I).mp hI
  let : IsReduced (Untwist K Y.firstInvariants) :=
    isReduced_of_injective Y.firstInvariants.val Subtype.val_injective
  exact prop_restriction_general red u v (row_equivariant e he)
    (lift red hc (row_surj e he hs) (row_equivariant e he) (detected e he hJ hj hk))

theorem cone_restriction (red : G.Reductive) {u : d.UpperIso (G.cupUntwist red.smooth)}
    (hc : Common red u) (v : d.HeightIso (G.cupUntwist red.smooth)) {J : Ideal G.Cone}
    (hJ : J.IsRadical) (hj : ∀ g : G.Point K, ∀ a ∈ J, (G.coneAction red.smooth).act g a ∈ J)
    {Z : G.AlgebraAction (G.Cone ⧸ J)}
    (hz : (G.coneAction red.smooth).Equivariant Z (Ideal.Quotient.mkₐ K J)) :
    RestrictionResult d (G.cupUntwist red.smooth) (firstUntwist Z red.smooth)
      u v (row (lieEvaluation red) hz) := by
  refine restriction_of_common (lieEvaluation red) hz hc hJ
    (((restriction red).1 J hJ hj).2 Z hz) hJ hj ?_ v
  intro a
  change (red.extEvaluation (G.barExt a)).val ∈ J ↔ G.evalH a ∈ J
  rw [red.extEvaluation_bar]
  rfl

theorem group_restriction (red : G.Reductive) {u : d.UpperIso (G.cupUntwist red.smooth)}
    (hc : Common red u) (v : d.HeightIso (G.cupUntwist red.smooth)) {L : Ideal G.Involutions}
    (hL : L.IsRadical) (hl : ∀ g : G.Point K, ∀ a ∈ L, (G.involutionAction red.smooth).act g a ∈ L)
    {Z : G.AlgebraAction (G.Involutions ⧸ L)}
    (hz : (G.involutionAction red.smooth).Equivariant Z (Ideal.Quotient.mkₐ K L)) :
    RestrictionResult d (G.cupUntwist red.smooth) (firstUntwist Z red.smooth)
      u v (row (groupEvaluation red) hz) := by
  have hg (g : G.Point K) : L.comap (actI g).toRingHom = L := by
    ext a
    rw [Ideal.mem_comap]
    change actI g a ∈ L ↔ a ∈ L
    rw [← G.involution_act red.smooth]
    refine ⟨fun ha => ?_,hl g a⟩
    have h := hl g⁻¹ _ ha
    rwa [← AlgHom.comp_apply,← AlgebraAction.act_mul,inv_mul_cancel,AlgebraAction.act_one,
      AlgHom.id_apply] at h
  refine restriction_of_common (groupEvaluation red) hz hc hL (((restriction red).2 L hL hl).2 Z hz)
    (psiIdeal_isRadical red (splitting red) hL) ?_ ?_ v
  · intro g a ha
    rw [G.cone_act]
    exact (show a ∈ (psiIdeal red (splitting red) L).comap (actN g).toRingHom from
      (psiIdeal_G_stable red (splitting_spec red).equivariant hg g).symm ▸ ha)
  intro a
  have he : evalExt red (G.barExt a) = G.evalH a := by
    rw [evalExt_apply,red.extEvaluation_bar]
    rfl
  rw [← he]
  change G.evalT (splitting red (G.barExt a)) ∈ L ↔
    G.barExt a ∈ (psiIdeal red (splitting red) L).comap (evalExt red).toRingHom
  rw [psiIdeal_comap_evalExt red _ hL]
  rfl

end
end PhaseTwo.ManuscriptUnion
