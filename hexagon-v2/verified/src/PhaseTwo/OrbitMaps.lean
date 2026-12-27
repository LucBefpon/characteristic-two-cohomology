import PhaseTwo.OrbitQuotient
import PhaseTwo.OrbitTangent

/-!
# The actual paired restriction maps

The cup algebra maps onto both algebras of infinitesimal invariants.
On the group side evaluation uses the multiplicative splitting. The
induced isomorphism is equivariant, and the same kernel is obtained
at every point of either orbit.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

abbrev lieAct (red : G.Reductive) (x : Null G) := closureAction red.smooth x.property

abbrev lieRing (red : G.Reductive) (x : Null G) := (lieAct red x).firstInvariants

abbrev groupRing (red : G.Reductive) (x : Null G) := (groupAction red x).firstInvariants

def cupL (red : G.Reductive) (x : Null G) : G.H →ₐ[K] lieRing red x :=
  restrictCup (cone_model red.smooth x.property).equiv

def cupG (red : G.Reductive) (x : Null G) : G.H →ₐ[K] groupRing red x :=
  ((groupRes red x).comp (G.evalT.comp ((splitting red).toAlgHom.comp G.barExt.toAlgHom))).codRestrict _
    (fun _ => Equivariant.on_first (group_model red x).equiv (G.evalT_invariant red.smooth _))

theorem cupL_apply (red : G.Reductive) (x : Null G) (v : G.H) :
    (cupL red x v).val = quotient x.property (G.evalH v) := rfl

theorem cupG_apply (red : G.Reductive) (x : Null G) (v : G.H) :
    (cupG red x v).val = groupRes red x (G.evalT (splitting red (G.barExt v))) := rfl

theorem cupL_surj (red : G.Reductive) (x : Null G) : Function.Surjective (cupL red x) := by
  intro a
  obtain ⟨b,hb,he⟩ := (cone_model red.smooth x.property).lifts red.smooth
    (cone_full red x) a.val a.property
  obtain ⟨v,hv⟩ := red.extEvaluation.surjective ⟨b,hb⟩
  obtain ⟨c,rfl⟩ := G.barExt.surjective v
  rw [red.extEvaluation_bar] at hv
  exact ⟨c,Subtype.ext ((congrArg (quotient x.property) (congrArg Subtype.val hv)).trans he)⟩

theorem cupG_surj (red : G.Reductive) (x : Null G) : Function.Surjective (cupG red x) := by
  intro a
  obtain ⟨b,hb,he⟩ := (group_model red x).lifts red.smooth
    (group_full red x (cone_full red x)) a.val a.property
  obtain ⟨t,ht⟩ := red.tateEvaluation.surjective ⟨b,hb⟩
  obtain ⟨v,rfl⟩ := (splitting red).surjective t
  obtain ⟨c,rfl⟩ := G.barExt.surjective v
  refine ⟨c,Subtype.ext ?_⟩
  rw [cupG_apply,evalT_eq_tateEvaluation red,ht]
  exact he

theorem cupL_zero (red : G.Reductive) (x : Null G) (v : G.H) :
    cupL red x v = 0 ↔ pull red x (G.evalH v) = 0 := by
  rw [← Subtype.val_inj,cupL_apply]
  exact (cone_model red.smooth x.property).ker (G.separating_of_smooth red.smooth) _

theorem cup_ker (red : G.Reductive) (x : Null G) (v : G.H) :
    cupL red x v = 0 ↔ cupG red x v = 0 := by
  rw [cupL_zero,← Subtype.val_inj,cupG_apply,Subalgebra.coe_zero,groupRes_zero,
    evalT_eq_tateEvaluation red,pull_pair,red.extEvaluation_bar]
  rfl

theorem cup_tr (red : G.Reductive) (x : Null G) (g : G.Point K) (v : G.H) :
    cupL red x v = 0 ↔ cupL red (tr x g) v = 0 := by
  rw [cupL_zero,cupL_zero,pull,pull,coneEval_translate red.smooth x.val x.property g
    (tr x g).property rfl,translate_pull (G.separating_of_smooth red.smooth)]
  have hi : Function.Injective (G.rightPull g) := by
    have hc (a : A) : G.rightPull g⁻¹ (G.rightPull g a) = a := by
      rw [← AlgHom.comp_apply,← rightPull_mul,inv_mul_cancel,rightPull_one,AlgHom.id_apply]
    exact Function.LeftInverse.injective hc
  rw [map_eq_zero_iff _ hi]

theorem cupL_equiv (red : G.Reductive) (x : Null G) :
    PointEquivariant G.cupAction (firstAction (lieAct red x) red.smooth) (cupL red x) := by
  intro g v
  apply Subtype.ext
  rw [cupL_apply]
  change _ = (lieRing red x).val ((firstAction (lieAct red x) red.smooth).act g _)
  rw [← Equivariant.on_act (first_equivariant (lieAct red x) red.smooth)]
  change _ = (lieAct red x).act g (quotient x.property (G.evalH v))
  rw [Equivariant.on_act (cone_model red.smooth x.property).equiv,
    Equivariant.on_act (G.evalH_rational red.smooth)]

theorem cupG_equiv (red : G.Reductive) (x : Null G) :
    PointEquivariant G.cupAction (firstAction (groupAction red x) red.smooth) (cupG red x) := by
  intro g v
  apply Subtype.ext
  rw [cupG_apply]
  change _ = (groupRing red x).val ((firstAction (groupAction red x) red.smooth).act g _)
  rw [← Equivariant.on_act (first_equivariant (groupAction red x) red.smooth)]
  change _ = (groupAction red x).act g (groupRes red x (G.evalT (splitting red (G.barExt v))))
  have h (v : G.FirstExt) :
      G.tateAction.act g (splitting red v) = splitting red (G.extAction.act g v) :=
    Equivariant.on_act (splitting_spec red).equivariant.1 _ _
  have hb : G.extAction.act g (G.barExt v) = G.barExt (G.cupAction.act g v) :=
    Equivariant.on_act G.bar_to_ext _ _
  rw [Equivariant.on_act (group_model red x).equiv,Equivariant.on_act (G.evalT_rational red.smooth),
    h,hb]

theorem paired_invariants (red : G.Reductive) (x : Null G) :
    ∃ e : lieRing red x ≃ₐ[K] groupRing red x,
      PointEquivariant (firstAction (lieAct red x) red.smooth)
        (firstAction (groupAction red x) red.smooth) e.toAlgHom ∧
      ∀ v, e (cupL red x v) = cupG red x v :=
  equivariant_quotients (cupL_surj red x) (cupG_surj red x) (cupL_equiv red x)
    (cupG_equiv red x) (cup_ker red x)

def lieU (red : G.Reductive) (x : Null G) :
    Untwist K G.H →ₐ[K] Untwist K (lieRing red x) := mapU (cupL red x)

def groupU (red : G.Reductive) (x : Null G) :
    Untwist K G.H →ₐ[K] Untwist K (groupRing red x) := mapU (cupG red x)

theorem lieU_equiv (red : G.Reductive) (x : Null G) :
    PointEquivariant (G.cupUntwist red.smooth) (firstUntwist (lieAct red x) red.smooth)
      (lieU red x) := restrictU_equivariant (cone_model red.smooth x.property).equiv

theorem groupU_equiv (red : G.Reductive) (x : Null G) :
    PointEquivariant (G.cupUntwist red.smooth) (firstUntwist (groupAction red x) red.smooth)
      (groupU red x) := by
  intro g v
  unfold AffineGroup.cupUntwist firstUntwist
  rw [AlgebraAction.untwist_act,AlgebraAction.untwist_act]
  exact congrArg (Untwist.of K _) (cupG_equiv red x g v.val)

theorem lieU_surj (red : G.Reductive) (x : Null G) : Function.Surjective (lieU red x) := by
  intro a
  obtain ⟨c,hc⟩ := cupL_surj red x a.val
  exact ⟨Untwist.of K _ c,congrArg (Untwist.of K _) hc⟩

theorem groupU_surj (red : G.Reductive) (x : Null G) : Function.Surjective (groupU red x) := by
  intro a
  obtain ⟨c,hc⟩ := cupG_surj red x a.val
  exact ⟨Untwist.of K _ c,congrArg (Untwist.of K _) hc⟩

theorem untwist_ker (red : G.Reductive) (x : Null G) (v : Untwist K G.H) :
    lieU red x v = 0 ↔ groupU red x v = 0 := cup_ker red x v.val

theorem untwist_tr (red : G.Reductive) (x : Null G) (g : G.Point K) (v : Untwist K G.H) :
    lieU red x v = 0 ↔ lieU red (tr x g) v = 0 := cup_tr red x g v.val

end
end PhaseTwo.Orbit
