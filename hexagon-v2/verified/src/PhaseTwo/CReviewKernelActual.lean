import PhaseTwo.CReviewKernelTransport

/-!
# Evaluation and the genuine restrictions of infinitesimal invariants
-/

noncomputable section
namespace PhaseTwo.CReview.Kernel

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Symbol
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep LeviCheck
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

universe u
variable {K A B C : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J L : Finset F.P}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {f : B →ₐ[K] C}
    {P : d.Λ → Prop} {T U : Submodule K B}


open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.TangentAndRees

variable [CharP K 2] [Algebra.FiniteType K A] {red : G.Reductive} {x y : Null G}

def untwistEquiv (e : B ≃ₐ[K] C) : Untwist K B ≃ₐ[K] Untwist K C :=
  AlgEquiv.ofBijective (mapU e.toAlgHom)
    ((Untwist.of K C).bijective.comp (e.bijective.comp (Untwist.of K B).symm.bijective))

def lieEval (red : G.Reductive) :
    Untwist K G.H ≃ₐ[K] Untwist K (G.coneAction red.smooth).firstInvariants :=
  untwistEquiv (G.barExt.trans red.extEvaluation)

def groupEval (red : G.Reductive) :
    Untwist K G.H ≃ₐ[K] Untwist K (G.involutionAction red.smooth).firstInvariants :=
  untwistEquiv ((G.barExt.trans (splitting red)).trans red.tateEvaluation)

def lieMap (red : G.Reductive) (x : Null G) :
    Untwist K (G.coneAction red.smooth).firstInvariants →ₐ[K] Untwist K (lieRing red x) :=
  mapU (((quotient x.property).comp (G.coneAction red.smooth).firstInvariants.val).codRestrict _
    (fun a => Equivariant.on_first (cone_model red.smooth x.property).equiv a.property))

def groupMap (red : G.Reductive) (x : Null G) :
    Untwist K (G.involutionAction red.smooth).firstInvariants →ₐ[K] Untwist K (groupRing red x) :=
  mapU (((groupRes red x).comp (G.involutionAction red.smooth).firstInvariants.val).codRestrict _
    (fun a => Equivariant.on_first (group_model red x).equiv a.property))

theorem lie_eval_map (red : G.Reductive) (x : Null G) (a : Untwist K G.H) :
    lieMap red x (lieEval red a) = lieU red x a := by
  apply (Untwist.of K _).symm.injective
  apply Subtype.ext
  change quotient x.property (red.extEvaluation (G.barExt a.val)).val = quotient x.property (G.evalH a.val)
  rw [red.extEvaluation_bar]
  rfl

theorem group_eval_map (red : G.Reductive) (x : Null G) (a : Untwist K G.H) :
    groupMap red x (groupEval red a) = groupU red x a := rfl

theorem lie_eval_equiv (red : G.Reductive) :
    PointEquivariant (G.cupUntwist red.smooth)
      (firstUntwist (G.coneAction red.smooth) red.smooth) (lieEval red).toAlgHom := by
  intro g x
  unfold AffineGroup.cupUntwist firstUntwist
  rw [AlgebraAction.untwist_act,AlgebraAction.untwist_act]
  apply (Untwist.of K _).symm.injective
  apply Subtype.ext
  change (red.extEvaluation (G.barExt (G.cupAction.act g x.val))).val =
    (G.coneAction red.smooth).firstInvariants.val
      ((firstAction (G.coneAction red.smooth) red.smooth).act g
        (red.extEvaluation (G.barExt x.val)))
  rw [← Equivariant.on_act (first_equivariant _ _),red.extEvaluation_bar,red.extEvaluation_bar]
  exact (Equivariant.on_act (G.evalH_rational red.smooth) g x.val).symm

theorem group_eval_equiv (red : G.Reductive) :
    PointEquivariant (G.cupUntwist red.smooth)
      (firstUntwist (G.involutionAction red.smooth) red.smooth) (groupEval red).toAlgHom := by
  intro g x
  unfold AffineGroup.cupUntwist firstUntwist
  rw [AlgebraAction.untwist_act,AlgebraAction.untwist_act]
  apply (Untwist.of K _).symm.injective
  apply Subtype.ext
  change G.evalT (splitting red (G.barExt (G.cupAction.act g x.val))) =
    (G.involutionAction red.smooth).firstInvariants.val
      ((firstAction (G.involutionAction red.smooth) red.smooth).act g
        (red.tateEvaluation (splitting red (G.barExt x.val))))
  rw [← Equivariant.on_act (first_equivariant _ _)]
  change _ = (G.involutionAction red.smooth).act g (G.evalT (splitting red (G.barExt x.val)))
  have hh (v : G.FirstExt) :
      G.tateAction.act g (splitting red v) = splitting red (G.extAction.act g v) :=
    Equivariant.on_act (splitting_spec red).equivariant.1 _ _
  have hb : G.extAction.act g (G.barExt x.val) = G.barExt (G.cupAction.act g x.val) :=
    Equivariant.on_act G.bar_to_ext _ _
  rw [Equivariant.on_act (G.evalT_rational red.smooth),hh,hb]

end PhaseTwo.CReview.Kernel
end
