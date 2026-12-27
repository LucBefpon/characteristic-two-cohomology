import PhaseTwo.OrbitImage
import PhaseTwo.Splitting

/-!
# Pullbacks of paired orbits

These equalities hold on the group, before adjoining roots, including
when the orbit maps are inseparable. The lower bound on the pullback
therefore passes from a single Borel representative to both orbits.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

def atE (red : G.Reductive) (x : Null G) : G.Involutions →ₐ[K] K :=
  involutionEval (expPoint red x).val (expPoint red x).property

def groupPull (red : G.Reductive) (x : Null G) : G.Involutions →ₐ[K] A :=
  (G.involutionAction red.smooth).orbitAt (atE red x)

theorem groupPull_apply (red : G.Reductive) (x : Null G) (g : G.Point K)
    (b : G.Involutions) : g.eval (groupPull red x b) = atE red (tr x g) b := by
  rw [groupPull,orbitAt_eval]
  exact (DFunLike.congr_fun (involutionEval_translate red.smooth (expPoint red x).property
    (expPoint red (tr x g)).property g (expPoint_equivariant red g x).symm) b).symm

theorem pull_pair (red : G.Reductive) (x : Null G) (a : G.FirstExt) :
    groupPull red x (red.tateEvaluation (splitting red a)).val =
      pull red x (red.extEvaluation a).val := by
  apply G.separating_of_smooth red.smooth
  intro g
  rw [groupPull_apply,pull_apply,splitting_closed]
  exact expPoint_pullback_eq_splitting red (tr x g) a

theorem stabilizer_pair (red : G.Reductive) (x : Null G) :
    (G.involutionAction red.smooth).stabilizer (atE red x) =
      (G.coneAction red.smooth).stabilizer (coneEval x.val x.property) := by
  ext g
  rw [atE,mem_involution_stabilizer_iff,mem_cone_stabilizer_iff]
  exact stabilizer_expPoint_eq red x g

theorem group_full (red : G.Reductive) (x : Null G)
    (hc : Full (G.coneAction red.smooth) (coneEval x.val x.property)) :
    Full (G.involutionAction red.smooth) (atE red x) := by
  intro a ha
  rw [stabilizer_pair] at ha
  obtain ⟨b,hb,he⟩ := hc a ha
  obtain ⟨v,hv⟩ := red.extEvaluation.surjective ⟨b,hb⟩
  let t := red.tateEvaluation (splitting red v)
  refine ⟨t.val,t.property,(pull_pair red x v).trans ?_⟩
  rw [hv]
  exact he

theorem cone_full_of_covered (red : G.Reductive) {F : G.Flag} {d : F.Data} (x : Null G)
    (h : Covered red d x.property) :
    Full (G.coneAction red.smooth) (coneEval x.val x.property) := by
  obtain ⟨J,_,_,hs,row,_⟩ := h
  apply (cone_model red.smooth x.property).full_of_row red.smooth _ row
  intro a ha
  obtain ⟨v,hv⟩ := hs (Untwist.of K _ ⟨a,ha⟩)
  exact ⟨G.evalH v.val,G.evalH_invariant red.smooth v.val,
    congrArg (fun z : Untwist K (closureAction red.smooth x.property).firstInvariants =>
      z.val.val) hv⟩

theorem cone_full_of_move (red : G.Reductive) {F : G.Flag} {d : F.Data}
    (x : Null G) {g : G.Point K} (h : Covered red d (tr x g).property) :
    Full (G.coneAction red.smooth) (coneEval x.val x.property) := by
  apply Full.of_translate (G.separating_of_smooth red.smooth) (g := g)
  rw [← coneEval_translate red.smooth x.val x.property g (tr x g).property rfl]
  exact cone_full_of_covered red (tr x g) h

def groupIdeal (red : G.Reductive) (x : Null G) : Ideal G.Involutions :=
  ideal (G.involutionAction red.smooth) (atE red x)

abbrev GroupCoord (red : G.Reductive) (x : Null G) := G.Involutions ⧸ groupIdeal red x

def groupRes (red : G.Reductive) (x : Null G) : G.Involutions →ₐ[K] GroupCoord red x :=
  res (G.involutionAction red.smooth) (atE red x)

def groupAction (red : G.Reductive) (x : Null G) : G.AlgebraAction (GroupCoord red x) :=
  action (G.involutionAction red.smooth) (atE red x) (G.separating_of_smooth red.smooth)

def groupPoint (red : G.Reductive) (x : Null G) : GroupCoord red x →ₐ[K] K :=
  point (G.involutionAction red.smooth) (atE red x)

theorem group_model (red : G.Reductive) (x : Null G) :
    Model (G.involutionAction red.smooth) (atE red x)
      (groupAction red x) (groupPoint red x) (groupRes red x) :=
  model _ _ (G.separating_of_smooth red.smooth)

theorem groupIdeal_prime (red : G.Reductive) (x : Null G) : (groupIdeal red x).IsPrime := by
  let := red.domain
  exact RingHom.ker_isPrime (groupPull red x).toRingHom

theorem groupRes_zero (red : G.Reductive) (x : Null G) (b : G.Involutions) :
    groupRes red x b = 0 ↔ groupPull red x b = 0 := res_zero _ _ _

theorem stabilizer_close (red : G.Reductive) (x : Null G) :
    (groupAction red x).stabilizer (groupPoint red x) =
      (closureAction red.smooth x.property).stabilizer (atRep x.property) :=
  (group_model red x).stabilizer.trans
    ((stabilizer_pair red x).trans (cone_model red.smooth x.property).stabilizer.symm)

end
end PhaseTwo.Orbit
