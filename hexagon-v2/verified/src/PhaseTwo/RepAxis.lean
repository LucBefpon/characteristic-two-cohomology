import PhaseTwo.RepSlotGood

/-!
# Partial-cell coordinates at even highest weights

For every root outside a face subsystem, fullness of the partial cell
gives a section restricting to the root parameter. Multiplication by the
normalized highest section doubles the inducing character without
changing this restriction.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.DefectGood _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J : Finset F.P}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    (u : Upper d J X) (e : Rows d J X)

theorem axis_section (red : G.Reductive) (p : d.OrdinaryData) (h : p.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing) (hj : OppositionStable d J)
    (a : outRoots d J) :
    ∃ i : face d J, ∃ f : d.nabla (i+i : face d J).val,
      ∀ t : K, f.val ((p.parameters.root a.val (outLift d J a).property).plus.u t) = t := by
  let := red.domain
  let U := partialCell J p h hc hj
  have hf : U.Full := partialCell_full J p h hr hc red.smooth hj
  obtain ⟨i,x,hx⟩ := hf.polynomial (MvPolynomial.X a)
  obtain ⟨y,hy⟩ := hf.highest i
  obtain ⟨f,_,hres⟩ := hx.mul hy
  rw [mul_one] at hres
  refine ⟨i,f,fun t => ?_⟩
  let z : ↥(outRoots d J) → K := Function.update 0 a t
  have he : MvPolynomial.aeval z
      (partialChart p.parameters J
        (faceAsFunction d J p.separates ((cartanFaceFamily d J).incl (i+i) f))) = t := by
    change MvPolynomial.aeval z (U.res (i+i) f) = _
    rw [hres,MvPolynomial.aeval_X]
    exact Function.update_self _ _ _
  rw [partialChart_at,faceAsFunction_incl] at he
  rwa [show z = _ from rfl,partialWord_update] at he


end PhaseTwo.Rep
