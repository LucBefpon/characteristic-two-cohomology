import PhaseTwo.ManuscriptEarlyLocalProducts
import PhaseTwo.ManuscriptEarlyLocalFull
import PhaseTwo.ManuscriptEarlyBarComparison

/-! # The full product arrows for the rank of ad y and the bar cohomology of G -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Slice
open CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep Germ Stabilization CharTwo.Local.Pairs MvPolynomial

variable {W J : Type} [AddCommGroup W] [Module K W] [Fintype J]
  [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {y : G.lie}
  {hy : G.rsq y = 0} {P : Law K W J}

abbrev rank (y : G.lie) := Module.finrank K (orbitImage y)

def mark (hy : G.rsq y = 0) : G.Cone →ₐ[K] K :=
  coneAt G.polyD (G.model.atVector y) (G.poly_zeroOf y hy).annihilates

def markH (hy : G.rsq y = 0) : G.H →ₐ[K] K := (mark hy).comp G.evalH

def base (P : Law K W J) : P.D.Cone →ₐ[K] K :=
  coneAt P.D (O K J) P.quadratic.origin.annihilates

def baseH (P : Law K W J) : P.D.H →ₐ[K] K :=
  P.D.descend (O K J) P.quadratic.origin.annihilates

abbrev Models (hy : G.rsq y = 0) (P : Law K W J) :=
  Products (D := G.polyD) (x := G.model.atVector y) (G.poly_zeroOf y hy).annihilates
    (P := P.D) P.quadratic.origin.annihilates (rank y)

omit [Fintype J] [CharP K 2] in
theorem base_eval (P : Law K W J) : (base P).comp P.D.eval = baseH P :=
  AlgHom.ext fun a => (point_eval _ P.quadratic.origin.annihilates a).symm

def barMap (m : Models hy P) :
    Arrow (markH hy) (Multiplicity.origin (K := K) (R := P.D.H) (baseH P) (rank y)) := by
  let h : (G.polyD.descend (G.model.atVector y) (G.poly_zeroOf y hy).annihilates).comp
      G.comparison.toAlgHom = markH hy := by
    apply AlgHom.ext
    intro a
    rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,markH,AlgHom.comp_apply,G.evalH_compare]
    obtain ⟨b,hb⟩ := G.polyD.cls_surjective (G.comparison a)
    rw [← hb]
    rfl
  exact (Arrow.iso G.comparison h).trans m.cohom

omit [Fintype J] in
theorem barMap_eval (m : Models hy P) (a : G.H) :
    m.cone.f (G.evalH a) =
      double (Fin (rank y)) P.D.Cone (mapAlgHom P.D.eval ((barMap m).f a)) :=
  m.evaluation (G.comparison a)

theorem proposition4_3 [IsAlgClosed K] (red : G.Reductive) (s : Data hy P) :
    Nonempty (Models hy P) := by
  let := G.finite_lie
  let b := Module.finBasis K (orbitImage y)
  obtain ⟨m,hu,h,hf⟩ := full b s red
  exact ⟨products _ _ m h hf (by rw [hu]; exact one_ne_zero)⟩

end Slice

end
end PhaseTwo.Manuscript.Local
