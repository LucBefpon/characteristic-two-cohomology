import PhaseTwo.EtalePresentation
import CharTwo.VertexMatrixConeDerivative
import CharTwo.VertexSymmetricCone

/-! # Theorem 12.6, the restricted square scheme under an étale cover

Formal étaleness lifts tangent points uniquely over every test algebra.
The induced isomorphism on the symmetric algebras intertwines the
restricted differential and therefore also the original equation ideals.
-/
namespace PhaseTwo.ManuscriptLate.EtalePower
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.DualTest
open CharTwo.Symbol.Jets
set_option autoImplicit false
set_option maxHeartbeats 820000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {Y : AffineGroup K B} {π : Y.Hom G}

private theorem origin_nil (R : Type) [CommRing R] [Algebra K R] :
    IsNilpotent (RingHom.ker (DualTest.origin K R)) := by
  refine ⟨2,?_⟩
  rw [pow_two (RingHom.ker (DualTest.origin K R))]
  apply bot_unique
  apply Ideal.mul_le.mpr
  intro x hx y hy
  obtain ⟨p,rfl⟩ := cut_surjective (K := K) 2 x
  obtain ⟨q,rfl⟩ := cut_surjective (K := K) 2 y
  rw [RingHom.mem_ker,DualTest.origin_cut] at hx hy
  rw [Ideal.mem_bot,← map_mul,cut_zero_iff,pow_two]
  exact mul_dvd_mul (Polynomial.X_dvd_iff.mpr hx) (Polynomial.X_dvd_iff.mpr hy)

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

private theorem point_pull {R : Type} [CommRing R] [Algebra K R] (π : Y.Hom G)
    (p : Y.Q →ₐ[K] R) :
    (DualTest.point (Y.vector_derives p)).eval.comp π.pull =
      (DualTest.point (G.vector_derives (p.comp π.pullQ))).eval := by
  apply AlgHom.ext
  intro a
  change cut K 2 (Polynomial.C (algebraMap K R (Y.ε (π.pull a))) +
    Polynomial.X * Polynomial.C (Y.vector p (π.pull a))) =
    cut K 2 (Polynomial.C (algebraMap K R (G.ε a)) +
      Polynomial.X * Polynomial.C (G.vector (p.comp π.pullQ) a))
  rw [π.counit,π.vector_pull]
  rfl

theorem tangent_points (he : Etale.Certificate π.pull)
    (R : Type) [CommRing R] [Algebra K R] :
    Function.Bijective (fun p : Y.Q →ₐ[K] R => p.comp π.pullQ) := by
  have hs : Function.Surjective (DualTest.origin K R) :=
    fun r => ⟨DualTest.constant K R r,DualTest.origin_constant r⟩
  have hl (a : G.Q →ₐ[K] R) :
      ∃! f : B →ₐ[K] Trunc R 2, (DualTest.origin K R).comp f = (1 : Y.Point R).eval ∧
        f.comp π.pull = (DualTest.point (G.vector_derives a)).eval := by
    apply he.lifts hs (origin_nil R)
    change (Point.extend (DualTest.origin K R) (DualTest.point (G.vector_derives a))).eval =
      (π.point (1 : Y.Point R)).eval
    rw [point_origin,map_one]
  constructor
  · intro p q h
    change p.comp π.pullQ = q.comp π.pullQ at h
    obtain ⟨f,_,hu⟩ := hl (q.comp π.pullQ)
    have hp := hu (DualTest.point (Y.vector_derives p)).eval
      ⟨congrArg Point.eval (point_origin _),(point_pull π p).trans (by rw [h])⟩
    have hq := hu (DualTest.point (Y.vector_derives q)).eval
      ⟨congrArg Point.eval (point_origin _),point_pull π q⟩
    apply Y.vector_injective
    rw [← point_slope (Y.vector_derives p),← point_slope (Y.vector_derives q),hp,hq]
  intro a
  obtain ⟨f,⟨hf,hg⟩,_⟩ := hl a
  let v := (DualTest.slope K R).comp f.toLinearMap
  have hv : DerivesAt (1 : Y.Point R) v := by
    have h := slope_derives (⟨f⟩ : Y.Point (Trunc R 2))
    rw [show Point.extend (DualTest.origin K R) (⟨f⟩ : Y.Point (Trunc R 2)) = 1
      from Point.ext hf] at h
    exact h
  refine ⟨Y.ofVector v,G.vector_injective ?_⟩
  change G.vector ((Y.ofVector v).comp π.pullQ) = G.vector a
  rw [π.vector_pull,Y.vector_ofVector hv]
  change (DualTest.slope K R).comp (f.comp π.pull).toLinearMap = _
  rw [hg,point_slope]

theorem pullQ_bijective (he : Etale.Certificate π.pull) : Function.Bijective π.pullQ := by
  obtain ⟨s,hs⟩ := (tangent_points he G.Q).2 (AlgHom.id K G.Q)
  change s.comp π.pullQ = AlgHom.id K G.Q at hs
  have hr : π.pullQ.comp s = AlgHom.id K Y.Q := by
    apply (tangent_points he Y.Q).1
    change (π.pullQ.comp s).comp π.pullQ = (AlgHom.id K _).comp π.pullQ
    rw [AlgHom.comp_assoc,hs,AlgHom.comp_id,AlgHom.id_comp]
  exact ⟨Function.LeftInverse.injective (g := s) (fun x => DFunLike.congr_fun hs x),
    Function.RightInverse.surjective (g := s) (fun x => DFunLike.congr_fun hr x)⟩

def lieEquiv (he : Etale.Certificate π.pull) :
    (G.Q ⧸ G.polyD.equations) ≃ₐ[K] (Y.Q ⧸ Y.polyD.equations) :=
  let u : Local.ChainEquiv G.polyD Y.polyD :=
    ⟨AlgEquiv.ofBijective π.pullQ (pullQ_bijective he),π.pullQ_d⟩
  Ideal.quotientEquivAlg _ _ u.e u.equations.symm

theorem lie_reduced_iff (he : Etale.Certificate π.pull) :
    IsReduced (G.Q ⧸ G.polyD.equations) ↔ IsReduced (Y.Q ⧸ Y.polyD.equations) := by
  let e := lieEquiv he
  exact ⟨fun _ => isReduced_of_injective e.symm e.symm.injective,
    fun _ => isReduced_of_injective e e.injective⟩

end
end PhaseTwo.ManuscriptLate.EtalePower
