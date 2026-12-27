import PhaseTwo.ManuscriptEarlyProjectiveDerivative
import CharTwo.VertexMatrixConeJets
import CharTwo.TangentPoints

/-! # Actual tangent vectors of projective matrices -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

open CharTwo.AffineGroup.DualTest CharTwo.Symbol.Jets

variable (K) [CharP K 2]

def infinitesimal (X : Mat K) : GL4 (Trunc K 2) where
  val := identityPlus X
  inv := identityPlus X
  val_inv := by rw [identityPlus_mul,CharTwo.twice K,identityPlus_zero]
  inv_val := by rw [identityPlus_mul,CharTwo.twice K,identityPlus_zero]

def arrow (X : Mat K) : (group K).Point (Trunc K 2) :=
  (points K _).symm (project (infinitesimal K X))

theorem arrow_entry (X : Mat K) (i j k l : I) :
    (arrow K X).eval (entry K i j k l) = identityPlus X i j * identityPlus X k l :=
  points_symm_eval K _ i j k l

theorem arrow_origin (X : Mat K) : Point.extend (origin K K) (arrow K X) = 1 := by
  apply Point.ext
  apply hom_ext
  intro i j k l
  have ho (i j : I) : origin K K (identityPlus X i j) = (1 : Mat K) i j :=
    congrArg (fun A : Mat K => A i j) (origin_identityPlus (K := K) X)
  rw [Point.extend_eval,arrow_entry,map_mul,ho,ho,Point.one_eval,counit,Algebra.algebraMap_self_apply]

def vector (X : Mat K) : (group K).lie :=
  ⟨Dual.ofLin _ ((slope K K).comp (arrow K X).eval.toLinearMap),by
    have h := slope_derives (arrow K X)
    rw [arrow_origin] at h
    exact h.specialize (LinearMap.id (R := K))⟩

theorem tangent_vector (X : Mat K) : tangent K (vector K X) = derivative K X := by
  ext ⟨i,l⟩ ⟨j,k⟩
  rw [tangent_apply,derivative_apply]
  change slope K K ((arrow K X).eval (entry K i j k l)) = _
  have ho (i j : I) : origin K K (identityPlus X i j) = (1 : Mat K) i j :=
    congrArg (fun A : Mat K => A i j) (origin_identityPlus (K := K) X)
  have hd (i j : I) : slope K K (identityPlus X i j) = X i j :=
    congrArg (fun A : Mat K => A i j) (slope_identityPlus (K := K) X)
  rw [arrow_entry,DualTest.slope_mul,ho,ho,hd,hd,add_comm,mul_comm _ (X i j)]

end
end PhaseTwo.Manuscript.Projective
