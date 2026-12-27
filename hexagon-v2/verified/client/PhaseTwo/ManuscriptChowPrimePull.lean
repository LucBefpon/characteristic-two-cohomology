import PhaseTwo.ManuscriptChowPrimeIso
import PhaseTwo.ManuscriptChowTranslate
import PhaseTwo.ManuscriptChowUnique

/-!
# The translated pullback on codimension-three prime cycles
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

open AffineGroup
variable {D : Type} [CommRing D] [Algebra F D] {G : AffineGroup F R}

theorem change_class {d d' : Bounds D} (h : d = d') (I : Ideal D) (g : d.bound I)
    (g' : d'.bound I) : changeBound (F := F) h (cl F d I g) = cl F d' I g' := by
  cases h
  rfl

variable [Algebra.FiniteType F R] [Algebra.FiniteType F D]

def OnPrimes (m : Motion F R D) (S : Paths F R) (ψ : PrimeChow F R →ₗ[ℤ] PrimeChow F D) :=
  ∀ P : Component F R, Usually S fun z =>
    ∃ h : (codimThree F D).bound (m.pulled P.val z),
      ψ ((rational F R).mkQ (Finsupp.single P 1)) =
        (rational F D).mkQ (fundamental F (m.pulled P.val z) h)

theorem transport_primes [IsDomain R] (hd : Motion.DimensionThree F D) (m : Motion F R D) (S : Paths F R) (hs : G.ε ∈ S.points)
    (h : codimThree F D = zeroBounds F D) (φ : CH3 F R →ₗ[ℤ] CH3 F D)
    (hn : φ ≠ 0) (hp : m.Pullback S ((changeBound h).toLinearMap.comp φ)) :
    ∃ ψ : PrimeChow F R →ₗ[ℤ] PrimeChow F D, ψ ≠ 0 ∧ ∀ T : Paths F R, G.ε ∈ T.points → OnPrimes m T ψ := by
  obtain ⟨e,he⟩ := prime_comparison F R
  obtain ⟨g,hg⟩ := prime_comparison F D
  let ψ := g.toLinearMap.comp (φ.comp e.symm.toLinearMap)
  have hψ (x) : ψ (e x) = g (φ x) := by simp only [ψ,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  refine ⟨ψ,fun hz => hn (LinearMap.ext fun x => g.injective ?_),fun T ht P => ?_⟩
  · rw [← hψ,hz,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  let v := cl F (codimThree F R) P.val (Or.inr P.property.2.le)
  have hv : e v = (rational F R).mkQ (Finsupp.single P 1) :=
    (he P.val (Or.inr P.property.2.le)).trans
      (congrArg (rational F R).mkQ (fundamental_prime F P))
  obtain ⟨χ,hχ⟩ := m.pullback T hd
  have hu := hχ.independent hd ht hs hp
  rw [hu] at hχ
  obtain ⟨s,hs,ha⟩ := hχ P.val (Or.inr P.property.2.le)
  refine ⟨s,hs,fun z hz hsz => ?_⟩
  obtain ⟨hm,hh⟩ := ha z hz hsz
  let J := m.pulled P.val z
  have hj : (codimThree F D).bound J := by rw [h];exact hm
  have hφ : φ v = cl F (codimThree F D) J hj := by
    apply (changeBound h).injective
    exact hh.symm.trans (change_class h J hj hm).symm
  exact ⟨hj,by rw [← hv,hψ,hφ];exact hg J hj⟩

end
end PhaseTwo.ManuscriptChow
