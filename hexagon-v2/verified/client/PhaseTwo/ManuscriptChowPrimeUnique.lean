import PhaseTwo.ManuscriptChowPrimePull

/-!
# Uniqueness from the inverse images of integral cycles under general translates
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
    [Algebra.FiniteType F R] [Algebra.FiniteType F D]

theorem OnPrimes.unique [IsDomain R] {m : Motion F R D} {S : Paths F R}
    {φ ψ : PrimeChow F R →ₗ[ℤ] PrimeChow F D} (h : OnPrimes m S φ) (g : OnPrimes m S ψ) :
    φ = ψ := by
  let q := (rational F R).mkQ
  have he : φ.comp q = ψ.comp q := by
    apply Finsupp.lhom_ext
    intro P n
    obtain ⟨z,_,⟨_,ha⟩,⟨_,hb⟩⟩ := ((h P).both (g P)).get
    rw [show Finsupp.single P n = n • Finsupp.single P (1 : ℤ) from by
        rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul]
    exact congrArg (n • ·) (ha.trans hb.symm)
  apply LinearMap.ext
  intro x
  obtain ⟨u,rfl⟩ := (rational F R).mkQ_surjective x
  exact LinearMap.congr_fun he u

def PrimeDetected (G : AffineGroup F R) (D : Type) [CommRing D] [Algebra F D]
    [Algebra.FiniteType F D] : Prop :=
  ∃ (ι : G.Involutions →ₐ[F] D) (φ : PrimeChow F R →ₗ[ℤ] PrimeChow F D),
    φ ≠ 0 ∧ (∃ S : Paths F R, G.ε ∈ S.points) ∧
    let m := right (G := G) ⟨ι.comp (Inversion.restrict G.σ)⟩
    ∀ S : Paths F R, G.ε ∈ S.points → OnPrimes m S φ ∧
      ∀ ψ, OnPrimes m S ψ → ψ = φ

theorem prime_detected [IsDomain R] (hd : Motion.DimensionThree F D)
    (h : Detected G D) : PrimeDetected G D := by
  obtain ⟨ι,h,S,φ,hs,hn,hp⟩ := h
  obtain ⟨ψ,hne,he⟩ := transport_primes hd _ S hs h φ hn hp
  exact ⟨ι,ψ,hne,⟨S,hs⟩,fun T ht => ⟨he T ht,fun _ hg => hg.unique (he T ht)⟩⟩

end
end PhaseTwo.ManuscriptChow
