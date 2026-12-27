import PhaseTwo.ManuscriptEmbeddingModelSymmetric
import PhaseTwo.ManuscriptEmbeddingModelPolynomial

/-!
# Recover all functions in high degrees from linear coordinates
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {W M : Type} [CommRing W] [Algebra K W] [AddCommGroup M] [Module K M]
    (U : SymmetricModel K M W) (B : G.Representation M)

def homogeneous (u : M →ₗ[K] R) : W →ₐ[K] Polynomial R :=
  U.lift ((Polynomial.X : Polynomial R) • ((Polynomial.CAlgHom (R := K) (A := R)).toLinearMap.comp u))

theorem homogeneous_linear (u : M →ₗ[K] R) (m : M) :
    homogeneous U u (U.linear m) = Polynomial.C (u m) * Polynomial.X := by
  rw [homogeneous,SymmetricModel.lift_linear,LinearMap.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem homogeneous_unit (u : M →ₗ[K] R) {v : M} (hv : u v = 1) :
    homogeneous U u (U.linear v) = Polynomial.X := by
  rw [homogeneous_linear,hv,map_one,one_mul]

theorem homogeneous_surjective (u : M →ₗ[K] R) {v : M} (hv : u v = 1)
    (hg : Algebra.adjoin K (Set.range u) = ⊤) (z : R) :
    ∃ N : ℕ, ∀ m ≥ N, ∃ w : W, homogeneous U u w = Polynomial.C z * Polynomial.X ^ m := by
  let D := (homogeneous U u).range
  have hX : Polynomial.X ∈ D := ⟨_,homogeneous_unit U u hv⟩
  have hz : z ∈ Algebra.adjoin K (Set.range u) := by rw [hg];trivial
  change ∃ N : ℕ, ∀ m ≥ N, Polynomial.C z * Polynomial.X ^ m ∈ D
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    refine ⟨1,fun m hm => ?_⟩
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add,pow_one,← mul_assoc]
    exact D.mul_mem ⟨_,homogeneous_linear U u y⟩ (D.pow_mem hX r)
  | algebraMap r =>
    exact ⟨0,fun m _ => D.mul_mem (D.algebraMap_mem r) (D.pow_mem hX m)⟩
  | add x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨k,hk⟩ := hy
    exact ⟨n+k,fun m hm => by rw [map_add,add_mul];exact D.add_mem (hn m (by omega)) (hk m (by omega))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨k,hk⟩ := hy
    refine ⟨n+k,fun m hm => ?_⟩
    have he : m = n + (m-n) := by omega
    rw [map_mul,he,pow_add,mul_mul_mul_comm]
    exact D.mul_mem (hn n le_rfl) (hk (m-n) (by omega))

end
end PhaseTwo.ManuscriptEmbedding.Model
