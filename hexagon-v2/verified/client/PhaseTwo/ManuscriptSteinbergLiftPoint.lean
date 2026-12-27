import PhaseTwo.ManuscriptSteinbergSpecialization

/-! # Specializing finitely many bounded functions to the original field -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol CharTwo.Projective
namespace Flags
variable {T : G.Torus r} {η : Lattice r} {π : CharTwo.Symbol.Action K (G.Point K) M}
  {D : Set M} {H J : Subgroup (G.Point K)}

open Polynomial
variable {L : Type} [Field L] [Algebra K L]

theorem specialize [IsAlgClosed K] [Algebra.FiniteType K R]
    (x : A →ₐ[K] K) (f : A →ₐ[K] R) (j : R →ₐ[K] L)
    (V : ValuationSubring L) (hr : ∀ b, j b ∈ V)
    (hx : ∀ a, x a = 0 → j (f a) ∈ V.nonunits) :
    ∃ b : R →ₐ[K] K, (∀ a, b (f a) = x a) ∧ ∀ z, j z = 1 → b z = 1 := by
  let s := j.toRingHom.codRestrict V.toSubring hr
  let I := (IsLocalRing.maximalIdeal V).comap s
  have hi : I ≠ ⊤ := Ideal.IsPrime.ne_top (inferInstance : I.IsPrime)
  obtain ⟨J,hJ,hle⟩ := Ideal.exists_le_maximal I hi
  obtain ⟨b,hb⟩ := Vertex.maximal_character K J
  have hz (z : R) (h : j z ∈ V.nonunits) : b z = 0 := by
    change z ∈ RingHom.ker b
    rw [hb]
    exact hle ((V.coe_mem_nonunits_iff (a := s z)).mp h)
  refine ⟨b,fun a => ?_,fun z he => ?_⟩
  · have he := hz _ (hx (a - algebraMap K A (x a))
      (by rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]))
    rwa [map_sub,AlgHom.commutes,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,
      sub_eq_zero] at he
  have hh := hz (z-1) (V.mem_nonunits_iff_or.mpr (.inl (by rw [map_sub,he,map_one,sub_self])))
  rwa [map_sub,map_one,sub_eq_zero] at hh

def evaluate (w : ι → M) : pol K M →ₐ[K] (ι → K) where
  toFun f i := f.val (w i)
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def read (w : ι → M) (j : (ι → K) →ₐ[K] L) : (M →ₗ[K] K) →ₗ[K] L :=
  j.toLinearMap.comp ((evaluate w).toLinearMap.comp coords)

theorem read_nonzero [Module.Finite K M] (w : ι → M) (hw : ∀ i, w i ≠ 0)
    (j : (ι → K) →ₐ[K] L) : ∃ e, read w j e ≠ 0 := by
  let b := Module.finBasis K M
  choose e he using fun i => Module.Projective.exists_dual_eq_one K (hw i)
  have h : ∑ k, (fun i => e i (b k)) * evaluate w (coord (b.coord k)) = (1 : ι → K) := by
    funext i
    rw [Finset.sum_apply]
    change ∑ k, e i (b k) * b.coord k (w i) = 1
    conv_rhs => rw [← he i,← b.sum_repr (w i),map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul,mul_comm];rfl
  by_contra! hn
  have hh := congrArg j h
  rw [map_sum,map_one,Finset.sum_eq_zero] at hh
  · exact zero_ne_one hh
  intro k _
  rw [map_mul,show j (evaluate w (coord (b.coord k))) = 0 from hn (b.coord k),mul_zero]


end Flags

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
