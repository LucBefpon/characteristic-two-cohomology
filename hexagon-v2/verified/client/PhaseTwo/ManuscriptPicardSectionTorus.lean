import PhaseTwo.ManuscriptPicardSectionCircuit
import CharTwo.SymbolTorusRank

/-! # Coroot directions through the ordered product -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

variable [Infinite K]

def axis (D : System d) (i : Fin F.rank) : G.lie := F.T.cocharacterTangent (d.coroot (D.α i))

theorem toral (D : System d) (i : Fin F.rank) : axis D i ∈ subgroupLie F.T.τ.range :=
  (F.T.cocharacter_velocity (d.coroot (D.α i))).choose_spec.toral

theorem pairs (D : System d) (i : Fin F.rank) (a : F.P) :
    F.T.dChar a (axis D i) = (D.pairingAt a i : K) :=
  (F.T.cocharacter_velocity (d.coroot (D.α i))).choose_spec.pairing a

theorem axes (D : System d) (hv : v ∈ subgroupLie F.T.τ.range) :
    ∑ i, F.T.dChar (D.ω i) v • axis D i = v := by
  apply sub_eq_zero.mp
  apply F.T.dChar_detect ((subgroupLie F.T.τ.range).sub_mem (Submodule.sum_mem _
    (fun i _ => Submodule.smul_mem _ _ (toral D i))) hv)
  intro a
  rw [map_sub,map_sum,sub_eq_zero]
  have h := congrArg (F.T.differentialAt v hv) (D.basis a)
  simp only [map_sum,map_zsmul] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  rw [map_smul,smul_eq_mul,pairs,mul_comm,zsmul_eq_mul]
  rfl

theorem reflect (g : Geometry d) (D : System d) (i : Fin F.rank) (hv : v ∈ subgroupLie F.T.τ.range) :
    localAd (D.pin i).n v = v - F.T.dChar (D.α i) v • axis D i := by
  have hi := (D.pin i).implements.inv_of_involution (reflection_twice (D.simple i))
  have ht : localAd (D.pin i).n v ∈ subgroupLie F.T.τ.range := by
    apply g.central
    have he := (D.pin i).implements.adjoint (F.T.tangent_weight_zero hv)
    rwa [map_zero] at he
  let S := subgroupLie F.T.τ.range
  apply sub_eq_zero.mp
  apply F.T.dChar_detect (S.sub_mem ht (S.sub_mem hv (S.smul_mem _ (toral D i))))
  intro a
  have he : F.T.dChar a (localAd (D.pin i).n v) =
      F.T.dChar (d.rootReflection (D.α i) a) v := by
    apply Eq.symm
    apply F.T.dChar_eq hv _ (z := (conjugate (D.pin i).n⁻¹).pull (F.T.charLift a))
    intro t
    obtain ⟨u,hu,he⟩ := hi t
    rw [localAd_pull]
    rw [inv_inv] at hu
    rw [hu,F.T.charLift_eval]
    exact congrArg Units.val (he a).symm
  rw [map_sub,sub_eq_zero,he,map_sub,map_smul,pairs,smul_eq_mul,mul_comm _ (↑(D.pairingAt a i):K)]
  change F.T.differentialAt v hv (d.rootReflection (D.α i) a) = _
  rw [reflection_apply,map_sub,map_zsmul,zsmul_eq_mul]
  rfl

variable [Algebra.FiniteType K A]

theorem remove_positive (g : Geometry d) (t : Test D z f) (h : u ++ l = order F.rank)
    (q : F.Parameter (D.α i)) (c : K) (hv : v ∈ subgroupLie F.T.τ.range) :
    stage D z f u (localAd (q.u c) v) = stage D z f u v := by
  let := finiteLie G
  obtain ⟨w,hw⟩ := jetSurjective G (stage D z f u)
  have he : q.series v w = C ((q.series v w).coeff 0) := by
    ext n
    rw [coeff_C]
    split
    · subst n;rfl
    rename_i hn
    by_contra hne
    have hs : Seen F (stage D z f u) (0 + (n:ℤ) • D.α i) := by
      rw [←hw]
      exact ⟨_,coefficient q (F.T.tangent_weight_zero hv) n,hne⟩
    apply positive_stage g t h (hs.positive g _) hs
    rw [zero_add,height,Lattice.smul_pair]
    exact mul_pos (by omega) (D.positive i)
  have hz : (q.series v w).eval (-c) = (q.series v w).eval 0 := by rw [he,eval_C,eval_C]
  rw [series_value,series_value,neg_neg,neg_zero,q.zero,localAd_one] at hz
  rw [←hw]
  exact hz

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
