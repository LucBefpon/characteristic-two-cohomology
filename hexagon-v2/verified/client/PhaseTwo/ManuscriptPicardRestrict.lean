import PhaseTwo.ManuscriptPicardRadial

/-!
# Detecting torus weights by restriction to the torus
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

open CharTwo.AffineGroup.OrbitRank CharTwo.AffineGroup.Cartier Module
open _root_.PhaseTwo.OrbitFieldGradedLocal

namespace Toral
variable [IsAlgClosed K] {f : R →ₐ[K] A} {i j : F.P} {a b : A}

def vanish (F : Y.Flag) : Submodule K A where
  carrier := {x | ∀ t, (F.T.τ t).eval x = 0}
  zero_mem' := fun t => map_zero _
  add_mem' := fun {_ _} ha hb t => by rw [map_add,ha,hb,zero_add]
  smul_mem' := fun c _ ha t => by rw [map_smul,ha,smul_zero]

theorem vanish_project (d : F.Data) (h : a ∈ vanish F) (i : F.P) :
    d.rightSplit.proj i a ∈ vanish F := by
  apply d.rightSplit.proj_mem _ h
  rintro _ ⟨u,rfl⟩ x hx t
  rw [← Y.regular_apply,Y.regular_right,Y.regular_apply,← map_mul]
  exact hx _

omit [IsAlgClosed K] in
theorem vanish_at_one (ha : a ∈ vanish F) : Y.ε a = 0 := by
  have he := ha (1 : TorusPoints K F.rank)
  rwa [map_one,Point.one_eval,Algebra.algebraMap_self_apply] at he

theorem agrees (d : F.Data) (i : F.P)
    (he : ∀ t, (F.T.τ t).eval a = (F.T.τ t).eval b) :
    Y.ε (d.rightSplit.proj i a) = Y.ε (d.rightSplit.proj i b) := by
  have h : a-b ∈ vanish F := fun t => by rw [map_sub,he,sub_self]
  have hx := vanish_at_one (vanish_project d h i)
  rwa [map_sub,map_sub,sub_eq_zero] at hx

theorem euler_agrees (l : lattice d f →ₗ[ℤ] ℤ) (r s : R)
    (he : ∀ t, (F.T.τ t).eval (f r) = (F.T.τ t).eval (f s)) :
    Y.ε (euler l r) = Y.ε (euler l s) := by
  have h : f r - f s ∈ vanish F := fun t => by rw [map_sub,he,sub_self]
  have hc : scale d (total l) (f r - f s) ∈ vanish F := by
    apply Submodule.sum_mem
    intro i _
    exact (vanish F).smul_mem _ (vanish_project d h i)
  have hx := vanish_at_one hc
  rw [map_sub,map_sub,sub_eq_zero] at hx
  exact hx

theorem restrict_nonzero (d : F.Data) (i : F.P)
    (h : ∀ t, (F.T.τ t).eval a = (character i t : K)) :
    d.rightSplit.proj i a ≠ 0 := by
  intro hz
  have ho : Y.ε a = 1 := by
    have he := h 1
    rwa [map_one,Point.one_eval,Algebra.algebraMap_self_apply,character_one,Units.val_one] at he
  apply one_ne_zero (α := K)
  rw [← ho,← d.rightSplit.sum_proj a,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases he : j = i
  · rw [he,hz,map_zero]
  obtain ⟨u,hu⟩ := Lattice.separate (K := K) he
  have ht : ∀ t, (F.T.τ t).eval (Y.regularR (F.T.τ u) a) =
      (F.T.τ t).eval ((character i u : K) • a) := by
    intro t
    rw [← Y.regular_apply,Y.regular_right,Y.regular_apply,← map_mul,h,map_smul,h,
      character_mul,Units.val_mul,smul_eq_mul,mul_comm]
  have h₀ := agrees d j ht
  have hp := d.rightSplit.torus_proj (show F.T.τ u ∈ F.T.τ.range from ⟨_,rfl⟩) j a
  change _ = F.T.χ j (F.T.τ u) • _ at hp
  rw [F.T.χ_apply] at hp
  rw [hp,map_smul,map_smul,map_smul] at h₀
  by_contra hn
  exact hu (Units.ext (smul_left_injective K hn h₀))

end Toral
end PhaseTwo.ManuscriptPicard
