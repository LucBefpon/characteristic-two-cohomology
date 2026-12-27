import PhaseTwo.ManuscriptPicardSectionTorus

/-! # A covector annihilating the conjugacy and section directions is zero -/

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

structure FullTest (D : System d) (z : Fin F.rank → K) (f : G.lie →ₗ[K] K) : Prop
    extends Test D z f where
  torus : ∀ (u : List (Fin F.rank)) i l, u ++ i :: l = order F.rank →
    stage D z f (u ++ [i]) (axis D i) = 0

variable [Algebra.FiniteType K A]

theorem torus_step (g : Geometry d) (t : FullTest D z f) (h : u ++ i :: l = order F.rank)
    (hv : v ∈ subgroupLie F.T.τ.range) :
    stage D z f (u ++ [i]) v =
      stage D z f u v - F.T.dChar (D.α i) v * stage D z f u (axis D i) := by
  have ht : localAd (D.pin i).n v ∈ subgroupLie F.T.τ.range := by
    apply g.central
    have he := (D.pin i).implements.adjoint (F.T.tangent_weight_zero hv)
    rwa [map_zero] at he
  rw [next,remove_positive g t.toTest h _ _ ht,reflect g D i hv,map_sub,map_smul,smul_eq_mul]

theorem axis_zero (g : Geometry d) (t : FullTest D z f) (h : u ++ i :: l = order F.rank) :
    stage D z f u (axis D i) = 0 := by
  have he := t.torus _ _ _ h
  have hp : D.pairingAt (D.α i) i = 2 :=
    (d.reflection (D.α i) (mem_simpleRoots.mp (D.simple i)).1).1
  rw [torus_step g t h (toral D i),pairs,hp,Int.cast_ofNat,two_mul,←sub_sub,sub_self,
    zero_sub,neg_eq_zero] at he
  exact he

theorem constant_torus (g : Geometry d) (t : FullTest D z f) (h : u ++ l = order F.rank)
    (hv : v ∈ subgroupLie F.T.τ.range) : stage D z f u v = f v := by
  induction l generalizing u with
  | nil =>
    rw [List.append_nil] at h
    rw [h,t.fixed]
  | cons i l ih =>
    have hh := ih (u := u ++ [i]) (by simpa only [List.append_assoc,List.singleton_append])
    rwa [torus_step g t h hv,axis_zero g t h,mul_zero,sub_zero] at hh

theorem zero (g : Geometry d) (t : FullTest D z f) : f = 0 := by
  apply silent g t.toTest
  rintro ⟨v,hv,hn⟩
  apply hn
  rw [← axes D (g.central _ hv),map_sum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨u,l,he⟩ := List.append_of_mem (show i ∈ order F.rank by simp [order])
  rw [map_smul,← constant_torus g t he.symm (toral D i),axis_zero g t he.symm,smul_zero]

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
