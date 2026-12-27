import PhaseTwo.ToralOpen
import PhaseTwo.ResidualCocharProduct
import PhaseTwo.IntervalNested

/-! # Lifting kernel classes of the difference map modulo two -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K]
  [CommRing A] [Algebra K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Rigidity PhaseTwo.Residual
variable {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {hs : Function.Surjective π} 
open CharTwo.OrbitLattice Module
variable {B : Type} [CommRing B] [Algebra K B] {M : AffineGroup K B}
  {D : M.Flag} {dM : D.Data} {u : D.P ≃ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
  {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ}


variable {r q : ℕ}

def binaryMap (f : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice q) :
    (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2) :=
  ((LinearMap.toMatrix' f).map (Int.castRingHom (ZMod 2))).mulVecLin

theorem binaryMap_apply (f : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice q)
    (x : CharTwo.Lattice r) : binaryMap f (reduce x) = reduce (f x) := by
  rw [binaryMap,reduce_mulVec,Matrix.mulVecLin_apply,LinearMap.toMatrix'_mulVec]

theorem reduce_sub {I : Type} (x y : I → ℤ) : reduce (x-y) = reduce x - reduce y :=
  map_sub (reduceLinear I) x y

theorem reduce_add {I : Type} (x y : I → ℤ) : reduce (x+y) = reduce x + reduce y :=
  map_add (reduceLinear I) x y

structure Nested (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (ρ : F.P →ₗ[ℤ] D.P)
    (v : F.P ≃ₗ[ℤ] F.P) (u : D.P ≃ₗ[ℤ] D.P) : Prop where
  onto : Function.Surjective ρ
  injective : Function.Injective (ρ.prod π)
  restrict : ∀ a, ρ (v a) = u (ρ a)
  reverse : ∀ a, π (v a) = -π a
  involutive : Function.Involutive u

def onDifference (ρ : F.P →ₗ[ℤ] D.P) (v : F.P ≃ₗ[ℤ] F.P) :
    (LinearMap.range (diffMod2 v)) →ₗ[ZMod 2] (Fin D.rank → ZMod 2) :=
  (binaryMap ρ).comp (LinearMap.range (diffMod2 v)).subtype

theorem onDifference_range (h : Nested π ρ v u) :
    LinearMap.range (onDifference (D := D) ρ v) = LinearMap.range (diffMod2 u) := by
  apply le_antisymm
  · rintro _ ⟨⟨_,x,rfl⟩,rfl⟩
    obtain ⟨a,rfl⟩ := reduce_surjective x
    refine ⟨reduce (ρ a),?_⟩
    change _ = binaryMap ρ (diffMod2 v (reduce a))
    rw [diffMod2_reduce,diffMod2_reduce,binaryMap_apply,map_sub,h.restrict]
  rintro _ ⟨x,rfl⟩
  obtain ⟨b,rfl⟩ := reduce_surjective x
  obtain ⟨a,rfl⟩ := h.onto b
  refine ⟨⟨_,reduce a,rfl⟩,?_⟩
  change binaryMap ρ (diffMod2 v (reduce a)) = _
  rw [diffMod2_reduce,diffMod2_reduce,binaryMap_apply,map_sub,h.restrict]

theorem Nested.lift (h : Nested π ρ v u) {x : LinearMap.range (diffMod2 v)}
    (hx : x ∈ LinearMap.ker (onDifference (D := D) ρ v)) :
    ∃ a, u (ρ a) = ρ a ∧ reduce (a-v a) = x.val := by
  obtain ⟨_,b,rfl⟩ := x
  obtain ⟨b,rfl⟩ := reduce_surjective b
  change binaryMap ρ (diffMod2 v (reduce b)) = 0 at hx
  rw [diffMod2_reduce,binaryMap_apply,reduce_zero,map_sub,h.restrict] at hx
  obtain ⟨z,hz⟩ := hx
  have he : u z = -z := by
    have hh := congrArg u hz
    rw [map_sub,h.involutive,map_add] at hh
    funext i
    have h₁ := congrFun hz i
    have h₂ := congrFun hh i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply] at h₁ h₂ ⊢
    omega
  obtain ⟨a,rfl⟩ := h.onto z
  have ha : v a = -a := by
    apply h.injective
    change (ρ (v a),π (v a)) = (ρ (-a),π (-a))
    rw [h.restrict,h.reverse,map_neg,map_neg,he]
  refine ⟨b-a,?_,?_⟩
  · rw [map_sub,map_sub,he]
    conv_rhs => rw [sub_eq_iff_eq_add.mp hz]
    abel
  change reduce _ = diffMod2 v (reduce b)
  rw [diffMod2_reduce,map_sub,ha,show b-a-(v b- -a) = b-v b-(a+a) by abel,
    reduce_sub (b-v b), (reduce_zero _).mpr ⟨a,rfl⟩,sub_zero]

end
end PhaseTwo.Toral
