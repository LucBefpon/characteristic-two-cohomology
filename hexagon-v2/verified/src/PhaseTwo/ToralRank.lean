import PhaseTwo.ToralLift

/-! # Dimension of the binary characters on the interchange coordinates -/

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


theorem swap_pair {r : ℕ} (x y : CharTwo.Lattice r) :
    Lattice.pair x y = Lattice.pair y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable (c : CocharacterForm F w π ρ)

def recordMap (v : F.P ≃ₗ[ℤ] F.P) : LinearMap.ker (onDifference (D := D) ρ v) →ₗ[ZMod 2]
    (Fin (a_w w) → ZMod 2) :=
  (binaryMap (torusDual c.A)).comp ((LinearMap.range (diffMod2 v)).subtype.comp
    (LinearMap.ker (onDifference (D := D) ρ v)).subtype)

theorem nested_even (h : Nested π ρ v u) {a : F.P} (ha : u (ρ a) = ρ a)
    (he : reduce (torusDual c.A (a-v a)) = 0) : reduce (a-v a) = 0 := by
  have h₁ : ρ (a-v a) = 0 := by rw [map_sub,h.restrict,ha,sub_self]
  have h₂ : π (a-v a) = π a + π a := by rw [map_sub,h.reverse,sub_neg_eq_add]
  obtain ⟨y,hy⟩ := (reduce_zero _).mp he
  have hp (z : F.Y) : 2 ∣ Lattice.pair (a-v a) z := by
    obtain ⟨⟨x,i,j⟩,rfl⟩ := c.equiv.surjective z
    rw [c.equiv_apply,pair_add,pair_add,dual_pair,dual_pair,h₁,zero_pair,h₂,
      add_pair,zero_add,swap_pair (a-v a),← dual_pair]
    rw [torusDual_apply] at hy
    rw [hy,pair_add]
    omega
  funext i
  change ((a-v a) i : ZMod 2) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat,← pair_unit (a-v a) i]
  exact hp _

theorem recordMap_injective (h : Nested π ρ v u) :
    Function.Injective (recordMap c v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,ha,he⟩ := h.lift x.property
  change binaryMap (torusDual c.A) x.val.val = 0 at hx
  rw [← he,binaryMap_apply] at hx
  exact Subtype.ext (Subtype.ext (he.symm.trans (nested_even c h ha hx)))

theorem recordMap_rank (h : Nested π ρ v u) :
    finrank (ZMod 2) (LinearMap.range (recordMap c v)) + a_w u = a_w v := by
  have he := LinearMap.finrank_range_add_finrank_ker (onDifference (D := D) ρ v)
  rw [onDifference_range h] at he
  rw [← (LinearEquiv.ofInjective _ (recordMap_injective c h)).finrank_eq,add_comm]
  exact he

theorem recordMap_rep (h : Nested π ρ v u) {x : Fin (a_w w) → ZMod 2}
    (hx : x ∈ LinearMap.range (recordMap c v)) :
    ∃ a, u (ρ a) = ρ a ∧ reduce (torusDual c.A (a-v a)) = x := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨a,ha,he⟩ := h.lift z.property
  refine ⟨a,ha,?_⟩
  change _ = binaryMap (torusDual c.A) z.val.val
  rw [← he,binaryMap_apply]

end
end PhaseTwo.Toral
