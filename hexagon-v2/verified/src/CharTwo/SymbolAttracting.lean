import CharTwo.SymbolRankOneSeparate
import CharTwo.SymbolParametricSpace
import CharTwo.SymbolOppositeLimits

/-!
# The attracting subgroups and the neutral rank-one factors

The positive and negative contracting sets are groups, containing
the corresponding parameter lines. The torus and both lines of
the isolated root are fixed by the chosen cocharacter.
-/
namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {a : F.P} {η : F.Y} {x y : G.Point K}

theorem HasLimit.contracts (h : F.HasLimit η x 1) : F.Contracts η x := by
  intro b
  have he := h b
  rwa [Point.one_eval,Algebra.algebraMap_self_apply] at he

def attracting (F : G.Flag) (η : F.Y) : Subgroup (G.Point K) where
  toSubmonoid := F.contracting η
  inv_mem' {x} hx := by
    change F.Contracts η x at hx
    have he := hx.limit.inv
    rw [inv_one] at he
    exact he.contracts

theorem LineFixed.mul (h : F.LineFixed η x) (k : F.LineFixed η y) :
    F.LineFixed η (x*y) := by
  intro z
  have he := congrArg₂ (· * ·) (h z) (k z)
  simpa only [mul_assoc,inv_mul_cancel_left] using he

theorem LineFixed.torus (η : F.Y) (t : TorusPoints K F.rank) :
    F.LineFixed η (F.T.τ t) := by
  intro z
  rw [← map_mul,mul_comm,map_mul,mul_inv_cancel_right]

theorem LineFixed.reflection {g : G.Point K} (h : Lattice.pair a η = 0)
    (hg : ∀ t, g⁻¹ * F.T.τ t * g =
      F.T.τ (t * (cocharacter (d.coroot a) (character a t))⁻¹)) :
    F.LineFixed η g := by
  intro z
  have he := hg (cocharacter η z)
  rw [character_pair,h,zpow_zero,show cocharacter (d.coroot a) (1 : Kˣ) = 1
    from funext fun _ => one_zpow _,inv_one,mul_one] at he
  have hs := congrArg (fun x => g*x*(F.T.τ (cocharacter η z))⁻¹) he
  simpa only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using hs

namespace Parameter
variable (p : F.Parameter a)

def line : Subgroup (G.Point K) where
  carrier := Set.range p.u
  one_mem' := ⟨0,p.zero⟩
  mul_mem' := by
    rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
    exact ⟨s+t,p.add _ _⟩
  inv_mem' := by
    rintro _ ⟨t,rfl⟩
    exact ⟨-t,eq_inv_of_mul_eq_one_left (by rw [← p.add,neg_add_cancel,p.zero])⟩

theorem line_fixed (h : Lattice.pair a η = 0) (t : K) : F.LineFixed η (p.u t) := by
  intro z
  rw [p.scales,character_pair,h,zpow_zero,Units.val_one,one_mul]

variable [IsAlgClosed K] [CharP K 2]

theorem line_velocity (c : K) : c • p.vector ∈ velocities p.line :=
  p.velocity (B := p.line) (fun x => ⟨x,rfl⟩) c

theorem attracts (h : 0 < Lattice.pair a η) (c : K) :
    c • p.vector ∈ velocities (F.attracting η) :=
  p.velocity (p.contracted _ h) c

theorem repels (h : Lattice.pair a η < 0) (c : K) :
    c • p.vector ∈ velocities (F.attracting (-η)) := by
  apply p.attracts
  simpa only [Lattice.pair,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_pos] using h

end Parameter
end
end CharTwo.AffineGroup.Flag
