import PhaseTwo.ResidualFactorRecovery

/-!
# Ordinary torus coordinates of the regular product
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

variable {H : Subgroup (N.Point K)}

variable {t l : ℕ} {q : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice t} {χ : Fin t → Bˣ}
    {c : CocharacterForm F w π ρ}

theorem CharacterTuple.norm (e : CharacterTuple H S q χ)
    (f : Factors H S θ) (x : N.Point K) :
    evalUnits (x*(θ.point x)⁻¹) χ = (evalUnits x χ)^2 := by
  obtain ⟨m,hm,t,ht,rfl⟩ := f.product x
  rw [map_mul,f.fixed m hm,f.inverse t ht,mul_inv_rev,inv_inv,
    e.mul,e.mul,e.mul,e.kills m hm,e.kills m⁻¹ (H.inv_mem hm),one_mul,mul_one,sq]

variable [Infinite K]

theorem tuple_test (T : N.SplitMap l) {p : CharTwo.Lattice l →ₗ[ℤ] CharTwo.Lattice t}
    (h : ∀ z, evalUnits (T.hom K z) χ = pushUnits K p z) (z : Fin l → Rˣ) :
    evalUnits (T.hom R z) χ = pushUnits R p z := by
  let z₀ := SplitMap.universal K l
  let L := SplitMap.Laurent K l
  funext i
  apply Units.ext
  have he : T.pull (χ i).val = (pushUnits L p z₀ i : L) := by
    apply SplitMap.laurent_ext
    intro x
    have hx : (fun j => Units.map (SplitMap.eval K x).toRingHom.toMonoidHom (z₀ j)) = x :=
      SplitMap.tuple_eval x
    have hm := congrFun (pushUnits_natural p (SplitMap.eval K x).toRingHom z₀) i
    rw [hx] at hm
    rw [← T.hom_eval]
    exact (congrArg Units.val (congrFun (h x) i)).trans (congrArg Units.val hm.symm)
  change (T.hom R z).eval (χ i).val = _
  rw [T.hom_eval,he]
  have hz : (fun j => Units.map (SplitMap.eval K z).toRingHom.toMonoidHom (z₀ j)) = z :=
    SplitMap.tuple_eval z
  have hm := congrFun (pushUnits_natural p (SplitMap.eval K z).toRingHom z₀) i
  rw [hz] at hm
  exact congrArg Units.val hm

namespace FactorUnits

variable (u : FactorUnits c (fixed θ) S) (sep : N.separating)
    (z : TorusPosition F w π U S θ) (f : Factors (fixed θ) S θ)
include u sep z

theorem direct_B (b : Fin (s-a_w w) → Rˣ) :
    evalUnits (torusPoint U c.B b) u.first = 1 ∧
    evalUnits (torusPoint U c.B b) u.second = b := by
  have he := u.recover sep z 1 b 1
  have ht : torusPoint U c.A (1 : Fin (a_w w) → Rˣ) = 1 := by
    rw [torusPoint,map_one,map_one]
  rw [CocharacterForm.factor,ht,map_one,map_one,inv_one,mul_one,mul_one,one_mul,one_pow] at he
  exact he

include f

theorem direct_ground [CharP K 2] (a : Fin (a_w w) → Kˣ) :
    evalUnits (torusPoint U c.A a) u.first = a ∧
    evalUnits (torusPoint U c.A a) u.second = 1 := by
  have he := u.recover sep z a 1 1
  have ht : torusPoint U c.B (1 : Fin (s-a_w w) → Kˣ) = 1 := by
    rw [torusPoint,map_one,map_one]
  rw [CocharacterForm.factor,ht,map_one,mul_one,mul_one,u.first_spec.norm f,
    u.second_spec.norm f] at he
  exact ⟨units_square_injective he.1,units_square_injective (he.2.trans (one_pow 2).symm)⟩

theorem direct_A [CharP K 2] (a : Fin (a_w w) → Rˣ) :
    evalUnits (torusPoint U c.A a) u.first = a ∧
    evalUnits (torusPoint U c.A a) u.second = 1 := by
  constructor
  · exact (tuple_test (cochart U c.A) (χ := u.first) (p := LinearMap.id)
      (fun x => (u.direct_ground sep z f x).1.trans (pushUnits_id _).symm) a).trans
        (pushUnits_id _)
  exact (tuple_test (cochart U c.A) (χ := u.second) (p := 0)
      (fun x => (u.direct_ground sep z f x).2.trans (pushUnits_zero _).symm) a).trans
        (pushUnits_zero _)

end FactorUnits

end
end PhaseTwo.Residual

