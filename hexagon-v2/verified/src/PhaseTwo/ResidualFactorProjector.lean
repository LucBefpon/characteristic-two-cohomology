import PhaseTwo.ResidualFactorCharacter
import CharTwo.VertexSchemeCharacter

/-!
# Extension of the torus coordinates to arbitrary tests

A multiplicative tuple of units has group-like coordinates. Its
restrictions to a reduced subgroup and to a split torus may therefore
be checked over the ground field.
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

variable {t : ℕ} {q : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice t} {χ : Fin t → Bˣ}

structure CharacterTuple (H : Subgroup (N.Point K)) (S : N.Torus s)
    (q : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice t) (χ : Fin t → Bˣ) : Prop where
  mul : ∀ x y : N.Point K, evalUnits (x*y) χ = evalUnits x χ * evalUnits y χ
  kills : ∀ x ∈ H, evalUnits x χ = 1
  torus : ∀ z, evalUnits (S.τ z) χ = pushUnits K q z

theorem CharacterTuple.groupLike (e : CharacterTuple H S q χ)
    (sep : N.separating) (i : Fin t) : N.GroupLike (χ i).val := by
  refine GroupLike.of_points sep ?_ (fun x y => ?_)
  · exact congrArg Units.val (congrFun (e.kills 1 H.one_mem) i)
  exact congrArg Units.val (congrFun (e.mul x y) i)

theorem CharacterTuple.mul_test (e : CharacterTuple H S q χ)
    (sep : N.separating) (x y : N.Point R) :
    evalUnits (x*y) χ = evalUnits x χ * evalUnits y χ := by
  funext i
  exact Units.ext ((e.groupLike sep i).eval_mul _ _)

theorem CharacterTuple.kills_test (e : CharacterTuple H S q χ)
    (m : (Hull.scheme H).Point R) : evalUnits ((Hull.incl H).point m) χ = 1 := by
  funext i
  have he : Hull.π H (χ i).val = 1 := by
    apply Hull.equality_of_members
    intro z
    have h := congrArg Units.val (congrFun (e.kills z.val z.property) i)
    rw [map_one]
    exact h
  apply Units.ext
  change m.eval (Hull.π H (χ i).val) = 1
  rw [he,map_one]

theorem CharacterTuple.torus_test [Infinite K] (e : CharacterTuple H S q χ) (z : Fin s → Rˣ) :
    evalUnits (S.splitMap.hom R z) χ = pushUnits R q z := by
  let z₀ := SplitMap.universal K s
  let T := SplitMap.Laurent K s
  funext i
  apply Units.ext
  have h : S.splitMap.pull (χ i).val = (pushUnits T q z₀ i : T) := by
    apply SplitMap.laurent_ext
    intro x
    have he : (fun j => Units.map (SplitMap.eval K x).toRingHom.toMonoidHom (z₀ j)) = x :=
      SplitMap.tuple_eval x
    have hm := congrFun (pushUnits_natural q (SplitMap.eval K x).toRingHom z₀) i
    rw [he] at hm
    rw [← S.splitMap.hom_eval,S.splitMap_ground]
    exact (congrArg Units.val (congrFun (e.torus x) i)).trans (congrArg Units.val hm.symm)
  change (S.splitMap.hom R z).eval (χ i).val = _
  rw [S.splitMap.hom_eval,h]
  have he : (fun j => Units.map (SplitMap.eval K z).toRingHom.toMonoidHom (z₀ j)) = z :=
    SplitMap.tuple_eval z
  have hm := congrFun (pushUnits_natural q (SplitMap.eval K z).toRingHom z₀) i
  rw [he] at hm
  exact congrArg Units.val hm

theorem CharacterTuple.factor [Infinite K] (e : CharacterTuple (fixed θ) S q χ)
    (sep : N.separating) (z : TorusPosition F w π U S θ)
    (c : CocharacterForm F w π ρ) (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ)
    (m : (Hull.scheme (fixed θ)).Point R) :
    evalUnits (c.factor U θ a b m) χ = pushUnits R q ((c.splitUnits R).symm (a,b)) := by
  have he : torusPoint U c.A a * (θ.point (torusPoint U c.A a))⁻¹ * torusPoint U c.B b =
      S.splitMap.hom R ((c.splitUnits R).symm (a,b)) := by
    rw [torusPoint,torusPoint,z.conjugates_test,z.place_test,← map_inv,← map_mul,← map_mul,
      c.first_units,c.split_embed]
  rw [CocharacterForm.factor,e.mul_test sep,e.mul_test sep,e.mul_test sep,e.kills_test,mul_one,
    ← e.mul_test sep,← e.mul_test sep,he,e.torus_test]

end
end PhaseTwo.Residual

