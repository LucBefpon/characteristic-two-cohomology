import PhaseTwo.OrbitFieldGeometric
import PhaseTwo.OrbitFieldPartner

/-! # Independence of the geometric field and the representative -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
variable (M : Type) [Field M] [Algebra K M] [CharP M 2] [IsAlgClosed M]

theorem ConeForm.change (c : ConeForm red I x) :
    ∃ y : Null (G.extendField M), ConeForm red I y := by
  obtain ⟨E,hE,hf,hg,ht,hs⟩ := SplitField.uniform_witness red L
  obtain ⟨y,hy⟩ := (cone_tower red E).mp ⟨x,c⟩
  obtain ⟨p,hp⟩ := hy.representative hs
  let f : E →ₐ[K] M := IsAlgClosed.lift
  let : Algebra E M := f.toRingHom.toAlgebra
  let : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  apply (cone_tower red E).mpr
  rw [hp]
  exact cone_rational M (red.extendField E) p

theorem Forms.change (f : Forms red I J x) : ∃ y : Null (G.extendField M), Forms red I J y := by
  obtain ⟨y,hy⟩ := f.cone.change M
  rw [← f.group_comap]
  exact ⟨y,hy.pair⟩

theorem GroupForm.change (c : GroupForm red J x) :
    ∃ y : Null (G.extendField M), GroupForm red J y := by
  obtain ⟨y,hy⟩ := c.pair.change M
  exact ⟨y,hy.group⟩

def coneClosures (red : G.Reductive) : Set (Ideal G.Cone) :=
  {I | ∃ x : Null (G.extendField (AlgebraicClosure K)), ConeForm red I x}

def involutionClosures (red : G.Reductive) : Set (Ideal G.Involutions) :=
  {J | ∃ x : Null (G.extendField (AlgebraicClosure K)), GroupForm red J x}

theorem cone_mem_iff :
    I ∈ coneClosures red ↔ ∃ y : Null (G.extendField M), ConeForm red I y :=
  ⟨fun ⟨_,h⟩ => h.change M,fun ⟨_,h⟩ => h.change (AlgebraicClosure K)⟩

theorem group_mem_iff :
    J ∈ involutionClosures red ↔ ∃ y : Null (G.extendField M), GroupForm red J y :=
  ⟨fun ⟨_,h⟩ => h.change M,fun ⟨_,h⟩ => h.change (AlgebraicClosure K)⟩

theorem cone_point (red : G.Reductive) (p : G.Cone →ₐ[K] K) :
    ideal (G.coneAction red.smooth) p ∈ coneClosures red :=
  cone_rational (AlgebraicClosure K) red p

theorem group_point (red : G.Reductive) (q : G.Involutions →ₐ[K] K) :
    ideal (G.involutionAction red.smooth) q ∈ involutionClosures red :=
  group_rational (AlgebraicClosure K) red q

theorem cone_split (m : SplitField.Marked G L) :
    I ∈ coneClosures red ↔ ∃ p, I = ideal (G.coneAction red.smooth) p := by
  rw [cone_mem_iff L]
  exact ⟨fun ⟨_,h⟩ => h.representative m,fun ⟨p,h⟩ => h.symm ▸ cone_rational L red p⟩

theorem group_split (m : SplitField.Marked G L) :
    J ∈ involutionClosures red ↔ ∃ q, J = ideal (G.involutionAction red.smooth) q := by
  rw [group_mem_iff L]
  exact ⟨fun ⟨_,h⟩ => h.representative m,fun ⟨q,h⟩ => h.symm ▸ group_rational L red q⟩

end
end PhaseTwo.OrbitField
