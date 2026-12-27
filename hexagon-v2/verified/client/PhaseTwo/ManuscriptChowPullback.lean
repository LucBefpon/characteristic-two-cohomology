import PhaseTwo.ManuscriptChowGeneral

/-!
# The pullback on Chow groups by a general group translate
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra.TensorProduct
variable {D : Type} [CommRing D]
    [Algebra F R] [Algebra F D] [Algebra F A] [Algebra F B]

open CharTwo.OrbitOpen Polynomial
open Motion

namespace Motion
variable {m : Motion F R D} {S : Paths F R}
    {I J : Ideal R} {a b c : CH₀ F D} {z : R →ₐ[F] F}

theorem Represents.equal (ha : m.Represents I a z) (hb : m.Represents J b z)
    (h : m.pulled I z = m.pulled J z) : a = b := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  congr 1

theorem Represents.empty (ha : m.Represents I a z) (h : m.pulled I z = ⊤) : a = 0 := by
  obtain ⟨u,rfl⟩ := ha
  exact cl_lower F (zeroBounds F D) _ _ h

theorem Represents.split (x : R) (ha : m.Represents I a z)
    (hb : m.Represents (residual I x) b z) (hc : m.Represents (cut I x) c z)
    (h : residual (m.pulled I z) (m.translated z x) = m.pulled (residual I x) z) :
    a = b + c := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  obtain ⟨w,rfl⟩ := hc
  have he : cut (m.pulled I z) (m.translated z x) = m.pulled (cut I x) z := by
    rw [cut,pulled,cut,pulled,Ideal.map_sup,Ideal.map_span,Set.image_singleton]
  have h₁ : (zeroBounds F D).bound (residual (m.pulled I z) (m.translated z x)) := h.symm ▸ v
  have h₂ : (zeroBounds F D).bound (cut (m.pulled I z) (m.translated z x)) := he.symm ▸ w
  have H := cl_split F (zeroBounds F D) (m.pulled I z) (m.translated z x) u h₁ h₂
  apply H.trans
  change pointClass F _ h₁ + pointClass F _ h₂ = _
  exact congrArg₂ (· + ·) (show pointClass F _ h₁ = pointClass F _ v by congr 1)
    (show pointClass F _ h₂ = pointClass F _ w by congr 1)

theorem Represents.joined (ha : m.Represents I a z) (hb : m.Represents J b z)
    (h : Joined F (m.pulled I z) (m.pulled J z)) : a = b := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  exact cl_family F (zeroBounds F D) _ _ _ _ h

/-- The class of every subscheme of codimension at least three must be the
class of its scheme-theoretic inverse image after a general translation. -/
def Pullback (m : Motion F R D) (S : Paths F R) (φ : CH3 F R →ₗ[ℤ] CH₀ F D) :=
  ∀ I h, m.Value S I (φ (cl F (codimThree F R) I h))

theorem pullback (m : Motion F R D) (S : Paths F R)
    [IsDomain R] [Algebra.FiniteType F R] [Algebra.FiniteType F D] (hd : DimensionThree F D) :
    ∃ φ : CH3 F R →ₗ[ℤ] CH₀ F D, m.Pullback S φ := by
  choose v hv using m.value_exists S hd
  obtain ⟨φ,hφ⟩ := descend F (codimThree F R) v (by
    intro I h hl
    obtain ⟨z,_,ha,he⟩ := ((hv I h).both (Usually.open_set (m.general_empty hd I hl))).get
    exact ha.empty he) (by
    intro I x h g f
    obtain ⟨z,_,⟨⟨ha,hb⟩,hc⟩,he⟩ := ((((hv I h).both (hv _ g)).both (hv _ f)).both
      (Usually.open_set (m.residual_good I x))).get
    exact Represents.split x ha hb hc he) (by
    intro I J h g e
    obtain ⟨z,_,⟨ha,hb⟩,he⟩ := (((hv I h).both (hv J g)).both (Usually.open_set
      (m.general_family e))).get
    exact ha.joined hb he)
  refine ⟨φ,fun I h => ?_⟩
  rw [hφ]
  exact hv _ _

end Motion

end
end PhaseTwo.ManuscriptChow
