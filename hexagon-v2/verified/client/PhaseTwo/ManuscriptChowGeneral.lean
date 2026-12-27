import PhaseTwo.ManuscriptChowAlong

/-!
# Independence of the moving translate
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

structure Paths (F R : Type) [Field F] [CommRing R] [Algebra F R] where
  points : Set (R →ₐ[F] F)
  dense : ∀ s : R, s ≠ 0 → ∃ z ∈ points, z s ≠ 0
  connect : ∀ z ∈ points, ∀ w ∈ points,
    ∃ γ : R →ₐ[F] F[X], atPoint γ 0 = z ∧ atPoint γ 1 = w

variable {S : Paths F R} {P Q : (R →ₐ[F] F) → Prop}

def Usually (S : Paths F R) (P : (R →ₐ[F] F) → Prop) :=
  ∃ s : R, s ≠ 0 ∧ ∀ z ∈ S.points, z s ≠ 0 → P z

theorem Usually.open_set (h : ∃ s : R, s ≠ 0 ∧ ∀ z : R →ₐ[F] F, z s ≠ 0 → P z) :
    Usually S P := by
  obtain ⟨s,hs,hg⟩ := h
  exact ⟨s,hs,fun z _ => hg z⟩

theorem Usually.get (h : Usually S P) : ∃ z ∈ S.points, P z := by
  obtain ⟨s,hs,hg⟩ := h
  obtain ⟨z,hz,hsz⟩ := S.dense s hs
  exact ⟨z,hz,hg z hz hsz⟩

theorem Usually.both [IsDomain R] (h : Usually S P) (g : Usually S Q) :
    Usually S (fun z => P z ∧ Q z) := by
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨u,hu,hf⟩ := g
  refine ⟨s*u,mul_ne_zero hs hu,?_⟩
  intro z hz h
  rw [map_mul,mul_ne_zero_iff] at h
  exact ⟨he z hz h.1,hf z hz h.2⟩

namespace Motion
variable (m : Motion F R D) (S : Paths F R)

def Represents (I : Ideal R) (y : CH₀ F D) (z : R →ₐ[F] F) :=
  ∃ h : Module.Finite F (D ⧸ m.pulled I z), pointClass F _ h = y

def Value (I : Ideal R) (y : CH₀ F D) := Usually S (m.Represents I y)

variable [IsDomain R] [Algebra.FiniteType F R] [Algebra.FiniteType F D]

theorem generic_track (I : Ideal R) : ∃ s : R, s ≠ 0 ∧ BasicOn (m.ambient I) s := by
  let := tensor_finiteType (F := F) (A := R ⧸ I) (B := D)
  exact generic_basis _

theorem value_exists (hd : DimensionThree F D) (I : Ideal R) (hi : (codimThree F R).bound I) :
    ∃ y, m.Value S I y := by
  obtain ⟨s,hs,hg⟩ := m.generic_track I
  obtain ⟨v,hv,hfin⟩ := m.general_finite hd I hi
  obtain ⟨z,hz,h⟩ := S.dense (s*v) (mul_ne_zero hs hv)
  rw [map_mul,mul_ne_zero_iff] at h
  refine ⟨pointClass F (m.pulled I z) (hfin z h.2),s*v,mul_ne_zero hs hv,?_⟩
  intro w hw h'
  rw [map_mul,mul_ne_zero_iff] at h'
  obtain ⟨γ,h₀,h₁⟩ := S.connect w hw z hz
  obtain ⟨B,_,_,u,t,p⟩ := track hg γ
  have ej : Joined F (m.pulled I w) (m.pulled I z) := by
    rw [← h₀,← h₁]
    exact ⟨B,inferInstance,inferInstance,u.comp includeRight,t,path_generated p,
      path_end p 0 (h₀.symm ▸ h'.1),path_end p 1 (h₁.symm ▸ h.1)⟩
  exact ⟨hfin w h'.2,cl_family F (zeroBounds F D) _ _ _ _ ej⟩

end Motion

end
end PhaseTwo.ManuscriptChow
