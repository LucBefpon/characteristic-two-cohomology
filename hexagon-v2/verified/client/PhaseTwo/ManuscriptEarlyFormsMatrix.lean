import PhaseTwo.ManuscriptEarlyFormsUpper
import CharTwo.SymbolSimultaneous

/-! # Constructing the bilinear form from one matrix coefficient -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
open Module.End
variable {M : Type} [AddCommGroup M] [Module L M] {V : H.Representation M}
   {x y v : M} {φ ψ : Module.Dual L M} {σ : L}

theorem orbit_ext (hs : SimpleAction V.onPoints) (hn : v ≠ 0)
    (h : ∀ g, φ (V.onPoints g v) = ψ (V.onPoints g v)) : φ = ψ := by
  have ht := hs.span hn (LinearMap.ker (φ - ψ)) fun g =>
    LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h g))
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp ht)

def Represents (V : H.Representation M) (v : M) (φ : Module.Dual L M) (σ : L)
    (x : M) (ψ : Module.Dual L M) : Prop :=
  ∀ h, ψ (V.onPoints h v) = σ * φ (V.onPoints h⁻¹ x)

def representable (V : H.Representation M) (v : M) (φ : Module.Dual L M) (σ : L) :
    Submodule L M where
  carrier := {x | ∃ ψ, Represents V v φ σ x ψ}
  zero_mem' := ⟨0,fun g => by rw [map_zero,map_zero,mul_zero];rfl⟩
  add_mem' := by
    rintro x y ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g,fun h => by rw [LinearMap.add_apply,hf h,hg h,map_add,map_add,mul_add]⟩
  smul_mem' := by
    rintro c x ⟨f,hf⟩
    exact ⟨c • f,fun h => by
      rw [LinearMap.smul_apply,hf h,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]⟩

theorem represents_orbit (h : ∀ g, φ (V.onPoints g⁻¹ v) = σ * φ (V.onPoints g v))
    (g : H.Point L) :
    Represents V v φ σ (V.onPoints g v) (φ.comp (V.onPoints g⁻¹)) := by
  intro k
  rw [LinearMap.comp_apply,← mul_apply_eq_comp,← map_mul,← mul_apply_eq_comp,← map_mul,
    ← h,mul_inv_rev,inv_inv]

theorem matrix (hs : SimpleAction V.onPoints) (hn : v ≠ 0)
    (h : ∀ g, φ (V.onPoints g⁻¹ v) = σ * φ (V.onPoints g v)) :
    ∃ Q : M →ₗ[L] Module.Dual L M, ∀ x, Represents V v φ σ x (Q x) := by
  have ht := hs.span hn (representable V v φ σ) fun g => ⟨_,represents_orbit h g⟩
  have he (x : M) : ∃ ψ, Represents V v φ σ x ψ := by
    change x ∈ representable V v φ σ
    rw [ht];trivial
  choose q hq using he
  refine ⟨{ toFun := q, map_add' := ?_,map_smul' := ?_ },hq⟩
  · intro x y
    exact orbit_ext hs hn fun g => by rw [hq _ g,LinearMap.add_apply,hq _ g,hq _ g,
      map_add,map_add,mul_add]
  intro c x
  exact orbit_ext hs hn fun g => by
    rw [RingHom.id_apply,hq _ g,LinearMap.smul_apply,hq _ g,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,mul_left_comm]

end
end PhaseTwo.Manuscript.Forms
