import CharTwo.SymbolFlagStandard
import CharTwo.SymbolOrbitCone

/-!
# A closed projective orbit with solvable stabilizers
-/
namespace CharTwo
open Symbol
noncomputable section
set_option autoImplicit false

variable {K V H A : Type} [Field K] [AddCommGroup V] [Module K V] [Group H]
    [CommRing A] [Algebra K A]

namespace Projective

def line (π : Action K H V) (x : V) : Subgroup H where
  carrier := {g | ∃ c : K, π g x = c • x}
  one_mem' := ⟨1,by rw [map_one,one_apply_eq_self,one_smul]⟩
  mul_mem' := by
    rintro g h ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨d*c,by rw [map_mul,mul_apply_eq_comp,hd,map_smul,hc,mul_smul]⟩
  inv_mem' := by
    rintro g ⟨c,hc⟩
    by_cases hn : x = 0
    · exact ⟨0,by rw [hn,map_zero,smul_zero]⟩
    have hm : c ≠ 0 := fun he => action_nonzero _ hn g (hc.trans (by rw [he,zero_smul]))
    have he := congrArg (π g⁻¹) hc
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_smul] at he
    exact ⟨c⁻¹,((congrArg (c⁻¹ • ·) he).trans (inv_smul_smul₀ hm _)).symm⟩

theorem line_conjugate {π : Action K H V} {x y : V} {g : H} {c : K} (hy : y ≠ 0)
    (h : y = c • π g x) (b : H) : b ∈ line π y ↔ g⁻¹*b*g ∈ line π x := by
  have hn : c ≠ 0 := fun hz => hy (by rw [h,hz,zero_smul])
  subst y
  constructor
  · rintro ⟨d,hd⟩
    rw [map_smul,smul_comm d] at hd
    have he := smul_right_injective V hn hd
    refine ⟨d,?_⟩
    rw [mul_assoc,map_mul,mul_apply_eq_comp,map_mul,mul_apply_eq_comp,he,map_smul,
      ← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  rintro ⟨d,hd⟩
  have he := congrArg (π g) hd
  rw [← mul_apply_eq_comp,← map_mul,← mul_assoc, mul_inv_cancel_left,map_mul,mul_apply_eq_comp,
    map_smul] at he
  exact ⟨d,by rw [map_smul,he,smul_comm]⟩

end Projective

namespace AffineGroup
variable {G : AffineGroup K A} {π : Action K (G.Point K) V} {x : V}

theorem Flag.RegularCoefficients.line_closed (reg : Flag.RegularCoefficients π) (hn : x ≠ 0) :
    G.Closed (Projective.line π x : Set (G.Point K)) := by
  intro g hg
  obtain ⟨e,he⟩ := Module.Projective.exists_dual_eq_one K hn
  have hne : π g x - e (π g x) • x ≠ 0 := sub_ne_zero.mpr (fun h => hg ⟨_,h⟩)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero K hne
  obtain ⟨a,ha⟩ := reg (f - f x • e) x
  have heq (b : G.Point K) : b.eval a = f (π b x - e (π b x) • x) := by
    rw [ha,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  refine ⟨fun b => b.eval a,⟨1,fun _ => a,fun _ => 1,fun b => by simp⟩,by dsimp only; rwa [heq],?_⟩
  rintro b ⟨c,hc⟩
  dsimp only
  rw [heq,hc,map_smul,he,smul_eq_mul,mul_one,sub_self,map_zero]

structure LineOrbit (π : Action K (G.Point K) V) (D : Set V) : Prop where
  finite : Module.Finite K V
  regular : Flag.RegularCoefficients π
  cone : Projective.Cone π D
  transitive : ∀ x ∈ D, x ≠ 0 → ∀ y ∈ D, y ≠ 0 → InOrbit π x y
  solvable : ∀ x ∈ D, x ≠ 0 → Group.IsSolvable (Projective.line π x)

theorem lineOrbit_exists (G : AffineGroup K A) [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A] :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V)
      (π : Action K (G.Point K) V) (D : Set V), LineOrbit π D := by
  obtain ⟨W,ρ,hW,reg,hf⟩ := G.finite_faithful
  let n := Module.finrank K W
  let I := Projective.Slots n
  let : Module.Finite K (Projective.Form K W I) := Projective.Form.finite _ _ _
  have hr := Projective.Form.regular reg I
  obtain ⟨D,hD,hc,ht⟩ := (Projective.FlagForm.cone ρ).closed_orbit hr
  refine ⟨_,inferInstance,inferInstance,_,D,⟨inferInstance,hr,hc,ht,fun x hx hn => ?_⟩⟩
  exact Projective.FlagForm.Coherent.solvable (hD hx) hn rfl hf _ fun _ h => h

end AffineGroup
end
end CharTwo
