import PhaseTwo.ManuscriptChowOrigin
import PhaseTwo.RepJetTangent

/-!
# Infinitesimal smoothness by an explicit correction of one coordinate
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

theorem three_smooth [CharP F 2] (a b : F) : Rep.InfSmooth F (Three a b) := by
  intro S T _ _ _ _ p hp hker f
  choose y hy using fun i => hp (f (universal a b i))
  let d := threefold a b y
  have hd : p d = 0 := by
    have he : p ∘ y = f ∘ universal a b := funext hy
    unfold d
    rw [threefold_map,he,← threefold_map,universal_relation,map_zero]
  let s : Fin 4 → S := ![y 0 + d,y 1,y 2,y 3]
  have hr : threefold a b s = 0 := by
    rcases subsingleton_or_nontrivial S with h|h
    · exact Subsingleton.elim _ _
    let : CharP S 2 := (Algebra.charP_iff F S 2).mp inferInstance
    have hsq : d^2 = 0 := (pow_two d).trans (hker d d hd hd)
    change (y 0 + d)^2 + algebraMap F S a * (y 1)^2 +
      algebraMap F S b * (y 2)^2 + algebraMap F S (a*b) * (y 3)^2 + (y 0 + d) = 0
    rw [CharTwo.add_sq,hsq,add_zero,← add_assoc]
    exact CharTwo.add_self_eq_zero d
  obtain ⟨g,hg⟩ := chart_point s hr
  refine ⟨g,three_ext (a := a) (b := b) (f := p.comp g) (g := f) ?_⟩
  intro i
  rw [AlgHom.comp_apply,hg]
  fin_cases i
  · change p (y 0+d) = _
    rw [map_add,hd,add_zero,hy]
    rfl
  · exact hy 1
  · exact hy 2
  · exact hy 3

end
end PhaseTwo.ManuscriptChow
