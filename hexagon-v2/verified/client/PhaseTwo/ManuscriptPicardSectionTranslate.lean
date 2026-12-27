import PhaseTwo.ManuscriptPicardSectionVelocity

/-!
# Right translation of the section tangent
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

open CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData
open CharTwo.Symbol.RationalPath
open PhaseTwo.ManuscriptSpringer

theorem right_at (w y : G.Point K) (a : A) :
    y.eval (G.rightPull w a) = (y*w).eval a := G.regular_right a w y

theorem right_counit (w : G.Point K) (a : A) :
    G.ε (G.rightPull w a) = w.eval a := by
  simpa only [Point.one_eval,Algebra.algebraMap_self_apply,one_mul] using right_at w 1 a

theorem right_back (w : G.Point K) (a : A) :
    w.eval (G.rightPull w⁻¹ a) = G.ε a := by
  rw [right_at,mul_inv_cancel,Point.one_eval,Algebra.algebraMap_self_apply]

def rightTranslate (w : G.Point K) : G.lie ≃ₗ[K] tangentSpace w.eval where
  toFun v := ⟨v.val.lin.comp (G.rightPull w).toLinearMap,fun a b => by
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul]
    rw [v.property,right_counit,right_counit]⟩
  invFun v := ⟨Dual.ofLin G (v.val.comp (G.rightPull w⁻¹).toLinearMap),fun a b => by
    change v.val (G.rightPull w⁻¹ (a*b)) = G.ε a * v.val (G.rightPull w⁻¹ b) +
      G.ε b * v.val (G.rightPull w⁻¹ a)
    rw [map_mul,v.property,right_back,right_back]⟩
  left_inv v := by
    apply Subtype.ext
    apply Dual.ext
    intro a
    change v.val.lin (G.rightPull w (G.rightPull w⁻¹ a)) = _
    rw [←AlgHom.comp_apply,←G.rightPull_mul,mul_inv_cancel,G.rightPull_one]
    rfl
  right_inv v := by
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    change v.val (G.rightPull w⁻¹ (G.rightPull w a)) = _
    rw [←AlgHom.comp_apply,←G.rightPull_mul,inv_mul_cancel,G.rightPull_one]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem stage_tangent [Infinite K] (D : System d) {y : K → G.Point K} (hy : HasVelocity y v)
    (s : Fin F.rank → K) : ∃ e : tangentSpace (inputs D 1 1), ∀ a,
      First (fun t => inputs D (y t) (torusPath s t) a) (inputs D 1 1 a) (e.val a) := by
  apply tangent_of_first
  intro a
  induction a using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨h,hh⟩ := ha
    obtain ⟨k,hk⟩ := hb
    simp only [map_add]
    exact ⟨_,hh.add hk⟩
  | tmul a b =>
    obtain ⟨h,hh⟩ := laurent_first s b
    simp only [inputs_tmul,Point.one_eval,Algebra.algebraMap_self_apply]
    exact ⟨_,(hy a).mul hh⟩

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
