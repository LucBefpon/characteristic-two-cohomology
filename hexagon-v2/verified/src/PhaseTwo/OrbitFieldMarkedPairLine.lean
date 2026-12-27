import PhaseTwo.OrbitFieldMarkedPairRational
import PhaseTwo.LineFieldGeometric
import PhaseTwo.LineFieldTangent

/-! Identification along the entire integrated line, including its tangent. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
open CharTwo.AstraSprint Polynomial
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}

theorem value {p : Null G} {q : Invol G} {φ : (additiveLine K).Hom G}
    (hφ : Canonical red p φ) (hp : Pair red p q) :
    φ.point (linePoint K (1 : K)) = q.val := by
  have h := SquarePair.Paired.map hφ (aeval (1 : K))
  rw [ray_ground,show scale p 1 = p from Subtype.ext (one_smul K _)] at h
  have e := h.right hp
  exact Point.ext (AlgHom.ext fun a => DFunLike.congr_fun e (Inversion.restrict G.σ a))

theorem HasPair.line (r : HasPair red x) :
    ∃ (p : Null G) (q : Invol G) (φ : (additiveLine K).Hom G) (g : (G.extendField L).Point L),
      Pair red p q ∧ Canonical red p φ ∧ φ.tangent (LineField.unit K) = p.val ∧
      φ.point (linePoint K (1 : K)) = q.val ∧ x = tr (extendNull red L p) g ∧
      ∀ t : L, (expPoint (red.extendField L) (scale x t)).val =
        g * (G.restrictPoint L L).symm (φ.point (linePoint K t)) * g⁻¹ := by
  obtain ⟨p,q,hp,⟨φ,hφ,_⟩,g,hg,_⟩ := r
  refine ⟨p,q,φ,g,hp,hφ,LineField.derivative red p hφ,value hφ hp,hg,fun t => ?_⟩
  change CharTwo.AstraSprint.Lines.line _ _ _ = _
  rw [hg,line_translate,(canonical_geometric_iff red p L φ).mp hφ,MulEquiv.symm_apply_apply]

end
end PhaseTwo.OrbitFieldMarkedPair
