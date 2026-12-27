import PhaseTwo.ManuscriptSteinbergIncidence

/-! # Every geometric point belongs to a conjugate of the positive half -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol CharTwo.Projective
namespace Flags
variable {T : G.Torus r} {η : Lattice r} {π : CharTwo.Symbol.Action K (G.Point K) M}
  {D : Set M} {H J : Subgroup (G.Point K)}

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem fixed_line [Module.Finite K M] (c : Cone π D) (reg : Flag.RegularCoefficients π)
    (a : ι → G.Point K) (ha : Function.Injective (family a))
    (w : ι → M) (hw : ∀ i, w i ∈ D) (hn : ∀ i, w i ≠ 0)
    (hf : ∀ i, a i ∈ Projective.line π (w i)) (x : G.Point K) :
    ∃ y ∈ D, y ≠ 0 ∧ x ∈ Projective.line π y := by
  obtain ⟨l⟩ := limit (family a) ha w hn x.eval
  obtain ⟨y,hy,he,hv⟩ := l.vector c hw
  exact ⟨y,hy,fun hz => zero_ne_one ((map_zero l.form).symm.trans (hz ▸ he)),
    l.fixed reg hf he hv⟩

theorem conjugate_half (hc : G.GeometricallyConnected) (g : Geometry d) (x : G.Point K) :
    ∃ y : G.Point K, y⁻¹*x*y ∈ F.T.half d.twiceRho := by
  obtain ⟨V,hV,hK,ρ,C,h⟩ := G.lineOrbit_exists
  let := h.finite
  obtain ⟨v,hv,hn,hB⟩ := highest h F.T d.twiceRho
  let I := G.Point K × TorusPoints K F.rank
  let a (i : I) := i.1 * F.T.τ i.2 * i.1⁻¹
  let w (i : I) := ρ i.1 v
  have ha : Function.Injective (family a) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    exact Density.detects g b fun y t => congrFun hb (y,t)
  have hw (i : I) : w i ∈ C := by simpa only [one_smul] using h.cone.stable i.1 1 v hv
  have hw' (i : I) : w i ≠ 0 := action_nonzero ρ hn i.1
  have hf (i : I) : a i ∈ Projective.line ρ (w i) := by
    rw [Projective.line_conjugate (hw' i) (show w i = (1:K) • ρ i.1 v by rw [one_smul])]
    dsimp only [a]
    rw [mul_assoc i.1,inv_mul_cancel_left,inv_mul_cancel_right]
    exact hB (F.T.torus_half _ ⟨i.2,rfl⟩)
  obtain ⟨u,hu,hu',hfix⟩ := fixed_line h.cone h.regular a ha w hw hw' hf x
  obtain ⟨y,c,he⟩ := h.transitive v hv hn u hu hu'
  exact ⟨y,by rw [← stabilizer hc g h hv hn hB]; exact (Projective.line_conjugate hu' he x).mp hfix⟩


end Flags

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
