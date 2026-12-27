import PhaseTwo.RootLineCanonical

/-! # Rationally normalized roots integrate over the original field -/
namespace PhaseTwo.RootLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.Lattice CharTwo.AstraSprint Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000
open CharTwo.AstraSprint.Lines LineField

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]
    [CharP K 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    (red : G.Reductive) {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
    (a : F.P) (ha : a ≠ 0) (c : (G.extendField L).Arc L) (hc : c.tangent ≠ 0)
    (hw : ∀ t x, F.T.τ t * c.specialize x * (F.T.τ t)⁻¹ = c.specialize ((character a t : L) * x))

include hc ha hw in
theorem geometric (t : Lˣ) (z : Null G)
    (ht : (t : L) • c.tangent = KernelField.vector L z.val) (u : L) :
    c.specialize ((t : L)*u) = line (red.extendField L) (extendNull red L z) u := by
  let P : (G.extendField L).Point L[X] := ⟨c.family⟩
  have hp : Path.Scaled F a P := ⟨c.specialize_zero,hw⟩
  have hv : (extendNull red L z).val ≠ 0 := by
    rw [KernelField.vector_null,← ht]
    exact smul_ne_zero t.ne_zero hc
  change Point.specializeAt ((t : L)*u) P = _
  rw [← Path.scale_at]
  apply path_line (red.extendField L) (hp.scale (t : L)) ha (extendNull red L z) hv
  intro x
  rw [Path.scale_eval,Arc.coeff_one_comp_mul,KernelField.vector_null,← ht]
  change (t : L) * _ = (t : L) * c.tangent.val.lin _
  rw [Arc.tangent_apply]

include red hs ha hc hw

theorem normalized :
    ∃ (t : Lˣ) (z : Null G) (φ : (additiveLine K).Hom G),
      z.val ≠ 0 ∧ (t : L) • c.tangent = KernelField.vector L z.val ∧
      Canonical red z φ ∧ φ.ClosedImmersion ∧
      ∀ u : L, G.restrictPoint L L (c.specialize ((t : L) * u)) = φ.point (linePoint K u) := by
  obtain ⟨t,φ,ht,he⟩ := RootField.all_values red hs a ha c hc hw
  have hz : KernelField.vector L (0 : G.lie) = 0 := by
    rw [KernelField.vector,TensorProduct.tmul_zero,map_zero]
  let v := φ.tangent (unit K)
  have hn : v ≠ 0 := by
    intro e
    exact smul_ne_zero t.ne_zero hc (ht.trans ((congrArg (KernelField.vector L) e).trans hz))
  let z : Null G := ⟨v,by
    apply KernelField.vector_injective L
    rw [← KernelField.vector_rsq,hz,show KernelField.vector L v = _ from ht.symm]
    exact (scale (velocity c) (t : L)).property⟩
  have hφ : Canonical red z φ := by
    apply (canonical_geometric_iff red z L φ).mpr
    intro u
    rw [← he,geometric red a ha c hc hw t z ht]
  exact ⟨t,z,φ,hn,ht,hφ,KernelField.line_closed red z hφ hn,he⟩

end
end PhaseTwo.RootLine

