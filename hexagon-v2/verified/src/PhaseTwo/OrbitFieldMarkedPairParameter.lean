import PhaseTwo.OrbitFieldMarkedPairGround

/-! Simultaneous rationality of a root group and its tangent in an ambient split torus. -/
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
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] (red : G.Reductive) {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
variable {B : Type} [CommRing B] [Algebra L B] [Algebra.FiniteType L B]
    {H : AffineGroup L B} {P : H.Flag} {d : F.Data} {b : P.Data}
    {e : P.P ≃ₗ[ℤ] F.P} {ι : H.Hom (G.extendField L)}

include red hs

omit [Algebra.FiniteType L B] in
theorem parameter (h : Matches ι e) (hc : ι.ClosedImmersion) {a : P.P}
    (ha : a ≠ 0) (p : P.Parameter a) (hp : p.vector ≠ 0) (u : L) :
    p.u u ∈ rational ι ↔ u • p.vector ∈ vectors ι := by
  obtain ⟨c,hd,he⟩ := push_arc ι p.arc
  have hc' : c.tangent ≠ 0 := by
    rw [hd]
    exact fun hv => hp (ι.inj_tangent hc (hv.trans (map_zero _).symm))
  have hv (x : L) : c.specialize x = ι.point (p.u x) := (he x).trans (congrArg ι.point (p.arc_at x))
  have hw (r : TorusPoints L F.rank) (x : L) :
      F.T.τ r * c.specialize x * (F.T.τ r)⁻¹ = c.specialize ((character (e a) r : L) * x) := by
    rw [hv,hv,parameter_scale h]
  rw [mem_rational,mem_vectors,← hv,map_smul]
  have hh := RootLine.rational_iff red hs (e a) ((map_ne_zero_iff e e.injective).mpr ha)
    c hc' hw u
  rwa [hd] at hh

omit [Algebra.FiniteType L B] in
theorem parameter_multiple (h : Matches ι e) (hc : ι.ClosedImmersion) {a : P.P}
    (ha : a ≠ 0) (p : P.Parameter a) (hp : p.vector ≠ 0) {u : L}
    (hu : p.u u ∈ rational ι) (t : K) : p.u (u * algebraMap K L t) ∈ rational ι := by
  rw [parameter red hs h hc ha p hp] at hu ⊢
  rw [mul_comm,mul_smul]
  exact mul_vector hu t

end
end PhaseTwo.OrbitFieldMarkedPair
