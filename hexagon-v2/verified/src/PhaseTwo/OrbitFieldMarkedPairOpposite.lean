import PhaseTwo.OrbitFieldMarkedPairParameter
import PhaseTwo.OrbitFieldMarkedPairExpansion

/-! Compatible positive and negative root parameters without a rational pinning assumption. -/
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

omit [CharP L 2] [Algebra.FiniteType L B] [IsAlgClosed L] in
theorem scalar_ground (hc : ι.ClosedImmersion) {v : H.lie} (hv : v ≠ 0)
    (h : v ∈ vectors ι) {u : L} (hu : u • v ∈ vectors ι) :
    u ∈ (algebraMap K L).range := by
  obtain ⟨z,hz⟩ := mem_vectors.mp h
  have hn : z ≠ 0 := by
    rintro rfl
    apply hv
    apply ι.inj_tangent hc
    rw [hz]
    simp [KernelField.vector]
  rw [mem_vectors,map_smul,hz] at hu
  exact (RootLine.vector_parameter z hn u).mp hu

include red hs

theorem opposite (h : Matches ι e) (hc : ι.ClosedImmersion) {a : P.P}
    (hb : b.RootSupport) (hd : b.NoDouble) (hr : b.RootRank)
    (r : b.Root a) (ha : a ∈ b.roots) (u : Lˣ) (hu : r.plus.u (u : L) ∈ rational ι) :
    r.minus.u ((u : L)⁻¹) ∈ rational ι := by
  have hn := ((b.positive a).mp ha).1
  have hv := r.plus_vector hb hd ha
  have hw := r.minus_vector hb hd ha
  obtain ⟨z,_,q,_,hq⟩ := parameter_ground red hs h hc (neg_ne_zero.mpr hn) r.minus hw
  have hv' := (parameter red hs h hc hn r.plus hv _).mp hu
  have hw' := (parameter red hs h hc (neg_ne_zero.mpr hn) r.minus hw (z : L)).mp
    (mem_rational.mpr ⟨q,hq⟩)
  have hadd := (vectors ι).add_mem hw' (bracket hw' hv')
  have hcon := conjugate hu hw'
  rw [rank_one r ha hb hd hr] at hcon
  have hm := (vectors ι).sub_mem hcon hadd
  rw [add_sub_cancel_left] at hm
  obtain ⟨k,hk⟩ := scalar_ground hc (smul_ne_zero u.ne_zero hv) hv' hm
  apply (parameter red hs h hc (neg_ne_zero.mpr hn) r.minus hw _).mpr
  have ht := mul_vector hw' k⁻¹
  rw [map_inv₀,hk,smul_smul,mul_inv, mul_assoc, inv_mul_cancel₀ z.ne_zero,mul_one] at ht
  exact ht

theorem choose_parameter (h : Matches ι e) (hc : ι.ClosedImmersion) {a : P.P}
    (hb : b.RootSupport) (hd : b.NoDouble) (hr : b.RootRank)
    (r : b.Root a) (ha : a ∈ b.roots) :
    ∃ u : Lˣ, r.plus.u (u : L) ∈ rational ι ∧ r.minus.u ((u : L)⁻¹) ∈ rational ι := by
  obtain ⟨u,_,q,_,he⟩ := parameter_ground red hs h hc ((b.positive a).mp ha).1 r.plus
    (r.plus_vector hb hd ha)
  have hu : r.plus.u (u : L) ∈ rational ι := mem_rational.mpr ⟨q,he⟩
  exact ⟨u,hu,opposite red hs h hc hb hd hr r ha u hu⟩

end
end PhaseTwo.OrbitFieldMarkedPair
