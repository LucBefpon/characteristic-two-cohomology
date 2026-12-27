import PhaseTwo.OrbitFieldMarkedPairValues
import PhaseTwo.OrbitFieldMarkedPairCascade

/-! The same conjugation makes the tangent and the integrated line simultaneously rational. -/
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

theorem transfer (redH : H.Reductive) (hι : IsLevi ι) (v : Null H)
    (hv : v.val ∈ vectors ι)
    (hy : ∀ z : K, (expPoint redH (scale v (algebraMap K L z))).val ∈ rational ι) :
    ∃ p : Null G, extendNull red L p = Rep.lieImage ι v ∧ ∃! φ, Canonical red p φ := by
  obtain ⟨z,hz⟩ := mem_vectors.mp hv
  have he : (Rep.lieImage ι v).val = localAd 1 (KernelField.vector L z) := by
    rw [localAd_one]
    exact hz
  obtain ⟨hz',_⟩ := cone_rep red he
  let p : Null G := ⟨z,hz'⟩
  have he' : extendNull red L p = Rep.lieImage ι v :=
    Subtype.ext ((vector_null L red p).trans hz.symm)
  refine ⟨p,he',of_exp_values (L := L) red p (fun u => ?_)⟩
  obtain ⟨q,hq⟩ := mem_rational.mp (hy u)
  have he'' : scale (Rep.lieImage ι v) (algebraMap K L u) =
      Rep.lieImage ι (scale v (algebraMap K L u)) := Subtype.ext (map_smul ι.tangent _ _).symm
  rw [he',he'']
  exact ⟨q,(expPoint_levi redH (red.extendField L) ι hι _).trans hq⟩

include hs in
theorem levi_line (h : Matches ι e) (hι : IsLevi ι) (redH : H.Reductive)
    (r : b.CascadeParameters) :
    ∃ (p : Null G) (k : (G.extendField L).Point L),
      ι.tangent r.X = localAd k (extendNull red L p).val ∧ ∃! φ, Canonical red p φ := by
  obtain ⟨_,hx,_⟩ := r.manuscript redH
  obtain ⟨t,ht,hy⟩ := cascade_line red hs h hι.1 redH r hx
  obtain ⟨p,hp,hφ⟩ := transfer red redH hι (tr ⟨r.X,hx⟩ (P.T.τ t)) ht hy
  refine ⟨p,(ι.point (P.T.τ t))⁻¹,?_,hφ⟩
  rw [hp]
  change _ = localAd _ (ι.tangent (localAd _ r.X))
  rw [Hom.adjoint_map,← localAd_mul,inv_mul_cancel,localAd_one]

end
end PhaseTwo.OrbitFieldMarkedPair
