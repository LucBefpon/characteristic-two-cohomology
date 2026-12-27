import PhaseTwo.OrbitFieldParameter
import PhaseTwo.SplitFieldUniform

/-!
# Every geometric orbit has a rational representative over a split field

The two choices are made using a common list of normalized negative root
parameters. No surjectivity of G(K) onto the geometric orbit is required.
-/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.Rigidity CharTwo.Extension.OrbitGeometry
open Rep HeightConjugate
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] (red : G.Reductive) {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
variable {B : Type} [CommRing B] [Algebra L B] [Algebra.FiniteType L B]
    {H : AffineGroup L B} {P : H.Flag} {d : F.Data} {b : P.Data}
    {e : P.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P}
    {ι : H.Hom (G.extendField L)}

include red hs in
theorem cascade_ground (h : Matches ι e) (hc : ι.ClosedImmersion) (redH : H.Reductive)
    (r : b.CascadeParameters) :
    (∃ (z : G.lie) (k : (G.extendField L).Point L),
        ι.tangent r.X = localAd k (KernelField.vector L z)) ∧
      ∃ q : G.Point K, IsConj (ι.point r.n) (extendPoint L q) := by
  choose c v q hv hq using negative_ground red hs h hc redH r
  constructor
  · obtain ⟨t,ht⟩ := cascade_vector r c
    have he : localAd (ι.point t) (ι.tangent r.X) =
        KernelField.vector L (∑ i, v i) := by
      rw [← Hom.adjoint_map,ht,map_sum,KernelField.vector,TensorProduct.tmul_sum,map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul,hv]; rfl
    refine ⟨∑ i, v i,(ι.point t)⁻¹,?_⟩
    rw [← he,← localAd_mul,inv_mul_cancel,localAd_one]
  refine ⟨(b.order.map q).prod,?_⟩
  have hd := ι.point.map_isConj (cascade_point redH r c)
  rw [map_list_prod,List.map_map] at hd
  change IsConj _ (extendHom G L (b.order.map q).prod)
  rw [map_list_prod,List.map_map]
  simpa only [Function.comp_def,hq,show ∀ p : G.Point K, extendHom G L p = extendPoint L p
    from fun _ => rfl] using hd

include hs in
theorem has_reps (d : F.Data) (x : Null (G.extendField L)) : HasReps red x := by
  obtain ⟨B,hB,aB,fB,H,redH,ι,hι,P,b,r,e,w,⟨g,hg⟩,hn,h,_⟩ :=
    lie_representative_at (red.extendField L) d x
  obtain ⟨⟨z,k,hz⟩,q,hq⟩ := cascade_ground red hs h.matches hι.1 redH r
  exact ⟨⟨z,g*k,by rw [hg,hz,localAd_mul]⟩,q,hn.trans hq⟩

theorem marked_reps (h : SplitField.Marked G L) (x : Null (G.extendField L)) :
    HasReps red x := by
  obtain ⟨F,σ,hs⟩ := h
  obtain ⟨d⟩ := F.data_exists (red.extendField L)
  exact has_reps red hs d x

theorem geometric_reps (red : G.Reductive) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧ IsGalois K E ∧
      ∀ (D : Type) [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D]
        (y : Null ((G.extendField E).extendField D)), HasReps (red.extendField E) y := by
  obtain ⟨E,hf,hg,h⟩ := SplitField.uniform red
  exact ⟨E,hf,hg,fun D _ _ _ _ => marked_reps (red.extendField E) (h D)⟩

end
end PhaseTwo.OrbitField
