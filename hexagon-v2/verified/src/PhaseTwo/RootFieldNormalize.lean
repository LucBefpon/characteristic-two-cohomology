import PhaseTwo.RootFieldHom

/-! # Normalization by the derivative and descent of a geometric root arc -/
namespace PhaseTwo.RootField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.Lattice CharTwo.AstraSprint Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]
    [CharP K 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    (red : G.Reductive) {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
    (a : F.P) (ha : a ≠ 0) (c : (G.extendField L).Arc L) (hc : c.tangent ≠ 0)
    (hw : ∀ t x, F.T.τ t * c.specialize x * (F.T.τ t)⁻¹ = c.specialize ((character a t : L) * x))

include hw in
omit [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] in
theorem tangent_weight : F.T.Weight a c.tangent := by
  let P : (G.extendField L).Point L[X] := ⟨c.family⟩
  have h : Path.Scaled F a P := ⟨c.specialize_zero,hw⟩
  have ht := Path.tangent_weight h (by decide : 0 < 1) (Path.first_flat P)
  rw [Nat.cast_one,one_smul] at ht
  have he : Path.tangent h (by decide : 0 < 1) (Path.first_flat P) = c.tangent := by
    apply Subtype.ext
    apply Dual.ext
    intro x
    rw [Path.tangent_apply,Arc.tangent_apply]
  rwa [he] at ht

include red hs ha hc hw

theorem normalized :
    ∃ (t : Lˣ) (v : G.lie) (φ : (additiveLine K).Hom G),
      (t : L) • c.tangent = KernelField.vector L v ∧ φ.tangent (LineField.unit K) = v ∧
      ∀ x : A, (φ.pull x).map (algebraMap K L) =
        (c.family ((1 : L) ⊗ₜ[K] x)).comp (C (t : L) * X) := by
  obtain ⟨d⟩ := F.data_exists (red.extendField L)
  obtain ⟨hr,hd⟩ := root_structure L _ (red.extendField L) F d
  have hv := tangent_weight a c hw
  obtain ⟨t,v,ht⟩ := RootVector.rational red hs a hc hv (fun _ => hr.spans ha hv hc)
  have hsigned := (d.mem_signedRoots a).mpr (hr.support _ ha _ hc hv)
  let P : (G.extendField L).Point L[X] := ⟨c.family⟩
  have hp : Path.Scaled F a P := ⟨c.specialize_zero,hw⟩
  have h₁ (x : A) : ((Path.scale P (t : L)).eval ((1 : L) ⊗ₜ[K] x)).coeff 1 =
      algebraMap K L (v.val.lin x) := by
    rw [← KernelField.vector_eval,← ht,Path.scale_eval,Arc.coeff_one_comp_mul]
    change (t : L) * _ = (t : L) * c.tangent.val.lin _
    rw [Arc.tangent_apply]
  obtain ⟨φ,hφ,_⟩ := hom hs (hp.scale (t : L)) d hr hd hsigned (fun x => ⟨_,(h₁ x).symm⟩)
  refine ⟨t,v,φ,ht,?_,fun x => (hφ x).trans (Path.scale_eval _ _ _)⟩
  apply Subtype.ext
  apply Dual.ext
  intro x
  apply (algebraMap K L).injective
  rw [Hom.tangent_apply,LineField.unit_eval,← coeff_map,hφ,h₁]

theorem all_values :
    ∃ (t : Lˣ) (φ : (additiveLine K).Hom G),
      (t : L) • c.tangent = KernelField.vector L (φ.tangent (LineField.unit K)) ∧
      ∀ u : L, G.restrictPoint L L (c.specialize ((t : L) * u)) = φ.point (linePoint K u) := by
  obtain ⟨t,v,φ,ht,hv,hφ⟩ := normalized red hs a ha c hc hw
  refine ⟨t,φ,by rw [hv,ht],fun u => ?_⟩
  apply Point.ext
  apply AlgHom.ext
  intro x
  have e := congrArg (Polynomial.eval u) (hφ x)
  rw [eval_map,eval_comp,eval_mul,eval_C,eval_X] at e
  rw [G.restrictPoint_eval,Arc.specialize_eval]
  exact e.symm

end
end PhaseTwo.RootField

