import PhaseTwo.ManuscriptEmbeddingChartCone

/-!
# The fraction field of the homogeneous coordinate domain
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {J : Type} [Field J] [Algebra K J] (f : Polynomial E →ₐ[K] J)
    (M : Submodule K E)

variable {T : Subalgebra K E} [IsFractionRing T E]

theorem in_field (hf : Function.Injective f) (D : Subalgebra K J) (H : Subfield J) (hD : ∀ z ∈ D, z ∈ H)
    (hM : ∀ x ∈ M, sectionMap f x ∈ D) (h1 : (1 : E) ∈ M)
    (hg : T ≤ Algebra.adjoin K (M : Set E)) (w : Polynomial E) : f w ∈ H := by
  have hX : f Polynomial.X ∈ H := by
    have := hD _ (hM 1 h1)
    rwa [sectionMap_apply,map_one,one_mul] at this
  have hc (x : E) (hx : x ∈ Algebra.adjoin K (M : Set E)) : f (Polynomial.C x) ∈ H := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      have he := (map_ne_zero_iff f hf).mpr Polynomial.X_ne_zero
      have hh := H.div_mem (hD _ (hM x hx)) hX
      rwa [sectionMap_apply,map_mul,mul_div_cancel_right₀ _ he] at hh
    | algebraMap r =>
      rw [← Polynomial.algebraMap_apply,AlgHom.commutes]
      exact hD _ (D.algebraMap_mem _)
    | add _ _ _ _ ha hb => rw [map_add,map_add]; exact H.add_mem ha hb
    | mul _ _ _ _ ha hb => rw [map_mul,map_mul]; exact H.mul_mem ha hb
  have ha (x : E) : f (Polynomial.C x) ∈ H := by
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective T x
    let u := f.comp (Polynomial.CAlgHom (R := K) (A := E))
    change u (_ / _) ∈ H
    rw [map_div₀]
    exact H.div_mem (hc _ (hg a.property)) (hc _ (hg b.property))
  induction w using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add];exact H.add_mem hp hq
  | monomial n x =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
    exact H.mul_mem (ha _) (H.pow_mem hX _)

theorem cone_field (hf : Function.Injective f) (hs : ∀ z, ∃ p q, z = f p / f q)
    (h1 : (1 : E) ∈ M) (hg : T ≤ Algebra.adjoin K (M : Set E)) :
    IsFractionRing (cone f M) J := by
  let D := cone f M
  let e : FractionRing D →+* J := IsFractionRing.lift (show Function.Injective (algebraMap D J) from Subtype.val_injective)
  have he (x : J) (hx : x ∈ D) : x ∈ e.fieldRange :=
    ⟨_,IsFractionRing.lift_algebraMap _ (⟨x,hx⟩ : D)⟩
  have hm := in_field f M hf D e.fieldRange he (fun _ => cone_mem f M) h1 hg
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p,q,rfl⟩ := hs z
  obtain ⟨u,hu⟩ := e.fieldRange.div_mem (hm p) (hm q)
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective D u
  refine ⟨a,b,?_⟩
  rw [←hu,map_div₀,IsFractionRing.lift_algebraMap,IsFractionRing.lift_algebraMap]

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
