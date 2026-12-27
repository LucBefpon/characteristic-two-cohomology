import PhaseTwo.ManuscriptOrbitModelsReduction

/-!
# Pointed affine products of homogeneous Lie orbit closures

The tangent ring to such a product is its own coordinate ring, with
the cone augmentation sent to the marked vertex. An étale model by
any one such product can thus be changed to any other whose graded
tangent cone is the same.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Models

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {n : Ideal B} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}
    {u : Tangent m →ₐ[K] Tangent n} {v : Tangent m →ₐ[K] Tangent p}

open CharTwo.Extension.TangentAndRees
open _root_.PhaseTwo.Orbit

theorem vertex_conical {f : Tangent m →ₐ[K] B} (hf : Function.Surjective f)
    (hg : Graded (RingHom.ker f)) (hy : RingHom.ker y = vertex f) :
    Conical y := by
  suffices he : ∀ n : Ideal B, n = vertex f →
      ∃ e : Tangent n ≃ₐ[K] B, Augmentation (y.comp e.toAlgHom) from he _ hy
  intro n hn
  subst n
  refine ⟨vertexTangent hf hg,?_⟩
  intro q hq a ha
  obtain ⟨b,hb,rfl⟩ := mem_piece.mp ha
  rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,vertexTangent,AlgEquiv.trans_apply,
    changeGr_term,NatGrading.grEquiv_term]
  change y ((vertexGrading hf hg).proj q b) = 0
  obtain ⟨r,rfl⟩ := hf b
  rw [vertex_projection hf hg,← RingHom.mem_ker,hy]
  exact (vertex_mem hf _).mpr ⟨_,by
    rw [project_of_piece (project_piece (K := K) q r) 0,ite_eq_right hq.symm],rfl⟩

theorem Conical.line (h : Conical x) : Conical (Multiplicity.line x) := by
  obtain ⟨e,he⟩ := h
  refine ⟨(line_graded x).trans (Polynomial.mapAlgEquiv e),?_⟩
  intro q hq a ha
  have hz : projectConstant x a ∈ piece K (RingHom.ker x) q := by
    obtain ⟨b,hb,rfl⟩ := mem_piece.mp ha
    exact mem_piece.mpr ⟨_,_,(gradedArrow_term (line_zero_point x) hb).symm⟩
  have hp := he hq hz
  obtain ⟨b,rfl⟩ := lineMap_surjective x a
  rw [project_lineMap] at hp
  change Multiplicity.line x (Polynomial.map e.toAlgHom.toRingHom
    ((line_graded x) (lineMap x b))) = 0
  have heq : (line_graded x) (lineMap x b) = b := (line_graded x).apply_symm_apply b
  rw [heq,line_apply,Polynomial.coeff_map]
  exact hp

theorem Conical.affine (h : Conical x) (i : ℕ) : Conical (origin x i) := by
  induction i with
  | zero => exact h.change _ (origin_zero x)
  | succ i ih => exact ih.line.change _ (origin_succ x i)

def HasConicalModel (x : R →ₐ[K] K) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
    (y : B →ₐ[K] K), Conical y ∧ ModelAt x y

theorem HasConicalModel.change (h : HasConicalModel x)
    (e : C ≃ₐ[K] R) (he : x.comp e.toAlgHom = z) : HasConicalModel z := by
  obtain ⟨_,_,_,ft,y,hc,hm⟩ := h
  exact ⟨_,_,_,ft,y,hc,hm.target_jet (JetAt.of_equiv e x) he⟩

theorem HasConicalModel.transfer (h : HasConicalModel x) (hc : Conical y)
    (ht : Equivalent K (RingHom.ker x) (RingHom.ker y)) : ModelAt x y := by
  obtain ⟨_,_,_,_,z,hz,hm⟩ := h
  obtain ⟨e,he⟩ := hz.iso hc ((equivalent_local hm.localIso).symm.trans ht)
  exact hm.source_equiv e he

theorem HasConicalModel.via_reduction [Algebra.FiniteType K B]
    (h : HasConicalModel x) (hc : Conical z)
    {A : Type} [CommRing A] [Algebra K A] {t : A →ₐ[K] K}
    (ht : Compares K (RingHom.ker t) (RingHom.ker x)) (hm : ModelAt t y)
    (hr : Compares K (RingHom.ker y) (RingHom.ker z)) :
    ModelAt x z :=
  h.transfer hc (same_reduction ht (hr.left (equivalent_local hm.localIso)))

end PhaseTwo.ManuscriptOrbit.Models
