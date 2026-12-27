import CharTwo.VertexTorusCriteria

/-!
# Diagonal equations for a closed subgroup in arbitrary bases

The kernel of the matrix coordinate presentation is finitely
generated. Evaluating its generators on diagonal matrices yields
a finite character support independent of the diagonalizing basis.
-/

noncomputable section
namespace CharTwo.AffineGroup.Torus

open CharTwo.Lattice CharTwo.Lattice.Diagonal Symbol MvPolynomial
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {n : ℕ}
    {π : Action K (G.Point K) V} {b : Module.Basis (Fin n) K V}
    {H : Subgroup (G.Point K)}

theorem diagonal_inverse {g : G.Point K} {z : TorusPoints K n} (h : π g = diagonal b z) :
    π g⁻¹ = diagonal b z⁻¹ := by
  calc
    _ = π g⁻¹ * (diagonal b z * diagonal b z⁻¹) := by
      rw [← map_mul,mul_inv_cancel,map_one,mul_one]
    _ = _ := by rw [← h,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

def diagonalGroup (π : Action K (G.Point K) V) (b : Module.Basis (Fin n) K V)
    (H : Subgroup (G.Point K)) : Subgroup (TorusPoints K n) where
  carrier := {t | ∃ g ∈ H, π g = diagonal b t}
  one_mem' := ⟨1,H.one_mem,by rw [map_one,map_one]⟩
  mul_mem' := by
    rintro x y ⟨g,hg,he⟩ ⟨k,hk,hk'⟩
    exact ⟨g*k,H.mul_mem hg hk,by rw [map_mul,he,hk',map_mul]⟩
  inv_mem' := by
    rintro z ⟨g,hg,he⟩
    exact ⟨g⁻¹,H.inv_mem hg,diagonal_inverse he⟩

namespace MatrixModel
variable (M : MatrixModel π b)

def present (H : Subgroup (G.Point K)) :
    MvPolynomial (Fin n × Fin n) K →ₐ[K] (A ⧸ vanishIdeal (H : Set (G.Point K))) :=
  (Ideal.Quotient.mkₐ K _).comp (aeval M.gen)

theorem present_surj (H : Subgroup (G.Point K)) : Function.Surjective (M.present H) :=
  (Ideal.Quotient.mkₐ_surjective K _).comp M.onto

theorem present_zero (p : MvPolynomial (Fin n × Fin n) K) :
    p ∈ RingHom.ker (M.present H) ↔ ∀ g ∈ H, aeval (entries b (π g)) p = 0 := by
  rw [RingHom.mem_ker,present,AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
  change (∀ g ∈ H, g.eval (aeval M.gen p) = 0) ↔ _
  simp only [M.eval_poly]

include M in
theorem points (hc : G.Closed (H : Set (G.Point K))) (y : Module.End K V)
    (hy : RingHom.ker (M.present H) ≤ RingHom.ker (aeval (R := K) (entries b y))) :
    ∃ g ∈ H, π g = y := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (M.present_surj H)
  let u := (Ideal.Quotient.liftₐ (RingHom.ker (M.present H))
    (aeval (R := K) (entries b y)) (fun _ h => hy h)).comp e.symm.toAlgHom
  let g : G.Point K := ⟨u.comp (Ideal.Quotient.mkₐ K _)⟩
  have hg : g ∈ H := hc.test fun a ha => by
    change u (Ideal.Quotient.mk _ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  refine ⟨g,hg,entries_injective b ?_⟩
  funext i
  rw [← M.eval g]
  have he (p : MvPolynomial (Fin n × Fin n) K) :
      u (M.present H p) = aeval (R := K) (entries b y) p := by
    unfold u e
    rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
    rfl
  have h := he (X i)
  change g.eval (aeval (R := K) M.gen (X i)) = aeval (R := K) (entries b y) (X i) at h
  rw [aeval_X,aeval_X] at h
  exact h

include M in
theorem uniform_relations (hc : G.Closed (H : Set (G.Point K))) :
    ∃ E : Finset (Lattice n), ∀ b' : Module.Basis (Fin n) K V, ∀ t,
      Solutions (shortRelations (diagonalGroup π b' H) E) t → t ∈ diagonalGroup π b' H := by
  classical
  obtain ⟨P,hP⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker (M.present H))
  choose B hB using fun p : MvPolynomial (Fin n × Fin n) K => polynomial_band (unitBand n) p
  refine ⟨P.biUnion B,fun b' t ht => M.points hc _ ?_⟩
  rw [← hP,Ideal.span_le]
  intro p hp
  have hp' : p ∈ RingHom.ker (M.present H) := hP ▸ Ideal.subset_span hp
  let f := fun i z => entries b (diagonal b' z) i
  have hf (i : Fin n × Fin n) : f i ∈ band K (unitBand n) :=
    diagonal_band b' (b i.2) (b.coord i.1)
  have hh := band_mono K (show B p ⊆ P.biUnion B from fun i hi =>
    Finset.mem_biUnion.mpr ⟨p,hp,hi⟩) (hB p f hf)
  apply vanish_short hh _ ht
  rintro z ⟨g,hg,he⟩
  change aeval (entries b (diagonal b' z)) p = 0
  rw [← he]
  exact (M.present_zero _).mp hp' _ hg

end MatrixModel

end CharTwo.AffineGroup.Torus
