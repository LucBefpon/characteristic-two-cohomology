import PhaseTwo.ManuscriptLateSmallFive

/-! # Corollary 12.4, scheme preimages on the three matrix models -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}
open CharTwo.AstraSprint.Lines CharTwo.PhaseTwo.AC
open PhaseTwo.Rep PhaseTwo.DerivedCover
open CharTwo.Extension.Rigidity CharTwo.Vertex
attribute [local instance] tensor_finiteType Sp.finite
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

def preideal (G : AffineGroup K A) (r : ℕ) (T : SO.End n alt G.Cone) : Ideal G.Cone :=
  Ideal.map (evalMatrix (K := K) T) (SO.matrixIdeal K n r alt)

def Result (red : G.Reductive) (I : Ideal G.Cone) : Prop :=
  IsIntegrallyClosed (G.Cone ⧸ I) ∧ Gorenstein (G.Cone ⧸ I) ∧
    ∃ x : Null G, I = Orbit.ideal (G.coneAction red.smooth) (coneEval x.val x.property)

theorem full_result (red : G.Reductive) (h : IsReduced (A ⧸ Inversion.equations G.σ))
    (P : M n G.Cone) (v : Vec n G.Cone)
    (ha : Pf.Alternating P) (hv : alt = true → v = 0)
    (hs : operator alt P v ^ 2 = 0) :
    Result red (preideal G n (operator alt P v)) := by
  have he : preideal G n (operator alt P v) = ⊥ := by
    apply bot_unique
    rw [preideal,Ideal.map_le_iff_le_comap]
    intro f hf
    change evalMatrix (K := K) (operator alt P v) f = 0
    apply cone_ext (G := G)
    intro x
    let p := coneEval x.val x.property
    have hh : (p.toRingHom.mapMatrix (operator alt P v))^2 = 0 := by
      rw [← map_pow,hs,map_zero]
    rw [RingHom.mapMatrix_apply,SO.operator_map] at hh
    have ht : SO.OnLocus n ((operator alt P v).map p.toRingHom) := by
      rw [SO.locus_coordinates,SO.operator_map _ _ _ p.toRingHom]
      refine ⟨_,_,⟨ha.map p.toRingHom,?_,hh,SO.top_rank K hh⟩,rfl⟩
      intro b
      exact funext fun i => by rw [hv b,Pi.zero_apply,map_zero,Pi.zero_apply]
    rw [map_zero,← AlgHom.comp_apply,evalMatrix_comp]
    simp only [SO.matrixIdeal,Ideal.mem_iInf,RingHom.mem_ker] at hf
    exact hf _ ht
  rw [he]
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨hn,hg⟩ := Classical.of_type red (type_of_group_reduced red d h)
  obtain ⟨c,hc,_⟩ := reference_line red
  let u := RingEquiv.quotientBot G.Cone
  refine ⟨IsIntegrallyClosed.of_equiv u.symm,gorenstein_equiv u hg,velocity c,?_⟩
  apply Eq.symm
  apply bot_unique
  intro z hz
  exact hc ((show pull red (velocity c) z = 0 from hz).trans (map_zero _).symm)

theorem cone_facts (K : Type) [Field K] [CharP K 2] (n : ℕ) :
    (Sp.coneZ K n).transpose = Sp.coneZ K n ∧
    Sp.coneZ K n * sympJ _ n * Sp.coneZ K n = 0 := by
  have h := (Minors.rank_test (evalMatrix (K := K) (Sp.coneZ K n))).mp (Sp.coneZ_equations K n)
  rw [Symplectic.value,variableMatrix_eval] at h
  exact ⟨h.1,h.2.1⟩

theorem square_zero (Z : M n R) (h : Z * sympJ _ n * Z = 0) :
    Z * sympJ _ n * (Z * sympJ _ n) = 0 := by rw [← mul_assoc,h,zero_mul]

theorem cone_characteristic (red : G.Reductive) : CharP G.Cone 2 :=
  let := red.domain
  let hc := (reference_line red).choose_spec.1
  let := Function.Injective.isDomain _ hc
  charP_of_injective_algebraMap (algebraMap K G.Cone).injective 2

end
end PhaseTwo.ManuscriptLate.Small
