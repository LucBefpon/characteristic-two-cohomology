import PhaseTwo.OrbitTangent
import PhaseTwo.ManuscriptOrbitFaces
import PhaseTwo.SpanGroupImage

/-!
# Embedded tangent cones for arbitrary reduced invariant closed subsets

The cone ideal transported by the splitting is homogeneous because each
null vector can be scaled by conjugation. The squares in the ambient
tangent ring come from cohomology. On a closed subset, their vanishing
can therefore be tested in the restricted image algebra. This requires
no irreducibility or surjectivity onto the full ring of invariants.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.Symbol
open CharTwo.Extension.TangentAndRees CharTwo.ExtensionA204.FaceAndDoubleRees
open CharTwo.Extension.ConstantRees CharTwo.Extension.IntrinsicOrder
open CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

structure Stable (I : Ideal G.Involutions) : Prop where
  radical : I.IsRadical
  invariant : ∀ g : G.Point K, I.comap (actI g).toRingHom = I

def toTangent (I : Ideal G.Involutions) : atOne G →ₐ[K] Gr (adic (nZ I)) :=
  gradedQuot (Ideal.Quotient.mkₐ K I) (Highest.involutionMaximal G)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem toTangent_term (I : Ideal G.Involutions) {q : ℕ} {a : G.Involutions}
    (ha : a ∈ adic (Highest.involutionMaximal G) q) :
    toTangent I (term (adic (Highest.involutionMaximal G)) q a ha) =
      term (adic (nZ I)) q (Ideal.Quotient.mkₐ K I a) (by
        change Ideal.Quotient.mkₐ K I a ∈ (Ideal.map (Ideal.Quotient.mkₐ K I).toRingHom
          (Highest.involutionMaximal G))^q
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ ha) :=
  gradedQuot_term (Ideal.Quotient.mkₐ K I) _ ha

namespace Stable
variable (red : G.Reductive) {I : Ideal G.Involutions} (h : Stable I)
include red h

theorem dilation :
    IsDilationStableConeIdeal G (psiIdeal red (splitting red) I) :=
  radical_dilationStable_of_G_stable_scaling G
    (psiIdeal_isRadical red (splitting red) h.radical)
    (psiIdeal_G_stable red (splitting_spec red).equivariant h.invariant)
    (fun v _ => Rep.scalable red v.property)

theorem contains_one (hne : I ≠ ⊤) :
    I ≤ RingHom.ker (involutionEval (1 : G.Point K) (one_pow 2)) := by
  have hi : ∀ g : G.Point K, ∀ a ∈ I, (G.involutionAction red.smooth).act g a ∈ I := by
    intro g a ha
    rw [G.involution_act]
    exact (show a ∈ I.comap (actI g).toRingHom from (h.invariant g).symm ▸ ha)
  have hex : ∃ x : Null G, I ≤ groupIdeal red x := by
    by_contra! hn
    apply hne
    apply top_unique
    intro a _
    rw [group_inter red h.radical hi]
    simp only [Submodule.mem_iInf]
    exact fun x hx => (hn x hx).elim
  obtain ⟨x,hx⟩ := hex
  intro b hb
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ b
  have hz : groupRes red x (Inversion.restrict G.σ a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hx hb)
  change involutionEval (1 : G.Point K) (one_pow 2) (Inversion.restrict G.σ a) = 0
  rw [involutionEval_restrict]
  exact (Span.groupOne_apply red x a).symm.trans
    ((congrArg (Span.groupOne red x) hz).trans (map_zero _))

theorem order_iff (q : ℕ) (z : AZ I) :
    z ∈ FZ I q ↔ z.val ∈ (nZ I)^q :=
  FZ_eq_inter_nZ_pow_of_dilationStable red (splitting_spec red) h.radical (h.dilation red) q z

def symbols :
    Gr (FZ I) ≃ₐ[K] AZ₀ red (splitting red) I :=
  grFZEquivAZ₀_of_dilationStable red (splitting_spec red) h.radical (h.dilation red)

def constant :
    letI := NatGrading.polyAlgebra K (AZ₀ red (splitting red) I)
    Polynomial (AZ₀ red (splitting red) I) ≃ₐ[Polynomial K] Family.Rees K (FZ I) :=
  constantReesZEquiv_of_dilationStable red (splitting_spec red) h.radical (h.dilation red)

theorem nilpotent {x : Gr (adic (nZ I))} (hx : IsNilpotent x) :
    x^2 = 0 :=
  tangentConeZ_nilpotent_sq_zero_of_dilationStable red (splitting_spec red)
    h.radical (h.dilation red) hx

def graded : NatGrading K (AZ₀ red (splitting red) I) :=
  AZ₀NatGrading red (splitting red) h.radical
    (homogeneous_of_dilationStable G red (h.dilation red))

theorem graded_proj (v : G.FirstExt) (q : ℕ) :
    (h.graded red).proj q (toAZ₀ red (splitting red) I v) =
      toAZ₀ red (splitting red) I ((firstExtNatGrading G).proj q v) := by
  let φ := splitting red
  let e := AZ₀EquivQuot red φ h.radical
  let J := (I.comap G.evalT.toRingHom).comap φ.toRingHom
  have hp : ∀ a ∈ J, ∀ k, (firstExtNatGrading G).proj k a ∈ J := by
    intro a ha k
    have he : (psiIdeal red φ I).comap (evalExt red).toRingHom = J :=
      psiIdeal_comap_evalExt red φ h.radical
    rw [← he] at ha ⊢
    exact homogeneous_of_dilationStable G red (h.dilation red) a ha k
  have he : e.symm (toAZ₀ red φ I v) = Ideal.Quotient.mk J v := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  change e (((firstExtNatGrading G).quotient J hp).proj q (e.symm (toAZ₀ red φ I v))) = _
  rw [he]
  rfl

theorem sub_induced :
    subFilt (nZ I) (AZ I) = (h.graded red).inducedFilt (phiZ red (splitting red) h.radical) := by
  funext q
  refine Eq.trans ?_ (FZ_eq_inducedFilt red (splitting_spec red) h.radical
    (homogeneous_of_dilationStable G red (h.dilation red)) q)
  ext a
  exact (h.order_iff red q a).symm

def subSymbols :
    Gr (subFilt (nZ I) (AZ I)) ≃ₐ[K] AZ₀ red (splitting red) I :=
  (changeGr K (h.sub_induced red)).trans
    ((h.graded red).grEquiv (phiZ red (splitting red) h.radical))

def inclusion : AZ₀ red (splitting red) I →ₐ[K] Gr (adic (nZ I)) :=
  (grIncl _ _).comp (h.subSymbols red).symm.toAlgHom

theorem inclusion_injective : Function.Injective (h.inclusion red) :=
  (grIncl_injective _ _).comp (h.subSymbols red).symm.injective

theorem commutes (v : G.FirstExt) :
    toTangent I (ambient red v) = h.inclusion red (toAZ₀ red (splitting red) I v) := by
  induction v using homogeneous_test with
  | hadd a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | hpure q v hv =>
    let φ := splitting red
    have ht : toAZ I (φ v) ∈ FZ I q :=
      (mem_FZ_iff _ _ _).mpr (Submodule.mem_sup_left ((splitting_spec red).mem_F hv))
    have hf : phiZ red φ h.radical (toAZ₀ red φ I v) ∈ subFilt (nZ I) (AZ I) q := by
      rw [phiZ_toAZ₀]
      exact (h.order_iff red q _).mp ht
    have hs : h.subSymbols red (term _ q _ hf) = toAZ₀ red φ I v := by
      rw [subSymbols,AlgEquiv.trans_apply,changeGr_term,NatGrading.grEquiv_term,
        AlgEquiv.symm_apply_apply,h.graded_proj red,proj_of_degree hv]
    have he := (h.subSymbols red).symm_apply_eq.mpr hs.symm
    rw [ambient_term red hv,toTangent_term,inclusion,AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom,he,grIncl_term]
    apply term_congr
    rw [phiZ_toAZ₀]
    rfl

/-- Vanishing of the square of any ambient symbol is detected in the
transported ideal, even for reducible invariant subsets. -/
theorem square_zero (a : atOne G) :
    toTangent I a ^ 2 = 0 ↔ grAdicToCone red a ∈ psiIdeal red (splitting red) I := by
  obtain ⟨v,hv⟩ := ambient_square red a
  rw [← map_pow,← hv,h.commutes red,map_eq_zero_iff _ (h.inclusion_injective red)]
  have he : toAZ₀ red (splitting red) I v = 0 ↔
      evalExt red v ∈ psiIdeal red (splitting red) I := by
    rw [← Subtype.val_inj]
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [he,← ambient_eval red v,hv,map_pow]
  exact ⟨fun ha => psiIdeal_isRadical red (splitting red) h.radical ⟨2,ha⟩,
    fun ha => Ideal.pow_mem_of_mem _ ha 2 (by decide)⟩

/-- The reduction of the scheme tangent cone equals the image by ψ as
a closed subset in the same Lie algebra, via equality of defining ideals. -/
theorem embedded :
    (RingHom.ker (initialMap G I).toRingHom).radical =
      (psiIdeal red (splitting red) I).comap G.polyD.restrict.toRingHom := by
  ext p
  change (∃ n : ℕ, initialMap G I (p^n) = 0) ↔ G.polyD.restrict p ∈ psiIdeal red (splitting red) I
  simp only [map_pow]
  rw [← grAdicToCone_tangentConeMap red p,← h.square_zero red]
  exact ⟨h.nilpotent red,fun hp => ⟨2,hp⟩⟩

end Stable
end PhaseTwo.ManuscriptOrbit
end
