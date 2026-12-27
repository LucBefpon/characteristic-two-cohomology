import PhaseTwo.ManuscriptEmbeddingModelConductor

/-!
# A single denominator for the finite normalization
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Symbol
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [IsDomain S] [Algebra S E] [IsFractionRing S E]

theorem clears (s : Finset (integralClosure S E)) :
    ∃ c : S, c ≠ 0 ∧ ∀ z ∈ s, ∃ u : S, algebraMap S E c * (z : E) = algebraMap S E u := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert z s _ ih =>
    obtain ⟨b,hb,h⟩ := ih
    obtain ⟨a,u,hu,he⟩ := IsFractionRing.div_surjective S (z : E)
    have hn := nonZeroDivisors.ne_zero hu
    have ha := (div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective S E)).mpr hn)).mp he
    refine ⟨b*u,mul_ne_zero hb hn,fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨b*a,by rw [map_mul,map_mul,mul_assoc,mul_comm (algebraMap S E u),ha]⟩
    obtain ⟨v,hv⟩ := h y hy
    exact ⟨u*v,by rw [mul_comm b,map_mul,map_mul,mul_assoc,hv]⟩

theorem common [Module.Finite S (integralClosure S E)] :
    ∃ c : S, c ≠ 0 ∧ ∀ z : integralClosure S E, ∃ u : S,
      algebraMap S E c * (z : E) = algebraMap S E u := by
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := S) (M := integralClosure S E)
  obtain ⟨c,hc,h⟩ := clears s
  refine ⟨c,hc,fun z => ?_⟩
  have hz : z ∈ Submodule.span S (s : Set (integralClosure S E)) := by rw [hs];exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem _ hy => exact h _ hy
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    exact ⟨a+b,by rw [Subalgebra.coe_add,mul_add,map_add,ha,hb]⟩
  | smul r z _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨r*a,by rw [show ((r • z : integralClosure S E) : E) = r • (z : E) from rfl,mul_smul_comm,ha,Algebra.smul_def,map_mul]⟩

include K in
theorem nonzero [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K S] : conductor S ≠ ⊥ := by
  let := finite (K := K) (S := S)
  let L := FractionRing S
  let f := algebraMap S L
  have inj := IsFractionRing.injective S L
  obtain ⟨c,hc,h⟩ := common (S := S) (E := L)
  apply (conductor S).ne_bot_iff.mpr
  refine ⟨c,fun a b hb he => ?_,hc⟩
  have e := div_mul_cancel₀ (f a) ((map_ne_zero_iff f inj).mpr hb)
  obtain ⟨u,hu⟩ := h ⟨_,(equation_iff hb e).mp he⟩
  change f c * (f a / f b) = f u at hu
  refine ⟨u,inj ?_⟩
  change f (c*a) = f (b*u)
  rw [map_mul,map_mul,←hu,mul_comm (f b),mul_assoc,e]

end
end PhaseTwo.ManuscriptEmbedding.Model
