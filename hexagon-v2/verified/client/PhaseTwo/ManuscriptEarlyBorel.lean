import CharTwo.CoverRank
import CharTwo.VertexSchemeFlags

/-!
# Open Borel orbits and highest lines in Lemma 3.4

The open set is relative to G·y. In affine coordinates it suffices
that the Borel orbit contain a nonempty principal open in G·y.
In particular no density of G·y in the ambient affine variety is needed.
-/

namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {y : B →ₐ[K] K} {F : G.Flag}

/-- A nonempty basic open in the G-orbit contained in B·y. -/
def BorelOpen (X : G.AlgebraAction B) (y : B →ₐ[K] K) (F : G.Flag) : Prop :=
  ∃ f : B, X.orbitAt y f ≠ 0 ∧ ∀ g : G.Point K, g.eval (X.orbitAt y f) ≠ 0 →
    ∃ b ∈ F.plus, g.eval.comp (X.orbitAt y) = b.eval.comp (X.orbitAt y)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (d : F.Data)

include red in
theorem BorelOpen.dense (h : BorelOpen X y F) :
    BorelDense d.weights (G.rightInvariants (X.stabilizer y)).toSubmodule := by
  obtain ⟨f,hf,ho⟩ := h
  intro a ha hz
  let := red.domain
  apply (mul_eq_zero.mp (show X.orbitAt y f * a = 0 from ?_)).resolve_left hf
  apply G.separating_of_smooth red.smooth
  intro g
  rw [map_mul, map_zero]
  by_cases hc : g.eval (X.orbitAt y f) = 0
  · rw [hc, zero_mul]
  obtain ⟨b,hb,he⟩ := ho g hc
  have hg : g.eval a = b.eval a := X.fiber_constant y ha _ _ he
  rw [hg]
  apply mul_eq_zero_of_right
  have hi := F.plus.inv_mem hb
  rw [(d.halves red).1] at hi
  obtain ⟨t,ht,u,hu,he'⟩ := F.T.half_mem.mp hi
  have hu' : u ∈ F.U := by rw [(d.radicals red).1]; exact hu
  have hbu : b = u⁻¹ * t⁻¹ := by rw [← mul_inv_rev, he', inv_inv]
  rw [hbu]
  exact hz u hu' t ht

include red in
theorem lemma3_4_weight (h : BorelOpen X y F) {a : A} (ha : a ∈ X.reducedRight y)
    (hn : a ≠ 0) {i : F.P} (hi : d.weights.Highest G.regularL i a) :
    G.ε a ≠ 0 ∧ d.Dominant i ∧
      ∀ t, F.T.τ t ∈ X.stabilizer y → character i t = 1 := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  rw [X.reducedRight_eq y (G.separating_of_smooth red.smooth)] at ha
  have he := (BorelOpen.dense red d h).nonzero ha hn hi
  refine ⟨he, (rank.rootGroups hr).dominant_regular hi hn, ?_⟩
  intro t ht
  have hv := highest_trivial (Y := (G.rightInvariants (X.stabilizer y)).toSubmodule)
    ha hi he (F.T.τ t) (rightInvariants_base d.weights _ _ ⟨t,rfl⟩ ht)
  change F.T.χ i (F.T.τ t) = 1 at hv
  rw [F.T.χ_apply] at hv
  exact Units.ext hv

include red in
theorem lemma3_4_unique (h : BorelOpen X y F) {a b : A}
    (ha : a ∈ X.reducedRight y) (hb : b ∈ X.reducedRight y) {i : F.P}
    (hi : d.weights.Highest G.regularL i a) (hj : d.weights.Highest G.regularL i b)
    (he : G.ε a = G.ε b) : a = b := by
  apply sub_eq_zero.mp
  by_contra hn
  have hw : d.weights.Highest G.regularL i (a-b) :=
    ⟨Submodule.sub_mem _ hi.1 hj.1, fun u hu => by rw [map_sub, hi.2 u hu, hj.2 u hu]⟩
  exact (lemma3_4_weight red d h ((X.reducedRight y).sub_mem ha hb) hn hw).1
    (by rw [map_sub, he, sub_self])

end
end PhaseTwo.Manuscript
