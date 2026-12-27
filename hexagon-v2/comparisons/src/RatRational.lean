import RatNormalization
import RatPointLifts
import RatPointPull
import RatTheoremA

/-!
# Entry point for the rational cohomology comparison

The source of the comparison is the finite-support sum of the actual
right derived fixed-vector groups at k. Positive degrees are normalized
by sending 1 successively through the connecting maps of a given exact
sequence. These values force the entire algebra map. The grading and
rationality are conclusions. See RatTheoremA for evaluation and symbols,
RatPointResolution for the action-on-tests definition and RatDeltaProduct
for the independent connecting-map characterization of multiplication.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar.Alternate Bar.Resolution Bar.Yoneda
open scoped DirectSum
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem zero_spanned (L : AffineGroup K A) [Module.Finite K A] (x : H L 0) :
    ∃ c : K, x = c • oneClass L := by
  obtain ⟨v, rfl⟩ := (degreeZero (unitRep L)).surjective x
  let u : fixed (unitRep L) := ⟨generator (Dual.augmentation L), unit_fixed L _⟩
  let c := val (Dual.augmentation L) v.val
  have e : c • u = v := Subtype.ext (generator_smul (Dual.augmentation L) v.val)
  exact ⟨c, (congrArg (degreeZero (unitRep L)) e.symm).trans
    (map_smul (degreeZero (unitRep L)) c u)⟩

namespace First
variable [CharP K 2] [Algebra.FiniteType K A] (G : AffineGroup K A)
attribute [local instance] finite_first finite_dist

/-- The only normalization on an algebra homomorphism is the ordinary
extension convention, in positive degrees. -/
def OnSequences (f : Total G →ₐ[K] G.FirstExt) : Prop :=
  ∀ (n : ℕ) (e : Self G.aug n),
    f (summand G (n+1) (Strings.value G.firstGroup (Delta.invZero G.firstGroup) e)) =
      (G.extensionClass (n+1) (Extension.positive e).project).val

theorem algebraComparison_sequences : OnSequences G (algebraComparison G).toAlgHom :=
  fun n e => (algebraComparison_apply G (n+1) _).trans
    (congrArg Subtype.val (comparison_sequence G e))

theorem hom_on_summands (f : Total G →ₐ[K] G.FirstExt) (hf : OnSequences G f)
    (n : ℕ) : ∀ x, f (summand G n x) = algebraComparison G (summand G n x) := by
  cases n with
  | zero =>
    intro x
    obtain ⟨c, rfl⟩ := zero_spanned G.firstGroup x
    rw [map_smul, summand_one, map_smul, map_smul, map_one, map_one]
  | succ n =>
    refine (sequence_surjective G (derived G.firstGroup) (Delta.invZero G.firstGroup)
      (derived_universal G.firstGroup) n).forall.mpr ?_
    intro e
    exact (hf n e).trans (algebraComparison_sequences G n e).symm

/-- No grading condition, bijectivity, equivariance, or compatibility
with any comparison map is needed as a hypothesis here. -/
theorem hom_unique (f : Total G →ₐ[K] G.FirstExt) (hf : OnSequences G f) :
    f = (algebraComparison G).toAlgHom := by
  apply AlgHom.ext
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | of n x => exact hom_on_summands G f hf n x

/-- The printed Ext of the actual first kernel compared with the
universal derived invariants, normalized by the given exact sequences. -/
theorem rational_comparison :
    (derived G.firstGroup).Universal ∧
    ∃! e : Total G ≃ₐ[K] G.FirstExt, OnSequences G e.toAlgHom ∧
      RationalIso (action G) G.extAction e ∧
      ∀ n x, e x ∈ G.FirstExtq n ↔ x ∈ LinearMap.range (summand G n) := by
  refine ⟨derived_universal G.firstGroup, algebraComparison G,
    ⟨algebraComparison_sequences G, algebraComparison_rational G,
      algebraComparison_degree G⟩, ?_⟩
  intro e he
  exact AlgEquiv.ext fun x => DFunLike.congr_fun (hom_unique G e.toAlgHom he.1) x

end First
end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.First.algebraComparison_sequences
#print axioms CharTwo.RatCoh.First.hom_unique
#print axioms CharTwo.RatCoh.First.rational_comparison
