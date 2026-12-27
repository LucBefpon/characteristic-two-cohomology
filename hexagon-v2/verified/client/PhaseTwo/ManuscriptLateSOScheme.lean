import PhaseTwo.ManuscriptLateSOOperator
import PhaseTwo.ManuscriptLateSpOrbitInvariants

/-! # Corollary 12.4, reduced orthogonal rank schemes in matrix coordinates

The vanishing ideal is taken on ordinary square-zero operators of given
rank bound. The last coordinate is absent in even dimension. The
identification with Pfaffian generators is an equality of ideals.
-/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open CharTwo CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields PhaseTwo.Clauses
open Pf (Polys evaluation)
def pos : SpVar n → Letter n × Letter n
  | .vec i => (i,i)
  | .mat i j _ => (i,j)

theorem pos_injective : Function.Injective (pos (n := n)) := by
  intro a b h
  cases a <;> cases b <;> simp only [pos,Prod.mk.injEq] at h <;>
    rcases h with ⟨h₁,h₂⟩ <;> subst_vars <;> first | rfl | omega

theorem finite (n : ℕ) : Finite (SpVar n) := Finite.of_injective pos pos_injective

attribute [local instance] finite

theorem eval_recover (φ : Polys K n →ₐ[K] K) :
    evaluation K ((spGenP K n).map φ) (fun i => φ (spGenV K n i)) = φ := by
  apply MvPolynomial.algHom_ext
  intro a
  rw [evaluation,MvPolynomial.aeval_X]
  cases a with
  | vec i => rfl
  | mat i j h =>
    change (spGenP K n).map φ i j = _
    rw [Matrix.map_apply,spGenP,Matrix.of_apply,dite_eq_left h]

variable (K)
def locusIdeal (n r : ℕ) (alt : Bool) : Ideal (Polys K n) :=
  ⨅ (P : Mat n K) (v : Letter n → K) (_ : RankPoint r alt P v), RingHom.ker (evaluation K P v)

abbrev Locus (n r : ℕ) (alt : Bool) := Polys K n ⧸ locusIdeal K n r alt

theorem locus_test (f : Polys K n) :
    f ∈ locusIdeal K n r alt ↔ ∀ (P : Mat n K) v, RankPoint r alt P v → evaluation K P v f = 0 := by
  simp only [locusIdeal,Ideal.mem_iInf,RingHom.mem_ker]

theorem top_rank {P : Mat n K} {v : Letter n → K} (h : operator alt P v^2 = 0) :
    (operator alt P v).rank ≤ n := by
  rw [pow_two] at h
  have he := Matrix.rank_add_rank_le_card_of_mul_eq_zero h
  simp only [Index,Tail,Letter,Fintype.card_sum,Fintype.card_fin] at he
  split at he <;> omega

variable [CharP K 2] [IsAlgClosed K]

theorem rank_ideal (n r : ℕ) (alt : Bool) :
    locusIdeal K n r alt = Pf.rankIdeal K n r alt := by
  ext f
  rw [locus_test]
  constructor
  · intro h
    apply (Pf.prime K n r alt).isRadical
    apply (CharTwo.Vertex.vanishes_iff_radical K _ _).mp
    intro φ hφ
    have hc := (Pf.rank_test φ.toRingHom).mp hφ
    exact (DFunLike.congr_fun (eval_recover φ).symm f).trans
      (h _ _ (rank_point_iff.mpr hc))
  intro h P v hp
  have hc := rank_point_iff.mp hp
  exact (Pf.eval_test hc.alt v).mpr hc h

theorem singularities (n r : ℕ) (alt : Bool) :
    IsIntegrallyClosed (Locus K n r alt) ∧ Gorenstein (Locus K n r alt) ∧
      StronglyFRegular (Locus K n r alt) := by
  unfold Locus
  rw [rank_ideal]
  exact Sp.pfaffian_singularities K n r alt

theorem full (n : ℕ) (alt : Bool) :
    locusIdeal K n n alt =
      Pf.presentation K n ⊔ Ideal.span {x | alt = true ∧ ∃ i, x = spGenV K n i} := by
  have he : Pf.presentation K n ⊔ Ideal.span {x | ∃ I : Col n, n < I.card ∧
      x = (Pf.extended (spGenP K n) (spGenV K n)).atSet I} = Pf.presentation K n := by
    have h := Pf.full_rank K n
    simpa only [Pf.rankIdeal,Bool.false_eq_true,false_and,Set.ofPred_false,Ideal.span_empty,
      sup_bot_eq] using h
  rw [rank_ideal,Pf.rankIdeal,he]

omit [CharP K 2] [IsAlgClosed K] in
theorem full_test (f : Polys K n) :
    f ∈ locusIdeal K n n alt ↔
      ∀ (P : Mat n K) v, Alternating P → (alt = true → v = 0) → operator alt P v ^ 2 = 0 →
        evaluation K P v f = 0 := by
  rw [locus_test]
  exact ⟨fun h P v ha hv hs => h _ _ ⟨ha,hv,hs,top_rank K hs⟩,
    fun h P v hz => h P v hz.1 hz.2.1 hz.2.2.1⟩

end
end PhaseTwo.ManuscriptLate.SO
