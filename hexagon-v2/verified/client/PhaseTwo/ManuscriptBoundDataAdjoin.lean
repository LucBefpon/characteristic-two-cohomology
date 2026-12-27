import PhaseTwo.ManuscriptBoundDataGraph

/-! # Corollary 10.3, extending a partial lift over a purely inseparable element -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BorelLift

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] {p : R →ₐ[K] S} {f : L →ₐ[K] S}
  {D : Subalgebra K (L × R)} {q : ℕ}

open Polynomial

/- A missing element x has minimal polynomial X^q - C (x^q) over
the first projection of the graph. Thus adjoining any lift does
not destroy injectivity of that projection. -/
theorem Graph.adjoin [Fact q.Prime] [CharP K q] (h : Graph q p f D)
    (hp : Function.Surjective p) {w : L × R} (he : p w.2 = f w.1)
    (hn : ∀ z ∈ D, z.1 ≠ w.1) :
    Graph q p f (Algebra.adjoin K (insert w (D : Set (L × R)))) := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) q (Fact.out : q.Prime).ne_zero
  let := (h.field hp).toField
  let c : D := ⟨w^q,h.powers _ _ he⟩
  let P : D[X] := X^q - C c
  have hi : Irreducible P := by
    refine irreducible_X_pow_sub_C_of_prime (Fact.out : q.Prime) ?_
    intro b hb
    apply hn b b.property
    exact frobenius_inj L q (congrArg (fun t : D => t.val.1) hb)
  let := Fact.mk hi
  have hw : eval₂ D.val.toRingHom w P = 0 := by
    rw [show P = _ from rfl,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
    exact sub_self _
  let φ := AdjoinRoot.lift D.val.toRingHom w hw
  have hr (z : L × R) (hz : z ∈ D) : z ∈ φ.range :=
    ⟨AdjoinRoot.of P ⟨z,hz⟩,AdjoinRoot.lift_of hw⟩
  have hx (z : L × R) (hz : z ∈ Algebra.adjoin K (insert w (D : Set (L × R)))) :
      p z.2 = f z.1 ∧ z ∈ φ.range := by
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl|hz
      · exact ⟨he,AdjoinRoot.root P,AdjoinRoot.lift_root hw⟩
      exact ⟨h.reduces _ hz,hr z hz⟩
    | algebraMap a => exact ⟨h.reduces _ (D.algebraMap_mem a),hr _ (D.algebraMap_mem a)⟩
    | add x y _ _ h₁ h₂ =>
      exact ⟨by rw [Prod.snd_add,Prod.fst_add,map_add,h₁.1,h₂.1,map_add],
        φ.range.add_mem h₁.2 h₂.2⟩
    | mul x y _ _ h₁ h₂ =>
      exact ⟨by rw [Prod.snd_mul,Prod.fst_mul,map_mul,h₁.1,h₂.1,map_mul],
        φ.range.mul_mem h₁.2 h₂.2⟩
  refine ⟨fun x y hxy => Algebra.subset_adjoin (Set.mem_insert_of_mem _ (h.powers x y hxy)),
    fun z hz => (hx z hz).1,?_⟩
  intro z hz he'
  obtain ⟨u,rfl⟩ := (hx z hz).2
  have hu : u = 0 := ((RingHom.fst L R).comp φ).injective
    (he'.trans (map_zero ((RingHom.fst L R).comp φ)).symm)
  rw [hu,map_zero]
  rfl

end BorelLift

end
end PhaseTwo.ManuscriptBound
