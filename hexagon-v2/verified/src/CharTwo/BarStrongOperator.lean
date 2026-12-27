import CharTwo.BarStrongTrace
import CharTwo.BarStrongAdjoint

/-!
# Lifting a splitting without changing its Frobenius exponent
Transport a selected component along the polynomial-module splitting,
take the top coordinate, and recover the ring-valued operator by the
perfect multiplication pairing. Only the top-symbol calculation is
needed on the finite list of polynomial basis vectors.
-/
noncomputable section
namespace CharTwo.Vertex.Transfer.Height

open Free Regular MvPolynomial FRegular
set_option autoImplicit false

variable {I σ B K C R : Type} [Field K] [CommRing C] [CommRing R] [Algebra K C] [Algebra K R]
  {J : Increasing K R} {H : ℤ → C → Prop} {E : Height K J H}
  {d : ℕ} {w : B → ℕ} {r : σ → C} {g : B → C} {s : σ → R} {u : B → R}

open Injective

namespace Lifts

variable [Fintype σ] [Fintype B] [CharP C 2] [CharP R 2] [IsDomain R]
  (U : E.Lifts d w r g s u) (Q : Coarse J d w s u)
  (hi : LinearIndependent K (word r g)) (hs : Submodule.span K (Set.range (word r g)) = ⊤)
  (hw : Symmetric w) (G : Grading (algebraMap K C) H)

include U Q hi hs hw G in
theorem lift_split {e n : ℕ} {f : C →+ C} {x : R} {z : C}
    (hx : E.A.Rep n z x) (hf : FLinear e f) (hz : f z = 1) :
    ∃ t : R →+ R, FLinear e t ∧ t x = 1 := by
  obtain ⟨L,hl⟩ := choice_of_words U.term hi hs
  let := (aeval (R := K) s).toRingHom.toAlgebra
  have hm (p : Poly σ K) : algebraMap (Poly σ K) R p = aeval s p := rfl
  obtain ⟨b,τ,ht⟩ := hw
  have hb (j : B) : w j ≤ w b := by rw [← ht j]; exact Nat.le_add_right _ _
  let m := Q.linearCoord hm b
  have hp : Function.Bijective (Coind.adjoint (A := R) m) :=
    Q.adjoint_of_surjective hm (U.onto_pairing Q hi ht)
  let a := (Q.coord b).toAddMonoidHom.comp (L.transported G e n f)
  have ha (p : Poly σ K) (y : R) : a ((algebraMap (Poly σ K) R p)^(2^e)*y) = p*a y := by
    change Q.coord b (L.transported G e n f ((algebraMap (Poly σ K) R p)^(2^e)*y)) =
      p * Q.coord b (L.transported G e n f y)
    rw [hm, L.transported_polynomial G e n f hl hs hf, Q.coord_mul_eval]
  refine ⟨_,recoverOperator_mul ha m hp, hp.injective ?_⟩
  rw [recoverOperator_adjoint]
  change (dualOperator ha x).lin = (Coind.adjoint (A := R) m 1).lin
  apply (Q.moduleBasis hm).ext
  intro j
  rw [Q.moduleBasis_apply]
  change a ((u j)^(2^e)*x) = m (u j * 1)
  rw [mul_one]
  exact U.coord_test Q hi L G hb hx hf hz j

end Lifts

theorem leading_exists (E : Height K J H) {x : R} (hx : x ≠ 0) :
    ∃ n : ℕ, ∃ z : C, z ≠ 0 ∧ E.A.Rep n z x := by
  let L : HeightChoice E := (E.A.choose (concentratedGrading K C) (concentratedGrading K R)).some
  have hh : L.equiv.symm x ≠ 0 := fun h => hx (L.equiv.symm.injective (h.trans (map_zero _).symm))
  obtain ⟨n,hz,ht⟩ := E.A.top hh
  have h := L.highest ht
  rw [show L.lift (L.equiv.symm x) = x from L.equiv.apply_symm_apply _] at h
  exact ⟨n,_,hz,h⟩

variable (E : Height K J H) (G : Grading (algebraMap K C) H)

include E G in
theorem strong_of_basis [Fintype σ] [Fintype B] [IsDomain C] [CharP K 2] (hd : 0 < d)
    (hr : ∀ i, H d (r i)) (hg : ∀ i, H (w i) (g i))
    (hi : LinearIndependent K (word r g)) (hs : Submodule.span K (Set.range (word r g)) = ⊤)
    (hw : Symmetric w) (h : FRegular.Strong C) : FRegular.Strong R := by
  let := Associated.domain E.equiv E.bottom
  let := CharP.of_ringHom_of_ne_zero (algebraMap K C) 2 (by decide)
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  choose s hs' using fun i => E.representative (hr i)
  choose u hu using fun i => E.representative (hg i)
  have U : E.Lifts d w r g s u := ⟨hs',hu⟩
  let Q := U.coarse G hd hr hg hi hs
  intro x hx
  obtain ⟨n,z,hz,he⟩ := E.leading_exists hx
  obtain ⟨e,f,hf,h1⟩ := h z hz
  exact ⟨e,U.lift_split Q hi hs hw G he hf h1⟩

end CharTwo.Vertex.Transfer.Height
