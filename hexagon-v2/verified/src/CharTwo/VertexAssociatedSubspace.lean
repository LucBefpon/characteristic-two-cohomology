import CharTwo.VertexAssociatedSplit

/-!
# Subspaces defined by a filtration-compatible projection

Take a subspace S of one internal degree in the associated graded,
and T in the original space. A projection into T need only preserve
symbols lying in S. Composing this projection with the chosen lift
then gives a linear equivalence S ≃ T.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer.Associated

open Regular
set_option autoImplicit false

variable {K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    {J : Increasing K R} {A : Associated K J HC HR}
    {S : Submodule K C} {T : Submodule K R} {q : ℤ}
    {P : R →ₗ[K] R}

structure Subspace (A : Associated K J HC HR) (q : ℤ)
    (S : Submodule K C) (T : Submodule K R) (P : R →ₗ[K] R) : Prop where
  pure : ∀ x ∈ S, HC q x
  closed : ∀ n, ∀ x ∈ S, A.proj n x ∈ S
  image : ∀ y, HR q y → P y ∈ T
  preserve : ∀ {n : ℕ} {x y}, A.Rep n x y → x ∈ S → A.Rep n x (P y)
  source : ∀ {n : ℕ} {x y}, A.Rep n x y → y ∈ T → x ∈ S

namespace Subspace

variable (h : A.Subspace q S T P) {G : Grading (algebraMap K C) HC}
    {L : Grading (algebraMap K R) HR} (B : Choice A G L)

def map (h : A.Subspace q S T P) (B : Choice A G L) : S →ₗ[K] T :=
  ((P.comp B.lift).comp S.subtype).codRestrict T fun x => h.image _
    ((B.graded q x.val).mpr (h.pure _ x.property))

theorem map_val (x : S) : (h.map B x).val = P (B.lift x.val) := rfl

theorem injective : Function.Injective (h.map B) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext
  by_contra hn
  obtain ⟨n,hp,hq⟩ := A.top hn
  have hr := h.preserve (B.highest hq) (h.closed n _ x.property)
  apply hp
  apply hr.zero_of_lower
  rw [← h.map_val B x,hx]
  exact Submodule.zero_mem _

theorem surjective : Function.Surjective (h.map B) := by
  have aux (n : ℕ) (y : T) (hy : y.val ∈ J.space ((n : ℤ)-1)) :
      ∃ x, h.map B x = y := by
    induction n generalizing y with
    | zero =>
      have hz := A.zero_low (show ((0 : ℕ) : ℤ)-1 < 0 by decide) ⟨y.val,hy⟩
      exact ⟨0,(map_zero _).trans (Subtype.ext hz.symm)⟩
    | succ n ih =>
      rw [Nat.cast_succ,add_sub_cancel_right] at hy
      let z := A.equiv.symm (J.term n ⟨y.val,hy⟩)
      have hr : A.Rep n z y.val := ⟨hy,(A.equiv.apply_symm_apply _).symm⟩
      let x : S := ⟨z,h.source hr y.property⟩
      have he := B.represent n z
      rw [hr.fixed] at he
      have hp : A.Rep n z (h.map B x).val := h.preserve he x.property
      obtain ⟨hl,hz⟩ := hp
      have hdiff : (y - h.map B x).val ∈ J.space ((n : ℤ)-1) :=
        (J.term_eq_iff ⟨y.val,hy⟩ ⟨(h.map B x).val,hl⟩).mp (hr.choose_spec.trans hz.symm)
      obtain ⟨w,hw⟩ := ih _ hdiff
      exact ⟨w+x,by rw [map_add,hw,sub_add_cancel]⟩
  intro y
  obtain ⟨m,hm⟩ := J.exhaustive y.val
  exact aux (m.toNat+1) y (J.mono (by omega) hm)

def equiv (h : A.Subspace q S T P) (G : Grading (algebraMap K C) HC)
    (L : Grading (algebraMap K R) HR) : S ≃ₗ[K] T :=
  let B := (A.choose G L).some
  LinearEquiv.ofBijective (h.map B) ⟨h.injective B,h.surjective B⟩

end Subspace
end CharTwo.Vertex.Transfer.Associated
