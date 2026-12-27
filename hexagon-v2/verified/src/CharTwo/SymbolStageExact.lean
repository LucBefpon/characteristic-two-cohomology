import CharTwo.SymbolStage
import CharTwo.SymbolHull

/-!
# Tate exactness and dimensions of successive stages

Exactness of a single row follows from detection on the preceding
stage. The representative description of the lower-stage condition
does not require that detection assumption.
-/
namespace CharTwo.Symbol
open Frontier.Tate
noncomputable section
set_option autoImplicit false

variable {K V R C : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup R] [Module K R] [AddCommGroup C] [Module K C]

theorem rank_exact (i : R →ₗ[K] V) (p : V →ₗ[K] C) [Module.Finite K R] [Module.Finite K C]
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (ex : ∀ v, p v = 0 ↔ ∃ x, i x = v) :
    Module.Finite K V ∧ Module.finrank K V = Module.finrank K R + Module.finrank K C := by
  let := Module.Finite.of_exact (f := i) (g := p) ex hp
  refine ⟨inferInstance, ?_⟩
  have hk : p.ker = i.range := Submodule.ext ex
  rw [← p.finrank_range_add_finrank_ker, hk, LinearMap.finrank_range_of_inj hi,
    LinearMap.range_eq_top.mpr hp, finrank_top, add_comm]

namespace Stage
variable {s : V →ₗ[K] V}

/-- An explicit linear quotient, intertwining the two involutions. -/
structure Projection (P Q : Stage s) (u : C →ₗ[K] C) where
  le : P.space ≤ Q.space
  p : Q.space →ₗ[K] C
  surjective : Function.Surjective p
  kernel : ∀ x : Q.space, p x = 0 ↔ x.val ∈ P.space
  intertwine : ∀ x : Q.space, u (p x) = p (Q.act x)

namespace Projection
variable {P Q : Stage s} {u : C →ₗ[K] C} (q : Projection P Q u)

def fixedMap : fixed Q.act →ₗ[K] fixed u := onFixed q.p q.intertwine

def rowMap : fixed Q.act →ₗ[K] H u := (cls u).comp q.fixedMap

theorem rowMap_apply (x : fixed Q.act) : q.rowMap x = cls u (q.fixedMap x) := rfl

theorem zero_iff_lower (x : fixed Q.act) : q.rowMap x = 0 ↔ x.val.val ∈ P.lower Q := by
  rw [rowMap_apply, cls_zero]
  change (∃ y, y + u y = q.p x.val) ↔ _
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨v,rfl⟩ := q.surjective y
    have h : (x.val - (v + Q.act v)).val ∈ P.space := by
      apply (q.kernel _).mp
      rw [map_sub, map_add, ← q.intertwine, hy, sub_self]
    exact Submodule.mem_sup.mpr ⟨_,h,_,(Q.mem_norms _).mpr ⟨_,v.property,rfl⟩,sub_add_cancel _ _⟩
  · intro h
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp h
    obtain ⟨v,hv,rfl⟩ := (Q.mem_norms _).mp hb
    let w : Q.space := ⟨v,hv⟩
    let z : Q.space := ⟨a,q.le ha⟩
    have he : x.val = z + (w + Q.act w) := Subtype.ext hab.symm
    refine ⟨q.p w, ?_⟩
    rw [he, map_add, (q.kernel z).mpr ha, zero_add, map_add, q.intertwine]

include q in
theorem rank [CharP K 2] (e : V →ₗ[K] R)
    (hs : Function.Involutive s) (hu : Function.Involutive u)
    (kill : ∀ x, e (x + s x) = 0) (det : P.Detect e)
    [Module.Finite K (H P.act)] [Module.Finite K (H u)] :
    Module.Finite K (H Q.act) ∧
      Module.finrank K (H Q.act) = Module.finrank K (H P.act) + Module.finrank K (H u) := by
  let i := Submodule.inclusion q.le
  have hi : Function.Injective i := Submodule.inclusion_injective q.le
  have ex : ∀ v, q.p v = 0 ↔ ∃ a, i a = v := by
    intro v
    rw [q.kernel]
    exact ⟨fun h => ⟨⟨v.val,h⟩,rfl⟩,by rintro ⟨a,rfl⟩; exact a.property⟩
  have hd : ∀ a, P.act a = a → e (i a).val = 0 → ∃ x, x + P.act x = a := by
    intro a hf hz
    obtain ⟨b,hb,he⟩ := (P.mem_norms _).mp
      (det a.val a.property (congrArg Subtype.val hf) hz)
    exact ⟨⟨b,hb⟩,Subtype.ext he⟩
  obtain ⟨I,F,_,_,_,_,_,hinj,hsurj,hex⟩ := evaluation K _ _ _ _ P.act Q.act u i q.p
    (e.domRestrict Q.space) (P.involutive hs) (Q.involutive hs) hu hi q.surjective ex
    (fun _ => rfl) q.intertwine (fun x => kill x.val) hd
  exact rank_exact I F hinj hsurj hex

end Projection
end Stage
end
end CharTwo.Symbol
