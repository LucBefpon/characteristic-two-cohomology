import CharTwo.BarScalarCochain

/-!
# Scalar extension as a graded cochain map

A product-preserving change on inputs intertwines every adjacent
face of the normalized bar differential. This gives a canonical
ring homomorphism on cohomology, commuting with degree projections.
-/

namespace CharTwo.Bar.Change
noncomputable section
open Cochain
set_option autoImplicit false

variable {K V L W : Type} [Field K] [Field L] [Algebra K L] [NonUnitalRing V] [Module K V]
    [NonUnitalRing W] [Module L W] (j : Change K L V W) [Module.Finite K V]

theorem cochain_shift (x : V) (f : Cochain K V) :
    shift (j.into x) (j.cochain f) = j.cochain (shift x f) := by
  apply j.unique
  intro l
  exact (j.cochain_apply f (x :: l)).trans (j.cochain_apply (shift x f) l).symm

theorem cochain_part (n : ℕ) (f : Cochain K V) :
    part L W n (j.cochain f) = j.cochain (part K V n f) := by
  apply j.unique
  intro l
  simp only [part_apply, List.length_map, j.cochain_apply]
  split <;> simp

theorem cochain_piece {f : Cochain K V} {q : ℕ} (hf : f ∈ piece K V q) :
    j.cochain f ∈ piece L W q := by
  have h := part_mem q (j.cochain f)
  rwa [j.cochain_part,part_same hf] at h

variable [IsScalarTower K V V] [SMulCommClass K V V]
    [IsScalarTower L W W] [SMulCommClass L W W]

theorem cochain_d (f : Cochain K V) :
    d L W (j.cochain f) = j.cochain (d K V f) := by
  apply j.unique
  intro l
  rw [j.cochain_apply]
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,d_cons,d_cons,j.cochain_shift,ih,map_add]
    congr 1
    cases l with
    | nil => exact (map_zero (algebraMap K L)).symm
    | cons y l =>
      change j.cochain f (j.into x * j.into y :: l.map j.into) = _
      rw [← j.mul]
      exact j.cochain_apply f (x*y::l)

def cycle : cycles K V →+* cycles L W where
  toFun z := ⟨j.cochain z.val,mem_cycles.mpr (by rw [j.cochain_d,d_cycle,map_zero])⟩
  map_one' := Subtype.ext (map_one j.cochain)
  map_zero' := Subtype.ext (map_zero j.cochain)
  map_add' a b := Subtype.ext (map_add j.cochain a.val b.val)
  map_mul' a b := Subtype.ext (map_mul j.cochain a.val b.val)

theorem cycle_val (z : cycles K V) : (j.cycle z).val = j.cochain z.val := rfl

def cohomology : H K V →+* H L W :=
  Ideal.Quotient.lift (boundaries K V) ((cls L W).toRingHom.comp j.cycle) <| by
    rintro z ⟨f,hf⟩
    apply cls_eq_zero_iff.mpr
    exact ⟨j.cochain f,(j.cochain_d f).trans (congrArg j.cochain hf)⟩

theorem cohomology_cls (z : cycles K V) :
    j.cohomology (cls K V z) = cls L W (j.cycle z) := rfl

theorem cohomology_component (q : ℕ) (x : H K V) :
    component L W q (j.cohomology x) = j.cohomology (component K V q x) := by
  obtain ⟨z,rfl⟩ := cls_surjective K V x
  rw [j.cohomology_cls,component_cls,component_cls,j.cohomology_cls]
  exact congrArg (cls L W) (Subtype.ext (j.cochain_part q z.val))

theorem cohomology_degree {q : ℕ} {x : H K V} (hx : x ∈ degree K V q) :
    j.cohomology x ∈ degree L W q := by
  have h := component_mem L W (j.cohomology x) q
  rwa [j.cohomology_component,component_same hx] at h

end
end CharTwo.Bar.Change
