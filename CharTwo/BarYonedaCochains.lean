import CharTwo.BarYonedaRealization

/-!
# Reading the comparison map as a normalized bar cocycle

The augmentation identifies the trivial module with the zeroth kernel.
The Hom complex in the resolution is the actual normalized cochain
complex. Its grading projections make equality of classes in degree n+1
equivalent to a difference lifted from the n-th term.
-/
namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

abbrev unitObj : Obj A := ⟨Ground ε⟩
abbrev End := Hom (unitObj ε) (unitObj ε)
abbrev Self (n : ℕ) := Seq (unitObj ε) (unitObj ε) n
abbrev Cycle := ↥(cycles K (V ε))
abbrev Hd (n : ℕ) := ↥(degree K (V ε) n)

def into (z : Cycle ε) : ToI ε (unitObj ε) := homEquiv ε z.val

def unitMap : ToI ε (unitObj ε) := into ε 1

theorem unitMap_apply (x : Ground ε) : unitMap ε x = (start ε x).val := rfl

theorem lift_into (z w : Cycle ε) :
    (lift ε z.val).comp (into ε w) = into ε (z*w) := by
  apply LinearMap.ext
  intro x
  have hw : lift ε w.val (start ε x).val = into ε w x := by
    rw [start_val,LinearMap.map_smul_of_tower,lift_η]
    rfl
  rw [LinearMap.comp_apply,← hw]
  exact restricted_composition ε z.val w.val x

theorem lift_unitMap (z : Cycle ε) :
    (lift ε z.val).comp (unitMap ε) = into ε z := by
  rw [unitMap,lift_into,mul_one]

variable [Module.Finite K A]

theorem into_cocycle {n : ℕ} {z : Cycle ε} (h : z.val ∈ piece K (V ε) n) :
    Cocycle ε n (into ε z) := by
  refine ⟨(homEquiv_degree ε).mp h,?_⟩
  intro x
  change ((δ ε).comp (homEquiv ε z.val)) x = 0
  rw [← homEquiv_d,d_cycle,map_zero]
  rfl

theorem of_cocycle {n : ℕ} {v : ToI ε (unitObj ε)} (h : Cocycle ε n v) :
    ∃ z : Cycle ε, z.val ∈ piece K (V ε) n ∧ into ε z = v := by
  obtain ⟨z,rfl⟩ := (homEquiv ε).surjective v
  have hz : z ∈ cycles K (V ε) := by
    rw [mem_cycles]
    apply (homEquiv ε).injective
    rw [homEquiv_d,map_zero]
    exact LinearMap.ext h.closed
  exact ⟨⟨z,hz⟩,(homEquiv_degree ε).mpr h.atTerm,rfl⟩

theorem difference_iff {n : ℕ} {z w : Cycle ε}
    (hz : z.val ∈ piece K (V ε) (n+1)) (hw : w.val ∈ piece K (V ε) (n+1)) :
    Difference ε n (into ε z) (into ε w) ↔ cls K (V ε) z = cls K (V ε) w := by
  rw [cls_eq_iff]
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨f,rfl⟩ := (homEquiv ε).surjective t
    refine ⟨f,(homEquiv ε).injective ?_⟩
    rw [homEquiv_d,map_sub]
    exact LinearMap.ext h
  · rintro ⟨f,h⟩
    refine ⟨homEquiv ε (part K (V ε) n f),(homEquiv_degree ε).mp (part_mem n f),?_⟩
    have he := homEquiv_d ε (part K (V ε) n f)
    rw [d_part,h,map_sub,part_same hz,part_same hw,map_sub] at he
    exact fun x => LinearMap.congr_fun he.symm x

variable [CharP K 2]

theorem unit_identifies : Identifies ε 0 (unitMap ε) := by
  refine ⟨into_cocycle ε (z := 1) one_mem_piece,fun x y h => start_injective ε (Subtype.ext h),?_⟩
  intro z hz hd
  have hm : (⟨z,hz⟩ : term ε 0) ∈ LinearMap.ker (differential ε 0) :=
    LinearMap.mem_ker.mpr (Subtype.ext hd)
  rw [← exact_first] at hm
  obtain ⟨x,hx⟩ := hm
  exact ⟨x,congrArg Subtype.val hx⟩

theorem self_compare {n : ℕ} {e d : Self ε n} {z w : Cycle ε}
    (h : e.Rep ε 0 (unitMap ε) (into ε z)) (k : d.Rep ε 0 (unitMap ε) (into ε w)) :
    e.Same d ↔ cls K (V ε) z = cls K (V ε) w := by
  rw [Seq.classification (unit_identifies ε) h k]
  exact difference_iff ε ((homEquiv_degree ε).mpr h.right.atTerm)
    ((homEquiv_degree ε).mpr k.right.atTerm)

end
end CharTwo.Bar.Yoneda
