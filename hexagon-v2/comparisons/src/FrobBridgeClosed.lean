import FrobBridgeSupport
import FrobBridgeIdeal
import FrobBridgeAtlas

/-! The reduced closed subspace as a locally ringed space on the
subtype.  Evaluate the existing sheaf on the largest ambient open
having the prescribed trace on Z. -/
namespace FrobBridge.Closed
open TopologicalSpace Char2Atlas Char2Atlas.Reduced
noncomputable section
set_option autoImplicit false

variable {K E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} [∀ y, IsLocalRing (L y)] {Z : Set Y}
    {U V : Opens Y} {A B : Opens Z}

theorem fibre_nontrivial (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)] (x : Z) :
    Nontrivial (Fibre L Z x.val) := by
  have h : germIdeal L Z x.val ≤ IsLocalRing.maximalIdeal (L x.val) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨W,hw,s,hs,rfl⟩
    exact mem_vanishing.mp hs ⟨x.val,hw⟩ x.property
  exact Ideal.Quotient.nontrivial_iff.mpr fun e =>
    Ideal.one_notMem (IsLocalRing.maximalIdeal (L x.val)) (h (e.symm ▸ Submodule.mem_top))

theorem fibre_local (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)] (x : Z) :
    IsLocalRing (Fibre L Z x.val) := by
  let := fibre_nontrivial L x
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

/-- The small-cover gluing law includes the empty cover of the empty open. -/
theorem glue (hz : IsClosed Z) {ι : Type} (W : ι → Opens Z) (i : ∀ a, W a ≤ A)
    (cov : ∀ x : A, ∃ a, x.val ∈ W a)
    (s : ∀ a, Sections L Z (ambient hz (W a)))
    (h : ∀ a b, res L Z (ambient_mono hz (inf_le_left : W a ⊓ W b ≤ W a)) (s a) =
      res L Z (ambient_mono hz inf_le_right) (s b)) :
    ∃! t : Sections L Z (ambient hz A), ∀ a, res L Z (ambient_mono hz (i a)) t = s a := by
  by_cases hn : Nonempty ι
  · have cover : ∀ x : ambient hz A, ∃ a, x.val ∈ ambient hz (W a) := by
      intro x
      by_cases hx : x.val ∈ Z
      · obtain ⟨a,ha⟩ := cov ⟨⟨x.val,hx⟩,x.property hx⟩
        exact ⟨a,fun _ => ha⟩
      exact ⟨hn.some,fun h' => (hx h').elim⟩
    apply Reduced.sheaf (fun a => ambient hz (W a)) _ cover s
    intro a b
    apply Reduced.ext
    intro x
    have hx : x.val ∈ ambient hz (W a ⊓ W b) :=
      fun k => ⟨x.property.1 k,x.property.2 k⟩
    exact congrArg (fun u : Sections L Z (ambient hz (W a ⊓ W b)) => u.val ⟨x.val,hx⟩) (h a b)
  refine ⟨0,fun a => (hn ⟨a⟩).elim,fun _ _ => ext_on hz fun x hx => ?_⟩
  obtain ⟨a,_⟩ := cov ⟨⟨x.val,hx⟩,x.property hx⟩
  exact (hn ⟨a⟩).elim

def atGerm (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)] (hz : IsClosed Z)
    {x : Z} (h : x ∈ A) : Sections L Z (ambient hz A) →+* Fibre L Z x.val where
  toFun t := t.val ⟨x.val,fun _ => h⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable [CharP K 2]

theorem fibre_reduced (r : Representatives L) (Z : Set Y) (y : Y) :
    IsReduced (Fibre L Z y) := by
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  rintro b ⟨n,hb⟩
  obtain ⟨U,hu,s,rfl⟩ := r y b
  have he : atPoint L Z hu (s ^ n) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [map_pow]
    exact hb
  obtain ⟨V,hv,i,hh⟩ := (zero_iff r hu (s ^ n)).mp he
  rw [map_pow] at hh
  have hr : (vanishing L Z V).IsRadical := (atlas L r).ideal_radical Z V
  exact (mem_germIdeal r).mpr ⟨V,hv,restrict i s,hr ⟨n,hh⟩,rfl⟩

def space (r : Representatives L) (hz : IsClosed Z) : Space where
  pts := Z
  top := inferInstance
  obj A := Sections L Z (ambient hz A)
  ring _ := inferInstance
  res i := res L Z (ambient_mono hz i)
  res_id _ _ := rfl
  res_comp _ _ _ := rfl
  glue W i h := glue hz W i h
  two A := by
    rw [← map_ofNat (reduce L Z (ambient hz A)) 2, two_zero K (Sec L _), map_zero]
  stalk x := Fibre L Z x.val
  stalkRing _ := inferInstance
  isLocal := fibre_local L
  germ := fun h => atGerm L hz h
  germ_res := by intro A B i x hx s; rfl
  rep := by
    intro x b
    obtain ⟨U,h,s,he⟩ := onto_germs r b
    let V : Opens Z := preimage continuous_subtype_val U
    have hx : x.val ∈ ambient hz V := fun _ => h
    exact ⟨V,h,extend L hz (trace hz U) s,
      (extend_at hz (trace hz U) s ⟨x.val,hx⟩ x.property).trans he⟩
  eq_germ := by
    intro A B x ha hb s t e
    obtain ⟨U,hu,i,j,h⟩ := (eq_germ_iff r (y := x.val) (fun _ => ha) (fun _ => hb) s t).mp e
    let V : Opens Z := preimage continuous_subtype_val U
    have k : V ≤ A := fun y hy => i hy y.property
    have l : V ≤ B := fun y hy => j hy y.property
    refine ⟨V,hu,k,l,ext_on hz fun z hz' => ?_⟩
    exact congrArg (fun u : Sections L Z U => u.val ⟨z.val,z.property hz'⟩) h

#print axioms fibre_nontrivial
#print axioms fibre_local
#print axioms fibre_reduced
#print axioms glue
#print axioms space

end
end FrobBridge.Closed
