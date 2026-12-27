import FrobBridgeArrow

/-! The ideal of sections vanishing in the residue fields along a set.
Compatibility is factorization of a morphism of module sheaves. -/
namespace FrobBridge.Space
open CategoryTheory TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {X : Space} {U V : Opens X.pts} {Z W : Set X.pts}

def ideal (X : Space) (Z : Set X.pts) (U : Opens X.pts) : Ideal (X.obj U) :=
  ⨅ x : U, ⨅ _ : x.val ∈ Z, (IsLocalRing.maximalIdeal (X.stalk x.val)).comap
    (X.germ x.property)

theorem mem_ideal {s : X.obj U} :
    s ∈ X.ideal Z U ↔ ∀ x : U, x.val ∈ Z →
      X.germ x.property s ∈ IsLocalRing.maximalIdeal (X.stalk x.val) := by
  simp only [ideal, Ideal.mem_iInf, Ideal.mem_comap]

theorem ideal_radical (X : Space) (Z : Set X.pts) (U : Opens X.pts) :
    (X.ideal Z U).IsRadical := by
  rintro s ⟨n,h⟩
  apply mem_ideal.mpr
  intro x hx
  have ht := mem_ideal.mp h x hx
  rw [map_pow] at ht
  have hp : (IsLocalRing.maximalIdeal (X.stalk x.val)).IsPrime := inferInstance
  exact hp.mem_of_pow_mem n ht

theorem ideal_mono (h : Z ⊆ W) (U : Opens X.pts) : X.ideal W U ≤ X.ideal Z U :=
  fun _ hs => mem_ideal.mpr fun x hx => mem_ideal.mp hs x (h hx)

theorem ideal_res (i : V ≤ U) {s : X.obj U} (hs : s ∈ X.ideal Z U) :
    X.res i s ∈ X.ideal Z V := by
  apply mem_ideal.mpr
  intro x hx
  rw [X.germ_res]
  exact mem_ideal.mp hs (Opens.inclusion i x) hx

def idealModule (X : Space) (Z : Set X.pts) : Modules X where
  obj U := X.ideal Z U
  group _ := inferInstance
  mod _ := inferInstance
  res i := {
    toFun s := ⟨X.res i s.val, ideal_res i s.property⟩
    map_zero' := Subtype.ext (map_zero _)
    map_add' _ _ := Subtype.ext (map_add _ _ _) }
  res_id _ s := Subtype.ext (X.res_id _ s.val)
  res_comp i j s := Subtype.ext (X.res_comp i j s.val)
  res_smul i r s := Subtype.ext (map_mul (X.res i) r s.val)
  glue := by
    intro U ι W sub cov s h
    obtain ⟨t,ht,hu⟩ := X.glue W sub cov (fun a => (s a).val)
      (fun i j => congrArg Subtype.val (h i j))
    have hm : t ∈ X.ideal Z U := by
      apply mem_ideal.mpr
      intro x hx
      obtain ⟨a,ha⟩ := cov x
      have hk := (s a).property
      rw [← ht a] at hk
      have he := mem_ideal.mp hk ⟨x.val,ha⟩ hx
      rw [X.germ_res] at he
      exact he
    exact ⟨⟨t,hm⟩,fun a => Subtype.ext (ht a),fun b hb =>
      Subtype.ext (hu b.val (fun a => congrArg Subtype.val (hb a)))⟩

def inclusion (X : Space) (Z : Set X.pts) : X.idealModule Z ⟶ X.structureModule where
  app U := (X.ideal Z U).subtype
  natural _ _ := rfl

def Stable (σ : X.FromFrob) (Z : Set X.pts) : Prop :=
  ∀ U (s : X.obj U), s ∈ X.ideal Z U → sectionsOf σ U s ∈ X.ideal Z U

def onIdeal {σ : X.FromFrob} (h : Stable σ Z) :
    (push X.absolute).obj (X.idealModule Z) ⟶ X.idealModule Z where
  app U := {
    toFun s := ⟨sectionsOf σ U s.val, h U _ s.property⟩
    map_add' _ _ := Subtype.ext (map_add (sectionsOf σ U) _ _)
    map_smul' r s := Subtype.ext (sectionsOf_linear σ U r s.val) }
  natural i s := Subtype.ext (σ.natural i s.val)

theorem stable_iff (σ : X.FromFrob) (Z : Set X.pts) :
    Stable σ Z ↔ ∃! l : (push X.absolute).obj (X.idealModule Z) ⟶ X.idealModule Z,
      (push X.absolute).map (X.inclusion Z) ≫ σ = l ≫ X.inclusion Z := by
  constructor
  · intro h
    refine ⟨onIdeal h,rfl,fun l hl => Modules.ext fun U s => ?_⟩
    exact Subtype.ext (congrArg (fun u : (push X.absolute).obj (X.idealModule Z) ⟶
      X.structureModule => u.app U s) hl.symm)
  · rintro ⟨l,hl,_⟩ U s hs
    have he : sectionsOf σ U s = (l.app U ⟨s,hs⟩).val :=
      congrArg (fun u : (push X.absolute).obj (X.idealModule Z) ⟶
        X.structureModule => u.app U ⟨s,hs⟩) hl
    rw [he]
    exact (l.app U ⟨s,hs⟩).property

#print axioms ideal_radical
#print axioms idealModule
#print axioms onIdeal
#print axioms stable_iff

end
end FrobBridge.Space
