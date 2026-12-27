import CharTwo.BarAlternateEquiv

/-!
# Cohomology of Hom(ground,I) for any resolution I

Cycles are maps landing in the q-th term and killed by the next
differential. Boundaries are images of the preceding differential
on Hom, with no incoming boundaries at q=0.
-/

namespace CharTwo.Bar.Alternate.Model
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {ε : A →ₐ[K] K}
    (R S : Model ε)


def Z (q : ℕ) : Submodule K R.Cochain where
  carrier := {z | R.Cycle z q}
  zero_mem' := ⟨fun _ => (R.term _).zero_mem,fun _ => map_zero _⟩
  add_mem' := by
    rintro z w ⟨hz,he⟩ ⟨hw,hf⟩
    exact ⟨fun c => (R.term _).add_mem (hz c) (hw c),
      fun c => by rw [LinearMap.add_apply,map_add,he,hf,zero_add]⟩
  smul_mem' := by
    rintro a z ⟨hz,he⟩
    exact ⟨fun c => (R.term _).smul_of_tower_mem a (hz c),
      fun c => by rw [LinearMap.smul_apply,R.d.map_smul_of_tower,he,smul_zero]⟩

def B (q : ℕ) : Submodule K (R.Z q) where
  carrier := {z | R.Boundary z.val}
  zero_mem' := ⟨0,LinearMap.comp_zero _⟩
  add_mem' := by
    rintro z w ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [LinearMap.comp_add,hu,hv]; rfl⟩
  smul_mem' := by
    rintro a z ⟨u,hu⟩
    refine ⟨a • u,?_⟩
    ext c
    exact (R.d.map_smul_of_tower a (u c)).trans (congrArg (a • ·) (LinearMap.congr_fun hu c))

theorem mem_B_zero (z : R.Z 0) : z ∈ R.B 0 ↔ z = 0 :=
  (boundary_zero_iff z.property.1).trans ⟨fun h => Subtype.ext h,fun h => by rw [h]; rfl⟩

theorem mem_B_succ (q : ℕ) (z : R.Z (q+1)) :
    z ∈ R.B (q+1) ↔ ∃ w : Ground ε →ₗ[A] R.term q, ∀ c, R.d (w c).val = z.val c := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := Boundary.homogeneous h z.property.1
    exact ⟨u.codRestrict _ hu.2,fun c => LinearMap.congr_fun he c⟩
  rintro ⟨w,hw⟩
  exact ⟨(R.term _).subtype.comp w,LinearMap.ext hw⟩

abbrev Cohomology (q : ℕ) := ↥(R.Z q) ⧸ R.B q

def classOf (q : ℕ) : R.Z q →ₗ[K] R.Cohomology q := (R.B q).mkQ

theorem classOf_surjective (q : ℕ) : Function.Surjective (R.classOf q) :=
  (R.B q).mkQ_surjective

theorem classOf_eq_iff {q : ℕ} {z w : R.Z q} :
    R.classOf q z = R.classOf q w ↔ R.Boundary (z.val-w.val) :=
  Submodule.Quotient.eq (R.B q)

variable [CharP K 2] {p q : ℕ}

def restrict (F : R.cycles) (hF : R.Raises R F.val q) : R.Z q :=
  ⟨F.val.comp R.start,fun c => by
      simpa only [zero_add,LinearMap.comp_apply] using hF 0 _ (R.first c),
    fun c => by rw [LinearMap.comp_apply,R.closed F _,R.d_start,map_zero]⟩

theorem restrict_eq_iff {F G : R.cycles} (hF : R.Raises R F.val q) (hG : R.Raises R G.val q) :
    R.classOf q (R.restrict F hF) = R.classOf q (R.restrict G hG) ↔ R.cls F = R.cls G := by
  rw [R.classOf_eq_iff,R.cls_eq_iff_restrict hF hG,LinearMap.sub_comp]
  rfl

theorem restrict_surjective (z : R.Z q) :
    ∃ F : R.cycles, ∃ hF : R.Raises R F.val q, R.restrict F hF = z := by
  obtain ⟨f,hc,hf,hs⟩ := R.lift_cycle R z.property
  exact ⟨⟨f,(R.chain_iff R _).mpr hc⟩,hf,Subtype.ext (LinearMap.ext hs)⟩

theorem represents (x : R.grade q) :
    ∃ F : R.cycles, R.Raises R F.val q ∧ R.cls F = x.val := x.property

def value (x : R.grade q) : R.Cohomology q :=
  R.classOf q (R.restrict (R.represents x).choose (R.represents x).choose_spec.1)

theorem value_eq (x : R.grade q) (F : R.cycles) (hF : R.Raises R F.val q)
    (he : R.cls F = x.val) : R.value x = R.classOf q (R.restrict F hF) :=
  (R.restrict_eq_iff _ _).mpr ((R.represents x).choose_spec.2.trans he.symm)

def toHom (q : ℕ) : R.grade q →ₗ[K] R.Cohomology q where
  toFun := R.value
  map_add' x y := by
    obtain ⟨F,hF,hx⟩ := R.represents x
    obtain ⟨G,hG,hy⟩ := R.represents y
    rw [R.value_eq x F hF hx,R.value_eq y G hG hy,
      R.value_eq (x+y) (F+G) (hF.add hG) (by rw [map_add,hx,hy]; rfl),← map_add]
    rfl
  map_smul' a x := by
    obtain ⟨F,hF,hx⟩ := R.represents x
    have h : R.Raises R (a • F).val q :=
      fun n y hy => (R.term _).smul_of_tower_mem a (hF n y hy)
    rw [R.value_eq x F hF hx,R.value_eq (a • x) (a • F) h (by rw [map_smul,hx]; rfl),
      RingHom.id_apply,← map_smul]
    rfl

theorem toHom_bijective (q : ℕ) : Function.Bijective (R.toHom q) := by
  constructor
  · intro x y h
    exact Subtype.ext ((R.represents x).choose_spec.2.symm.trans
      (((R.restrict_eq_iff _ _).mp h).trans (R.represents y).choose_spec.2))
  · intro y
    obtain ⟨z,rfl⟩ := R.classOf_surjective q y
    obtain ⟨F,hF,rfl⟩ := R.restrict_surjective z
    exact ⟨⟨R.cls F,F,hF,rfl⟩,R.value_eq _ F hF rfl⟩

def cohomologyEquiv (q : ℕ) : R.grade q ≃ₗ[K] R.Cohomology q :=
  LinearEquiv.ofBijective (R.toHom q) (R.toHom_bijective q)

theorem cohomologyEquiv_apply (x : R.grade q) (F : R.cycles) (hF : R.Raises R F.val q)
    (he : R.cls F = x.val) :
    R.cohomologyEquiv q x = R.classOf q (R.restrict F hF) := R.value_eq x _ _ he

end
end CharTwo.Bar.Alternate.Model
