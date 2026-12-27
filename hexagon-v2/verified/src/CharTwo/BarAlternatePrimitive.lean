import CharTwo.BarAlternateLift

/-!
# Projection onto a homogeneous summand

Restricting a nullhomotopy to the augmentation gives a primitive.
Projecting to the previous term always supplies one of the proper
degree. At degree zero the boundary condition is equality.
-/

namespace CharTwo.Bar.Alternate.Model
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {ε : A →ₐ[K] K}
    (R S : Model ε)


def proj (q : ℕ) : Module.End A R.space :=
  R.assemble fun n => if n = q then (R.term n).subtype else 0

theorem proj_same (n : ℕ) {x : R.space} (hx : x ∈ R.term n) : R.proj n x = x := by
  rw [proj,R.assemble_apply _ n hx,ite_eq_left rfl]
  rfl

theorem proj_other {q n : ℕ} (h : n ≠ q) {x : R.space} (hx : x ∈ R.term n) :
    R.proj q x = 0 := by
  rw [proj,R.assemble_apply _ n hx,ite_eq_right h]
  rfl

theorem proj_mem (q : ℕ) (x : R.space) : R.proj q x ∈ R.term q := by
  have he : (⨆ n, R.term n) ≤ Submodule.comap (R.proj q) (R.term q) := by
    refine iSup_le fun n y hy => ?_
    change R.proj q y ∈ R.term q
    by_cases h : n = q
    · subst q; rwa [R.proj_same _ hy]
    rw [R.proj_other h hy]
    exact Submodule.zero_mem _
  rw [R.exhaustive] at he
  exact he Submodule.mem_top

theorem proj_zero_d (x : R.space) : R.proj 0 (R.d x) = 0 := by
  have he : (R.proj 0).comp R.d = 0 := by
    apply R.linear_ext
    intro n y hy
    exact R.proj_other (Nat.succ_ne_zero n) (R.up n y hy)
  exact LinearMap.congr_fun he x

theorem proj_succ_d (q : ℕ) (x : R.space) :
    R.proj (q+1) (R.d x) = R.d (R.proj q x) := by
  have he : (R.proj (q+1)).comp R.d = R.d.comp (R.proj q) := by
    apply R.linear_ext
    intro n y hy
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    by_cases h : n = q
    · subst q
      rw [R.proj_same _ hy,R.proj_same _ (R.up n y hy)]
    rw [R.proj_other (Nat.succ_ne_succ_iff.mpr h) (R.up n y hy),R.proj_other h hy,map_zero]
  exact LinearMap.congr_fun he x

abbrev Cochain := Ground ε →ₗ[A] R.space

def Boundary (z : R.Cochain) : Prop := ∃ w : R.Cochain, R.d.comp w = z

def Primitive (w : R.Cochain) (q : ℕ) : Prop :=
  (q = 0 → w = 0) ∧ (∀ c, w c ∈ R.term (q-1))

variable {R S} {q : ℕ} {z : R.Cochain}

theorem Boundary.homogeneous (h : R.Boundary z) (hz : ∀ c, z c ∈ R.term q) :
    ∃ w : R.Cochain, R.Primitive w q ∧ R.d.comp w = z := by
  obtain ⟨w,rfl⟩ := h
  cases q with
  | zero =>
    refine ⟨0,⟨fun _ => rfl,fun _ => Submodule.zero_mem _⟩,?_⟩
    rw [LinearMap.comp_zero]
    ext c
    exact (R.proj_zero_d (w c)).symm.trans (R.proj_same 0 (hz c))
  | succ n =>
    refine ⟨(R.proj n).comp w,⟨fun h => (Nat.succ_ne_zero _ h).elim,
        fun c => R.proj_mem _ _⟩,?_⟩
    ext c
    exact (R.proj_succ_d n (w c)).symm.trans (R.proj_same _ (hz c))

theorem boundary_zero_iff (hz : ∀ c, z c ∈ R.term 0) :
    R.Boundary z ↔ z = 0 := by
  constructor
  · intro h
    obtain ⟨w,hw,hz'⟩ := h.homogeneous hz
    rw [← hz',hw.1 rfl,LinearMap.comp_zero]
  · rintro rfl
    exact ⟨0,LinearMap.comp_zero _⟩

theorem Homotopic.restrict {f g : R.Arrow S} (h : R.Homotopic S f g) :
    S.Boundary ((f-g).comp R.start) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u.comp R.start,?_⟩
  rw [← hu]
  ext c
  simp [delta_apply]

end
end CharTwo.Bar.Alternate.Model
