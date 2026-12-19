import CharTwo.BarAlternateHomotopy

/-!
# Derived endomorphisms for an arbitrary injective resolution

The quotient uses the full endomorphism algebra. In each nonnegative
degree, equality in this quotient is exactly homogeneous chain homotopy.
-/

namespace CharTwo.Bar.Alternate.Model
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {ε : A →ₐ[K] K}
    (R S : Model ε)


theorem delta_zero : R.delta S 0 = 0 := by
  ext x
  simp [delta_apply]

theorem delta_add (f g : R.Arrow S) : R.delta S (f+g) = R.delta S f + R.delta S g := by
  ext x
  simp only [delta_apply,LinearMap.add_apply,map_add,add_add_add_comm]

theorem delta_post {a : S.Arrow S} (ha : S.Chain S a) (u : R.Arrow S) :
    R.delta S (a.comp u) = a.comp (R.delta S u) := by
  ext x
  rw [delta_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    ha,delta_apply,map_add]

theorem delta_pre {a : R.Arrow R} (ha : R.Chain R a) (u : R.Arrow S) :
    R.delta S (u.comp a) = (R.delta S u).comp a := by
  ext x
  simp only [delta_apply,LinearMap.comp_apply,ha x]

variable [CharP K 2]

def cycles : Subalgebra K (Module.End A R.space) where
  carrier := {F | R.delta R F = 0}
  zero_mem' := R.delta_zero R
  one_mem' := (R.chain_iff R 1).mpr (fun _ => rfl)
  add_mem' := fun {F G} hF hG => (R.chain_iff R _).mpr <|
    ((R.chain_iff R F).mp hF).add ((R.chain_iff R G).mp hG)
  mul_mem' := fun {F G} hF hG => (R.chain_iff R _).mpr <|
    ((R.chain_iff R F).mp hF).comp ((R.chain_iff R G).mp hG)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (R.chain_iff R _).mpr (Chain.smul (f := (1 : Module.End A R.space)) (fun _ => rfl) c)

theorem closed (F : R.cycles) : R.Chain R F.val := (R.chain_iff R _).mp F.property

def nullMaps : Ideal R.cycles where
  carrier := {F | ∃ u, R.delta R u = F.val}
  zero_mem' := ⟨0,R.delta_zero R⟩
  add_mem' := by
    rintro F G ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,(R.delta_add R _ _).trans (congrArg₂ (· + ·) hu hv)⟩
  smul_mem' := by
    rintro F G ⟨u,hu⟩
    exact ⟨F.val.comp u,by rw [R.delta_post R (R.closed F),hu]; rfl⟩

instance : R.nullMaps.IsTwoSided where
  mul_mem_of_left := by
    rintro F G ⟨u,hu⟩
    exact ⟨u.comp G.val,by rw [R.delta_pre R (R.closed G),hu]; rfl⟩

abbrev Ext := ↥R.cycles ⧸ R.nullMaps

def cls : R.cycles →ₐ[K] R.Ext := Ideal.Quotient.mkₐ K R.nullMaps

theorem cls_surjective : Function.Surjective R.cls := Ideal.Quotient.mkₐ_surjective K R.nullMaps

theorem cls_eq_iff {F G : R.cycles} : R.cls F = R.cls G ↔ R.Homotopic R F.val G.val :=
  Ideal.Quotient.eq

theorem cls_zero_iff {F : R.cycles} : R.cls F = 0 ↔ ∃ u, R.delta R u = F.val :=
  Ideal.Quotient.eq_zero_iff_mem

theorem cls_eq_iff_graded {F G : R.cycles} {q : ℕ} (hf : R.Raises R F.val q)
    (hg : R.Raises R G.val q) : R.cls F = R.cls G ↔ R.GradedHomotopic R q F.val G.val :=
  (R.cls_eq_iff).trans ⟨fun h => h.graded (R.closed F) (R.closed G) hf hg,
    GradedHomotopic.forget⟩

theorem cls_eq_iff_restrict {F G : R.cycles} {q : ℕ} (hf : R.Raises R F.val q)
    (hg : R.Raises R G.val q) :
    R.cls F = R.cls G ↔ R.Boundary ((F.val - G.val).comp R.start) :=
  (R.cls_eq_iff).trans (homotopic_iff (R.closed F) (R.closed G) hf hg)

def grade (q : ℕ) : Submodule K R.Ext where
  carrier := {x | ∃ F : R.cycles, R.Raises R F.val q ∧ R.cls F = x}
  zero_mem' := ⟨0, fun _ _ _ => Submodule.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨F,hF,rfl⟩ ⟨G,hG,rfl⟩
    exact ⟨F+G,hF.add hG,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨F,hF,rfl⟩
    exact ⟨c • F,fun n x hx => (R.term _).smul_of_tower_mem c (hF n x hx),map_smul _ _ _⟩

theorem one_mem_grade : (1 : R.Ext) ∈ R.grade 0 :=
  ⟨1,fun _ _ hx => hx,map_one _⟩

theorem mul_mem_grade {p q : ℕ} {x y : R.Ext} (hx : x ∈ R.grade p) (hy : y ∈ R.grade q) :
    x*y ∈ R.grade (p+q) := by
  obtain ⟨F,hF,rfl⟩ := hx
  obtain ⟨G,hG,rfl⟩ := hy
  exact ⟨F*G,hF.comp hG,map_mul _ _ _⟩

end
end CharTwo.Bar.Alternate.Model
