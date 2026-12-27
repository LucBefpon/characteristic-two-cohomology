import CharTwo.BarAlternatePrimitive

/-!
# Homotopy uniqueness and the comparison theorem

The criterion uses only the restriction to the augmented object.
The inductive extension of a homotopy respects the degree at every
step, including the bottom term.
-/

namespace CharTwo.Bar.Alternate.Model
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {ε : A →ₐ[K] K}
    (R S : Model ε)


structure HomStep (f : R.Arrow S) (q n : ℕ) where
  map : R.term n →ₗ[A] S.space
  degree : ∀ x, S.d (map x) ∈ S.term (n+q)
  closed : ∀ x, R.d x.val = 0 → S.d (map x) = f x.val

variable {R S} {f g : R.Arrow S} {q n : ℕ}

theorem initialHomMap (hf : R.Raises S f q) (h : S.Boundary (f.comp R.start)) :
    ∃ u : R.term 0 →ₗ[A] S.space, (q = 0 → u = 0) ∧
      (∀ x, u x ∈ S.term (q-1)) ∧ ∀ c, S.d (u (R.beginMap c)) = f (R.start c) := by
  have hd : ∀ c, (f.comp R.start) c ∈ S.term q := fun c => by
    simpa only [zero_add,LinearMap.comp_apply] using hf 0 _ (R.first c)
  obtain ⟨w,hw,he⟩ := h.homogeneous hd
  by_cases hq : q = 0
  · refine ⟨0,fun _ => rfl,fun _ => (S.term _).zero_mem,?_⟩
    rw [hw.1 hq,LinearMap.comp_zero] at he
    intro c
    rw [LinearMap.zero_apply,map_zero]
    exact LinearMap.congr_fun he c
  obtain ⟨u,hu⟩ := S.injective (q-1) R.beginMap R.beginMap_injective (w.codRestrict _ hw.2)
  refine ⟨(S.term _).subtype.comp u,fun h => (hq h).elim,fun x => (u x).property,?_⟩
  intro c
  exact (congrArg S.d (congrArg Subtype.val (LinearMap.congr_fun hu c))).trans
    (LinearMap.congr_fun he c)

theorem initialHom (hf : R.Raises S f q) (h : S.Boundary (f.comp R.start)) :
    ∃ t : R.HomStep S f q 0, (q = 0 → t.map = 0) ∧ ∀ x, t.map x ∈ S.term (q-1) := by
  obtain ⟨u,hu,hu',he⟩ := initialHomMap hf h
  refine ⟨⟨u,?_,?_⟩,hu,hu'⟩
  · intro x
    cases q with
    | zero =>
      rw [hu rfl,LinearMap.zero_apply,map_zero]
      exact (S.term _).zero_mem
    | succ q =>
      rw [zero_add]
      exact S.up q _ (hu' x)
  · intro x hx
    obtain ⟨c,hc⟩ := (R.exact₀ _ x.property).mp hx
    rw [show x = R.beginMap c from Subtype.ext hc.symm]
    exact he c

theorem HomStep.nextStep (t : R.HomStep S f q n) (hc : R.Chain S f) (hf : R.Raises S f q) :
    ∃ v : R.HomStep S f q (n+1), (∀ x, v.map x ∈ S.term (n+q)) ∧
      ∀ x, v.map (R.step n x) = f x.val - S.d (t.map x) := by
  let z := f.comp (R.term n).subtype - S.d.comp t.map
  have hz : ∀ x, z x ∈ S.term (n+q) := fun x =>
    (S.term _).sub_mem (hf n _ x.property) (t.degree x)
  obtain ⟨g,hg⟩ := extend_map (S.injective _) (R.step n) (z.codRestrict _ hz)
    (fun x h => Subtype.ext (sub_eq_zero.mpr (t.closed x (congrArg Subtype.val h)).symm))
  let a := (S.term _).subtype.comp g
  have ha : ∀ x, a (R.step n x) = f x.val - S.d (t.map x) :=
    fun x => congrArg Subtype.val (hg x)
  refine ⟨⟨a,?_,?_⟩,fun x => (g x).property,ha⟩
  · intro x
    rw [Nat.succ_add]
    exact S.up _ _ (g x).property
  · intro x hx
    obtain ⟨y,hy,he⟩ := (R.exact n _ x.property).mp hx
    rw [show x = R.step n ⟨y,hy⟩ from Subtype.ext he.symm,ha,map_sub,S.d_sq,sub_zero,hc y]
    rfl

def HomStep.extend (t : R.HomStep S f q 0) (hc : R.Chain S f) (hf : R.Raises S f q) :
    (n : ℕ) → R.HomStep S f q n
  | 0 => t
  | n+1 => ((t.extend hc hf n).nextStep hc hf).choose

theorem nullhomotopy (hc : R.Chain S f) (hf : R.Raises S f q)
    (h : S.Boundary (f.comp R.start)) :
    ∃ u, R.HomotopyDegree S u q ∧ R.delta S u = f := by
  obtain ⟨t,ht,ht'⟩ := initialHom hf h
  let u := R.assemble fun n => (t.extend hc hf n).map
  have hu : ∀ n, ∀ x, ∀ hx : x ∈ R.term n, u x = (t.extend hc hf n).map ⟨x,hx⟩ :=
    fun n _ hx => R.assemble_apply _ n hx
  refine ⟨u,⟨?_,?_,?_⟩,?_⟩
  · intro x hx hq
    rw [hu 0 _ hx,HomStep.extend,ht hq]
    rfl
  · intro x hx
    rw [hu 0 _ hx]
    exact ht' _
  · intro n x hx
    rw [hu (n+1) _ hx]
    exact ((t.extend hc hf n).nextStep hc hf).choose_spec.1 _
  · apply R.linear_ext
    intro n x hx
    rw [delta_apply,hu n _ hx,hu (n+1) _ (R.up n _ hx)]
    have he := ((t.extend hc hf n).nextStep hc hf).choose_spec.2 ⟨x,hx⟩
    exact (congrArg (S.d ((t.extend hc hf n).map ⟨x,hx⟩) + ·) he).trans (add_sub_cancel _ _)

theorem gradedHomotopic_iff (hc : R.Chain S f) (hc' : R.Chain S g)
    (hf : R.Raises S f q) (hg : R.Raises S g q) :
    R.GradedHomotopic S q f g ↔ S.Boundary ((f-g).comp R.start) :=
  ⟨fun h => h.forget.restrict,nullhomotopy (hc.sub hc') (hf.sub hg)⟩

theorem homotopic_iff (hc : R.Chain S f) (hc' : R.Chain S g)
    (hf : R.Raises S f q) (hg : R.Raises S g q) :
    R.Homotopic S f g ↔ S.Boundary ((f-g).comp R.start) :=
  ⟨Homotopic.restrict,fun h => ((gradedHomotopic_iff hc hc' hf hg).mpr h).forget⟩

theorem Homotopic.graded (h : R.Homotopic S f g) (hc : R.Chain S f) (hc' : R.Chain S g)
    (hf : R.Raises S f q) (hg : R.Raises S g q) : R.GradedHomotopic S q f g :=
  (gradedHomotopic_iff hc hc' hf hg).mpr h.restrict

theorem Comparison.graded (u v : R.Comparison S) : R.GradedHomotopic S 0 u.map v.map := by
  apply (gradedHomotopic_iff u.chain v.chain u.degree v.degree).mpr
  refine ⟨0,?_⟩
  ext c
  simp [u.start,v.start]

theorem Comparison.homotopic (u v : R.Comparison S) : R.Homotopic S u.map v.map :=
  (u.graded v).forget

theorem Comparison.retract (u : R.Comparison S) (v : S.Comparison R) :
    R.Homotopic R (v.map.comp u.map) LinearMap.id := (v.comp u).homotopic (Comparison.id R)

end
end CharTwo.Bar.Alternate.Model
