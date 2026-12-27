import CharTwo.BarAlternateRestriction

/-!
# Inductive extension on a restricted resolution

The extension property is used in the target category, after
restriction of scalars on the source. This works for an arbitrary
augmentation-preserving algebra homomorphism.
-/

namespace CharTwo.Bar.Alternate.Restriction
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  {ε : A →ₐ[K] K} {θ : B →ₐ[K] K} (F : A →ₐ[K] B)
  (R : Model θ) (S : Model ε)

variable {F R S} {f g : Map R S} {q n : ℕ}

theorem Linear.sub (hf : Linear F f) (hg : Linear F g) : Linear F (f-g) := by
  intro a x
  rw [LinearMap.sub_apply,hf a x,hg a x,LinearMap.sub_apply,smul_sub]

theorem Raises.sub (hf : Raises R S f q) (hg : Raises R S g q) :
    Raises R S (f-g) q := fun n x hx => (S.term _).sub_mem (hf n x hx) (hg n x hx)

theorem Chain.sub (hf : Chain R S f) (hg : Chain R S g) : Chain R S (f-g) :=
  fun x => by rw [LinearMap.sub_apply,map_sub,hf x,hg x,LinearMap.sub_apply]

def retag (θ : B →ₐ[K] K) (c : Ground ε) : Ground θ := c

def Linear.onGround (hf : Linear F f) (hF : ∀ a, θ (F a) = ε a) (z : R.Cochain) :
    S.Cochain where
  toFun c := f (z (retag θ c))
  map_add' c b := by
    change f (z ((retag θ c) + (retag θ b))) = _
    rw [map_add,map_add]
  map_smul' a c := by
    have h : retag θ (a • c) = F a • (retag θ c) := by
      change ε a * val (K := K) ε c = θ (F a) * val (K := K) ε c
      rw [hF]
    rw [h,map_smul,hf a _]
    rfl

theorem base_iff (hf : Linear F f) (hF : ∀ a, θ (F a) = ε a) :
    Base R S f ↔ S.Boundary (hf.onGround hF R.start) := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,LinearMap.ext fun c => hw (val (K := K) ε c)⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,fun c => LinearMap.congr_fun hw (c : Ground ε)⟩

theorem initialMap (hF : ∀ a, θ (F a) = ε a) (hl : Linear F f)
    (hf : Raises R S f q) (h : Base R S f) :
    ∃ u : R.term 0 →ₗ[K] S.space, Linear F u ∧ (q = 0 → u = 0) ∧
      (∀ x, u x ∈ S.term (q-1)) ∧ ∀ c, S.d (u (R.beginMap c)) = f (R.start c) := by
  have hd : ∀ c, hl.onGround hF R.start c ∈ S.term q := fun c => by
    have hh := hf 0 _ (R.first (retag θ c))
    rw [zero_add] at hh
    exact hh
  obtain ⟨w,hw,he⟩ := ((base_iff hl hF).mp h).homogeneous hd
  by_cases hq : q = 0
  · refine ⟨0,fun _ _ => by simp,fun _ => rfl,fun _ => (S.term _).zero_mem,?_⟩
    rw [hw.1 hq,LinearMap.comp_zero] at he
    intro c
    rw [LinearMap.zero_apply,map_zero]
    exact LinearMap.congr_fun he (retag ε c)
  let t : Ground θ →ₗ[K] S.term (q-1) := (w.codRestrict _ hw.2).restrictScalars K
  have ht : Linear F t := by
    intro a c
    have hh : retag ε (F a • c) = a • (retag ε c) := by
      change θ (F a) * val (K := K) θ c = ε a * val (K := K) θ c
      rw [hF]
    apply Subtype.ext
    change w (retag ε (F a • c)) = a • w (retag ε c)
    rw [hh,map_smul]
  obtain ⟨g,hg,hg'⟩ := extend F (S.injective _) R.beginMap t ht (fun x hx => by
    rw [R.beginMap_injective (hx.trans (map_zero _).symm),map_zero])
  refine ⟨((S.term _).subtype.restrictScalars K).comp g,?_,fun h => (hq h).elim,
    fun x => (g x).property,?_⟩
  · exact fun a x => congrArg Subtype.val (hg a x)
  intro c
  exact (congrArg S.d (congrArg Subtype.val (hg' c))).trans
    (LinearMap.congr_fun he (retag ε c))

structure Step (F : A →ₐ[K] B) (R : Model θ) (S : Model ε) (f : Map R S) (q n : ℕ) where
  map : R.term n →ₗ[K] S.space
  linear : Linear F map
  degree : ∀ x, S.d (map x) ∈ S.term (n+q)
  closed : ∀ x, R.d x.val = 0 → S.d (map x) = f x.val

theorem initial (hF : ∀ a, θ (F a) = ε a) (hl : Linear F f)
    (hf : Raises R S f q) (h : Base R S f) :
    ∃ t : Step F R S f q 0, (q = 0 → t.map = 0) ∧ ∀ x, t.map x ∈ S.term (q-1) := by
  obtain ⟨u,hl',hu,hu',he⟩ := initialMap hF hl hf h
  refine ⟨⟨u,hl',?_,?_⟩,hu,hu'⟩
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

theorem Step.nextStep (t : Step F R S f q n) (hl : Linear F f)
    (hc : Chain R S f) (hf : Raises R S f q) :
    ∃ v : Step F R S f q (n+1), (∀ x, v.map x ∈ S.term (n+q)) ∧
      ∀ x, v.map (R.step n x) = f x.val - S.d (t.map x) := by
  let z := f.comp ((R.term n).subtype.restrictScalars K) - (S.d.restrictScalars K).comp t.map
  have hz : ∀ x, z x ∈ (S.term (n+q)).restrictScalars K := fun x =>
    (S.term _).sub_mem (hf n _ x.property) (t.degree x)
  let z' : R.term n →ₗ[K] S.term (n+q) := z.codRestrict _ hz
  have hz' : Linear F z' := by
    intro a x
    apply Subtype.ext
    change f (F a • x.val) - S.d (t.map (F a • x)) = a • (f x.val - S.d (t.map x))
    rw [hl a _,t.linear a _,map_smul,smul_sub]
  obtain ⟨g,hg,hg'⟩ := extend F (S.injective _) (R.step n) z' hz'
    (fun x h => Subtype.ext (sub_eq_zero.mpr (t.closed x (congrArg Subtype.val h)).symm))
  let a := ((S.term _).subtype.restrictScalars K).comp g
  have ha : ∀ x, a (R.step n x) = f x.val - S.d (t.map x) :=
    fun x => congrArg Subtype.val (hg' x)
  refine ⟨⟨a,fun b x => congrArg Subtype.val (hg b x),?_,?_⟩,fun x => (g x).property,ha⟩
  · intro x
    rw [Nat.succ_add]
    exact S.up _ _ (g x).property
  · intro x hx
    obtain ⟨y,hy,he⟩ := (R.exact n _ x.property).mp hx
    rw [show x = R.step n ⟨y,hy⟩ from Subtype.ext he.symm,ha,map_sub,S.d_sq,sub_zero,hc y]
    rfl

end
end CharTwo.Bar.Alternate.Restriction
