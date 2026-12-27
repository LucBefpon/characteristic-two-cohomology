import CharTwo.BarAlternateMaps

/-!
# Lifting a cocycle through arbitrary injective resolutions

A degree-q cocycle of Hom(ground,S) extends across the augmentation
of R to a homogeneous chain map R → S of degree q.
-/

namespace CharTwo.Bar.Alternate.Model
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {ε : A →ₐ[K] K}
    (R S : Model ε)


def Cycle (z : Ground ε →ₗ[A] R.space) (q : ℕ) : Prop :=
  (∀ c, z c ∈ R.term q) ∧ ∀ c, R.d (z c) = 0

structure LiftStep (q n : ℕ) where
  map : R.term n →ₗ[A] S.space
  degree : ∀ x, map x ∈ S.term (n+q)
  closed : ∀ x, R.d x.val = 0 → S.d (map x) = 0

variable {q n : ℕ} {z : Ground ε →ₗ[A] S.space}

theorem initialLift (hz : S.Cycle z q) :
    ∃ t : R.LiftStep S q 0, ∀ c, t.map (R.beginMap c) = z c := by
  obtain ⟨g,hg⟩ := S.injective q R.beginMap R.beginMap_injective (z.codRestrict _ hz.1)
  let a := (S.term q).subtype.comp g
  have ha : ∀ c, a (R.beginMap c) = z c :=
    fun c => congrArg Subtype.val (LinearMap.congr_fun hg c)
  refine ⟨⟨a,fun x => by rw [zero_add]; exact (g x).property,?_⟩,ha⟩
  intro x hx
  obtain ⟨c,hc⟩ := (R.exact₀ _ x.property).mp hx
  rw [show x = R.beginMap c from Subtype.ext hc.symm,ha,hz.2 c]

variable {R S}

theorem LiftStep.nextStep (t : R.LiftStep S q n) :
    ∃ u : R.LiftStep S q (n+1), ∀ x, u.map (R.step n x) = S.d (t.map x) := by
  have ht : ∀ x, (S.d.comp t.map) x ∈ S.term (n+1+q) := by
    intro x
    rw [Nat.succ_add]
    exact S.up _ _ (t.degree x)
  obtain ⟨g,hg⟩ := extend_map (S.injective _) (R.step n) ((S.d.comp t.map).codRestrict _ ht)
    (fun x h => Subtype.ext (t.closed x (congrArg Subtype.val h)))
  let a := (S.term _).subtype.comp g
  have ha : ∀ x, a (R.step n x) = S.d (t.map x) := fun x => congrArg Subtype.val (hg x)
  refine ⟨⟨a,fun x => (g x).property,?_⟩,ha⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := (R.exact n _ x.property).mp hx
  rw [show x = R.step n ⟨y,hy⟩ from Subtype.ext he.symm,ha,S.d_sq]

def LiftStep.extend (t : R.LiftStep S q 0) : (n : ℕ) → R.LiftStep S q n
  | 0 => t
  | n+1 => (t.extend n).nextStep.choose

theorem LiftStep.extend_step (t : R.LiftStep S q 0) (n : ℕ) (x : R.term n) :
    (t.extend (n+1)).map (R.step n x) = S.d ((t.extend n).map x) :=
  (t.extend n).nextStep.choose_spec x

variable (R S)

theorem lift_cycle (hz : S.Cycle z q) :
    ∃ f : R.Arrow S, R.Chain S f ∧ R.Raises S f q ∧ ∀ c, f (R.start c) = z c := by
  obtain ⟨t,ht⟩ := R.initialLift S hz
  let f := R.assemble fun n => (t.extend n).map
  have hf : ∀ n, ∀ x, ∀ hx : x ∈ R.term n, f x = (t.extend n).map ⟨x,hx⟩ :=
    fun n _ hx => R.assemble_apply _ n hx
  refine ⟨f,?_,?_,?_⟩
  · have he : S.d.comp f = f.comp R.d := by
      apply R.linear_ext
      intro n x hx
      rw [LinearMap.comp_apply,LinearMap.comp_apply,hf n x hx,hf (n+1) _ (R.up n x hx)]
      exact (t.extend_step n ⟨x,hx⟩).symm
    exact fun x => LinearMap.congr_fun he x
  · intro n x hx
    rw [hf n x hx]
    exact (t.extend n).degree _
  · intro c
    rw [hf 0 _ (R.first c)]
    exact ht c

theorem has_comparison : Nonempty (R.Comparison S) := by
  obtain ⟨f,hf,hd,hc⟩ := R.lift_cycle S (z := S.start) (q := 0) ⟨S.first,S.d_start⟩
  exact ⟨⟨f,hf,hd,hc⟩⟩

def compare : R.Comparison S := R.has_comparison S |>.some

end
end CharTwo.Bar.Alternate.Model
