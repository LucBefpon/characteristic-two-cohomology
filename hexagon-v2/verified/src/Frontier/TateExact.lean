import Frontier.TateStatement

/-! # Evaluation and exactness for the periodic complex -/
namespace Frontier.Tate
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

variable {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B]

theorem fixed_eq {s : A →ₗ[K] A} (x : fixed s) : s x.val = x.val := x.property

theorem cls_surjective (s : A →ₗ[K] A) : Function.Surjective (cls s) :=
  (boundaries s).mkQ_surjective

theorem cls_zero (s : A →ₗ[K] A) (x : fixed s) :
    cls s x = 0 ↔ ∃ a, a + s a = x.val :=
  Submodule.Quotient.mk_eq_zero (boundaries s)

theorem double_zero (K : Type*) [Field K] [CharP K 2] {V : Type*}
    [AddCommGroup V] [Module K V] (x : V) : x + x = 0 := by
  rw [← one_smul K x, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]

theorem fixed_iff [CharP K 2] (s : A →ₗ[K] A) (a : A) :
    a ∈ fixed s ↔ a + s a = 0 := by
  change s a = a ↔ _
  exact ⟨fun h => by rw [h, double_zero K],
    fun h => add_left_cancel (h.trans (double_zero K a).symm)⟩

theorem norm_fixed (s : A →ₗ[K] A) (hs : Function.Involutive s) (a : A) :
    a + s a ∈ fixed s := by
  change s (a + s a) = a + s a
  rw [map_add, hs a, add_comm]

variable {s : A →ₗ[K] A} {t : B →ₗ[K] B}

def onFixed (f : A →ₗ[K] B) (h : ∀ x, t (f x) = f (s x)) :
    fixed s →ₗ[K] fixed t :=
  (f.comp (fixed s).subtype).codRestrict (fixed t) fun x => by
    change t (f x.val) = f x.val
    rw [h, fixed_eq x]

def push (f : A →ₗ[K] B) (h : ∀ x, t (f x) = f (s x)) : H s →ₗ[K] H t :=
  (boundaries s).mapQ (boundaries t) (onFixed f h) (by
    intro x hx
    change ∃ a, a + s a = x.val at hx
    obtain ⟨a, ha⟩ := hx
    change ∃ b, b + t b = f x.val
    exact ⟨f a, by rw [h, ← map_add, ha]⟩)

theorem push_cls (f : A →ₗ[K] B) (h : ∀ x, t (f x) = f (s x)) (x : fixed s) :
    push f h (cls s x) = cls t (onFixed f h x) := rfl

theorem push_induces (f : A →ₗ[K] B) (h : ∀ x, t (f x) = f (s x)) :
    induces s t f (push f h) := by
  intro x y hxy
  exact (push_cls f h x).trans (congrArg (cls t) (Subtype.ext hxy))

def descend (s : A →ₗ[K] A) (f : A →ₗ[K] B) (h : ∀ a, f (a + s a) = 0) :
    H s →ₗ[K] B :=
  (boundaries s).liftQ (f.comp (fixed s).subtype) (by
    intro x hx
    change ∃ a, a + s a = x.val at hx
    obtain ⟨a, ha⟩ := hx
    change f x.val = 0
    rw [← ha, h])

theorem descend_cls (s : A →ₗ[K] A) (f : A →ₗ[K] B) (h : ∀ a, f (a + s a) = 0)
    (x : fixed s) : descend s f h (cls s x) = f x.val := rfl

/-- The injectivity test at the lower layer also kills the connecting
class. The cycle lift and exactness are constructed on representatives. -/
theorem evaluation : evaluationStatement := by
  intro K A B C E _ _ _ _ _ _ _ _ _ _ s t u i p ev _ ht _ hi hp ex hsi htp kill detect
  have pi : ∀ a, p (i a) = 0 := fun a => (ex _).mpr ⟨a, rfl⟩
  have lower : Function.Injective ((descend t ev kill).comp (push i hsi)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨a, rfl⟩ := cls_surjective s x
    intro hx
    exact (cls_zero s a).mpr (detect a.val (fixed_eq a) hx)
  refine ⟨push i hsi, push p htp, descend t ev kill,
    push_induces i hsi, push_induces p htp, descend_cls t ev kill, lower, ?_, ?_, ?_⟩
  · intro x y hxy
    exact lower (congrArg (descend t ev kill) hxy)
  · intro z
    obtain ⟨c, rfl⟩ := cls_surjective u z
    obtain ⟨b, hb⟩ := hp c.val
    have hk : p (b + t b) = 0 := by
      rw [map_add, ← htp, hb, fixed_eq c, double_zero K]
    obtain ⟨a, ha⟩ := (ex _).mp hk
    have haf : s a = a := hi (by rw [← hsi, ha]; exact norm_fixed t ht b)
    obtain ⟨x, hx⟩ := detect a haf (by rw [ha, kill])
    have hfix : b - i x ∈ fixed t := by
      apply (fixed_iff t _).mpr
      rw [map_sub, hsi, sub_add_sub_comm, ← map_add, hx, ha, sub_self]
    refine ⟨cls t ⟨b - i x, hfix⟩, push_induces p htp _ c ?_⟩
    change p (b - i x) = c.val
    rw [map_sub, pi, sub_zero, hb]
  · intro z
    constructor
    · obtain ⟨b, rfl⟩ := cls_surjective t z
      intro hz
      rw [push_cls, cls_zero] at hz
      obtain ⟨c, hc⟩ := hz
      change c + u c = p b.val at hc
      obtain ⟨d, hd⟩ := hp c
      let n : fixed t := ⟨d + t d, norm_fixed t ht d⟩
      have hk : p (b - n).val = 0 := by
        change p (b.val - (d + t d)) = 0
        rw [map_sub, map_add, ← htp, hd, hc, sub_self]
      obtain ⟨a, ha⟩ := (ex _).mp hk
      have haf : s a = a := hi (by rw [← hsi, ha, fixed_eq])
      refine ⟨cls s ⟨a, haf⟩, ?_⟩
      rw [push_induces i hsi _ (b - n) ha, map_sub, (cls_zero t n).mpr ⟨d, rfl⟩, sub_zero]
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := cls_surjective s x
      rw [push_cls, push_cls, cls_zero]
      change ∃ c, c + u c = p (i a.val)
      exact ⟨0, by rw [map_zero, add_zero, pi]⟩

theorem detection : detectionStatement := by
  intro K A B C E _ _ _ _ _ _ _ _ _ I P ev top highest ex lower disjoint pick lift
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  by_contra hne
  obtain ⟨x, hx, hzero, hhi⟩ := pick b hne hb
  have hproj : P x ≠ 0 := by
    intro h
    obtain ⟨a, rfl⟩ := (ex _).mp h
    have ha := (injective_iff_map_eq_zero _).mp lower a hzero
    exact hx (by rw [ha, map_zero])
  obtain ⟨hxTop, y, hyTop, hy, c, hc, hxy⟩ := lift x hhi hproj
  have hk : P (x - c • y) = 0 := by rw [map_sub, map_smul, hxy, sub_self]
  obtain ⟨a, ha⟩ := (ex _).mp hk
  have ht : I a ∈ top := by rw [ha]; exact top.sub_mem hxTop (top.smul_mem c hyTop)
  have he : x = c • y := sub_eq_zero.mp (ha.symm.trans (disjoint a ht))
  rw [he, map_smul] at hzero
  exact (smul_ne_zero hc hy) hzero

end
end Frontier.Tate
