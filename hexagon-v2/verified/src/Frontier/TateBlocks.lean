import Frontier.TateExact

/-! # Pairs exchanged by an involution and products of blocks -/
namespace Frontier.Tate
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem paired : pairedStatement := by
  intro K A B _ _ _ _ _ _ e s h
  have van : ∀ x : H s, x = 0 := by
    intro x
    obtain ⟨⟨⟨a, b⟩, hab⟩, rfl⟩ := cls_surjective s x
    change s (a, b) = (a, b) at hab
    rw [h] at hab
    have hb : e a = b := congrArg Prod.snd hab
    apply (cls_zero s _).mpr
    refine ⟨(a, 0), ?_⟩
    change (a, (0 : B)) + s (a, 0) = (a, b)
    rw [h, map_zero, hb]
    exact Prod.ext (add_zero _) (zero_add _)
  exact ⟨fun x y => (van x).trans (van y).symm⟩

theorem product : productStatement := by
  intro K ι _ V _ _ s t ht
  let f : ∀ i, (∀ j, V j) →ₗ[K] V i := fun i => LinearMap.proj i
  have commute : ∀ i x, s i (f i x) = f i (t x) := fun i x => (ht x i).symm
  let F : H t →ₗ[K] (∀ i, H (s i)) := LinearMap.pi fun i => push (f i) (commute i)
  have hF : ∀ x : fixed t, ∀ i, ∀ y : fixed (s i), x.val i = y.val →
      F (cls t x) i = cls (s i) y := by
    intro x i y hxy
    exact push_induces (f i) (commute i) x y hxy
  have hinj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro z
    obtain ⟨x, rfl⟩ := cls_surjective t z
    intro hx
    have hn : ∀ i, ∃ a, a + s i a = x.val i := by
      intro i
      let y := onFixed (f i) (commute i) x
      apply (cls_zero (s i) y).mp
      rw [← hF x i y rfl, hx]
      rfl
    obtain ⟨a, ha⟩ := Classical.axiomOfChoice hn
    apply (cls_zero t x).mpr
    refine ⟨a, ?_⟩
    funext i
    rw [Pi.add_apply, ht, ha]
  have hsurj : Function.Surjective F := by
    intro z
    have hz : ∀ i, ∃ y, cls (s i) y = z i := fun i => cls_surjective (s i) (z i)
    obtain ⟨y, hy⟩ := Classical.axiomOfChoice hz
    let a := fun i => (y i).val
    have ha : t a = a := by
      funext i
      rw [ht]
      exact fixed_eq (y i)
    let x : fixed t := ⟨a, ha⟩
    refine ⟨cls t x, ?_⟩
    funext i
    exact (hF x i (y i) rfl).trans (hy i)
  exact ⟨LinearEquiv.ofBijective F ⟨hinj, hsurj⟩, hF⟩

end Frontier.Tate
