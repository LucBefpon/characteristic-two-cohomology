import CharTwo.BarYonedaPullback

/-!
# Realization and classification of extensions by comparison maps

The canonical representative is the truncated resolution with its final
term pulled back along the prescribed cocycle. Every diagram with that
final cocycle gives a map to this representative. Thus equality of the
cohomology classes is equivalent to an ordinary zigzag of morphisms.
-/
namespace CharTwo.Bar.Yoneda.Seq
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [Ring A] [Algebra K A] [Module.Finite K A]
    {ε : A →ₐ[K] K} {X Y : Obj A} {p n : ℕ} {u : ToI ε X} {v w : ToI ε Y}

theorem realize (n : ℕ) (h : Identifies ε p u) (k : Cocycle ε (p+n+1) v) :
    ∃ e : Seq X Y n, e.Rep ε p u v ∧ ∀ {X' Y' : Obj A} (d : Seq X' Y' n)
      (a : Hom X' X) (b : Hom Y' Y), d.Rep ε p (u.comp a) (v.comp b) → d.Maps e a b := by
  induction n generalizing X p with
  | zero =>
    refine ⟨.one (pullSequence h k),.one (pull_rep h k),?_⟩
    intro X' Y' d a b hd
    cases hd with
    | one hs => exact .one (pull_maps h k a b hs)
  | succ n ih =>
    have j := inc_identifies ε (p+1)
    have kv : Cocycle ε (p+1+n+1) v := by rwa [show p+1+n = p+(n+1) by omega]
    obtain ⟨e,he,hu⟩ := ih j kv
    refine ⟨.cons (pullSequence h j.toCocycle) e,.cons (pull_rep h j.toCocycle) he,?_⟩
    intro X' Y' d a b hd
    cases hd with
    | cons hs ht =>
      obtain ⟨c,hc⟩ := j.factor hs.right
      exact .cons (pull_maps h j.toCocycle a c (by rwa [hc])) (hu _ c b (by rwa [hc]))

theorem same_of_rep {e d : Seq X Y n} (h : Identifies ε p u)
    (he : e.Rep ε p u v) (hd : d.Rep ε p u v) : e.Same d := by
  obtain ⟨r,_,hr⟩ := realize n h he.right
  have er : Step e r := hr e LinearMap.id LinearMap.id he
  have dr : Step d r := hr d LinearMap.id LinearMap.id hd
  exact .trans _ _ _ (.rel _ _ er) (.symm _ _ (.rel _ _ dr))

theorem classification {e d : Seq X Y n} (h : Identifies ε p u)
    (he : e.Rep ε p u v) (hd : d.Rep ε p u w) :
    e.Same d ↔ Difference ε (p+n) v w := by
  refine ⟨fun k => he.compare ((same_rep k h.toCocycle).mpr hd),?_⟩
  intro k
  exact same_of_rep h (he.adjust k) hd

end
end CharTwo.Bar.Yoneda.Seq
