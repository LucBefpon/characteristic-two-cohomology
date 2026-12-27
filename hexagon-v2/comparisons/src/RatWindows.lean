import RatStrings

/-!
# Matching every short-exact square in an iterated connecting map

Fix a homogeneous map to the normalized resolution. Composing with
a connecting ladder gives a new homogeneous map. Its restriction at the
augmentation is exactly the right endpoint of a comparison diagram in
the release, so all the squares assemble for an arbitrary length.
-/

noncomputable section
namespace CharTwo.RatCoh.Strings
open AffineGroup Bar Bar.Alternate Bar.FiniteGroup Bar.Resolution
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower dualFinite
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
  [Module.Finite K A] {X Y : Yoneda.Obj G.Dual} {n p : ℕ}

local notation "ε" => Dual.augmentation G

def initialInclusion (X : Yoneda.Obj G.Dual) :
    X.V →ₗ[G.Dual] (Term (bundle G X) 0).space :=
  (Short.entry (bundle G X)).comp (identify G X).toLinearMap

structure Window (X : Yoneda.Obj G.Dual) (p : ℕ) where
  f : ∀ n, (Term (bundle G X) n).space →ₗ[G.Dual] I ε
  atTerm : ∀ n x, f n x ∈ term ε (p+n)
  comm : ∀ n x, δ ε (f n x) = f (n+1) (step (bundle G X) n x)

namespace Window
variable {G} (T : Window G X p)

def initial : Yoneda.ToI ε X := (T.f 0).comp (initialInclusion G X)

variable [CharP K 2] (s : Yoneda.Short X Y)

def next : Window G Y (p+1) where
  f n := (T.f (n+1)).comp ((short G s).boundary.f n (n+1) rfl)
  atTerm n x := by
    rw [Nat.succ_add]
    exact T.atTerm (n+1) _
  comm n x := (T.comm (n+1) _).trans
    (congrArg (T.f (n+1+1)) ((short G s).boundary.comm n (n+1) rfl x))

theorem square : s.Rep ε p T.initial (T.next s).initial := by
  let a := (short G s).middle.comp (identify G s.M).toLinearMap
  refine ⟨(T.f 0).comp a, fun m => T.atTerm 0 _, ?_, ?_⟩
  · intro x
    exact congrArg (T.f 0) ((short G s).middle_i (identify G X x))
  · intro m
    exact (T.comm 0 (a m)).trans
      (congrArg (T.f 1) ((short G s).middle_d (identify G s.M m)))

/-- A single diagram gives this formula for every fixed vector of Y. -/
theorem diagram (e : Yoneda.Seq X Y n) :
    ∃ v : Yoneda.ToI ε Y, e.Rep ε p T.initial v ∧
      ∀ y : fixed (bundle G Y),
        v ((identify G Y).symm y.val) = T.f (n+1) (lift G e y).val.val := by
  induction e generalizing p with
  | one s => exact ⟨(T.next s).initial, .one (T.square s), fun _ => rfl⟩
  | cons s e ih =>
    obtain ⟨v, h, hv⟩ := ih (T.next s)
    exact ⟨v, .cons (T.square s) h, fun y => hv y⟩

end Window
end CharTwo.RatCoh.Strings

#print axioms CharTwo.RatCoh.Strings.Window.square
#print axioms CharTwo.RatCoh.Strings.Window.diagram
