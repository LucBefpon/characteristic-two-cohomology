import RatFunctor

/-!
# Vanishing on injectives

For every injective resolution of any injective coefficient we split
the maps onto the cycles, by a direct inductive extension argument.
The splittings are equivariant, hence preserve fixed vectors.
-/

noncomputable section
namespace CharTwo.RatCoh
open Bar Bar.Alternate Bar.FiniteGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {X Y Z W : Rep G}

theorem split_step (a : Mor X Y) (b : Mor Y Z) (c : Mor Z W)
    (ba : ∀ x, b (a x) = 0) (e : LinearMap.range b = LinearMap.ker c)
    (inj : IsInjectiveModule G.Dual Y.space)
    (r : Mor Y X) (hr : ∀ y, b y = 0 → a (r y) = y) :
    ∃ t : Mor Z Y, ∀ z, c z = 0 → b (t z) = z := by
  obtain ⟨t, ht⟩ := extend_map inj b (LinearMap.id - a.comp r) (by
    intro y hy
    change y - a (r y) = 0
    rw [hr _ hy, sub_self])
  refine ⟨t, ?_⟩
  intro z hz
  obtain ⟨y, rfl⟩ := (show z ∈ LinearMap.range b by rw [e]; exact LinearMap.mem_ker.mpr hz)
  rw [ht]
  change b (y - a (r y)) = b y
  rw [map_sub, ba, sub_zero]

variable [Module.Finite K A]

theorem injModule (X : Rep G) (h : IsInjective G X.rep) :
    IsInjectiveModule G.Dual X.space := X.inj_iff.mp h

namespace IRes
variable (I : IRes X)

theorem split (h : IsInjective G X.rep) (n : ℕ) :
    ∃ r : Mor (I.obj (n+1)) (I.obj n), ∀ z, I.d (n+1) z = 0 → I.d n (r z) = z := by
  induction n with
  | zero =>
    obtain ⟨r, hr⟩ := injModule X h I.j I.mono LinearMap.id
    apply split_step I.j (I.d 0) (I.d 1) I.dj (I.exact 0) (injModule _ (I.inj 0)) r
    intro y hy
    obtain ⟨x, rfl⟩ := (show y ∈ LinearMap.range I.j by rw [I.exact₀]; exact hy)
    exact congrArg I.j (LinearMap.congr_fun hr x)
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    exact split_step (I.d n) (I.d (n+1)) (I.d (n+2)) (I.sq n) (I.exact (n+1))
      (injModule _ (I.inj (n+1))) r hr

theorem acyclic (h : IsInjective G X.rep) (n : ℕ) (x : I.inv.H (n+1)) : x = 0 := by
  obtain ⟨z, rfl⟩ := I.inv.onto _ x
  obtain ⟨r, hr⟩ := I.split h n
  exact (I.inv.cls_zero_succ n z).mpr ⟨fixedMap r z.val, Subtype.ext
    (hr z.val.val (congrArg Subtype.val (I.inv.closed z)))⟩

end IRes

theorem efface (X : Rep G) (n : ℕ) (x : (cochains X).H (n+1)) :
    (cochainMap (embed X)).onH (n+1) x = 0 :=
  (resolve (E X)).acyclic (injE X) n _

end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.IRes.acyclic
#print axioms CharTwo.RatCoh.efface
