import IndBPrincipal

/-!
The universal property of an orbit quotient for Zariski sheaf targets.
The target is an arbitrary functor on affine tests in any object universe,
with gluing for principal covers. It need not be another orbit construction.
We allow a parameter Spec R, so obtain the same property after base change.
-/
noncomputable section
namespace IndB
open Principal Presentation
set_option autoImplicit false
set_option maxHeartbeats 850000
universe u

variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

/-- The affine basis sheaf test, stated with principal localizations. -/
structure Zariski (K : Type) [Field K] where
  Obj : ∀ (R : Type) [CommRing R] [Algebra K R], Type u
  map : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S],
    (R →ₐ[K] S) → Obj R → Obj S
  map_id : ∀ {R : Type} [CommRing R] [Algebra K R] (x : Obj R), map (AlgHom.id K R) x = x
  map_comp : ∀ {R S T : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T] (g : S →ₐ[K] T) (f : R →ₐ[K] S) (x : Obj R),
    map g (map f x) = map (g.comp f) x
  glue : ∀ {R ι : Type} [CommRing R] [Algebra K R] [Finite ι] (x : ι → R),
    Ideal.span (Set.range x) = ⊤ → ∀ p : ∀ i, Obj (Localization.Away (x i)),
      (∀ {V : Type} [CommRing V] [Algebra K V] (i j : ι)
        (a : Localization.Away (x i) →ₐ[K] V) (b : Localization.Away (x j) →ₐ[K] V),
        a.comp (loc K (x i)) = b.comp (loc K (x j)) → map a (p i) = map b (p j)) →
      ∃! z : Obj R, ∀ i, map (loc K (x i)) z = p i

def asZariski {P : Presentation K} (h : Sheaf P) : Zariski K where
  Obj R := P.Space R
  map f x := x.res f
  map_id _ := rfl
  map_comp _ _ _ := rfl
  glue x hx p hp := h (fun i => Localization.Away (x i)) _ (fppf _ hx) p hp

theorem Zariski.separate (X : Zariski K) {ι : Type} [Finite ι] {x : ι → R}
    (hx : Ideal.span (Set.range x) = ⊤) {p q : X.Obj R}
    (e : ∀ i, X.map (loc K (x i)) p = X.map (loc K (x i)) q) : p = q := by
  have h := X.glue x hx (fun i => X.map (loc K (x i)) q) (by
    intro V _ _ i j a b hab
    rw [X.map_comp,X.map_comp,hab])
  exact h.unique e (fun _ => rfl)

namespace Presentation
variable (P : Presentation K)

def Locally : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra K S] (q : P.Space S),
    ∃ s : Finset S, Ideal.span (Set.range (fun r : s => r.val)) = ⊤ ∧
      ∀ r : s, ∃ x : P.Obj (Localization.Away r.val), q.has (loc K r.val) x

/-- A natural map from the object being acted on. -/
structure Before (X : Zariski K) (R : Type) [CommRing R] [Algebra K R] where
  app : ∀ {S : Type} [CommRing S] [Algebra K S], (R →ₐ[K] S) → P.Obj S → X.Obj S
  natural : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (f : R →ₐ[K] S) (a : S →ₐ[K] T) (x : P.Obj S),
    X.map a (app f x) = app (a.comp f) (P.map a x)

/-- A natural map out of the quotient. -/
structure After (X : Zariski K) (R : Type) [CommRing R] [Algebra K R] where
  app : ∀ {S : Type} [CommRing S] [Algebra K S], (R →ₐ[K] S) → P.Space S → X.Obj S
  natural : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (f : R →ₐ[K] S) (a : S →ₐ[K] T) (q : P.Space S),
    X.map a (app f q) = app (a.comp f) (q.res a)

variable {P} {X : Zariski K} (b : P.Before X R)

theorem After.ext {a c : P.After X R} (e : @a.app = @c.app) : a = c := by
  cases a
  cases c
  cases e
  rfl

def Before.Invariant : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) {x y : P.Obj S},
    P.rel x y → b.app f x = b.app f y

def Before.Factors (a : P.After X R) : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (x : P.Obj S),
    a.app f (P.proj x) = b.app f x

variable (H : P.Locally) (hb : b.Invariant)

include H hb in
theorem Before.local_value (f : R →ₐ[K] S) (q : P.Space S) :
    ∃! z : X.Obj S, ∀ {T : Type} [CommRing T] [Algebra K T]
      (a : S →ₐ[K] T) (x : P.Obj T), q.has a x → X.map a z = b.app (a.comp f) x := by
  obtain ⟨s,hs,h⟩ := H q
  choose x hx using h
  let i := fun r : s => loc K r.val
  obtain ⟨z,hz,_⟩ := X.glue _ hs (fun r => b.app ((i r).comp f) (x r)) (by
    intro V _ _ r t a c e
    rw [b.natural,b.natural,←AlgHom.comp_assoc,←AlgHom.comp_assoc]
    unfold i
    rw [e]
    exact hb _ (q.compatible (hx r) (hx t) a c e))
  refine ⟨z,?_,fun w hw => X.separate hs fun r => (hw _ _ (hx r)).trans (hz r).symm⟩
  intro T _ _ a y hy
  have ht : Ideal.span (Set.range (a ∘ fun r : s => r.val)) = ⊤ := by
    rw [Set.range_comp,←Ideal.map_span,hs,Ideal.map_top]
  apply X.separate ht
  intro r
  obtain ⟨v,hv⟩ := factor a r.val
  change X.map (loc K (a r.val)) (X.map a z) = X.map (loc K (a r.val)) _
  rw [X.map_comp,←hv,←X.map_comp,hz,b.natural,b.natural,←AlgHom.comp_assoc,←AlgHom.comp_assoc]
  unfold i
  rw [hv]
  exact hb _ (q.compatible (hx r) hy _ _ hv)

include H in
/-- The coequalizer test against arbitrary Zariski sheaves. -/
theorem universal : b.Invariant ↔ ∃! a : P.After X R, b.Factors a := by
  constructor
  · intro h
    let a : P.After X R := {
      app := fun f q => (b.local_value H h f q).choose
      natural := by
        intro S T _ _ _ _ f u q
        apply (b.local_value H h (u.comp f) (q.res u)).choose_spec.2
        intro V _ _ v x hx
        rw [X.map_comp]
        exact (b.local_value H h f q).choose_spec.1 (v.comp u) x hx }
    refine ⟨a,?_,?_⟩
    · intro S _ _ f x
      have he := (b.local_value H h f (P.proj x)).choose_spec.1 _ _ (proj_has x)
      rw [X.map_id] at he
      exact he
    intro a' ha
    have e : @a'.app = @a.app := by
      funext S _ _ f q
      apply (b.local_value H h f q).choose_spec.2
      intro T _ _ u x hx
      rw [a'.natural,(q.has_iff u x).mp hx,ha]
    exact After.ext e
  rintro ⟨a,ha,_⟩ S _ _ f x y he
  rw [←ha,←ha,proj_eq.mpr he]

end Presentation
#print axioms Presentation.universal
end IndB
