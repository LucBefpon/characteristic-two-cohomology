import RatFixed

/-!
# A functorial supply of injective rational modules

Coinduction is from the underlying vector space. The unit is a
monomorphism because evaluation at 1 retracts it. The exactness
argument uses vector-space splittings before coinduction.
-/

noncomputable section
namespace CharTwo.RatCoh
open Bar Bar.Alternate Bar.FiniteGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [Module.Finite K A] {X Y Z : Rep G}

def E (X : Rep G) : Rep G where
  space := Coind K G.Dual X.space
  rep := ofModule G _

theorem injE (X : Rep G) : IsInjective G (E X).rep :=
  injective_of_module G (Coind.injective K G.Dual X.space)

def value (x : (E X).space) (a : G.Dual) : X.space := (show Coind K G.Dual X.space from x) a

theorem extE {x y : (E X).space} (h : ∀ a, value x a = value y a) : x = y := Coind.ext h

theorem value_smul (x : (E X).space) (a b : G.Dual) :
    value (a • x) b = value x (b * a) :=
  congrArg (fun t : Coind K G.Dual X.space => t b) (ofModule_action G a
    (show Coind K G.Dual X.space from x))

def embed (X : Rep G) : Mor X (E X) where
  toFun := Coind.adjoint (A := G.Dual) (LinearMap.id : X.space →ₗ[K] X.space)
  map_add' := map_add _
  map_smul' a x := by
    apply extE
    intro b
    exact (mul_smul b a x).symm.trans
      (value_smul (X := X) (Coind.adjoint (A := G.Dual)
        (LinearMap.id : X.space →ₗ[K] X.space) x) a b).symm

theorem value_embed (x : X.space) (a : G.Dual) : value (embed X x) a = a • x := rfl

theorem embed_mono (X : Rep G) : Function.Injective (embed X) := by
  intro x y h
  have e := congrArg (fun z => value z 1) h
  change (1 : G.Dual) • x = (1 : G.Dual) • y at e
  rwa [one_smul, one_smul] at e

/-- Every coefficient embeds in a rational injective, independently of
any of the characteristic-two or first-kernel hypotheses. -/
theorem enough (X : Rep G) :
    ∃ (Y : Rep G) (u : Mor X Y), Function.Injective u ∧ IsInjective G Y.rep :=
  ⟨E X, embed X, embed_mono X, injE X⟩

def post (f : X.space →ₗ[K] Y.space) : Mor (E X) (E Y) where
  toFun := Coind.post G.Dual f
  map_add' := map_add _
  map_smul' a x := by
    apply extE
    intro b
    exact (congrArg f (value_smul x a b)).trans
      (value_smul (X := Y) (Coind.post G.Dual f x) a b).symm

theorem value_post (f : X.space →ₗ[K] Y.space) (x : (E X).space) (a : G.Dual) :
    value (post f x) a = f (value x a) := rfl

def Emap (f : Mor X Y) : Mor (E X) (E Y) := post (f.restrictScalars K)

theorem value_Emap (f : Mor X Y) (x : (E X).space) (a : G.Dual) :
    value (Emap f x) a = f (value x a) := rfl

theorem embed_natural (f : Mor X Y) (x : X.space) :
    Emap f (embed X x) = embed Y (f x) :=
  extE fun a => map_smul f a x

theorem Emap_id (X : Rep G) : Emap (LinearMap.id : Mor X X) = LinearMap.id :=
  LinearMap.ext fun _ => extE fun _ => rfl

theorem Emap_comp (g : Mor Y Z) (f : Mor X Y) :
    Emap (g.comp f) = (Emap g).comp (Emap f) := LinearMap.ext fun _ => extE fun _ => rfl

theorem Emap_add (g f : Mor X Y) : Emap (g + f) = Emap g + Emap f :=
  LinearMap.ext fun _ => extE fun _ => rfl

theorem Emap_mono {f : Mor X Y} (hf : Function.Injective f) : Function.Injective (Emap f) :=
  fun _ _ h => extE fun a => hf (congrArg (fun z => value z a) h)

theorem Emap_split {f : Mor X Y} (hf : Function.Surjective f) :
    ∃ r : Mor (E Y) (E X), ∀ x, Emap f (r x) = x := by
  obtain ⟨s, hs⟩ := (f.restrictScalars K).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hf)
  exact ⟨post s, fun x => extE fun a => LinearMap.congr_fun hs (value x a)⟩

theorem Emap_epi {f : Mor X Y} (hf : Function.Surjective f) : Function.Surjective (Emap f) := by
  obtain ⟨r, hr⟩ := Emap_split hf
  exact fun x => ⟨r x, hr x⟩

theorem fixed_Emap_epi {f : Mor X Y} (hf : Function.Surjective f) :
    Function.Surjective (fixedMap (Emap f)) := by
  obtain ⟨r, hr⟩ := Emap_split hf
  exact fun x => ⟨fixedMap r x, Subtype.ext (hr x.val)⟩

theorem Emap_ker (s : Short X Y Z) (y : (E Y).space) :
    Emap s.p y = 0 ↔ ∃ x, Emap s.i x = y := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := (s.i.restrictScalars K).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr s.mono)
    refine ⟨post r y, extE fun a => ?_⟩
    change s.i (r (value y a)) = value y a
    have ha : s.p (value y a) = 0 := congrArg (fun u => value u a) h
    obtain ⟨x, hx⟩ := (s.ker _).mp ha
    rw [← hx]
    exact congrArg s.i (LinearMap.congr_fun hr x)
  · rintro ⟨x, rfl⟩
    exact extE fun a => s.pi (value x a)

def Short.coind (s : Short X Y Z) : Short (E X) (E Y) (E Z) where
  i := Emap s.i
  p := Emap s.p
  mono := Emap_mono s.mono
  exact := by
    ext y
    exact (Emap_ker s y).symm
  epi := Emap_epi s.epi

end CharTwo.RatCoh
