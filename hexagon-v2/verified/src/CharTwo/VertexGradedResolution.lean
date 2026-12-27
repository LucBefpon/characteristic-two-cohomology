import CharTwo.VertexGradedCoind

/-!
# Comparison of graded injective resolutions

Slot zero is the augmented object, slot one is the first injective
module. Every graded map on augmented objects lifts. Two lifts agree on
cycles up to a boundary provided by a graded map. In degree zero they
agree on cycles exactly.
-/

noncomputable section
namespace CharTwo.Canonical
set_option autoImplicit false

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

structure Resolution (U : IndexedAlgebra K R ℤ) where
  obj : ℕ → Pieces U
  d : ∀ n, (obj n).Hom (obj (n+1))
  embed : ∀ j, Function.Injective ((d 0).app j)
  exact : ∀ n j, LinearMap.range ((d n).app j) = LinearMap.ker ((d (n+1)).app j)
  inj : ∀ n, (obj (n+1)).Injective

variable {U : IndexedAlgebra K R ℤ}

def cochainD (U : IndexedAlgebra K R ℤ) (n : ℕ) :
    (cochains U n).Hom (cochains U (n+1)) where
  app _ := LinearMap.restrict ((differential K R n).restrictScalars K)
    (fun _ h => homogeneous_d U h)
  commute a x := Subtype.ext (map_smul (differential K R n) a.val x.val)

abbrev Internal.resolution [CharP K 2] (G : Internal U) : Resolution U where
  obj := cochains U
  d := cochainD U
  embed := fun _ _ _ h => Subtype.ext (start_injective K R (congrArg Subtype.val h))
  exact := by
    intro n j
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨y,rfl⟩
      exact Subtype.ext (square K R n y.val)
    intro hx
    obtain ⟨y,hy,e⟩ := homogeneous_exact U x.property (congrArg Subtype.val hx)
    exact ⟨⟨y,hy⟩,Subtype.ext e⟩
  inj := G.graded_injective

namespace Resolution

variable {A B C : Resolution U}

theorem square (A : Resolution U) (n : ℕ) (j : ℤ) (x : (A.obj n).part j) :
    (A.d (n+1)).app j ((A.d n).app j x) = 0 := by
  rw [←LinearMap.mem_ker,←A.exact]
  exact LinearMap.mem_range_self _ _

theorem preimage (A : Resolution U) (n : ℕ) (j : ℤ) (x : (A.obj (n+1)).part j)
    (h : (A.d (n+1)).app j x = 0) : ∃ y, (A.d n).app j y = x := by
  rw [←LinearMap.mem_ker,←A.exact] at h
  exact h

structure Chain (A B : Resolution U) where
  map : ∀ n, (A.obj n).Hom (B.obj n)
  commute : ∀ n j x, (B.d n).app j ((map n).app j x) = (map (n+1)).app j ((A.d n).app j x)

def ident (A : Resolution U) : Chain A A where
  map n := (A.obj n).ident
  commute _ _ _ := rfl

def Chain.comp (g : Chain B C) (f : Chain A B) : Chain A C where
  map n := (g.map n).comp (f.map n)
  commute n j x := by
    change (C.d n).app j ((g.map n).app j ((f.map n).app j x)) =
      (g.map (n+1)).app j ((f.map (n+1)).app j _)
    rw [g.commute,f.commute]

structure Partial (A B : Resolution U) (n : ℕ) where
  map : (A.obj n).Hom (B.obj n)
  ker : ∀ j, LinearMap.ker ((A.d n).app j) ≤ LinearMap.ker (((B.d n).comp map).app j)

def startLift (u : (A.obj 0).Hom (B.obj 0)) : Partial A B 0 where
  map := u
  ker j := by rw [LinearMap.ker_eq_bot.mpr (A.embed j)];exact bot_le

theorem Partial.step {n : ℕ} (p : Partial A B n) :
    ∃ q : Partial A B (n+1), ∀ j x, (B.d n).app j (p.map.app j x) =
      q.map.app j ((A.d n).app j x) := by
  obtain ⟨g,hg⟩ := B.inj n _ _ (A.d n) ((B.d n).comp p.map) p.ker
  refine ⟨⟨g,?_⟩,fun j x => (hg j x).symm⟩
  intro j y hy
  obtain ⟨x,rfl⟩ := A.preimage n j y hy
  change (B.d (n+1)).app j (g.app j ((A.d n).app j x)) = 0
  rw [hg]
  exact B.square n j _

def steps (u : (A.obj 0).Hom (B.obj 0)) : ∀ n, Partial A B n
  | 0 => startLift u
  | n+1 => (steps u n).step.choose

def lift (u : (A.obj 0).Hom (B.obj 0)) : Chain A B where
  map n := (steps u n).map
  commute n := (steps u n).step.choose_spec

theorem lift_start (u : (A.obj 0).Hom (B.obj 0)) : (lift (A := A) (B := B) u).map 0 = u := rfl

/-- The cycle part of the comparison homotopy. The witness in resolution
degree zero can be taken zero, so no term from the augmentation enters
the induced cohomology. -/
theorem Chain.homotopy (f g : Chain A B)
    (h : ∀ j x, (f.map 0).app j x = (g.map 0).app j x) (n : ℕ) :
    ∃ s : (A.obj (n+1)).Hom (B.obj n), (n = 0 → ∀ j x, s.app j x = 0) ∧
      ∀ j x, (A.d (n+1)).app j x = 0 →
        (f.map (n+1)).app j x - (g.map (n+1)).app j x = (B.d n).app j (s.app j x) := by
  induction n with
  | zero =>
    refine ⟨Pieces.Hom.zero _ _, fun _ _ _ => rfl,?_⟩
    intro j x hx
    obtain ⟨y,rfl⟩ := A.preimage 0 j x hx
    rw [←f.commute,←g.commute,h,sub_self]
    exact (map_zero _).symm
  | succ n ih =>
    obtain ⟨s,_,hs⟩ := ih
    let t := ((f.map (n+1)).sub (g.map (n+1))).sub ((B.d n).comp s)
    have hk (j : ℤ) : LinearMap.ker ((A.d (n+1)).app j) ≤ LinearMap.ker (t.app j) := by
      intro x hx
      exact sub_eq_zero.mpr (hs j x hx)
    obtain ⟨u,hu⟩ := B.inj n _ _ (A.d (n+1)) t hk
    refine ⟨u,fun h => (Nat.succ_ne_zero _ h).elim,?_⟩
    intro j x hx
    obtain ⟨y,rfl⟩ := A.preimage (n+1) j x hx
    rw [←f.commute,←g.commute,hu]
    change _ = (B.d (n+1)).app j
      ((f.map (n+1)).app j y - (g.map (n+1)).app j y - (B.d n).app j (s.app j y))
    rw [map_sub,map_sub,B.square,sub_zero]

end Resolution
end CharTwo.Canonical
