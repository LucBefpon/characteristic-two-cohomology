import Char2AtlasReducedSections

/-!
Compatible splitting yields a unique splitting of the quotient sheaf.
This applies to sections which need not have a global lift. Conversely,
commutation with reduction implies preservation of the ideal sheaf.
-/
namespace Char2Atlas.Reduced
open TopologicalSpace CharTwo.Vertex.FRegular
noncomputable section
set_option autoImplicit false

variable {K E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} [∀ y, IsLocalRing (L y)] {Z : Set Y}
    {U V : Opens Y} {y : Y} {σ : Operator L 1}

/-- Independence of the choice of local lift, possibly on a different open. -/
theorem respect (rep : Representatives L) (hp : Preserves σ Z)
    (hy : y ∈ U) (hy' : y ∈ V) (s : Sec L U) (t : Sec L V)
    (he : atPoint L Z hy s = atPoint L Z hy' t) :
    atPoint L Z hy (σ.app U s) = atPoint L Z hy' (σ.app V t) := by
  obtain ⟨W, hw, i, j, h⟩ := (eq_iff rep _ _ _ _).mp he
  refine (eq_iff rep _ _ _ _).mpr ⟨W, hw, i, j, ?_⟩
  rw [σ.natural, σ.natural, ← map_sub]
  exact hp W _ h

theorem exists_value (rep : Representatives L) (hp : Preserves σ Z) (a : Fibre L Z y) :
    ∃ b : Fibre L Z y, ∀ (U : Opens Y) (hy : y ∈ U) (s : Sec L U),
      atPoint L Z hy s = a → atPoint L Z hy (σ.app U s) = b := by
  obtain ⟨V, hv, t, rfl⟩ := onto rep a
  exact ⟨_, fun _ hy s h => respect rep hp hy hv s t h⟩

def value (rep : Representatives L) (hp : Preserves σ Z) (a : Fibre L Z y) : Fibre L Z y :=
  (exists_value rep hp a).choose

theorem value_eq (rep : Representatives L) (hp : Preserves σ Z) (hy : y ∈ U) (s : Sec L U) :
    value rep hp (atPoint L Z hy s) = atPoint L Z hy (σ.app U s) :=
  ((exists_value rep hp _).choose_spec U hy s rfl).symm

def app (rep : Representatives L) (hp : Preserves σ Z) (U : Opens Y) :
    Sections L Z U →+ Sections L Z U where
  toFun s := ⟨fun x => value rep hp (s.val x), by
    intro y hy
    obtain ⟨V, hv, i, t, ht⟩ := s.property y hy
    refine ⟨V, hv, i, σ.app V t, fun z hz => ?_⟩
    exact (congrArg (value rep hp) (ht z hz)).trans (value_eq rep hp hz t)⟩
  map_zero' := by
    apply ext
    intro x
    have he := value_eq rep hp x.property 0
    rw [map_zero, map_zero, map_zero] at he
    exact he
  map_add' s t := by
    apply ext
    intro x
    obtain ⟨V, hv, i, a, b, ha, hb⟩ := Liftable.pair s.property t.property x.property
    change value rep hp (s.val x + t.val x) = value rep hp (s.val x) + value rep hp (t.val x)
    rw [show s.val x = _ from ha _ hv, show t.val x = _ from hb _ hv,
      ← map_add, value_eq, map_add, map_add, value_eq, value_eq]

theorem app_apply (rep : Representatives L) (hp : Preserves σ Z)
    (s : Sections L Z U) (x : U) :
    (app rep hp U s).val x = value rep hp (s.val x) := rfl

theorem app_linear (rep : Representatives L) (hp : Preserves σ Z) (U : Opens Y) :
    FLinear 1 (app rep hp U) := by
  intro s t
  apply ext
  intro x
  obtain ⟨V, hv, i, a, b, ha, hb⟩ := Liftable.pair s.property t.property x.property
  rw [app_apply, Subring.coe_mul, Pi.mul_apply, Subring.coe_pow, Pi.pow_apply,
    Subring.coe_mul, Pi.mul_apply, app_apply, show s.val x = _ from ha _ hv,
    show t.val x = _ from hb _ hv, ← map_pow, ← map_mul, value_eq, σ.linear, map_mul, value_eq]

structure Splitting (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)] (Z : Set Y) where
  app : ∀ U : Opens Y, Sections L Z U →+ Sections L Z U
  natural : ∀ {U V : Opens Y} (i : V ≤ U) (s : Sections L Z U),
    res L Z i (app U s) = app V (res L Z i s)
  linear : ∀ U, FLinear 1 (app U)
  one : ∀ U, app U 1 = 1

theorem Splitting.retract (τ : Splitting L Z) (s : Sections L Z U) :
    τ.app U (s ^ 2) = s := by
  have h := τ.linear U s 1
  rw [mul_one, τ.one, mul_one] at h
  exact h

def Splitting.Induced (τ : Splitting L Z) (σ : Operator L 1) : Prop :=
  ∀ U (s : Sec L U), τ.app U (reduce L Z U s) = reduce L Z U (σ.app U s)

def descend (rep : Representatives L) (hp : Preserves σ Z) (hn : σ.Normalized) :
    Splitting L Z where
  app := app rep hp
  natural _ _ := rfl
  linear := app_linear rep hp
  one U := ext fun x => by
    have h := value_eq rep hp x.property 1
    rw [map_one, hn, map_one] at h
    exact h

theorem induced (rep : Representatives L) (hp : Preserves σ Z) (hn : σ.Normalized) :
    (descend rep hp hn).Induced σ :=
  fun _ s => ext fun x => value_eq rep hp x.property s

theorem Splitting.unique {τ τ' : Splitting L Z} (h : τ.Induced σ) (h' : τ'.Induced σ) : τ = τ' := by
  have he : τ.app = τ'.app := by
    funext U
    apply AddMonoidHom.ext
    intro s
    apply ext
    intro x
    obtain ⟨V, hv, i, a, ha⟩ := local_lift s x.property
    have hv' : res L Z i (τ.app U s) = res L Z i (τ'.app U s) := by
      rw [τ.natural, τ'.natural, ha, h, h']
    exact congrArg (fun z : Sections L Z V => z.val ⟨x.val, hv⟩) hv'
  cases τ
  cases τ'
  congr

theorem preserves_iff (rep : Representatives L) (hn : σ.Normalized) :
    Preserves σ Z ↔ ∃! τ : Splitting L Z, τ.Induced σ := by
  constructor
  · intro hp
    exact ⟨descend rep hp hn, induced rep hp hn, fun _ h => Splitting.unique h (induced rep hp hn)⟩
  · rintro ⟨τ, ht, _⟩ U s hs
    rw [← kernel rep, RingHom.mem_ker] at hs ⊢
    rw [← ht, hs, map_zero]

end
end Char2Atlas.Reduced
