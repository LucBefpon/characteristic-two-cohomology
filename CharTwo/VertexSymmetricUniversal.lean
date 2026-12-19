import CharTwo.Nullcone

/-!
# A coordinate-free test for a symmetric algebra

A model gives one linear map and its universal property against every
commutative test algebra. Its degree-`q` part is defined intrinsically
by products of `q` generators. No basis, point-density assumption or
differential enters this definition.
-/

namespace CharTwo
noncomputable section
set_option autoImplicit false

/-- The universal property of the commutative symmetric algebra on `M`. -/
structure SymmetricModel (K M R : Type) [CommRing K] [AddCommGroup M] [Module K M]
    [CommRing R] [Algebra K R] where
  linear : M →ₗ[K] R
  universal : ∀ (S : Type) [CommRing S] [Algebra K S] (u : M →ₗ[K] S),
    ∃! f : R →ₐ[K] S, f.toLinearMap.comp linear = u

namespace SymmetricModel

variable {K M N L R S T : Type} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup L] [Module K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (U : SymmetricModel K M R)

/-- Extend any linear map to a unique algebra map. -/
def lift (u : M →ₗ[K] S) : R →ₐ[K] S :=
  (U.universal S u).choose

theorem lift_comp (u : M →ₗ[K] S) : (U.lift u).toLinearMap.comp U.linear = u :=
  (U.universal S u).choose_spec.1

@[simp] theorem lift_linear (u : M →ₗ[K] S) (m : M) :
    U.lift u (U.linear m) = u m :=
  LinearMap.congr_fun (U.lift_comp u) m

theorem hom_ext {f g : R →ₐ[K] S} (h : ∀ m, f (U.linear m) = g (U.linear m)) : f = g :=
  (U.universal S (g.toLinearMap.comp U.linear)).unique (LinearMap.ext h) rfl

/-- The bijection is realized by restriction along the generators. -/
def homEquiv (S : Type) [CommRing S] [Algebra K S] : (R →ₐ[K] S) ≃ (M →ₗ[K] S) where
  toFun f := f.toLinearMap.comp U.linear
  invFun u := U.lift u
  left_inv _ := U.hom_ext fun m => U.lift_linear _ m
  right_inv u := U.lift_comp u

/-- Functoriality in the generating module. -/
def map (V : SymmetricModel K N S) (a : M →ₗ[K] N) : R →ₐ[K] S :=
  U.lift (V.linear.comp a)

@[simp] theorem map_linear (V : SymmetricModel K N S) (a : M →ₗ[K] N) (m : M) :
    U.map V a (U.linear m) = V.linear (a m) :=
  U.lift_linear _ m

theorem map_comp (V : SymmetricModel K N S) (W : SymmetricModel K L T)
    (a : M →ₗ[K] N) (b : N →ₗ[K] L) :
    (V.map W b).comp (U.map V a) = U.map W (b.comp a) := by
  apply U.hom_ext
  intro m
  rw [AlgHom.comp_apply, map_linear, map_linear, map_linear, LinearMap.comp_apply]

theorem map_id : U.map U LinearMap.id = AlgHom.id K R := by
  apply U.hom_ext
  intro m
  exact U.map_linear U _ m

/-- The canonical equivalence between any two realizations. -/
def change (V : SymmetricModel K M S) : R ≃ₐ[K] S :=
  AlgEquiv.ofAlgHom (U.lift V.linear) (V.lift U.linear)
    (V.hom_ext fun m => by rw [AlgHom.comp_apply, lift_linear, lift_linear, AlgHom.id_apply])
    (U.hom_ext fun m => by rw [AlgHom.comp_apply, lift_linear, lift_linear, AlgHom.id_apply])

@[simp] theorem change_linear (V : SymmetricModel K M S) (m : M) :
    U.change V (U.linear m) = V.linear m :=
  U.lift_linear _ m

theorem change_symm (V : SymmetricModel K M S) : (U.change V).symm = V.change U := rfl

theorem change_unique (V : SymmetricModel K M S) (f : R →ₐ[K] S)
    (h : ∀ m, f (U.linear m) = V.linear m) :
    f = (U.change V).toAlgHom :=
  U.hom_ext fun m => (h m).trans (U.change_linear V m).symm

theorem change_change (V : SymmetricModel K M S) (W : SymmetricModel K M T) (x : R) :
    V.change W (U.change V x) = U.change W x := by
  have h := U.change_unique W ((V.change W).toAlgHom.comp (U.change V).toAlgHom)
    (fun m => by rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
      change_linear, change_linear])
  exact DFunLike.congr_fun h x

theorem change_self (x : R) : U.change U x = x :=
  DFunLike.congr_fun (U.change_unique U (AlgHom.id K R) (fun _ => rfl)).symm x

/-- Intrinsic symmetric powers as subspaces of the algebra. -/
def part (q : ℕ) : Submodule K R := LinearMap.range U.linear ^ q

theorem part_one : U.part 1 = LinearMap.range U.linear := pow_one _

theorem linear_mem (m : M) : U.linear m ∈ U.part 1 := by
  rw [part_one]
  exact LinearMap.mem_range_self _ _

theorem part_add (q p : ℕ) : U.part (q+p) = U.part q * U.part p :=
  pow_add _ _ _

theorem mul_mem {q p : ℕ} {x y : R} (hx : x ∈ U.part q) (hy : y ∈ U.part p) :
    x*y ∈ U.part (q+p) := by
  rw [part_add]
  exact Submodule.mul_mem_mul hx hy

theorem change_part (V : SymmetricModel K M S) (q : ℕ) :
    (U.part q).map (U.change V).toAlgHom.toLinearMap = V.part q := by
  change (LinearMap.range U.linear ^ q).map (U.lift V.linear).toLinearMap = _
  rw [Submodule.map_pow, ← LinearMap.range_comp, lift_comp]
  rfl

theorem change_mem (V : SymmetricModel K M S) {q : ℕ} {x : R} :
    U.change V x ∈ V.part q ↔ x ∈ U.part q := by
  rw [← U.change_part V]
  constructor
  · rintro ⟨y,hy,h⟩
    exact (U.change V).injective h ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem map_mem (V : SymmetricModel K N S) (a : M →ₗ[K] N)
    {q : ℕ} {x : R} (hx : x ∈ U.part q) : U.map V a x ∈ V.part q := by
  have he : (U.part q).map (U.map V a).toLinearMap =
      LinearMap.range (V.linear.comp a) ^ q := by
    unfold part map
    rw [Submodule.map_pow, ← LinearMap.range_comp, lift_comp]
  have h : (U.part q).map (U.map V a).toLinearMap ≤ V.part q := by
    rw [he]
    exact pow_le_pow_left' (LinearMap.range_comp_le_range _ _) _
  exact h ⟨x,hx,rfl⟩

/-- The universal property forces generation as an algebra. -/
theorem adjoin : Algebra.adjoin K (Set.range U.linear) = ⊤ := by
  let B := Algebra.adjoin K (Set.range U.linear)
  let u : M →ₗ[K] B := U.linear.codRestrict B.toSubmodule fun m => Algebra.subset_adjoin ⟨m,rfl⟩
  have h : B.val.comp (U.lift u) = AlgHom.id K R := by
    apply U.hom_ext
    intro m
    rw [AlgHom.comp_apply, lift_linear]
    rfl
  exact top_unique fun x _ => (show B.val (U.lift u x) = x from DFunLike.congr_fun h x) ▸
    (U.lift u x).property

theorem induction {p : R → Prop} (x : R) (gen : ∀ m, p (U.linear m))
    (scalar : ∀ c, p (algebraMap K R c))
    (add : ∀ x y, p x → p y → p (x+y)) (mul : ∀ x y, p x → p y → p (x*y)) :
    p x := by
  have hx : x ∈ Algebra.adjoin K (Set.range U.linear) := by rw [adjoin]; trivial
  exact Algebra.adjoin_induction (p := fun y _ => p y)
    (by rintro _ ⟨m,rfl⟩; exact gen m) scalar
    (fun x y _ _ => add x y) (fun x y _ _ => mul x y) hx

theorem deriv_ext {D E : Derivation K R R} (h : ∀ m, D (U.linear m) = E (U.linear m)) :
    D = E := by
  apply Derivation.ext
  intro x
  apply U.induction (p := fun y => D y = E y) x h
  · intro c
    rw [Derivation.map_algebraMap, Derivation.map_algebraMap]
  · intro y z hy hz
    rw [map_add, map_add, hy, hz]
  · intro y z hy hz
    rw [D.leibniz, E.leibniz, hy, hz]

end SymmetricModel
end
end CharTwo
