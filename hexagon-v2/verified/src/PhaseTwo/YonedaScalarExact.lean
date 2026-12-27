import PhaseTwo.YonedaScalarMap

/-! # Exactness of extended sequences of distribution modules -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 290000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra L B]
    {F : A →+* B} {X Y : Obj A} {X' Y' : Obj B} {n : ℕ}
attribute [local instance] scalars tower
variable {Z : Obj A} {Z' : Obj B}
    {i : X.V →ₛₗ[F] X'.V} {j : Y.V →ₛₗ[F] Y'.V}
    {k : Z.V →ₛₗ[F] Z'.V}

theorem arrow_injective (hi : Extended K L F i) (hj : Extended K L F j)
    {f : X.V →ₗ[A] Y.V} {g : X'.V →ₗ[B] Y'.V} (hg : ∀ x, g (i x) = j (f x))
    (hf : Function.Injective f) : Function.Injective g := by
  obtain ⟨e,he⟩ := hi
  obtain ⟨d,hd⟩ := hj
  intro x y h
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  rw [tensor_square e he d hd hg,tensor_square e he d hd hg] at h
  exact congrArg e (Representation.injective_test L (f := f.restrictScalars K) hf (d.injective h))

theorem arrow_surjective (hi : Extended K L F i) (hj : Extended K L F j)
    {f : X.V →ₗ[A] Y.V} {g : X'.V →ₗ[B] Y'.V} (hg : ∀ x, g (i x) = j (f x))
    (hf : Function.Surjective f) : Function.Surjective g := by
  obtain ⟨e,he⟩ := hi
  obtain ⟨d,hd⟩ := hj
  intro y
  obtain ⟨y,rfl⟩ := d.surjective y
  obtain ⟨x,rfl⟩ := LinearMap.lTensor_surjective L (g := f.restrictScalars K) hf y
  exact ⟨e x, tensor_square e he d hd hg x⟩

theorem arrows_exact (hi : Extended K L F i) (hj : Extended K L F j)
    (hk : Extended K L F k) {f : X.V →ₗ[A] Y.V} {g : Y.V →ₗ[A] Z.V}
    {u : X'.V →ₗ[B] Y'.V} {v : Y'.V →ₗ[B] Z'.V}
    (hu : ∀ x, u (i x) = j (f x)) (hv : ∀ y, v (j y) = k (g y))
    (he : LinearMap.range f = LinearMap.ker g) (hg : Function.Surjective g) :
    LinearMap.range u = LinearMap.ker v := by
  obtain ⟨d,hd⟩ := hi
  obtain ⟨e,he'⟩ := hj
  obtain ⟨r,hr⟩ := hk
  have a : Function.Exact (f.restrictScalars K) (g.restrictScalars K) :=
    (LinearMap.exact_iff (f := f) (g := g)).mpr he.symm
  have b := lTensor_exact L a hg
  apply Eq.symm
  apply LinearMap.exact_iff.mp
  intro y
  obtain ⟨y,rfl⟩ := e.surjective y
  rw [tensor_square e he' r hr hv, map_eq_zero_iff r r.injective, b y]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨d x,tensor_square d hd e he' hu x⟩
  · rintro ⟨x,hx⟩
    obtain ⟨x,rfl⟩ := d.surjective x
    rw [tensor_square d hd e he' hu] at hx
    exact ⟨x,e.injective hx⟩

end
end PhaseTwo.YonedaScalar
