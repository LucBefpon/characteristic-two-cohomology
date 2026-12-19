import CharTwo.LocalPairs
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear coordinates adapted to a square-zero operator

The middle space is the actual quotient of the kernel by the image
viewed as a submodule of the kernel. Right inverses of the two quotient
maps give the splittings used in the local comparison.
-/

namespace CharTwo.Local
noncomputable section
open Pairs

structure Operator (K W : Type) [Field K] [AddCommGroup W] [Module K W] where
  δ : W →ₗ[K] W
  sq : ∀ y, δ (δ y) = 0

namespace Operator
variable {I J K W : Type} [Field K] [AddCommGroup W] [Module K W] (T : Operator K W)

abbrev image := LinearMap.range T.δ
abbrev kernel := LinearMap.ker T.δ

theorem image_le : T.image ≤ T.kernel := by
  rintro _ ⟨y, rfl⟩
  exact T.sq y

def inside : Submodule K T.kernel := T.image.comap T.kernel.subtype
abbrev Residue := T.kernel ⧸ T.inside

def incl : T.image →ₗ[K] T.kernel := Submodule.inclusion T.image_le

theorem mk_incl (a : T.image) : T.inside.mkQ (T.incl a) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr a.property

theorem mk_zero (a : T.kernel) : T.inside.mkQ a = 0 ↔ a.val ∈ T.image :=
  Submodule.Quotient.mk_eq_zero _

def lift : T.Residue →ₗ[K] T.kernel :=
  (T.inside.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr T.inside.mkQ_surjective)).choose

theorem mk_lift (a : T.Residue) : T.inside.mkQ (T.lift a) = a :=
  LinearMap.congr_fun (T.inside.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr T.inside.mkQ_surjective)).choose_spec a

def inverse : T.image →ₗ[K] W :=
  (T.δ.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr T.δ.surjective_rangeRestrict)).choose

theorem δ_inverse (a : T.image) : T.δ (T.inverse a) = a.val :=
  congrArg Subtype.val (LinearMap.congr_fun (T.δ.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr T.δ.surjective_rangeRestrict)).choose_spec a)

def combine : T.image × T.Residue × T.image →ₗ[K] W :=
  T.image.subtype.coprod ((T.kernel.subtype.comp T.lift).coprod T.inverse)

theorem combine_val (u : T.image) (z : T.Residue) (v : T.image) :
    T.combine (u,z,v) = u.val + ((T.lift z).val + T.inverse v) := rfl

theorem δ_combine (u : T.image) (z : T.Residue) (v : T.image) :
    T.δ (T.combine (u,z,v)) = v.val := by
  rw [combine_val, map_add, map_add, T.δ_inverse, show T.δ u.val = 0 from T.image_le u.property,
    show T.δ (T.lift z).val = 0 from (T.lift z).property, zero_add, zero_add]

theorem combine_bijective : Function.Bijective T.combine := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,z,v⟩ h
    have hv : v = 0 := Subtype.ext ((T.δ_combine u z v).symm.trans ((congrArg T.δ h).trans
      (map_zero T.δ)))
    subst v
    rw [combine_val, map_zero, add_zero] at h
    have hk : T.incl u + T.lift z = 0 := Subtype.ext h
    have hz := congrArg T.inside.mkQ hk
    rw [map_add, mk_incl, mk_lift, map_zero, zero_add] at hz
    subst z
    rw [map_zero, add_zero] at hk
    have hu : u = 0 := Subtype.ext (congrArg (fun y : T.kernel => y.val) hk)
    subst u
    rfl
  · intro w
    let v := T.δ.rangeRestrict w
    have h : w - T.inverse v ∈ T.kernel := by
      rw [LinearMap.mem_ker, map_sub, δ_inverse, sub_eq_zero]
      rfl
    let b : T.kernel := ⟨_,h⟩
    let z := T.inside.mkQ b
    have hu : (b - T.lift z).val ∈ T.image := by
      rw [← T.mk_zero, map_sub, mk_lift, sub_eq_zero]
    refine ⟨(⟨_,hu⟩, z, v), ?_⟩
    rw [combine_val]
    change w - T.inverse v - (T.lift z).val + ((T.lift z).val + T.inverse v) = w
    rw [← add_assoc, sub_add_cancel, sub_add_cancel]

def coordinates : W ≃ₗ[K] T.image × T.Residue × T.image :=
  (LinearEquiv.ofBijective T.combine T.combine_bijective).symm

theorem coordinates_combine (u : T.image) (z : T.Residue) (v : T.image) :
    T.coordinates (T.combine (u,z,v)) = (u,z,v) := T.coordinates.apply_symm_apply _

theorem coords_δ (w : W) :
    T.coordinates (T.δ w) = (T.δ.rangeRestrict w, 0, 0) := by
  have h : T.combine (T.δ.rangeRestrict w, 0, 0) = T.δ w := by
    rw [combine_val, map_zero, map_zero, Submodule.coe_zero, zero_add, add_zero]
    rfl
  exact (congrArg T.coordinates h.symm).trans (T.coordinates_combine _ _ _)

theorem coords_v (w : W) : (T.coordinates w).2.2 = T.δ.rangeRestrict w := by
  obtain ⟨⟨u,z,v⟩,rfl⟩ := T.combine_bijective.surjective w
  rw [T.coordinates_combine]
  exact Subtype.ext (T.δ_combine u z v).symm

theorem coords_z (w : T.kernel) : (T.coordinates w.val).2.1 = T.inside.mkQ w := by
  let c := T.coordinates w.val
  have he : T.combine (c.1,c.2.1,c.2.2) = w.val := T.coordinates.symm_apply_apply _
  have hv : c.2.2 = 0 := Subtype.ext ((T.δ_combine _ _ _).symm.trans
    ((congrArg T.δ he).trans w.property))
  rw [hv, combine_val, map_zero, add_zero] at he
  have hk : T.incl c.1 + T.lift c.2.1 = w := Subtype.ext he
  have h := congrArg T.inside.mkQ hk
  rw [map_add, mk_incl, mk_lift, zero_add] at h
  exact h

/-- A pair of bases, one for the image and one for the quotient. -/
structure Bases (T : Operator K W) (I J : Type) where
  img : Module.Basis I K T.image
  res : Module.Basis J K T.Residue

abbrev U := Fin (Module.finrank K T.image)
abbrev Z := Fin (Module.finrank K T.Residue)

def chosen [Module.Finite K W] : Bases T T.U T.Z :=
  ⟨Module.finBasis K T.image, Module.finBasis K T.Residue⟩

namespace Bases
variable {T} (B : Bases T I J)

def basis : Module.Basis (Slots I J) K W :=
  (B.img.prod (B.res.prod B.img)).map T.coordinates.symm

theorem repr_u (w : W) (i : I) :
    B.basis.repr w (u i) = B.img.repr (T.coordinates w).1 i := by
  rw [basis, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Module.Basis.prod_repr_inl]

theorem repr_z (w : W) (j : J) :
    B.basis.repr w (z j) = B.res.repr (T.coordinates w).2.1 j := by
  rw [basis, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Module.Basis.prod_repr_inr, Module.Basis.prod_repr_inl]

theorem repr_v (w : W) (i : I) :
    B.basis.repr w (v i) = B.img.repr (T.δ.rangeRestrict w) i := by
  rw [basis, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Module.Basis.prod_repr_inr, Module.Basis.prod_repr_inr, T.coords_v]

theorem u_δ (w : W) (i : I) : B.basis.repr (T.δ w) (u i) = B.basis.repr w (v i) := by
  rw [B.repr_u, T.coords_δ, B.repr_v]

theorem z_δ (w : W) (j : J) : B.basis.repr (T.δ w) (z j) = 0 := by
  rw [B.repr_z, T.coords_δ, map_zero, Finsupp.zero_apply]

theorem v_δ (w : W) (i : I) : B.basis.repr (T.δ w) (v i) = 0 := by
  have h : T.δ.rangeRestrict (T.δ w) = 0 := Subtype.ext (T.sq w)
  rw [B.repr_v, h, map_zero, Finsupp.zero_apply]

theorem z_kernel (w : T.kernel) (j : J) :
    B.basis.repr w.val (z j) = B.res.repr (T.inside.mkQ w) j := by
  rw [B.repr_z, T.coords_z]

theorem kernel_iff (w : W) : w ∈ T.kernel ↔ ∀ i, B.basis.repr w (v i) = 0 := by
  have he : w ∈ T.kernel ↔ T.δ.rangeRestrict w = 0 :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [he]
  simp only [B.repr_v]
  exact ⟨fun h i => by rw [h,map_zero,Finsupp.zero_apply], fun h =>
    B.img.ext_elem fun i => by rw [map_zero,Finsupp.zero_apply,h]⟩

end Bases
end Operator
end
end CharTwo.Local
