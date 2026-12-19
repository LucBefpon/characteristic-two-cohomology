import CharTwo.HeightProduct
import CharTwo.SymbolContractedOrder
import CharTwo.PointSeparation

/-!
# Embedding the multisection algebra in the original coordinate ring

The sum of the components is injective because each component transforms
on the right according to its own character of the actual torus.
-/
namespace CharTwo.AffineGroup.Flag.Data
open AddMonoidAlgebra CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

def collapse : d.Cartan →ₐ[K] (G.Point K → K) :=
  (liftNCAlgHom (AlgHom.id K (G.Point K → K)) (1 : Multiplicative ↥d.Λ →* (G.Point K → K))
    (fun _ _ => Commute.all _ _)).comp d.cartanFamily.sums.val

theorem collapse_incl (i : d.Λ) (f : d.cartanFamily.space i) :
    d.collapse (d.cartanFamily.incl i f) = f.val := by
  change liftNC (AlgHom.id K (G.Point K → K)).toLinearMap.toAddMonoidHom
    (fun _ : Multiplicative ↥d.Λ => (1 : G.Point K → K)) (single i f.val) = _
  rw [liftNC_single,mul_one]
  rfl

theorem collapse_sum (x : d.Cartan) :
    d.collapse x = ∑ i ∈ x.val.coeff.support, x.val.coeff i := by
  conv_lhs => rw [← d.cartanFamily.total x,map_sum]
  exact Finset.sum_congr rfl fun i _ => d.collapse_incl _ _

theorem collapse_regular (x : d.Cartan) : d.collapse x ∈ G.regular.range := by
  rw [d.collapse_sum]
  exact Subalgebra.sum_mem _ fun i _ => (x.property i).1

theorem collapse_injective : Function.Injective d.collapse := by
  classical
  apply (injective_iff_map_eq_zero d.collapse).mpr
  intro x hx
  rw [d.collapse_sum] at hx
  let c (a : F.P) : G.Point K → K := if h : a ∈ d.Λ then x.val.coeff ⟨a,h⟩ else 0
  have hc (i : d.Λ) : c i.val = x.val.coeff i := dite_eq_left i.property
  let S := x.val.coeff.support
  have hz (t : TorusPoints K F.rank) :
      ∑ a ∈ S.image Subtype.val, (character a t : K) • c a = 0 := by
    rw [Finset.sum_image (Set.injOn_of_injective Subtype.val_injective)]
    funext g
    rw [Finset.sum_apply]
    have he := congrFun hx (g * (F.T.τ t)⁻¹)
    rw [Finset.sum_apply] at he
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro i _
    rw [hc,Pi.smul_apply,smul_eq_mul]
    have hi := (x.property i).2.2 g (F.T.τ t) ⟨t,rfl⟩
    change x.val.coeff i _ = F.T.χ i.val _ * _ at hi
    rw [hi,Torus.χ_apply]
  apply d.cartan_ext
  intro i
  change x.val.coeff i = 0
  by_cases hi : i ∈ S
  · rw [← hc]
    exact Lattice.coefficient_zero _ _ hz _ (Finset.mem_image_of_mem _ hi)
  exact Finsupp.notMem_support_iff.mp hi

variable (sep : G.separating)

omit [Infinite K] in
include sep in
theorem regular_injective : Function.Injective G.regular := fun _ _ he =>
  sep fun g => congrFun he g

def asFunction : d.Cartan →ₐ[K] A :=
  (AlgEquiv.ofInjective G.regular (regular_injective sep)).symm.toAlgHom.comp
    (d.collapse.codRestrict G.regular.range d.collapse_regular)

theorem asFunction_eq (x : d.Cartan) : G.regular (d.asFunction sep x) = d.collapse x := by
  let u := AlgEquiv.ofInjective G.regular (regular_injective sep)
  exact congrArg Subtype.val (u.apply_symm_apply ⟨_,d.collapse_regular x⟩)

theorem asFunction_injective : Function.Injective (d.asFunction sep) := by
  intro x y h
  apply d.collapse_injective
  rw [← d.asFunction_eq sep x,← d.asFunction_eq sep y,h]

theorem asFunction_incl (i : d.Λ) (f : d.cartanFamily.space i) :
    G.regular (d.asFunction sep (d.cartanFamily.incl i f)) = f.val := by
  rw [d.asFunction_eq,d.collapse_incl]

theorem asFunction_mem (i : d.Λ) (f : d.cartanFamily.space i) :
    d.asFunction sep (d.cartanFamily.incl i f) ∈ d.inducedSpace i.val := by
  rw [d.mem_inducedSpace,d.asFunction_incl]
  exact f.property

theorem asFunction_of_mem {i : d.Λ} {a : A} (ha : a ∈ d.inducedSpace i.val) :
    d.asFunction sep (d.cartanFamily.incl i ⟨G.regular a,ha⟩) = a :=
  regular_injective sep (d.asFunction_incl sep _ _)

end
end CharTwo.AffineGroup.Flag.Data
