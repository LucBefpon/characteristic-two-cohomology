import PhaseTwo.ResidualCocharEigen
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# Splitting an intermediate lattice containing all doubles

Smith coordinates for an inclusion with quotient killed by two give
the unrestricted coordinates and the coordinates divisible by two.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

open CharTwo.OrbitLattice

variable {Z : Type} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
    {I : Submodule ℤ Z}

theorem full_rank_of_doubles (h : ∀ z : Z, z+z ∈ I) : finrank ℤ I = finrank ℤ Z := by
  let f := ((LinearMap.id : Z →ₗ[ℤ] Z) + LinearMap.id).codRestrict I h
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro z hz
    have he : (2 : ℤ) • z = 0 := (two_smul ℤ z).trans (congrArg Subtype.val hz)
    exact (smul_eq_zero.mp he).resolve_left (by decide)
  exact le_antisymm I.finrank_le (LinearMap.finrank_le_finrank_of_injective hi)

theorem smith_divisibility (b : Basis (Fin s) ℤ Z) (h : ∀ z : Z, z+z ∈ I) :
    ∃ (B : Basis (Fin s) ℤ Z) (a : Fin s → ℤ), (∀ i, a i ∣ 2) ∧
      ∀ x : Z, x ∈ I ↔ ∀ i, a i ∣ B.equivFun x i := by
  obtain ⟨B,a,C,hC⟩ := Submodule.exists_smith_normal_form_of_rank_eq b (full_rank_of_doubles h)
  have he (c : Fin s → ℤ) (i : Fin s) :
      B.repr (∑ j, c j • a j • B j) i = a i * c i := by
    simp only [← mul_smul,B.repr_sum_self,mul_comm]
  have hm (x : Z) : x ∈ I ↔ ∀ i, a i ∣ B.equivFun x i := by
    simp_rw [C.mem_submodule_iff',hC]
    constructor
    · rintro ⟨c,rfl⟩ i
      exact ⟨c i,he c i⟩
    intro hx
    choose c hc using hx
    exact ⟨c,B.ext_elem fun i => (hc i).trans (he c i).symm⟩
  refine ⟨B,a,fun i => ?_,hm⟩
  have h₂ := (hm _).mp (h (B i)) i
  simpa only [map_add,Pi.add_apply,Basis.equivFun_self,ite_true,one_add_one_eq_two] using h₂

theorem even_coordinates (b : Basis (Fin s) ℤ Z) (h : ∀ z : Z, z+z ∈ I) :
    ∃ (B : Basis (Fin s) ℤ Z) (P : Fin s → Prop), ∀ x : Z,
      x ∈ I ↔ ∀ i, ¬ P i → (2 : ℤ) ∣ B.equivFun x i := by
  obtain ⟨B,a,ha,hm⟩ := smith_divisibility b h
  refine ⟨B,fun i => ¬ (2 : ℤ) ∣ a i,fun x => ?_⟩
  rw [hm]
  constructor
  · exact fun hx i hi => dvd_trans (not_not.mp hi) (hx i)
  intro hx i
  by_cases hi : (2 : ℤ) ∣ a i
  · exact dvd_trans (ha i) (hx i (not_not.mpr hi))
  have h₁ : a i ∣ 1 := by
    have he : a i - 2*(a i/2) = 1 := by omega
    rw [← he]
    exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_left (ha i) _)
  exact dvd_trans h₁ (one_dvd _)

theorem split_doubles (b : Basis (Fin s) ℤ Z) (h : ∀ z : Z, z+z ∈ I) :
    ∃ (a t : ℕ) (f : Z ≃ₗ[ℤ] CharTwo.Lattice a × CharTwo.Lattice t),
      a+t = s ∧ ∀ x : Z, x ∈ I ↔ ∃ y, (f x).2 = y+y := by
  classical
  obtain ⟨B,P,hm⟩ := even_coordinates b h
  let J := {i // P i}
  let H := {i // ¬ P i}
  let a := Fintype.card J
  let t := Fintype.card H
  let e : Fin a ⊕ Fin t ≃ Fin s :=
    (Equiv.sumCongr (Fintype.equivFin J).symm (Fintype.equivFin H).symm).trans (Equiv.sumCompl P)
  let f := B.equivFun.trans ((LinearEquiv.funCongrLeft ℤ ℤ e).trans
    (LinearEquiv.sumPiEquivProdPi ℤ (Fin a) (Fin t) (fun _ => ℤ)))
  have hc : a+t=s := by
    have he := Fintype.card_congr e
    rwa [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at he
  have he (x : Z) (i : Fin t) : (f x).2 i = B.equivFun x ((Fintype.equivFin H).symm i).val := rfl
  refine ⟨a,t,f,hc,fun x => ?_⟩
  rw [hm]
  constructor
  · intro hx
    have hd (i : Fin t) : (2 : ℤ) ∣ (f x).2 i := by rw [he]; exact hx _ ((Fintype.equivFin H).symm i).property
    choose y hy using hd
    exact ⟨y,funext fun i => (hy i).trans (two_mul _)⟩
  rintro ⟨y,hy⟩ i hi
  let k : H := ⟨i,hi⟩
  refine ⟨y (Fintype.equivFin H k),?_⟩
  have h' := congrFun hy (Fintype.equivFin H k)
  rw [he,Equiv.symm_apply_apply,Pi.add_apply,← two_mul] at h'
  exact h'

end
end PhaseTwo.Residual

