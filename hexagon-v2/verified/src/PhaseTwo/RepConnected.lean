import PhaseTwo.RepDensity

/-!
# A connectedness test from an open Borel orbit

A finite coset cover promotes density of HB to density of H°B.
Intersecting that set with each H-translate then reduces connectedness
to the stabilizer inside the Borel.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}


open scoped Pointwise

variable {H B : Subgroup (G.Point K)}

omit [IsAlgClosed K] in
theorem dense_neutral_product (red : G.Reductive) (hc : G.Closed (H : Set (G.Point K)))
    (hd : ∀ a : A, (∀ h ∈ H, ∀ b ∈ B, (h * b).eval a = 0) → a = 0) :
    ∀ a : A, (∀ h ∈ neutral H, ∀ b ∈ B, (h * b).eval a = 0) → a = 0 := by
  let := red.domain
  obtain ⟨n,g,_,hcov⟩ := closed_finite_cosets hc
  intro a ha
  have hz : (∏ i : Fin n, G.regularL (g i) a) = 0 := by
    apply hd
    intro h hh b hb
    obtain ⟨i,x,hx,rfl⟩ := hcov _ hh
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [← G.regular_apply,G.regular_left,mul_assoc,inv_mul_cancel_left,G.regular_apply]
    exact ha _ hx _ hb
  by_contra h
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => act_ne G (g i) h) hz

theorem connected_of_dense (red : G.Reductive) (hc : G.Closed (H : Set (G.Point K)))
    (hb : G.Closed (B : Set (G.Point K)))
    (hd : ∀ a : A, (∀ h ∈ H, ∀ b ∈ B, (h * b).eval a = 0) → a = 0)
    (hi : H ⊓ B ≤ neutral H) : G.Connected (H : Set (G.Point K)) := by
  have hd' := dense_neutral_product red hc hd
  suffices H = neutral H by rw [this]; exact neutral_connected H
  apply le_antisymm _ (neutral_le H)
  intro g hg
  have hp := (neutral_closed hc).parametrized.mul hb.parametrized
  have he (a : A) :
      (∀ x ∈ (neutral H : Set (G.Point K)) * (B : Set (G.Point K)), x.eval a = 0) ↔
      ∀ x ∈ (⊤ : Subgroup (G.Point K)), x.eval a = 0 := by
    constructor
    · intro hh x _
      rw [hd' a (fun h ht b h' => hh _ ⟨h,ht,b,h',rfl⟩),map_zero]
    exact fun hh x _ => hh x (Subgroup.mem_top _)
  obtain ⟨_,⟨x,hx,b,hb',rfl⟩,_,⟨y,hy,c,hc',rfl⟩,hm⟩ :=
    hp.translate (red.connected K) he (Subgroup.mem_top g)
  have hg' : x⁻¹ * g * y = b * c⁻¹ := by
    have h := congrArg (fun z => x⁻¹ * z * c⁻¹) hm
    simpa only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel,mul_one] using h.symm
  have hB : x⁻¹ * g * y ∈ neutral H := hi
    ⟨H.mul_mem (H.mul_mem (H.inv_mem (neutral_le H hx)) hg) (neutral_le H hy),
      hg'.symm ▸ B.mul_mem hb' (B.inv_mem hc')⟩
  simpa only [mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] using
    (neutral H).mul_mem ((neutral H).mul_mem hx hB) ((neutral H).inv_mem hy)

theorem centralizer_product_dense (red : G.Reductive) {n : G.Point K}
    (ho : OpenAt F n) (a : A)
    (ha : ∀ h ∈ Subgroup.centralizer ({n} : Set (G.Point K)),
      ∀ b ∈ F.plus, (h * b).eval a = 0) : a = 0 := by
  have hz : ∀ g : G.Point K, g.eval (G.σ a) = 0 := by
    apply dense_of_open red ho
    intro g b hb he
    have h : g⁻¹ * b ∈ Subgroup.centralizer ({n} : Set (G.Point K)) := by
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      have h' := congrArg (fun z => g⁻¹ * z * b) he
      simpa only [Commute,SemiconjBy,mul_assoc,inv_mul_cancel,one_mul,mul_one,
        inv_mul_cancel_left] using h'
    rw [← Point.inv_eval]
    simpa only [mul_inv_cancel_right] using ha _ h _ (F.plus.inv_mem hb)
  apply G.separating_of_smooth red.smooth
  intro g
  rw [map_zero]
  simpa only [← Point.inv_eval,inv_inv] using hz g⁻¹


end PhaseTwo.Rep
