import CharTwo.ExampleCoupledProduct
import CharTwo.GroupCohomology

/-!
# Künneth isomorphism for inversion Tate cohomology in characteristic two

Over any field of characteristic two, every linear involution splits as
trivial summands plus free two-dimensional summands. The resulting
contracting homotopy gives an algebra isomorphism
`G₁.T ⊗[K] G₂.T ≃ₐ[K] (prodGroup G₁ G₂).T` for any two affine group
schemes `G₁, G₂`.
-/
namespace CharTwo.Coupled
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup Algebra.TensorProduct Symbol

section Splitting

private theorem add_self_v (K : Type) {V : Type} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] (x : V) : x + x = 0 := by
  have h := CharTwo.add_self_eq_zero (1 : K)
  calc
    x + x = (1 : K) • x + (1 : K) • x := by rw [one_smul]
    _ = ((1 : K) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [h, zero_smul]

private theorem eq_of_add_eq_zero (K : Type) {V : Type} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] {x y : V} (h : x + y = 0) : x = y := by
  have := congrArg (· + y) h
  simpa only [add_assoc, add_self_v K, add_zero, zero_add] using this

variable {K V : Type} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

structure InvSplit (s : V →ₗ[K] V) where
  q : V →ₗ[K] V
  h : V →ₗ[K] V
  sq : ∀ x, s (q x) = q x
  qs : ∀ x, q (s x) = q x
  homotopy : ∀ x, q x + (h (x + s x) + (h x + s (h x))) = x

theorem invSplit_exists (s : V →ₗ[K] V) (hs : ∀ x, s (s x) = x) : Nonempty (InvSplit s) := by
  let N : V →ₗ[K] V := LinearMap.id + s
  have hN (x : V) : N x = x + s x := rfl
  have hNN (x : V) : N (N x) = 0 := by
    rw [hN, hN, map_add, hs]
    calc
      x + s x + (s x + x) = (x + x) + (s x + s x) := by abel
      _ = 0 := by rw [add_self_v K, add_self_v K, add_zero]
  let kerN : Submodule K V := LinearMap.ker N
  let imN : Submodule K V := LinearMap.range N
  obtain ⟨H', hH'⟩ := Submodule.exists_isCompl (imN.comap kerN.subtype)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl kerN
  let e1 : (kerN × W) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl kerN W hW
  let e2 : ((imN.comap kerN.subtype) × H') ≃ₗ[K] kerN :=
    Submodule.prodEquivOfIsCompl (imN.comap kerN.subtype) H' hH'
  let NW_lin : W →ₗ[K] imN :=
    (N.comp W.subtype).codRestrict imN fun w => ⟨w.val, rfl⟩
  have hNW_bij : Function.Bijective NW_lin := by
    constructor
    · intro w₁ w₂ he
      have h0 : N (w₁.val - w₂.val) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val he
      have hmem : w₁.val - w₂.val ∈ kerN ⊓ W := ⟨h0, W.sub_mem w₁.prop w₂.prop⟩
      rw [hW.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext (sub_eq_zero.mp hmem)
    · rintro ⟨_, ⟨x, rfl⟩⟩
      let w : W := (e1.symm x).2
      refine ⟨w, Subtype.ext ?_⟩
      change N w.val = N x
      have hx : ((e1.symm x).1 : V) + w.val = x := e1.apply_symm_apply x
      rw [← hx, map_add, (e1.symm x).1.prop, zero_add]
  let NW : W ≃ₗ[K] imN := LinearEquiv.ofBijective NW_lin hNW_bij
  let pKer : V →ₗ[K] kerN := (LinearMap.fst K kerN W).comp e1.symm.toLinearMap
  let pW : V →ₗ[K] W := (LinearMap.snd K kerN W).comp e1.symm.toLinearMap
  let pIm : kerN →ₗ[K] imN.comap kerN.subtype :=
    (LinearMap.fst K _ H').comp e2.symm.toLinearMap
  let pH : kerN →ₗ[K] H' :=
    (LinearMap.snd K _ H').comp e2.symm.toLinearMap
  let q : V →ₗ[K] V := kerN.subtype.comp (H'.subtype.comp (pH.comp pKer))
  let toIm : imN.comap kerN.subtype →ₗ[K] imN :=
    { toFun := fun y => ⟨y.val.val, y.prop⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let h : V →ₗ[K] V := W.subtype.comp (NW.symm.toLinearMap.comp (toIm.comp (pIm.comp pKer)))
  have hdecomp1 (x : V) : (pKer x : V) + (pW x : V) = x := by
    have he := e1.apply_symm_apply x
    exact he
  have hdecomp2 (y : kerN) : ((pIm y : kerN) : V) + ((pH y : kerN) : V) = (y : V) :=
    congrArg Subtype.val (e2.apply_symm_apply y)
  have hKer_mem (y : kerN) : pKer (y : V) = y := by
    have he := e1.symm_apply_apply (y, 0)
    have h0 : e1 (y, 0) = (y : V) := by change (y : V) + (0 : V) = (y : V); exact add_zero _
    rw [h0] at he
    exact congrArg Prod.fst he
  have hIm_mem (y : imN.comap kerN.subtype) : pIm (y : kerN) = y ∧ pH (y : kerN) = 0 := by
    have he := e2.symm_apply_apply (y, 0)
    have h0 : e2 (y, 0) = (y : kerN) := by
      change (y : kerN) + (0 : kerN) = (y : kerN); exact add_zero _
    rw [h0] at he
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  have hqN (x : V) : q (N x) = 0 := by
    let y : imN.comap kerN.subtype := ⟨⟨N x, hNN x⟩, ⟨x, rfl⟩⟩
    change ((pH (pKer (y : V)) : kerN) : V) = 0
    rw [hKer_mem ⟨N x, hNN x⟩, (hIm_mem y).2]
    rfl
  have hhN (x : V) : h (N x) = (pW x : V) := by
    let y : imN.comap kerN.subtype := ⟨⟨N x, hNN x⟩, ⟨x, rfl⟩⟩
    change (NW.symm (toIm (pIm (pKer (y : V)))) : V) = (pW x : V)
    rw [hKer_mem ⟨N x, hNN x⟩, (hIm_mem y).1]
    have hNx : toIm y = NW (pW x) := by
      apply Subtype.ext
      change N x = N (pW x : V)
      conv_lhs => rw [← hdecomp1 x]
      rw [map_add, (pKer x).prop, zero_add]
    rw [hNx, NW.symm_apply_apply]
  have hNh (x : V) : N (h x) = ((pIm (pKer x) : kerN) : V) :=
    congrArg Subtype.val (NW.apply_symm_apply (toIm (pIm (pKer x))))
  refine ⟨⟨q, h, ?_, ?_, ?_⟩⟩
  · intro x
    have h0 : N (q x) = 0 := (pH (pKer x)).val.prop
    exact (eq_of_add_eq_zero K h0).symm
  · intro x
    have h0 : q x + q (s x) = 0 := by rw [← map_add]; exact hqN x
    exact (eq_of_add_eq_zero K h0).symm
  · intro x
    change q x + (h (N x) + N (h x)) = x
    rw [hhN, hNh]
    have h2 := hdecomp2 (pKer x)
    have h1 := hdecomp1 x
    calc
      q x + ((pW x : V) + ((pIm (pKer x) : kerN) : V))
          = (((pIm (pKer x) : kerN) : V) + ((pH (pKer x) : kerN) : V)) + (pW x : V) := by
        change ((pH (pKer x) : kerN) : V) + _ = _; abel
      _ = (pKer x : V) + (pW x : V) := by rw [h2]
      _ = x := h1

end Splitting

variable {K A₁ A₂ B₁ B₂ : Type} [Field K] [CharP K 2]
  [CommRing A₁] [Algebra K A₁] [CommRing A₂] [Algebra K A₂]
  [CommRing B₁] [Algebra K B₁] [CommRing B₂] [Algebra K B₂]

def kunnethMap (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) :
    G₁.T ⊗[K] G₂.T →ₐ[K] (prodGroup G₁ G₂).T :=
  productMap (fstHom G₁ G₂).pullT (sndHom G₁ G₂).pullT

omit [CharP K 2] in
theorem kunnethMap_tmul (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂)
    (z₁ : Frontier.Tate.fixedRing G₁.σ.toRingHom)
    (z₂ : Frontier.Tate.fixedRing G₂.σ.toRingHom) :
    kunnethMap G₁ G₂ (cls G₁.σ.toRingHom z₁ ⊗ₜ[K] cls G₂.σ.toRingHom z₂) =
      cls (prodGroup G₁ G₂).σ.toRingHom
        ⟨z₁.val ⊗ₜ[K] z₂.val, by
          change (prodGroup G₁ G₂).σ (z₁.val ⊗ₜ[K] z₂.val) = z₁.val ⊗ₜ[K] z₂.val
          rw [prodGroup_sigma_tmul]
          exact congrArg₂ (· ⊗ₜ[K] ·) z₁.prop z₂.prop⟩ := by
  rw [kunnethMap, productMap_apply_tmul]
  change mapTate _ _ (cls _ z₁) * mapTate _ _ (cls _ z₂) = _
  rw [mapTate_cls, mapTate_cls, ← map_mul]
  apply congrArg (cls _)
  apply Subtype.ext
  change (z₁.val ⊗ₜ[K] (1 : A₂)) * ((1 : A₁) ⊗ₜ[K] z₂.val) = z₁.val ⊗ₜ[K] z₂.val
  rw [tmul_mul_tmul, mul_one, one_mul]

theorem kunnethMap_bijective (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) :
    Function.Bijective (kunnethMap G₁ G₂) := by
  obtain ⟨sp₁⟩ := invSplit_exists (K := K) G₁.σ.toLinearMap G₁.involutive
  obtain ⟨sp₂⟩ := invSplit_exists (K := K) G₂.σ.toLinearMap G₂.involutive
  have h1sq (a : A₁) : G₁.σ (sp₁.q a) = sp₁.q a := sp₁.sq a
  have h2sq (b : A₂) : G₂.σ (sp₂.q b) = sp₂.q b := sp₂.sq b
  have h1qs (a : A₁) : sp₁.q (G₁.σ a) = sp₁.q a := sp₁.qs a
  have h2qs (b : A₂) : sp₂.q (G₂.σ b) = sp₂.q b := sp₂.qs b
  have h1hom (a : A₁) : sp₁.q a + (sp₁.h (a + G₁.σ a) + (sp₁.h a + G₁.σ (sp₁.h a))) = a :=
    sp₁.homotopy a
  have h2hom (b : A₂) : sp₂.q b + (sp₂.h (b + G₂.σ b) + (sp₂.h b + G₂.σ (sp₂.h b))) = b :=
    sp₂.homotopy b
  let r₁ : A₁ →ₗ[K] G₁.T :=
    { toFun := fun a => cls G₁.σ.toRingHom ⟨sp₁.q a, h1sq a⟩
      map_add' := fun a b => by
        rw [← map_add]; apply congrArg (cls _); exact Subtype.ext (map_add sp₁.q a b)
      map_smul' := fun c a => by
        change cls G₁.σ.toRingHom ⟨sp₁.q (c • a), _⟩ = c • cls G₁.σ.toRingHom ⟨sp₁.q a, _⟩
        rw [Algebra.smul_def c (cls G₁.σ.toRingHom _), tate_algebraMap, ← map_mul]
        apply congrArg (cls _)
        apply Subtype.ext
        change sp₁.q (c • a) = algebraMap K A₁ c * sp₁.q a
        rw [map_smul, Algebra.smul_def] }
  let r₂ : A₂ →ₗ[K] G₂.T :=
    { toFun := fun b => cls G₂.σ.toRingHom ⟨sp₂.q b, h2sq b⟩
      map_add' := fun a b => by
        rw [← map_add]; apply congrArg (cls _); exact Subtype.ext (map_add sp₂.q a b)
      map_smul' := fun c b => by
        change cls G₂.σ.toRingHom ⟨sp₂.q (c • b), _⟩ = c • cls G₂.σ.toRingHom ⟨sp₂.q b, _⟩
        rw [Algebra.smul_def c (cls G₂.σ.toRingHom _), tate_algebraMap, ← map_mul]
        apply congrArg (cls _)
        apply Subtype.ext
        change sp₂.q (c • b) = algebraMap K A₂ c * sp₂.q b
        rw [map_smul, Algebra.smul_def] }
  have hr₁_fixed (z : Frontier.Tate.fixedRing G₁.σ.toRingHom) : r₁ z.val = cls G₁.σ.toRingHom z := by
    apply (cls_eq_iff _ _).mpr
    refine ⟨sp₁.h z.val, ?_⟩
    have hz : G₁.σ z.val = z.val := z.prop
    have h0 : z.val + G₁.σ z.val = 0 := by rw [hz]; exact add_self_v K z.val
    have hh := h1hom z.val
    rw [h0, map_zero, zero_add] at hh
    change sp₁.h z.val + G₁.σ (sp₁.h z.val) = sp₁.q z.val - z.val
    have hsub : sp₁.q z.val - z.val + (sp₁.h z.val + G₁.σ (sp₁.h z.val)) = 0 := by
      have := congrArg (· - z.val) hh
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    exact (eq_of_add_eq_zero K hsub).symm
  have hr₂_fixed (z : Frontier.Tate.fixedRing G₂.σ.toRingHom) : r₂ z.val = cls G₂.σ.toRingHom z := by
    apply (cls_eq_iff _ _).mpr
    refine ⟨sp₂.h z.val, ?_⟩
    have hz : G₂.σ z.val = z.val := z.prop
    have h0 : z.val + G₂.σ z.val = 0 := by rw [hz]; exact add_self_v K z.val
    have hh := h2hom z.val
    rw [h0, map_zero, zero_add] at hh
    change sp₂.h z.val + G₂.σ (sp₂.h z.val) = sp₂.q z.val - z.val
    have hsub : sp₂.q z.val - z.val + (sp₂.h z.val + G₂.σ (sp₂.h z.val)) = 0 := by
      have := congrArg (· - z.val) hh
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    exact (eq_of_add_eq_zero K hsub).symm
  let invLin : A₁ ⊗[K] A₂ →ₗ[K] G₁.T ⊗[K] G₂.T := TensorProduct.map r₁ r₂
  have hinv_transfer (t : A₁ ⊗[K] A₂) : invLin (t + (prodGroup G₁ G₂).σ t) = 0 := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add (prodGroup G₁ G₂).σ]
      calc
        invLin (x + y + ((prodGroup G₁ G₂).σ x + (prodGroup G₁ G₂).σ y))
            = invLin ((x + (prodGroup G₁ G₂).σ x) + (y + (prodGroup G₁ G₂).σ y)) := by
          congr 1; abel
        _ = 0 := by rw [map_add, hx, hy, add_zero]
    | tmul a b =>
      rw [prodGroup_sigma_tmul, map_add]
      change r₁ a ⊗ₜ[K] r₂ b + r₁ (G₁.σ a) ⊗ₜ[K] r₂ (G₂.σ b) = 0
      have h1 : r₁ (G₁.σ a) = r₁ a := by
        change cls G₁.σ.toRingHom ⟨sp₁.q (G₁.σ a), _⟩ = cls G₁.σ.toRingHom ⟨sp₁.q a, _⟩
        congr 1; exact Subtype.ext (h1qs a)
      have h2 : r₂ (G₂.σ b) = r₂ b := by
        change cls G₂.σ.toRingHom ⟨sp₂.q (G₂.σ b), _⟩ = cls G₂.σ.toRingHom ⟨sp₂.q b, _⟩
        congr 1; exact Subtype.ext (h2qs b)
      rw [h1, h2]
      exact add_self_v K _
  have hinv_well {z w : Frontier.Tate.fixedRing (prodGroup G₁ G₂).σ.toRingHom}
      (he : cls (prodGroup G₁ G₂).σ.toRingHom z = cls (prodGroup G₁ G₂).σ.toRingHom w) :
      invLin z.val = invLin w.val := by
    obtain ⟨u, hu⟩ := (cls_eq_iff z w).mp he
    have h0 : invLin (z.val - w.val) = 0 := by
      rw [← hu]
      exact hinv_transfer u
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  let H : A₁ ⊗[K] A₂ →ₗ[K] A₁ ⊗[K] A₂ :=
    TensorProduct.map sp₁.h G₂.σ.toLinearMap + TensorProduct.map sp₁.q sp₂.h
  let Q : A₁ ⊗[K] A₂ →ₗ[K] A₁ ⊗[K] A₂ := TensorProduct.map sp₁.q sp₂.q
  have hQ_fix (t : A₁ ⊗[K] A₂) : (prodGroup G₁ G₂).σ (Q t) = Q t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      change (prodGroup G₁ G₂).σ (sp₁.q a ⊗ₜ[K] sp₂.q b) = sp₁.q a ⊗ₜ[K] sp₂.q b
      rw [prodGroup_sigma_tmul, h1sq, h2sq]
  have hH_homotopy (t : A₁ ⊗[K] A₂) :
      Q t + (H (t + (prodGroup G₁ G₂).σ t) + (H t + (prodGroup G₁ G₂).σ (H t))) = t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      calc
        Q (x + y) + (H (x + y + (prodGroup G₁ G₂).σ (x + y)) +
            (H (x + y) + (prodGroup G₁ G₂).σ (H (x + y))))
            = (Q x + (H (x + (prodGroup G₁ G₂).σ x) + (H x + (prodGroup G₁ G₂).σ (H x)))) +
              (Q y + (H (y + (prodGroup G₁ G₂).σ y) + (H y + (prodGroup G₁ G₂).σ (H y)))) := by
          simp only [map_add]; abel
        _ = x + y := by rw [hx, hy]
    | tmul a b =>
      have hs2 : G₂.σ (G₂.σ b) = b := G₂.involutive b
      have hN1 : sp₁.h (a + G₁.σ a) = sp₁.h a + sp₁.h (G₁.σ a) := map_add sp₁.h a (G₁.σ a)
      have hN2 : sp₂.h (b + G₂.σ b) = sp₂.h b + sp₂.h (G₂.σ b) := map_add sp₂.h b (G₂.σ b)
      have ht1 : (sp₁.h a + sp₁.h (G₁.σ a) + (sp₁.h a + G₁.σ (sp₁.h a))) =
          sp₁.h (G₁.σ a) + G₁.σ (sp₁.h a) := by
        calc
          sp₁.h a + sp₁.h (G₁.σ a) + (sp₁.h a + G₁.σ (sp₁.h a))
              = (sp₁.h a + sp₁.h a) + (sp₁.h (G₁.σ a) + G₁.σ (sp₁.h a)) := by abel
          _ = sp₁.h (G₁.σ a) + G₁.σ (sp₁.h a) := by rw [add_self_v K, zero_add]
      have hsimp1 : sp₁.q a + (sp₁.h (G₁.σ a) + G₁.σ (sp₁.h a)) = a := by
        rw [← ht1, ← hN1]; exact h1hom a
      have ht2 : (sp₂.h b + sp₂.h (G₂.σ b) + (sp₂.h b + G₂.σ (sp₂.h b))) =
          sp₂.h (G₂.σ b) + G₂.σ (sp₂.h b) := by
        calc
          sp₂.h b + sp₂.h (G₂.σ b) + (sp₂.h b + G₂.σ (sp₂.h b))
              = (sp₂.h b + sp₂.h b) + (sp₂.h (G₂.σ b) + G₂.σ (sp₂.h b)) := by abel
          _ = sp₂.h (G₂.σ b) + G₂.σ (sp₂.h b) := by rw [add_self_v K, zero_add]
      have hsimp2 : sp₂.q b + (sp₂.h (G₂.σ b) + G₂.σ (sp₂.h b)) = b := by
        rw [← ht2, ← hN2]; exact h2hom b
      have hHs : H (a ⊗ₜ[K] b + (prodGroup G₁ G₂).σ (a ⊗ₜ[K] b)) +
          (H (a ⊗ₜ[K] b) + (prodGroup G₁ G₂).σ (H (a ⊗ₜ[K] b))) =
          (sp₁.h (G₁.σ a) + G₁.σ (sp₁.h a)) ⊗ₜ[K] b +
          sp₁.q a ⊗ₜ[K] (sp₂.h (G₂.σ b) + G₂.σ (sp₂.h b)) := by
        simp only [H, LinearMap.add_apply, map_add, prodGroup_sigma_tmul,
          TensorProduct.map_tmul, AlgHom.toLinearMap_apply, h1qs, h1sq, hs2]
        have hc1 : sp₁.h a ⊗ₜ[K] G₂.σ b + sp₁.h a ⊗ₜ[K] G₂.σ b = 0 := add_self_v K _
        have hc2 : sp₁.q a ⊗ₜ[K] sp₂.h b + sp₁.q a ⊗ₜ[K] sp₂.h b = 0 := add_self_v K _
        calc
          _ = (sp₁.h a ⊗ₜ[K] G₂.σ b + sp₁.h a ⊗ₜ[K] G₂.σ b) +
                (sp₁.q a ⊗ₜ[K] sp₂.h b + sp₁.q a ⊗ₜ[K] sp₂.h b) +
                (sp₁.h (G₁.σ a) ⊗ₜ[K] b + G₁.σ (sp₁.h a) ⊗ₜ[K] b) +
                (sp₁.q a ⊗ₜ[K] sp₂.h (G₂.σ b) + sp₁.q a ⊗ₜ[K] G₂.σ (sp₂.h b)) := by abel
          _ = (sp₁.h (G₁.σ a) + G₁.σ (sp₁.h a)) ⊗ₜ[K] b +
              sp₁.q a ⊗ₜ[K] (sp₂.h (G₂.σ b) + G₂.σ (sp₂.h b)) := by
            rw [hc1, hc2, zero_add, zero_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
      rw [hHs]
      change sp₁.q a ⊗ₜ[K] sp₂.q b +
          ((sp₁.h (G₁.σ a) + G₁.σ (sp₁.h a)) ⊗ₜ[K] b +
            sp₁.q a ⊗ₜ[K] (sp₂.h (G₂.σ b) + G₂.σ (sp₂.h b))) = a ⊗ₜ[K] b
      calc
        sp₁.q a ⊗ₜ[K] sp₂.q b +
            ((sp₁.h (G₁.σ a) + G₁.σ (sp₁.h a)) ⊗ₜ[K] b +
              sp₁.q a ⊗ₜ[K] (sp₂.h (G₂.σ b) + G₂.σ (sp₂.h b)))
            = sp₁.q a ⊗ₜ[K] (sp₂.q b + (sp₂.h (G₂.σ b) + G₂.σ (sp₂.h b))) +
              (sp₁.h (G₁.σ a) + G₁.σ (sp₁.h a)) ⊗ₜ[K] b := by
          rw [TensorProduct.tmul_add (sp₁.q a) (sp₂.q b)]; abel
        _ = (sp₁.q a + (sp₁.h (G₁.σ a) + G₁.σ (sp₁.h a))) ⊗ₜ[K] b := by
          rw [hsimp2, ← TensorProduct.add_tmul]
        _ = a ⊗ₜ[K] b := by rw [hsimp1]
  have hQ_kunneth (t : A₁ ⊗[K] A₂) :
      kunnethMap G₁ G₂ (invLin t) = cls (prodGroup G₁ G₂).σ.toRingHom ⟨Q t, hQ_fix t⟩ := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, ← map_add]
      apply congrArg (cls _)
      exact Subtype.ext (map_add Q x y).symm
    | tmul a b =>
      change kunnethMap G₁ G₂
        (cls G₁.σ.toRingHom ⟨sp₁.q a, h1sq a⟩ ⊗ₜ[K] cls G₂.σ.toRingHom ⟨sp₂.q b, h2sq b⟩) = _
      rw [kunnethMap_tmul]
      rfl
  constructor
  · intro x y he
    have hback (u : G₁.T ⊗[K] G₂.T) :
        ∀ z : Frontier.Tate.fixedRing (prodGroup G₁ G₂).σ.toRingHom,
          kunnethMap G₁ G₂ u = cls (prodGroup G₁ G₂).σ.toRingHom z → invLin z.val = u := by
      induction u using TensorProduct.inductionOn with
      | add u v hu hv =>
        intro z hz
        obtain ⟨a, ha⟩ := cls_surjective (prodGroup G₁ G₂).σ.toRingHom (kunnethMap G₁ G₂ u)
        obtain ⟨b, hb⟩ := cls_surjective (prodGroup G₁ G₂).σ.toRingHom (kunnethMap G₁ G₂ v)
        have hsum : cls (prodGroup G₁ G₂).σ.toRingHom (a + b) =
            cls (prodGroup G₁ G₂).σ.toRingHom z := by
          rw [map_add, ha, hb, ← map_add, hz]
        rw [← hinv_well hsum, Subring.coe_add, map_add, hu a ha.symm, hv b hb.symm]
      | tmul t₁ t₂ =>
        intro z hz
        obtain ⟨z₁, rfl⟩ := cls_surjective G₁.σ.toRingHom t₁
        obtain ⟨z₂, rfl⟩ := cls_surjective G₂.σ.toRingHom t₂
        rw [kunnethMap_tmul] at hz
        rw [← hinv_well hz]
        change r₁ z₁.val ⊗ₜ[K] r₂ z₂.val = cls G₁.σ.toRingHom z₁ ⊗ₜ[K] cls G₂.σ.toRingHom z₂
        rw [hr₁_fixed, hr₂_fixed]
    obtain ⟨z, hz⟩ := cls_surjective (prodGroup G₁ G₂).σ.toRingHom (kunnethMap G₁ G₂ x)
    exact (hback x z hz.symm).symm.trans (hback y z (he.symm.trans hz.symm))
  · intro y
    obtain ⟨z, rfl⟩ := cls_surjective (prodGroup G₁ G₂).σ.toRingHom y
    refine ⟨invLin z.val, ?_⟩
    rw [hQ_kunneth]
    apply (cls_eq_iff _ _).mpr
    refine ⟨H z.val, ?_⟩
    have hz : (prodGroup G₁ G₂).σ z.val = z.val := z.prop
    have h0 : z.val + (prodGroup G₁ G₂).σ z.val = 0 := by rw [hz]; exact add_self_v K z.val
    have hh := hH_homotopy z.val
    rw [h0, map_zero, zero_add] at hh
    change H z.val + (prodGroup G₁ G₂).σ (H z.val) = Q z.val - z.val
    have hsub : Q z.val - z.val + (H z.val + (prodGroup G₁ G₂).σ (H z.val)) = 0 := by
      have := congrArg (· - z.val) hh
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    exact (eq_of_add_eq_zero K hsub).symm

def kunneth (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) :
    G₁.T ⊗[K] G₂.T ≃ₐ[K] (prodGroup G₁ G₂).T :=
  AlgEquiv.ofBijective (kunnethMap G₁ G₂) (kunnethMap_bijective G₁ G₂)

theorem kunneth_tmul (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂)
    (t₁ : G₁.T) (t₂ : G₂.T) :
    kunneth G₁ G₂ (t₁ ⊗ₜ[K] t₂) = (fstHom G₁ G₂).pullT t₁ * (sndHom G₁ G₂).pullT t₂ :=
  productMap_apply_tmul _ _ t₁ t₂

theorem kunneth_natural {G₁ : AffineGroup K A₁} {G₂ : AffineGroup K A₂}
    {H₁ : AffineGroup K B₁} {H₂ : AffineGroup K B₂}
    (f₁ : G₁.Hom H₁) (f₂ : G₂.Hom H₂) (t : H₁.T ⊗[K] H₂.T) :
    (prodHom f₁ f₂).pullT (kunneth H₁ H₂ t) =
      kunneth G₁ G₂ (Algebra.TensorProduct.map f₁.pullT f₂.pullT t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul t₁ t₂ =>
    obtain ⟨z₁, rfl⟩ := cls_surjective H₁.σ.toRingHom t₁
    obtain ⟨z₂, rfl⟩ := cls_surjective H₂.σ.toRingHom t₂
    rw [Algebra.TensorProduct.map_tmul]
    simp only [kunneth, AlgEquiv.coe_ofBijective]
    rw [kunnethMap_tmul]
    change mapTate _ _ (cls _ _) =
      kunnethMap G₁ G₂ (mapTate _ _ (cls _ z₁) ⊗ₜ[K] mapTate _ _ (cls _ z₂))
    rw [mapTate_cls, mapTate_cls, mapTate_cls, kunnethMap_tmul]
    rfl

end
end CharTwo.Coupled
