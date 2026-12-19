import CharTwo.Frobenius

/-! # Hopf structure on the first Frobenius kernel -/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] (G : AffineGroup K A)

local notation "tmap" => Algebra.TensorProduct.map
local notation "tassoc" => Algebra.TensorProduct.assoc

/-- Transport all Hopf identities through a surjection that respects the operations. -/
def quotientGroup (p : A →ₐ[K] B) (hp : Function.Surjective p)
    (δ : B →ₐ[K] B ⊗[K] B) (e : B →ₐ[K] K) (s : B →ₐ[K] B)
    (hδ : ∀ a, δ (p a) = tmap p p (G.Δ a))
    (he : ∀ a, e (p a) = G.ε a) (hs : ∀ a, s (p a) = p (G.σ a)) : AffineGroup K B where
  Δ := δ
  ε := e
  σ := s
  coassoc x := by
    obtain ⟨a, rfl⟩ := hp x
    rw [hδ]
    let F := tmap p (tmap p p)
    calc
      _ = F (tassoc K K K A A A (tmap G.Δ (AlgHom.id K A) (G.Δ a))) := by
        generalize G.Δ a = t
        induction t using TensorProduct.inductionOn with
        | add t u ht hu => simp only [map_add, ht, hu]
        | tmul x y =>
          rw [map_tmul, map_tmul, map_tmul, hδ, AlgHom.id_apply, AlgHom.id_apply]
          generalize G.Δ x = t
          induction t using TensorProduct.inductionOn with
          | add t u ht hu => simp only [map_add, TensorProduct.add_tmul, ht, hu]
          | tmul x y => simp only [F, map_tmul, assoc_tmul]
      _ = F (tmap (AlgHom.id K A) G.Δ (G.Δ a)) := by rw [G.coassoc]
      _ = _ := by
        generalize G.Δ a = t
        induction t using TensorProduct.inductionOn with
        | add t u ht hu => simp only [map_add, ht, hu]
        | tmul x y => simp only [F, map_tmul, AlgHom.id_apply, hδ]
  counit_left x := by
    obtain ⟨a, rfl⟩ := hp x
    rw [hδ]
    conv_rhs => rw [← G.counit_left a]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => simp only [map_add, ht, hu]
    | tmul x y =>
      rw [map_tmul, productMap_apply_tmul, productMap_apply_tmul, AlgHom.comp_apply,
        he, map_mul, AlgHom.comp_apply]
      exact congrArg (· * p y) (p.commutes _).symm
  counit_right x := by
    obtain ⟨a, rfl⟩ := hp x
    rw [hδ]
    conv_rhs => rw [← G.counit_right a]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => simp only [map_add, ht, hu]
    | tmul x y =>
      rw [map_tmul, productMap_apply_tmul, productMap_apply_tmul, AlgHom.comp_apply,
        he, map_mul, AlgHom.comp_apply]
      exact congrArg (p x * ·) (p.commutes _).symm
  antipode x := by
    obtain ⟨a, rfl⟩ := hp x
    rw [hδ, he, ← p.commutes, ← G.antipode]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => simp only [map_add, ht, hu]
    | tmul x y => rw [map_tmul, productMap_apply_tmul, productMap_apply_tmul, hs, map_mul]; rfl

variable [CharP K 2]

theorem first_comul_ker :
    G.firstIdeal ≤ RingHom.ker ((tmap G.π G.π).comp G.Δ) := by
  let x : G.Point (G.First ⊗[K] G.First) := ⟨includeLeft.comp G.π⟩
  let y : G.Point (G.First ⊗[K] G.First) := ⟨includeRight.comp G.π⟩
  have hx : G.InFirst x := by
    apply (G.inFirst_iff x).mpr
    intro a ha
    change (includeLeft : G.First →ₐ[K] G.First ⊗[K] G.First) (G.π a) = 0
    rw [(G.π_eq_zero a).mpr ha, map_zero]
  have hy : G.InFirst y := by
    apply (G.inFirst_iff y).mpr
    intro a ha
    change (includeRight : G.First →ₐ[K] G.First ⊗[K] G.First) (G.π a) = 0
    rw [(G.π_eq_zero a).mpr ha, map_zero]
  have hxy := (G.inFirst_iff (x * y)).mp ((G.firstSubgroup (G.First ⊗[K] G.First)).mul_mem (x := x) (y := y) hx hy)
  have h : (x * y).eval = (tmap G.π G.π).comp G.Δ := by
    apply AlgHom.ext
    intro a
    rw [Point.mul_eval, AlgHom.comp_apply]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => rw [map_add, map_add, ht, hu]
    | tmul a b =>
      rw [productMap_apply_tmul, map_tmul]
      change (G.π a ⊗ₜ[K] (1 : G.First)) * ((1 : G.First) ⊗ₜ[K] G.π b) = _
      rw [tmul_mul_tmul, mul_one, one_mul]
  rw [← h]
  exact hxy

def firstComul : G.First →ₐ[K] G.First ⊗[K] G.First :=
  Ideal.Quotient.liftₐ G.firstIdeal ((tmap G.π G.π).comp G.Δ) fun _ h => G.first_comul_ker h

def firstInv : G.First →ₐ[K] G.First :=
  ((G.firstPoints G.First).symm ⟨(⟨G.π⟩ : G.Point G.First)⁻¹,
    (G.firstSubgroup G.First).inv_mem ((G.firstPoints G.First) (AlgHom.id _ _)).property⟩)

/-- The actual group scheme `G₁`, with its induced group law. -/
def firstGroup : AffineGroup K G.First :=
  G.quotientGroup G.π G.π_surjective G.firstComul G.firstCounit G.firstInv
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

@[simp] theorem firstGroup_Δ (a : A) : G.firstGroup.Δ (G.π a) = tmap G.π G.π (G.Δ a) := rfl
@[simp] theorem firstGroup_ε (a : A) : G.firstGroup.ε (G.π a) = G.ε a := rfl
@[simp] theorem firstGroup_σ (a : A) : G.firstGroup.σ (G.π a) = G.π (G.σ a) := rfl

namespace Hom
variable {G} {H : AffineGroup K B}

/-- Coproduct compatibility suffices for a homomorphism of groups. -/
def ofComul (p : B →ₐ[K] A) (h : ∀ b, G.Δ (p b) = tmap p p (H.Δ b)) : G.Hom H where
  pull := p
  product := by
    intro S _ _ x y
    apply Point.ext
    apply AlgHom.ext
    intro b
    change (x * y).eval (p b) = productMap (x.eval.comp p) (y.eval.comp p) (H.Δ b)
    rw [Point.mul_eval, h]
    generalize H.Δ b = t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rw [map_tmul, productMap_apply_tmul, productMap_apply_tmul]; rfl

def first (f : G.Hom H) : G.firstGroup.Hom H.firstGroup :=
  ofComul f.onFirst <| by
    intro b
    obtain ⟨a, rfl⟩ := H.π_surjective b
    rw [f.onFirst_π, firstGroup_Δ, firstGroup_Δ, f.comul]
    generalize H.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp only [map_tmul, onFirst_π]

@[simp] theorem first_pull_π (f : G.Hom H) (a : B) :
    f.first.pull (H.π a) = G.π (f.pull a) := rfl

end Hom

def firstInclusion : G.firstGroup.Hom G := Hom.ofComul G.π G.firstGroup_Δ

end
end CharTwo.AffineGroup
