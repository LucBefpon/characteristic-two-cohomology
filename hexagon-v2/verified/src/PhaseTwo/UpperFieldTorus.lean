import PhaseTwo.UpperFieldEigen
import CharTwo.CentralTorus

/-! # Split-torus weights tested on every algebra -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B}

open Lattice AddMonoidAlgebra
variable {r : ℕ}

def Weight (σ : (splitTorus K r).Hom G) (X : G.AlgebraAction R) (b : Lattice r) (x : R) :
    Prop := (X.alongHom σ).ρ x = x ⊗ₜ[K] single b (1:K)

theorem weight_test (σ : (splitTorus K r).Hom G) (X : G.AlgebraAction R) (b : Lattice r) (x : R) :
    Weight σ X b x ↔ ∀ (T : Type) [CommRing T] [Algebra K T] (p : R →ₐ[K] T)
      (t : Fin r → Tˣ),
      X.point p (σ.point ⟨SplitMap.eval K t⟩) x = p x * ((∏ i, t i ^ b i : Tˣ) : T) := by
  constructor
  · intro hx T _ _ p t
    rw [← X.alongHom_point,(X.alongHom σ).point_def,hx,productMap_apply_tmul]
    change p x * SplitMap.eval K t (single b (1:K)) = _
    rw [SplitMap.eval_single,one_smul]
  intro hx
  unfold Weight
  rw [← (X.alongHom σ).point_universal,X.alongHom_point]
  let f : SplitMap.Laurent K r →ₐ[K] R ⊗[K] SplitMap.Laurent K r := includeRight
  have ht := hx _ includeLeft (SplitMap.tuple f)
  rw [SplitMap.eval_tuple] at ht
  have hk := SplitMap.eval_single (K := K) (SplitMap.tuple f) b 1
  rw [SplitMap.eval_tuple,one_smul] at hk
  rw [← hk] at ht
  rw [ht]
  change x ⊗ₜ[K] (1 : SplitMap.Laurent K r) * ((1:R) ⊗ₜ[K] single b (1:K)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

variable {L : Type} [Field L] [Algebra K L]

def squared (K : Type) [Field K] [Algebra K L] (t : TorusPoints L r) :
    ((splitTorus K r).extendField L).Point L :=
  ((splitTorus K r).restrictPoint L L).symm ⟨SplitMap.eval K (t * t)⟩

theorem squared_eval (K : Type) [Field K] [Algebra K L] (b : Lattice r) (t : TorusPoints L r) :
    (squared K t).eval ((1:L) ⊗ₜ[K] single b (1:K)) = (character b t : L)^2 := by
  rw [squared,restrictPoint_symm_one]
  change SplitMap.eval K (t*t) (single b (1:K)) = _
  rw [SplitMap.eval_single,one_smul]
  change (character b (t*t) : L) = _
  rw [character_mul,Units.val_mul,pow_two]

theorem squared_surjective [IsAlgClosed L] (K : Type) [Field K] [Algebra K L] :
    Function.Surjective (squared (L := L) (r := r) K) := by
  intro g
  obtain ⟨⟨f⟩,rfl⟩ := ((splitTorus K r).restrictPoint L L).symm.surjective g
  let s := SplitMap.tuple f
  choose c hc using fun i => IsAlgClosed.exists_pow_nat_eq (s i : L) (by decide : 0 < 2)
  have hn (i) : c i ≠ 0 := fun he => (s i).ne_zero
    ((hc i).symm.trans (by rw [he]; simp))
  let t : TorusPoints L r := fun i => Units.mk0 (c i) (hn i)
  have ht : t * t = SplitMap.tuple f := by
    funext i
    apply Units.ext
    exact (pow_two (c i)).symm.trans (hc i)
  refine ⟨t,?_⟩
  rw [squared,ht,SplitMap.eval_tuple]

end PhaseTwo.UpperField
