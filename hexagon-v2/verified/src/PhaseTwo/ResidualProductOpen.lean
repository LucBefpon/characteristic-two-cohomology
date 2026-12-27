import PhaseTwo.ResidualFactor
import PhaseTwo.ChartSection

/-!
# Affine coordinates crossed with two split tori

Each torus variable is centred at the identity. In particular evaluation
at the zero vector and the identity tuple is the polynomial origin.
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

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

variable {H : Subgroup (N.Point K)}

open _root_.PhaseTwo.Chart CharTwo.ExtensionA204.IntegrationDischarge
open MvPolynomial
variable {C D ι : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {p q : ℕ}

/-- Localize only the two torus components. -/
def productDivisor (ι : Type) (p q : ℕ) (C : Type) [CommRing C] :
    MvPolynomial (ι ⊕ Fin p ⊕ Fin q) C :=
  ∏ i : Fin p ⊕ Fin q, (1 + X (Sum.inr i))

abbrev OpenProduct (ι : Type) (p q : ℕ) (C : Type) [CommRing C] :=
  Localization.Away (productDivisor ι p q C)

namespace OpenProduct

section
variable (K ι : Type) [Field K] (p q : ℕ) (C : Type) [CommRing C] [Algebra K C]

abbrev embed : MvPolynomial (ι ⊕ Fin p ⊕ Fin q) C →ₐ[K] OpenProduct ι p q C :=
  loc K (productDivisor ι p q C)

def base : C →ₐ[K] OpenProduct ι p q C :=
  (embed K ι p q C).comp (constants K _ C)

def outer (i : ι) : OpenProduct ι p q C :=
  embed K ι p q C (X (Sum.inl i))

theorem torus_unit (i : Fin p ⊕ Fin q) :
    IsUnit (embed K ι p q C (1 + X (Sum.inr i))) := by
  have hu : IsUnit (embed K ι p q C (∏ i : Fin p ⊕ Fin q, (1 + X (Sum.inr i)))) :=
    loc_unit K (productDivisor ι p q C)
  rw [map_prod,IsUnit.prod_iff] at hu
  exact hu i (Finset.mem_univ i)

def ta (i : Fin p) : (OpenProduct ι p q C)ˣ := (torus_unit K ι p q C (Sum.inl i)).unit

def tb (i : Fin q) : (OpenProduct ι p q C)ˣ := (torus_unit K ι p q C (Sum.inr i)).unit

theorem ta_val (i : Fin p) :
    (ta K ι p q C i : OpenProduct ι p q C) = embed K ι p q C (1 + X (Sum.inr (Sum.inl i))) := rfl

theorem tb_val (i : Fin q) :
    (tb K ι p q C i : OpenProduct ι p q C) = embed K ι p q C (1 + X (Sum.inr (Sum.inr i))) := rfl

theorem base_apply (x : C) :
    base K ι p q C x = embed K ι p q C (MvPolynomial.C x) := rfl

theorem finite_type [Finite ι] [Algebra.FiniteType K C] :
    Algebra.FiniteType K (OpenProduct ι p q C) := by
  let := poly_type K (ι ⊕ Fin p ⊕ Fin q) C
  exact loc_type K (productDivisor ι p q C)

end

variable (g : C →ₐ[K] R) (x : ι → R) (a : Fin p → Rˣ) (b : Fin q → Rˣ)

def coords {R : Type} [CommRing R] (x : ι → R) (a : Fin p → Rˣ) (b : Fin q → Rˣ) :
    ι ⊕ Fin p ⊕ Fin q → R := Sum.elim x fun i => (Sum.elim a b i).val - 1

theorem divisor_eval :
    poly g (coords x a b) (productDivisor ι p q C) = ∏ i, (Sum.elim a b i).val := by
  simp only [productDivisor,map_prod,map_add,map_one,poly_X,coords,Sum.elim_inr]
  exact Finset.prod_congr rfl (fun _ _ => by abel)

theorem divisor_unit : IsUnit (poly g (coords x a b) (productDivisor ι p q C)) := by
  rw [divisor_eval,IsUnit.prod_iff]
  exact fun i _ => (Sum.elim a b i).isUnit

def specialize : OpenProduct ι p q C →ₐ[K] R :=
  awayLiftAlgHom (poly g (coords x a b)) (divisor_unit g x a b)

theorem specialize_embed :
    (specialize g x a b).comp (embed K ι p q C) = poly g (coords x a b) :=
  loc_eval (divisor_unit g x a b)

theorem specialize_base : (specialize g x a b).comp (base K ι p q C) = g := by
  rw [base,← AlgHom.comp_assoc,specialize_embed,poly_constants]

theorem specialize_outer (i : ι) : specialize g x a b (outer K ι p q C i) = x i := by
  change ((specialize g x a b).comp (embed K ι p q C)) (X (Sum.inl i)) = _
  rw [specialize_embed,poly_X]
  rfl

theorem specialize_ta :
    (fun i => Units.map (specialize g x a b).toRingHom.toMonoidHom (ta K ι p q C i)) = a := by
  funext i
  apply Units.ext
  change ((specialize g x a b).comp (embed K ι p q C)) (1+X (Sum.inr (Sum.inl i))) = _
  rw [specialize_embed,map_add,map_one,poly_X]
  change 1 + ((a i : R) - 1) = _
  abel

theorem specialize_tb :
    (fun i => Units.map (specialize g x a b).toRingHom.toMonoidHom (tb K ι p q C i)) = b := by
  funext i
  apply Units.ext
  change ((specialize g x a b).comp (embed K ι p q C)) (1+X (Sum.inr (Sum.inr i))) = _
  rw [specialize_embed,map_add,map_one,poly_X]
  change 1 + ((b i : R) - 1) = _
  abel

end OpenProduct

end
end PhaseTwo.Residual

