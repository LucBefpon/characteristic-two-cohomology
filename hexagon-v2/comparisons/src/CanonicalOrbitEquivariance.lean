import CanonicalOrbitCartierWeight
import CanonicalOrbitAction

/-!
# Equivariance of the Cartier generator

Conjugation preserves Frobenius linearity. Commuting with dilation forces
the unique multiplying element to have degree zero. The resulting scalar
character is trivial on the center, so the orbit's action fixes the map.
-/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup
open CharTwo.Vertex.FRegular CharTwo.Vertex.Injective
open PhaseTwo.ManuscriptVolume (Perfect perfect_iff)
open Commutator (squared squared_apply squared_linear)
set_option autoImplicit false
open scoped Classical

theorem perfect_one {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    (e : R ≃ₗ[R] Coind B R B) : Perfect (e 1).lin := by
  apply perfect_iff.mpr
  have he : Coind.adjoint (A := R) (e 1).lin = e.toLinearMap := by
    apply LinearMap.ext
    intro a
    refine Coind.ext fun z => ?_
    change e 1 (z*a) = e a z
    rw [show e a = a • e 1 from by rw [← map_smul,smul_eq_mul,mul_one]]
    rfl
  rw [he]
  exact e.bijective

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} (X : G.AlgebraAction R) (g : G.Point K) {C : R →+ R}

def conjugateOp (C : R →+ R) : R →+ R :=
  (X.act g).toAddMonoidHom.comp (C.comp (X.act g⁻¹).toAddMonoidHom)

theorem conjugate_linear (h : FLinear 1 C) : FLinear 1 (conjugateOp X g C) := by
  intro x y
  change X.act g (C (X.act g⁻¹ (x^2*y))) = x * X.act g (C (X.act g⁻¹ y))
  rw [map_mul,map_pow,h.square,map_mul,act_inv_apply]

variable [IsDomain R] [CharP R 2]
    (hc : FLinear 1 C)
    (hp : ∀ u : R →+ R, FLinear 1 u → ∃! a : R, ∀ x, C (a*x) = u x)

omit [Algebra K R] in
include hc hp in
theorem squared_faithful {a b : R} (h : ∀ z, squared C (a*z) = squared C (b*z)) : a = b := by
  have he (z : R) : C (a*z) = C (b*z) := frobenius_inj R 2 (h z)
  let v := C.comp (AddMonoidHom.mulLeft a)
  have hv : FLinear 1 v := by
    intro x y
    change C (a*(x^2*y)) = x*C (a*y)
    rw [mul_left_comm,hc.square]
  exact (hp v hv).unique (fun _ => rfl) (fun z => (he z).symm)

omit [Algebra K R] in
include hc hp in
theorem squared_nonzero : squared C ≠ 0 := by
  intro h
  exact one_ne_zero (squared_faithful hc hp (a := 1) (b := 0) (fun z => by rw [h]; rfl))

variable [IsAlgClosed K] {α : Kˣ → R ≃ₐ[K] R} {j : ℤ}
    (hα : ∀ g c z, α c (X.act g z) = X.act g (α c z))
    (hzero : ∀ z, (∀ c, α c z = z) → ∃ a : K, algebraMap K R a = z)
    (hd : ∀ c z, squared C (α c z) = (↑(c^j) : K) • α c (squared C z))

include hc hp hα hzero hd in
theorem scalar_operator : ∃ t : K, ∀ z, X.act g (squared C z) = t • squared C (X.act g z) := by
  obtain ⟨a,ha,_⟩ := hp (conjugateOp X g C) (conjugate_linear X g hc)
  have he (z : R) : squared C (a*z) = X.act g (squared C (X.act g⁻¹ z)) := by
    rw [squared_apply,squared_apply,ha,map_pow]
    rfl
  have hf (c : Kˣ) : α c a = a := by
    apply squared_faithful hc hp
    intro z
    obtain ⟨z,rfl⟩ := (α c).surjective z
    rw [← map_mul,hd,he,he,hα,← hα g⁻¹,hd,map_smul]
  obtain ⟨t,ht⟩ := hzero a hf
  refine ⟨t,fun z => ?_⟩
  have hv : X.act g⁻¹ (X.act g z) = z := by simpa only [inv_inv] using act_inv_apply X g⁻¹ z
  rw [Algebra.smul_def,← (squared_linear hc).scalars K t,ht,he,hv]

include hc hp hα hzero hd in
theorem invariant_operator
    (htr : ∀ χ : G.Point K →* K, (∀ g, (∀ z, X.act g z = z) → χ g = 1) → ∀ g, χ g = 1) :
    ∀ g z, squared C (X.act g z) = X.act g (squared C z) := by
  choose t ht using fun g => scalar_operator X g hc hp hα hzero hd
  obtain ⟨z,hz⟩ : ∃ z, squared C z ≠ 0 := by
    by_contra! he
    exact squared_nonzero hc hp (AddMonoidHom.ext he)
  have hi (g : G.Point K) (a b : K)
      (he : ∀ u, a • squared C (X.act g u) = b • squared C (X.act g u)) : a = b := by
    have hu := he (X.act g⁻¹ z)
    rw [act_inv_apply] at hu
    exact smul_left_injective K hz hu
  let χ : G.Point K →* K :=
    { toFun := t
      map_one' := by
        apply hi 1
        intro u
        rw [← ht,X.act_one,one_smul]
        rfl
      map_mul' := by
        intro g h
        apply hi (g*h)
        intro u
        rw [← ht,X.act_mul,AlgHom.comp_apply,AlgHom.comp_apply,ht h,map_smul,ht g,
          smul_smul,mul_comm] }
  have hχ : ∀ g, t g = 1 := by
    apply htr χ
    intro g hg
    change t g = 1
    apply hi g
    intro u
    rw [← ht,hg,hg,one_smul]
  intro g z
  rw [ht,hχ,one_smul]

#print axioms CanonicalOrbit.invariant_operator

end
end CanonicalOrbit
