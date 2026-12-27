import CanonicalOrbitBase

/-!
# Equivariance of homogeneous relative generators

A second relative perfect functional of the same degree differs by
a scalar. Applied to conjugation this gives a character, which is
trivial if characters trivial on the action kernel are trivial.
-/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.Vertex.Injective
open PhaseTwo.ManuscriptVolume (Perfect)
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [CommRing R] [Algebra K B] [Algebra K R] [Algebra B R] [IsScalarTower K B R]
    {G : AffineGroup K A} {t : R →ₗ[B] B}
    {α : Kˣ → R ≃ₐ[K] R} {β : Kˣ → B ≃ₐ[K] B} {q : ℤ}
    (hzero : ∀ z, (∀ c, α c z = z) → ∃ a : K, algebraMap K R a = z)
    (ht : Perfect t)
    (hd : ∀ c z, t (α c z) = (↑(c^q) : K) • β c (t z))

include hzero ht hd in
theorem scalar_relative (u : R →ₗ[B] B)
    (hu : ∀ c z, u (α c z) = (↑(c^q) : K) • β c (u z)) :
    ∃ a : K, ∀ z, u z = a • t z := by
  obtain ⟨b,hb,_⟩ := ht u
  have he (c : Kˣ) : α c b = b := by
    apply ht.equiv.injective
    refine Coind.ext fun z => ?_
    obtain ⟨z,rfl⟩ := (α c).surjective z
    rw [ht.equiv_apply,ht.equiv_apply,mul_comm _ b,← map_mul,hd,hb,hu,mul_comm,hb]
  obtain ⟨a,ha⟩ := hzero b he
  exact ⟨a,fun z => by rw [← hb,← ha,← Algebra.smul_def,LinearMap.map_smul_of_tower]⟩

variable (X : G.AlgebraAction R) (Y : G.AlgebraAction B)
    (hi : Function.Injective (algebraMap B R))
    (ha : ∀ g c z, α c (X.act g z) = X.act g (α c z))
    (hb : ∀ g c z, β c (Y.act g z) = Y.act g (β c z))
    (he : ∀ g b, X.act g (algebraMap B R b) = algebraMap B R (Y.act g b))

include he in
def translated (g : G.Point K) (t : R →ₗ[B] B) : R →ₗ[B] B where
  toFun z := Y.act g (t (X.act g⁻¹ z))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' b z := by
    rw [Algebra.smul_def,map_mul,he,← Algebra.smul_def,map_smul,smul_eq_mul,map_mul,act_inv_apply]
    rfl

include hzero ht hd ha hb he in
theorem scalar_translate (g : G.Point K) :
    ∃ a : K, ∀ z, Y.act g (t z) = a • t (X.act g z) := by
  have h (c : Kˣ) (z : R) : translated X Y he g t (α c z) =
      (↑(c^q) : K) • β c (translated X Y he g t z) := by
    change Y.act g (t (X.act g⁻¹ (α c z))) = _ • β c (Y.act g (t (X.act g⁻¹ z)))
    rw [← ha,hd,map_smul,hb]
  obtain ⟨a,h⟩ := scalar_relative hzero ht hd _ h
  refine ⟨a,fun z => ?_⟩
  have h' : X.act g⁻¹ (X.act g z) = z := by simpa only [inv_inv] using act_inv_apply X g⁻¹ z
  rw [← h]
  change _ = Y.act g (t (X.act g⁻¹ (X.act g z)))
  rw [h']

include hzero ht hd ha hb he hi in
theorem relative_invariant [Nontrivial R]
    (htr : ∀ χ : G.Point K →* K, (∀ g, (∀ z, X.act g z = z) → χ g = 1) → ∀ g, χ g = 1) :
    ∀ g z, t (X.act g z) = Y.act g (t z) := by
  choose a ha' using fun g => scalar_translate hzero ht hd X Y ha hb he g
  obtain ⟨z,hz⟩ : ∃ z, t z ≠ 0 := by
    by_contra! hz
    exact one_ne_zero (ht.equiv.injective (show ht.equiv 1 = ht.equiv 0 from
      Coind.ext fun b => (hz (b*1)).trans (hz (b*0)).symm))
  have test (g : G.Point K) (u v : K)
      (h : ∀ y, u • t (X.act g y) = v • t (X.act g y)) : u = v := by
    have h' := h (X.act g⁻¹ z)
    rw [act_inv_apply] at h'
    exact smul_left_injective K hz h'
  let χ : G.Point K →* K :=
    { toFun := a
      map_one' := by
        apply test 1
        intro y
        rw [← ha',Y.act_one,X.act_one,one_smul]
        rfl
      map_mul' := by
        intro g k
        apply test (g*k)
        intro y
        rw [← ha',Y.act_mul,X.act_mul,AlgHom.comp_apply,AlgHom.comp_apply,ha' k,
          map_smul,ha' g,smul_smul,mul_comm] }
  have hχ : ∀ g, a g = 1 := by
    apply htr χ
    intro g hg
    change a g = 1
    apply test g
    intro y
    have hY (b : B) : Y.act g b = b := hi ((he g b).symm.trans (hg _))
    rw [← ha',hg,hY,one_smul]
  intro g z
  rw [ha',hχ,one_smul]

#print axioms CanonicalOrbit.relative_invariant

end CanonicalOrbit
