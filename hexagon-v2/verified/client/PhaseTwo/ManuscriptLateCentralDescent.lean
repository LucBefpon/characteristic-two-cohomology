import PhaseTwo.ManuscriptLateCentral

/-! # Theorem 12.6, descent of the reduced involution subscheme

For a central isogeny with kernel killed by two the scheme-theoretic
preimage of the reduced involution locus is reduced when the source
is semisimple simply connected. This is the descent step in the last
paragraph of the proof.
-/
namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup
open PhaseTwo.DerivedCover
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 910000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G}

/-- A flat map preserves the inclusion of the target coordinate
ring of a closed image into the source coordinate ring. -/
private theorem pullback_test {S T : Type} [CommRing S] [CommRing T]
    [Algebra K S] [Algebra K T]
    (p : B →ₐ[K] S) (q : A →ₐ[K] T) (f : B →ₐ[K] A)
    (φ : S →ₐ[K] T) (hc : φ.comp p = q.comp f)
    (hf : letI := f.toRingHom.toAlgebra; OrbitOpen.Flat B A)
    (hi : Function.Injective φ) {u : A →ₐ[K] R} {v : S →ₐ[K] R}
    (he : v.comp p = u.comp f) {a : A}
    (h : ∀ {U : Type} [CommRing U] [Algebra K U] (l : A →ₐ[K] U) (r : T →ₐ[K] U),
      l.comp f = (r.comp q).comp f → l a = 0) : u a = 0 := by
  let := f.toRingHom.toAlgebra
  let := p.toRingHom.toAlgebra
  let := (q.comp f).toRingHom.toAlgebra
  let := (u.comp f).toRingHom.toAlgebra
  let : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  let : IsScalarTower K B T := IsScalarTower.of_algebraMap_eq fun k => ((q.comp f).commutes k).symm
  let ψ : S →ₐ[B] T := { φ.toRingHom with commutes' := fun b => DFunLike.congr_fun hc b }
  let l : A →ₐ[K] A ⊗[B] T :=
    (includeLeft (R := B) (S := B) (A := A) (B := T)).restrictScalars K
  let r : T →ₐ[K] A ⊗[B] T :=
    (includeRight (R := B) (A := A) (B := T)).restrictScalars K
  have h₁ : a ⊗ₜ[B] (1 : T) = 0 := by
    apply h l r
    apply AlgHom.ext
    intro b
    change (f b) ⊗ₜ[B] (1 : T) = (1 : A) ⊗ₜ[B] (q (f b))
    have hb : f b = b • (1 : A) := by rw [Algebra.smul_def,mul_one]; rfl
    have hb' : q (f b) = b • (1 : T) := by rw [Algebra.smul_def,mul_one]; rfl
    rw [hb',hb,TensorProduct.smul_tmul]
  have h₂ : a ⊗ₜ[B] (1 : S) = 0 := by
    apply hf ψ.toLinearMap hi
    rw [LinearMap.lTensor_tmul,map_zero,AlgHom.toLinearMap_apply,map_one,h₁]
  let u' : A →ₐ[B] R := { u.toRingHom with commutes' := fun _ => rfl }
  let v' : S →ₐ[B] R := { v.toRingHom with commutes' := fun b => DFunLike.congr_fun he b }
  have ht := congrArg (productMap u' v') h₂
  rwa [productMap_apply_tmul,map_one,mul_one,map_zero] at ht

variable [IsAlgClosed K] [Algebra.FiniteType K B]

theorem injective_locus (hπ : Function.Bijective (π.point (R := K))) :
    Function.Injective π.pullI := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a
  obtain ⟨b,rfl⟩ := Inversion.restrict_surjective G.σ a
  rw [Hom.pullI_restrict]
  intro h
  apply onLocus_ext
  intro y hy
  obtain ⟨x,rfl⟩ := hπ.surjective y
  have hx : x^2 = 1 := hπ.injective (by rw [map_pow,hy,map_one])
  have hu := congrArg (involutionEval x hx) h
  rw [involutionEval_restrict,map_zero] at hu
  exact hu

variable [Algebra.FiniteType K A] [CharP K 2]

theorem onLocus_preimage (hs : Semisimple L) (hc : SimplyConnected L)
    (hπ : CentralIsogeny π) (hb : Function.Bijective (π.point (R := K)))
    (h₂ : ∀ {U : Type} [CommRing U] [Algebra K U] (z : L.Point U), π.point z = 1 → z^2 = 1)
    {x : L.Point R} (hx : OnLocus (π.point x)) : OnLocus x := by
  obtain ⟨v,hv⟩ := hx
  apply OnLocus.iff.mpr
  intro a ha
  apply pullback_test (Inversion.restrict G.σ) (Inversion.restrict L.σ)
    π.pull π.pullI rfl (by
      let := π.pull.toRingHom.toAlgebra
      intro M N _ _ _ _ f h
      exact hπ.faithful.flat f h)
    (injective_locus hb) (u := x.eval) hv
  intro U _ _ l r he
  let y : L.Point U := ⟨l⟩
  let w : L.Point U := ⟨r.comp (Inversion.restrict L.σ)⟩
  have hy : π.point y = π.point w := Point.ext he
  have h : π.point (y * w⁻¹) = 1 := by rw [map_mul,map_inv,hy,mul_inv_cancel]
  have hz : y * w⁻¹ ∈ SchemeCenter.points L U := by
    intro V _ _ f
    apply hπ.central
    change Point.extend f (π.point (y * w⁻¹)) = 1
    rw [h,map_one]
  have h' := translate_point hs hc hz (h₂ _ h) (show OnLocus w from ⟨r,rfl⟩)
  rw [inv_mul_cancel_right] at h'
  exact OnLocus.iff.mp h' a ha

end
end PhaseTwo.ManuscriptLate
