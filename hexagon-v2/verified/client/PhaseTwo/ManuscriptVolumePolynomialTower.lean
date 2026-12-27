import PhaseTwo.ManuscriptVolumeCoordinateDual

/-!
# Transport to the normalization along the relative generator
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}

open CharTwo.Vertex CharTwo.Vertex.Injective CharTwo.Vertex.Free
open CharTwo.Extension2C.PoincareAlgebra
open MvPolynomial
variable {σ B R : Type} [CommRing B] [CommRing R] [Algebra K B] [Algebra K R] [Fintype σ]
    {m : ℕ} {H : ℤ → B → Prop} {L : ℤ → R → Prop} {r : σ → B}
    {β : Kˣ → B ≃ₐ[K] B} {α : Kˣ → R ≃ₐ[K] R}

omit [Fintype σ] in
theorem polynomial_system (u : B →ₐ[K] R) (hi : Function.Injective u) (hf : u.toRingHom.Finite)
    (hs : System K H m r) (h : ∀ i, L m (u (r i))) :
    System K L m (u ∘ r) := by
  have he : aeval (R := K) (u ∘ r) = u.comp (aeval r) := (comp_aeval r u).symm
  refine ⟨hs.pos,h,?_,?_⟩
  · rw [he]
    exact hi.comp hs.injective
  rw [he]
  exact hf.comp hs.finite

omit [Fintype σ] in
theorem polynomial_tower {n q : ℤ} (u : B →ₐ[K] R)
    (he : ∀ c : Kˣ, ∀ b, α c (u b) = u (β c b))
    (hg : Generator β r q)
    (hf : let _ := u.toAlgebra
          ∃ f : R →ₗ[B] B, Perfect f ∧
            ∀ (c : Kˣ) (a : R), f (α c a) = (↑(c^n) : K) • β c (f a)) :
    Generator α (u ∘ r) (n+q) := by
  let P := MvPolynomial σ K
  let := u.toAlgebra
  let := (aeval (R := K) r).toRingHom.toAlgebra
  let := (aeval (R := K) (u ∘ r)).toRingHom.toAlgebra
  let : IsScalarTower K B R := IsScalarTower.of_algebraMap_eq fun k => (u.commutes k).symm
  let : IsScalarTower K P B := IsScalarTower.of_algebraMap_eq fun k =>
    ((aeval (R := K) r).commutes k).symm
  let : IsScalarTower P B R := IsScalarTower.of_algebraMap_eq fun p =>
    (comp_aeval_apply r u p).symm
  obtain ⟨g,hg,hg'⟩ := hg
  obtain ⟨f,hf,hf'⟩ := hf
  exact ⟨_,hf.trans hg,Dilated.trans hf' hg' he⟩

end
end PhaseTwo.ManuscriptVolume
