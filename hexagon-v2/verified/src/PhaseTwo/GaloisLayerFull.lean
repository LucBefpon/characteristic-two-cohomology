import PhaseTwo.GaloisLayerUnique
import PhaseTwo.GaloisLayerKernel

/-! # Simultaneous filtrations of a graded representation and each homogeneous degree -/

noncomputable section
namespace PhaseTwo.GaloisLayer
open CharTwo CharTwo.AffineGroup HeightKernel GaloisFiltration
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {T P Q : Submodule K M}
    {D : ℕ → Submodule K M} {R : ℕ → ℤ → Submodule K M}

variable (b : Basis T D R) (z : Layers V R)
open GroundFiltration

structure Full (z : Layers V R) (T : Submodule K M) (D : ℕ → Submodule K M) : Prop where
  finite : ∀ q, Module.Finite K (D q)
  stages :
    ∃ (J : ∀ q, Filtration z (fun _ => ⊥) (D q)) (F : Filtration z (cutoff D) T),
      (∀ q, ∃ n, (J q).stage n = D q) ∧
      (∀ q m, ∃ n, (J q).stage n = R q m) ∧
      (∀ q n, ∃ i, F.stage i = cutoff D q ⊔ (J q).stage n) ∧
      (∀ q, ∃ i, F.stage i = cutoff D q) ∧
      (∀ q m, ∃ i, F.stage i = cutoff D q ⊔ R q m) ∧
      (∀ q a, (∃! n, Step z (fun _ => ⊥)
        ((J q).stage n) ((J q).stage (n+1)) a) ↔ a.1 = q) ∧
      ∀ a, ∃! n, Step z (cutoff D) (F.stage n) (F.stage (n+1)) a

include b

theorem full : Full z T D := by
  choose J hJ using degree_filtration b z
  obtain ⟨F,hF⟩ := assemble b z J
  refine ⟨b.finite,J,F,fun q => (hJ q).1,fun q => (hJ q).2,hF,?_,?_,
    fun q a => (J q).in_degree b a,F.every b⟩
  · intro q
    obtain ⟨n,hn⟩ := hF q 0
    exact ⟨n,by rw [hn,(J q).zero,sup_bot_eq]⟩
  intro q m
  obtain ⟨n,hn⟩ := (hJ q).2 m
  obtain ⟨i,hi⟩ := hF q n
  exact ⟨i,by rw [hi,hn]⟩

end PhaseTwo.GaloisLayer
