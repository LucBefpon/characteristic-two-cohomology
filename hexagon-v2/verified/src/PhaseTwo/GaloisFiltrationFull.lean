import PhaseTwo.GaloisFiltrationUnique

/-!
# Strict Galois-orbit filtrations through both gradings

The orbit indexed by a is added precisely when the projection of the
symbol in its bidegree first becomes nonzero. The filtration of the
whole algebra retains every stage from every degree.
-/

noncomputable section
namespace PhaseTwo.GaloisFiltration
open CharTwo CharTwo.AffineGroup CohomologyHeight HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {U : Increasing K R} {X : H.AlgebraAction R}
    {Y : H.AlgebraAction U.Gr} {D : ℕ → Submodule K R}
    {E I : Type} [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
variable (b : Basis U X Y D) (r : Columns U Y D E I)
open GroundFiltration

structure Columns.Full (X : H.AlgebraAction R) : Prop where
  finite : ∀ q, Module.Finite K (D q)
  stages :
    ∃ (J : ∀ q, r.Filtration X (fun _ => ⊥) (D q)) (F : r.Filtration X (cutoff D) ⊤),
      (∀ q, ∃ n, (J q).stage n = D q) ∧
      (∀ q m, ∃ n, (J q).stage n = level U D q m) ∧
      (∀ q n, ∃ i, F.stage i = cutoff D q ⊔ (J q).stage n) ∧
      (∀ q, ∃ i, F.stage i = cutoff D q) ∧
      (∀ q m, ∃ i, F.stage i = cutoff D q ⊔ level U D q m) ∧
      (∀ q a, (∃! n, r.Step X (fun _ => ⊥)
        ((J q).stage n) ((J q).stage (n+1)) a) ↔ r.degree a = q) ∧
      ∀ a, ∃! n, r.Step X (cutoff D) (F.stage n) (F.stage (n+1)) a

include b

theorem Columns.full : r.Full X := by
  choose J hJ using r.degree_filtration b
  obtain ⟨F,hF⟩ := r.assemble b J
  refine ⟨b.finite,J,F,fun q => (hJ q).1,fun q => (hJ q).2,hF,?_,?_,
    fun q a => (J q).in_degree b a,F.every⟩
  · intro q
    obtain ⟨n,hn⟩ := hF q 0
    exact ⟨n,by rw [hn,(J q).zero,sup_bot_eq]⟩
  intro q m
  obtain ⟨n,hn⟩ := (hJ q).2 m
  obtain ⟨i,hi⟩ := hF q n
  exact ⟨i,by rw [hi,hn]⟩

theorem full (s : GaloisBlock.System K E U.Gr I) {ht : I → ℤ} {deg : I → ℕ}
    (hr : ∀ a, Y.rep.Intertwines Y.rep (s.projection a))
    (hh : s.Grade U.grade ht) (hd : s.Grade (fun q => symbols U (D q)) deg) :
    (⟨s,ht,deg,hr,hh,hd⟩ : Columns U Y D E I).Full X :=
  Columns.full b _

end PhaseTwo.GaloisFiltration
