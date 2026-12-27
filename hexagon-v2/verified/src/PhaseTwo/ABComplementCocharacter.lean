import PhaseTwo.ABComplementFactor

/-! # No prior embedding or primitivity hypothesis on a cocharacter -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep
variable {ρ : (splitTorus K 1).Hom G}
variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {ι : L.Hom G}


theorem scale_regular (ρ : (splitTorus K 1).Hom G) :
    Torus.LaurentFamily (Torus.onLine (scale ρ K)) := by
  intro a
  obtain ⟨E,c,h⟩ := (splitTorus_chart K 1).regular (ρ.pull a)
  refine ⟨E,c,fun t => ?_⟩
  change (ρ.point (parameter K K (t 0))).eval a = _
  have he : parameter K K (t 0) = (splitTorus_chart K 1).τ t := by
    have ht : (fun _ : Fin 1 => t 0) = t := funext fun i => congrArg t (Subsingleton.elim _ i)
    exact Point.ext (congrArg (SplitMap.eval K) ht)
  rw [he,Hom.point_eval,h]

theorem cocharacter_ext [Infinite K] {ρ' : (splitTorus K 1).Hom G}
    (h : ∀ z, scale ρ K z = scale ρ' K z) : ρ = ρ' := by
  apply Hom.ext
  apply AlgHom.ext
  intro a
  apply line_separating K
  intro g
  obtain ⟨z,rfl⟩ := parameter_onto K K g
  exact congrArg (fun w => w.eval a) (h z)

theorem cocharacter [IsAlgClosed K] (ρ : (splitTorus K 1).Hom G) :
    ∃ (s : ℕ) (T : G.Torus s) (η : Lattice s), ρ = ray T η := by
  have hf := scale_regular ρ
  obtain ⟨s,T,hT⟩ := image_torus hf
  have ht : (scale ρ K).range ≤ T.τ.range := by
    rw [← hT]
    rintro _ ⟨z,rfl⟩
    exact ⟨fun _ => z,rfl⟩
  obtain ⟨η,he,_⟩ := T.cocharacters _ hf ht
  refine ⟨s,T,η,cocharacter_ext fun z => ?_⟩
  rw [scale_ray]
  exact DFunLike.congr_fun he z

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem point_iff_scheme (redL : L.Reductive) (red : G.Reductive) (hc : ι.ClosedImmersion) :
    Factors ρ ι K ↔ SchemeComplement ρ ι := by
  obtain ⟨_,T,η,rfl⟩ := cocharacter ρ
  exact factors_iff_scheme redL red hc

theorem levi_iff_point_factorization (redL : L.Reductive) (red : G.Reductive) :
    IsLevi ι ↔ ι.ClosedImmersion ∧ ∃ ρ : (splitTorus K 1).Hom G, Factors ρ ι K := by
  constructor
  · intro h
    obtain ⟨hc,_,T,η,hρ⟩ := (levi_iff_scheme_complement redL red).mp h
    exact ⟨hc,ray T η,hρ K⟩
  rintro ⟨hc,ρ,h⟩
  obtain ⟨_,T,η,rfl⟩ := cocharacter ρ
  exact h.ground.levi redL hc

theorem SchemeComplement.levi [Algebra.FiniteType K B] (h : SchemeComplement ρ ι)
    (redL : L.Reductive) : IsLevi ι := by
  obtain ⟨_,T,η,rfl⟩ := cocharacter ρ
  exact (h K).ground.levi redL (SchemeComplement.closed h redL)

/-- The full equivalence between the geometric Levi condition and unique
multiplication on all test algebras. The right side requires only an
actual cocharacter, without an embedding of the alleged Levi. -/
theorem levi_iff_scheme [Algebra.FiniteType K B] (redL : L.Reductive) (red : G.Reductive) :
    IsLevi ι ↔ ∃ ρ : (splitTorus K 1).Hom G, SchemeComplement ρ ι := by
  constructor
  · intro h
    obtain ⟨_,_,T,η,hρ⟩ := (levi_iff_scheme_complement redL red).mp h
    exact ⟨ray T η,hρ⟩
  rintro ⟨ρ,h⟩
  exact SchemeComplement.levi h redL

end
end PhaseTwo.ABComplement
