import PhaseTwo.ManuscriptLateConeFibers

/-! # Corollary on translations, the full Lie nullcone torsor

For a central isogeny with semisimple simply connected source, projection
of reduced restricted nullcones is faithfully flat of finite presentation.
Its fibers are principal homogeneous spaces under the first Frobenius
kernel of the additive Lie kernel, on arbitrary test algebras.
-/
namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open PhaseTwo.DerivedCover ConeDescent
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G}

/-- The printed Lie torsor statement for the full reduced restricted nullcones. -/
theorem nullcone_torsor (hs : Semisimple L) (hc : SimplyConnected L)
    (redG : G.Reductive) (hπ : CentralIsogeny π) :
    Fppf π.pullN.toRingHom ∧
    ∀ {R : Type} [CommRing R] [Algebra K R] (y : L.Cone →ₐ[K] R),
      (∀ w : Module.Dual K L.lie →ₗ[K] R, KernelOne π w →
        ∃! x : L.Cone →ₐ[K] R, values x = w + values y ∧ x.comp π.pullN = y.comp π.pullN) ∧
      (∀ x : L.Cone →ₐ[K] R, x.comp π.pullN = y.comp π.pullN →
        ∃! w, KernelOne π w ∧ values x = w + values y) := by
  constructor
  · have hi := ConeDescent.injective hs.reductive redG hπ
    let := (Rep.paired_domains hs.reductive).1
    let := Function.Injective.isDomain π.pullN hi
    let : Algebra.FiniteType K G.Cone :=
      Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
    apply LocusDescent.fppf π.pullN (ConeDescent.finite hs.reductive redG hπ) hi
    intro x y
    obtain ⟨e⟩ := fiber_equiv hs hc redG hπ x y
    exact e.toLinearEquiv.finrank_eq
  intro R _ _ y
  refine ⟨fun w hw => ?_,fun _ h => unique_translation hs.reductive hπ h⟩
  obtain ⟨x,hx,hu⟩ := translate hs hc hπ hw y
  exact ⟨x,⟨hx,projection (by rw [hx,add_sub_cancel_right]; exact hw)⟩,fun _ h => hu _ h.1⟩

end
end PhaseTwo.ManuscriptLate
