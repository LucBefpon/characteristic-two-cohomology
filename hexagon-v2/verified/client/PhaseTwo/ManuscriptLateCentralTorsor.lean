import PhaseTwo.ManuscriptLateCentralFibers
import PhaseTwo.ManuscriptLateCentralDescent
import PhaseTwo.RepDMaps

/-! # Corollary on translations, the full group involution torsor

For a central isogeny with semisimple simply connected source, the
map on reduced involution loci is faithfully flat of finite presentation.
The two-torsion in the scheme kernel acts by translation and acts simply
transitively on each nonempty fiber over every test algebra.
-/
namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 960000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G}

/-- The printed group torsor statement for the full involution loci,
with the fppf map and the torsor identity on all test algebras. -/
theorem involution_torsor (hs : Semisimple L) (hc : SimplyConnected L) (hπ : CentralIsogeny π) :
    Fppf π.pullI.toRingHom ∧
    ∀ {R : Type} [CommRing R] [Algebra K R] (y : L.Point R), OnLocus y →
      (∀ z : L.Point R, π.point z = 1 → z^2 = 1 →
        OnLocus (z*y) ∧ π.point (z*y) = π.point y) ∧
      (∀ x : L.Point R, OnLocus x → π.point x = π.point y →
        ∃! z : L.Point R, π.point z = 1 ∧ z^2 = 1 ∧ z*y = x) := by
  constructor
  · have hi := LocusDescent.injective hs.reductive hπ
    let := (Rep.paired_domains hs.reductive).2
    let := Function.Injective.isDomain π.pullI hi
    apply LocusDescent.fppf π.pullI (LocusDescent.finite hπ) hi
    intro x y
    obtain ⟨e⟩ := LocusDescent.fiber_equiv hs hc hπ x y
    exact e.toLinearEquiv.finrank_eq
  intro R _ _ y hy
  exact ⟨fun z hz h₂ => ⟨translate_point hs hc (LocusDescent.central_kernel hπ hz) h₂ hy,
    by rw [map_mul,hz,one_mul]⟩,fun _ hx he => LocusDescent.unique_translation hπ hx hy he⟩

/-- In the chart case the kernel itself is killed by two, so the
square of the group maps and their reduced involution loci is cartesian. -/
theorem involution_cartesian (hs : Semisimple L) (hc : SimplyConnected L)
    (hπ : CentralIsogeny π) (hb : Function.Bijective (π.point (R := K)))
    (h₂ : ∀ {U : Type} [CommRing U] [Algebra K U] (z : L.Point U), π.point z = 1 → z^2 = 1) :
    Cartesian π.pull (Inversion.restrict G.σ) π.pullI (Inversion.restrict L.σ) := by
  refine ⟨rfl,?_⟩
  intro R _ _ l r he
  obtain ⟨f,hf⟩ := onLocus_preimage hs hc hπ hb h₂
    (x := (⟨r⟩ : L.Point R)) ⟨l,he⟩
  change f.comp (Inversion.restrict L.σ) = r at hf
  refine ⟨f,⟨?_,hf⟩,?_⟩
  · apply AlgHom.ext
    intro z
    obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ z
    change (f.comp (Inversion.restrict L.σ)) (π.pull a) =
      (l.comp (Inversion.restrict G.σ)) a
    rw [hf,he]
    rfl
  intro g hg
  apply AlgHom.ext
  intro z
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective L.σ z
  exact DFunLike.congr_fun (hg.2.trans hf.symm) a

end
end PhaseTwo.ManuscriptLate
