import PhaseTwo.HeightCommutantTransport

/-! # Scalar commutant for normalized ground sections -/
namespace PhaseTwo.HeightCommutant
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    {R : Type} [CommRing R] [Algebra K R] {X : G.frobeniusTwist.AlgebraAction R}
    [Algebra.FiniteType K A]
    {S : Type} [CommRing S] [Algebra L S] {e : R →+* S}
    {Y : (G.extendField L).AlgebraAction S} {p : GroundSection.Model d X Y e}
open GroundSection

theorem normalized (s : G.Smooth) (hs : UpperField.Matches F σ) (N : Normalization p)
    (T : R →ₗ[K] R) (hT : X.rep.Intertwines X.rep T)
    (hJ : ∀ m x, N.equiv s x ∈ piece d d.height m → N.equiv s (T x) ∈ piece d d.height m) :
    ∃ c : d.Λ → K, ∀ i x, read d i (N.equiv s (T x)) = c i • read d i (N.equiv s x) := by
  have each (i : d.Λ) : ∃ c : K, ∀ x, N.coordinate i (T x) = c * N.coordinate i x := by
    refine scalar_of_split T (N.coordinate i) (fun a x => Eigen d a (p.E (e x))) i.val
      (simultaneous p hs T hT) ?_ (coordinate_kernel s N T hJ i)
    intro a x he hx
    exact GroundSection.at_one he i (mt (coordinate_iff N i x).mpr hx)
  choose c hc using each
  exact ⟨c,fun i x => matrix_scalar hT (N.coordinate i) (hc i) x⟩

theorem commutant (s : G.Smooth) (hs : UpperField.Matches F σ) (p : Model d X Y e)
    {Z : G.frobeniusTwist.AlgebraAction (GroundSection.Cartan d)}
    (hZ : GroundSection.Translates d Z)
    (T : GroundSection.Cartan d →ₗ[K] GroundSection.Cartan d)
    (hT : Z.rep.Intertwines Z.rep T)
    (hJ : ∀ m x, x ∈ piece d d.height m → T x ∈ piece d d.height m) :
    ∃ c : d.Λ → K, ∀ i x, read d i (T x) = c i • read d i x := by
  obtain ⟨N⟩ := normalization p hs
  have he := GroundSection.translates_unique hZ (N.translates s)
  subst Z
  let f := (N.equiv s).symm
  have hf : RationalIso (N.action s) X f := ⟨(N.rational s).backward,(N.rational s).forward⟩
  have h (y : R) : N.equiv s (transport f T y) = T (N.equiv s y) := by
    rw [transport_apply]
    exact AlgEquiv.apply_symm_apply (N.equiv s) _
  obtain ⟨c,hc⟩ := normalized s hs N (transport f T) (transport_intertwines hf hT)
    (fun m x hx => by rw [h]; exact hJ _ _ hx)
  refine ⟨c,fun i x => ?_⟩
  obtain ⟨y,rfl⟩ := (N.equiv s).surjective x
  rw [← h,hc]

end
end PhaseTwo.HeightCommutant
