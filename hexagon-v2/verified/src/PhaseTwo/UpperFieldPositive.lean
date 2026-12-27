import PhaseTwo.UpperFieldProject
import PhaseTwo.UpperFieldReduced
import CharTwo.VertexCharacters

/-! # Smoothness of the contraction equations and the reduced upper ideal -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 660000

variable {K A R S : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)
variable (η : Lattice r) {i j : Lattice r} {a b : A}

theorem positive_lifting (s : G.Smooth) : Lifting K (A ⧸ positiveIdeal T η) := by
  intro R S _ _ _ _ π hp sq f
  let I := positiveIdeal T η
  let q := Ideal.Quotient.mkₐ K I
  let x := f.comp q
  have hx : positiveIdeal T η ≤ RingHom.ker x.toRingHom := by
    intro a ha
    change f (q a) = 0
    rw [show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  obtain ⟨y,he,hz⟩ := path_lift s π hp sq (curve T η x hx) (curve_zero T η x hx)
  let z := projectLift T η π sq x hx y he
  have hk : I ≤ RingHom.ker z := projectLift_ideal T η π sq x hx y he hz
  refine ⟨Ideal.Quotient.liftₐ I z hk,?_⟩
  apply AlgHom.ext
  intro b
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I b
  exact DFunLike.congr_fun (projectLift_eq T η π sq x hx y he) a

variable [CharP K 2] [Algebra.FiniteType K A]

theorem positive_radical (s : G.Smooth) : (positiveIdeal T η).IsRadical :=
  (Ideal.isRadical_iff_quotient_reduced _).mpr (reduced (positive_lifting T η s))

theorem positive_hull [IsAlgClosed K] (s : G.Smooth) :
    positiveIdeal T η = Hull.ideal (T.rising η) := by
  ext a
  rw [← (positive_radical T η s).radical,← Vertex.vanishes_iff_radical K]
  constructor
  · intro h x hx
    exact h x.eval ((points_ideal T η x).mpr hx)
  intro h f hf
  exact h (⟨f⟩ : G.Point K) ((points_ideal T η ⟨f⟩).mp hf)

end PhaseTwo.UpperField
