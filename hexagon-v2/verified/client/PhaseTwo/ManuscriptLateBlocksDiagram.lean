import PhaseTwo.ManuscriptLateClassicalG2
import PhaseTwo.ManuscriptLatePerpendicularCover
import PhaseTwo.ACSubdiagram

/-! # Theorem 12.6, the full weight lattice on a derived Levi

Simple-coroot coordinates restrict surjectively on the Levi. Passing
to its commutator group removes precisely the central directions. This
gives the scheme-theoretic simply connectedness of each factor.
-/
namespace PhaseTwo.ManuscriptLate.Blocks
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Rep
open CharTwo.Vertex CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 990000
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}
    {ι : L.Hom G} {κ : M.Hom G} {F : G.Flag} {J : L.Flag} {d : F.Data} {e : J.Data}
    {i j : Node d}
open CharTwo.Extension.FaceData
variable {u : J.P ≃ₗ[ℤ] F.P} {μ : F.Y}

theorem saturated (h : Function.Surjective (restriction d)) : SimpleSaturated d := by
  choose b hb using fun i : Node d => h (fun j => if i = j then 1 else 0)
  apply oddWeights_iff_saturated.mp
  refine ⟨⟨0,b,?_⟩⟩
  intro i j
  simpa [restriction] using congrFun (hb i) j

variable [IsAlgClosed K]

theorem face_onto (h : Function.Surjective (restriction d)) (hf : LeviFace d ι e u μ) :
    Function.Surjective (restriction e) := by
  intro w
  obtain ⟨a,ha⟩ := h (Function.extend hf.node w 0)
  refine ⟨u.symm a,funext fun j => ?_⟩
  change Lattice.pair _ _ = _
  rw [← hf.pair (node_root j),u.apply_symm_apply]
  change restriction d a (hf.node j) = _
  rw [ha,hf.node_injective.extend_apply]

omit [IsAlgClosed K] in
theorem derived_onto (h : Function.Surjective (restriction d)) (w : F.P →ₗ[ℤ] J.P)
    (hr : d.roots.image w = e.roots)
    (hp : ∀ a, ∀ b ∈ d.roots, Lattice.pair a (d.coroot b) =
      Lattice.pair (w a) (e.coroot (w b))) : Function.Surjective (restriction e) := by
  intro v
  let f : Node d → ℤ := fun i =>
    if h : w i.val ∈ simpleRoots e.roots then v ⟨_,h⟩ else 0
  obtain ⟨a,ha⟩ := h f
  refine ⟨w a,funext fun j => ?_⟩
  have hj : j.val ∈ d.roots.image w := by rw [hr]; exact node_root j
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hj
  have hroot (x) (hx : x ∈ d.roots) : w x ∈ e.roots := by
    rw [← hr]
    exact Finset.mem_image_of_mem w hx
  have hu : b ∈ simpleRoots d.roots := by
    refine mem_simpleRoots.mpr ⟨hb,fun x hx y hy hxy => ?_⟩
    exact (mem_simpleRoots.mp j.property).2 _ (hroot x hx) _ (hroot y hy)
      (by rw [← map_add,hxy,he])
  have hwb : w b ∈ simpleRoots e.roots := he.symm ▸ j.property
  have he' : (⟨w b,hwb⟩ : Node e) = j := Subtype.ext he
  change Lattice.pair (w a) (e.coroot j.val) = _
  rw [← he,← hp a b hb]
  change restriction d a ⟨b,hu⟩ = _
  rw [ha,show f ⟨b,hu⟩ = v ⟨w b,hwb⟩ from dite_eq_left hwb,he']

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem derived_diagram (red : G.Reductive) (hs : Semisimple L)
    (hi : ι.ClosedImmersion) (hrange : (ι.point (R := K)).range = _root_.commutator (G.Point K))
    (ho : Function.Surjective (restriction d)) :
    SimplyConnected L ∧ ∃ (J : L.Flag) (e : J.Data) (g : Node d ≃ Node e),
      ∀ i j, cartan d i j = cartan e (g i) (g j) := by
  obtain ⟨_,_,_,p⟩ := Classical.placement red d hi hrange
  obtain ⟨J,e,w,q,hr⟩ := p.chamber red hs.reductive
  have hp (a) (b) (hb : b ∈ d.roots) : Lattice.pair a (d.coroot b) =
      Lattice.pair (w a) (e.coroot (w b)) := by
    have hbr : w b ∈ e.roots := hr ▸ Finset.mem_image_of_mem w hb
    rw [q.coroot red hb hbr,dual_pair]
  refine ⟨(Perpendicular.simply hs.reductive (d := e)
    ⟨restriction_injective hs.reductive hs.perfect e,derived_onto ho w hr hp⟩).2,J,e,?_⟩
  exact Classical.cartan_transport w hr (q.injective red) (q.reflects_sum red) hp

end
end PhaseTwo.ManuscriptLate.Blocks
