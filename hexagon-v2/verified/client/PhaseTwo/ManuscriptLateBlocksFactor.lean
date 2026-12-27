import PhaseTwo.ManuscriptLateBlocksPiece
import PhaseTwo.ManuscriptLateBlocksDiagram
import PhaseTwo.ManuscriptLateBlocksMultiply

/-! # Theorem 12.6, component factorization

The subgroups constructed here are the derived groups of actual Levi
subgroups of the given group. For a union of connected components the
two maps multiply to an isomorphism with the original group.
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
variable {S : Finset (Node d)} {P : M.Flag} {b : P.Data}

structure Factor (d : F.Data) (S : Finset (Node d)) (ι : L.Hom G) (e : J.Data) where
  semisimple : Semisimple L
  simply : SimplyConnected L
  closed : ι.ClosedImmersion
  image : (ι.point (R := K)).range = piece d S
  node : Node e → Node d
  injective : Function.Injective node
  region : ∀ i, i ∈ S ↔ ∃ j, node j = i
  entry : ∀ i j, cartan e i j = cartan d (node i) (node j)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem exists_factor (hs : Semisimple G) (hc : SimplyConnected G) (d : F.Data)
    (S : Finset (Node d)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (L : AffineGroup K B) (J : L.Flag) (e : J.Data) (ι : L.Hom G), Nonempty (Factor d S ι e) := by
  have ho := (ManuscriptNormal.coordinates hs hc d).2
  have red := hs.reductive
  obtain ⟨rank,_⟩ := root_structure K G red F d
  obtain ⟨μ,hd,hμ⟩ := select_cocharacter rank.support (saturated ho) S
  obtain ⟨H,rh,hh,J,e,u,hf⟩ := levi_face red hd
  let T := _root_.commutator ((Hull.scheme H).Point K)
  let i := Hull.incl H
  let j := Hull.incl T
  have ht := semisimple_of_perfect (derived_reductive rh) (hull_perfect rh)
  obtain ⟨ht',P,b,g,hg⟩ := derived_diagram rh ht (ι := j) (Hull.onto T) (derived_range rh)
    (face_onto ho hf)
  refine ⟨_,inferInstance,inferInstance,inferInstance,Hull.scheme T,P,b,i.comp j,
    ⟨⟨ht,ht',?_,?_,fun k => hf.node (g.symm k),hf.node_injective.comp g.symm.injective,?_,?_⟩⟩⟩
  · intro x
    obtain ⟨y,rfl⟩ := Hull.onto T x
    obtain ⟨z,rfl⟩ := Hull.onto H y
    exact ⟨z,rfl⟩
  · rw [← face_range red rh hf hh.1 hμ,← derived_range rh]
    exact Subgroup.ext fun x => ⟨by
      rintro ⟨y,rfl⟩
      exact ⟨j.point y,⟨y,rfl⟩,rfl⟩,by
      rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,rfl⟩⟩
  · intro x
    rw [← hμ,hf.node_range]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨g y,by rw [g.symm_apply_apply]⟩
    rintro ⟨y,rfl⟩
    exact ⟨_,rfl⟩
  intro k l
  have he := hg (g.symm k) (g.symm l)
  rw [g.apply_symm_apply,g.apply_symm_apply] at he
  exact he.symm.trans (hf.pair (node_root _) _).symm

variable [Algebra.FiniteType K B] [Algebra.FiniteType K C]

theorem factorization (hs : Semisimple G) (hc : SimplyConnected G)
    (h : Factor d S ι e) (k : Factor d Sᶜ κ b)
    (ho : ∀ i ∈ S, ∀ j ∈ Sᶜ, cartan d j i = 0) :
    ∃ f : (prodGroup L M).Isomorphism G, ∀ {R : Type} [CommRing R] [Algebra K R]
      (x : (prodGroup L M).Point R), f.hom.point x =
        ι.point ((fstHom L M).point x) * κ.point ((sndHom L M).point x) := by
  apply factor_iso hs hc h.semisimple k.semisimple h.closed k.closed
  · intro x y
    have ht := saturated (ManuscriptNormal.coordinates hs hc d).2
    exact across (root_structure K G hs.reductive F d).1.support ht ho
      (h.image ▸ (show ι.point x ∈ (ι.point (R := K)).range from ⟨x,rfl⟩))
      (k.image ▸ (show κ.point y ∈ (κ.point (R := K)).range from ⟨y,rfl⟩))
  rw [h.image,k.image,generate hs]

end
end PhaseTwo.ManuscriptLate.Blocks
