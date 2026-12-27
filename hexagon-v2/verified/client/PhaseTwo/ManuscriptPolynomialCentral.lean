import PhaseTwo.ManuscriptPolynomialTorus
import PhaseTwo.ManuscriptPolynomialMultiplication

/-!
# Integral central splitting from normalized dominant minors
-/
namespace PhaseTwo.ManuscriptPolynomial
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Rep
open CharTwo.Vertex CharTwo.AstraSprint.Levi CharTwo.Extension.FaceData
open PhaseTwo.ManuscriptOrbit.Smooth PhaseTwo.ManuscriptLate.Blocks
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}
    {ι : L.Hom G} {κ : M.Hom G} {F : G.Flag} {d : F.Data} {r n : ℕ}

open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.Highest
attribute [local instance] tensor_finiteType splitTorus_finiteType
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

namespace Complement

theorem monomial (c : Complement d r) (red : G.Reductive)
    (h : Commutes (Hull.incl (_root_.commutator (G.Point K))) c.torus) (b : Lattice r) :
    (sndHom (Hull.scheme (_root_.commutator (G.Point K))) (splitTorus K r)).pull
      (AddMonoidAlgebra.single b 1) ∈ (mult h).pull.range := by
  let H := _root_.commutator (G.Point K)
  let D := Hull.scheme H
  have hz : restriction d (-c.s b) = 0 := by rw [map_neg,c.rs,neg_zero]
  obtain ⟨f,hf⟩ := all_dominant_realized red F d (weight_free red d hz)
  refine ⟨f,?_⟩
  apply (prodGroup D (splitTorus K r)).separating_of_smooth
    (reductive (derived_reductive red) (splitTorus_reductive K r)).smooth
  intro z
  change ((mult h).point z).eval f = ((sndHom D (splitTorus K r)).point z).eval
    (AddMonoidAlgebra.single b 1)
  rw [mult_point]
  obtain ⟨t,ht⟩ := splitTorus_chart_surjective K r ((sndHom D (splitTorus K r)).point z)
  rw [← ht,c.torus_point,minor_torus hf,neg_neg,Lattice.character_pull,c.right,
    Hom.point_eval,free_minor red hf hz,map_one,mul_one]
  change (character b t : K) = SplitMap.eval K t (AddMonoidAlgebra.single b 1)
  rw [SplitMap.eval_single,one_smul]
  rfl

theorem split (c : Complement d r) (red : G.Reductive) :
    Nonempty ((prodGroup (Hull.scheme (_root_.commutator (G.Point K))) (splitTorus K r)).Isomorphism G) := by
  let H := _root_.commutator (G.Point K)
  have h : Commutes (Hull.incl H) c.torus :=
    commutes (derived_reductive red) (splitTorus_reductive K r)
      fun x y => Subgroup.mem_center_iff.mp (c.central red y) _
  apply iso_exists red h (Hull.onto H)
  · rw [derived_range red]
    exact c.generate red
  intro a
  induction a using AddMonoidAlgebra.induction_on with
  | of b =>
    rw [AddMonoidAlgebra.of_apply]
    exact c.monomial red h b
  | add x y hx hy =>
    rw [map_add]
    exact (mult h).pull.range.add_mem hx hy
  | smul t x hx =>
    rw [map_smul]
    exact (mult h).pull.range.smul_mem hx t

end Complement

theorem even_decomposition (red : G.Reductive) (h : RootsEven d) :
    ∃ (r : ℕ) (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (L : AffineGroup K B) (J : L.Flag) (e : J.Data),
      Semisimple L ∧ SimplyConnected L ∧ Isolated e ∧
        Nonempty ((prodGroup L (splitTorus K r)).Isomorphism G) := by
  obtain ⟨ho,hi,r,⟨c⟩⟩ := split_lattice red h
  let H := _root_.commutator (G.Point K)
  have hs := semisimple_of_perfect (derived_reductive red) (hull_perfect red)
  obtain ⟨hc,J,e,g,hg⟩ := derived_diagram red hs (ι := Hull.incl H) (Hull.onto H)
    (derived_range red) ho
  refine ⟨r,_,inferInstance,inferInstance,inferInstance,Hull.scheme H,J,e,hs,hc,?_,c.split red⟩
  intro i j hij
  obtain ⟨a,rfl⟩ := g.surjective i
  obtain ⟨b,rfl⟩ := g.surjective j
  rw [← hg]
  exact hi a b (fun hab => hij (congrArg g hab))

end
end PhaseTwo.ManuscriptPolynomial
