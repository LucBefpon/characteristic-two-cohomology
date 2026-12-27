import PhaseTwo.GroundCharacterSection
import PhaseTwo.GroundFiltrationAlgebra
import CharTwo.HighestCoefficients

/-! # Geometric untwisting of the whole induced module over a splitting field -/
namespace PhaseTwo.InducedHom
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (red : G.Reductive) (hs : UpperField.Matches F σ) (d : F.Data)
    {a b : F.P}
open GroundSection GroundFiltration
variable {V : G.frobeniusTwist.Representation (induced d a)}
    {W : G.frobeniusTwist.Representation (induced d b)}

include red hs

theorem nontrivial (ha : d.Dominant a) : Nontrivial (induced d a) := by
  let f := Highest.principalMinor (red.extendField L) F d a ha
  have hm := Highest.principalMinor_spec (red.extendField L) F d a ha
  let z : d.nabla a := ⟨(G.extendField L).regular f, d.mem_inducedSpace.mp
    (hm.induced ((G.extendField L).separating_of_smooth (red.extendField L).smooth))⟩
  obtain ⟨x,hx⟩ := UpperField.values_surjective red d hs a z
  by_contra! h
  have hz : x = 0 := by
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul c y => rw [Subsingleton.elim y 0,TensorProduct.tmul_zero]
    | add y w hy hw => rw [hy,hw,add_zero]
  have he := hx 1
  have h1 : z.val 1 = 1 := hm.norm
  rw [hz,map_zero,Pi.zero_apply,h1,one_pow] at he
  exact zero_ne_one he

theorem exists_form (hV : V.TestMap G.frobeniusTwist.leftRegular.rep (induced d a).subtype) :
    Nonempty (Form V (Induced.rep ((G.extendField L).separating_of_smooth
      (red.extendField L).smooth) d.weights a)) := by
  choose y hy using UpperField.values_surjective red d hs a
  have hi : Function.Injective (values d a) :=
    fun _ _ h => ABDimension.injective_subtype L _ (points_injective red.smooth h)
  have hb : Function.Bijective y := by
    constructor
    · intro x z h
      apply Subtype.ext
      funext g
      apply frobenius_inj L 2
      change x.val g ^ 2 = z.val g ^ 2
      rw [← hy,← hy,h]
    intro x
    obtain ⟨f,hf⟩ := values_square d a x
    exact ⟨f,hi (funext fun g => (hy f g).trans (hf g).symm)⟩
  let e : d.nabla a ≃+ L ⊗[K] induced d a :=
    { Equiv.ofBijective y hb with
      map_add' := by
        intro x z
        apply hi
        funext g
        change values d a (y (x+z)) g = values d a (y x + y z) g
        rw [hy,map_add,Pi.add_apply,hy,hy]
        exact add_pow_char (x.val g) (z.val g) 2 }
  refine ⟨⟨e,?_,?_⟩⟩
  · intro c x
    apply hi
    funext g
    change values d a (y (c • x)) g = values d a (c^2 • y x) g
    rw [hy,map_smul,Pi.smul_apply,smul_eq_mul,hy]
    exact mul_pow c (x.val g) 2
  intro g x
  rw [Induced.onPoints]
  apply hi
  funext u
  have left := onTest_scalar (Scalar.Extends.original K L (Relative.Twist K A))
    (GroundCharacter.left_scalar (G := G.frobeniusTwist) (L := L))
    ((G.relativeFrobenius.scalarExtension L).point g)
    ((induced d a).subtype.baseChange L (y x))
  change values d a (y (inducedAct d.weights a g x)) u =
    values d a (V.onTest L _ (y x)) u
  rw [hy,values,LinearMap.comp_apply,← hV]
  have id (z : L ⊗[K] Relative.Twist K A) :
      (Scalar.Extends.original K L (Relative.Twist K A)).equiv z = z := by
    induction z using TensorProduct.inductionOn with
    | tmul c t =>
      rw [Scalar.Extends.equiv_tmul]
      change c • (1:L) ⊗ₜ[K] t = c ⊗ₜ[K] t
      rw [Scalar.smul_one]
    | add z w hz hw => rw [map_add,hz,hw]
  rw [id,id] at left
  rw [left]
  exact ((GroundCharacter.left_value _ u g).trans (hy x (g⁻¹ * u))).symm

end
end PhaseTwo.InducedHom
