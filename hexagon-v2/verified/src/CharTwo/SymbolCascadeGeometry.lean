import CharTwo.SymbolNormalizer

/-!
# Cascade geometry from adjoint root spaces

Self-centralization in the Lie algebra and spanning by the
indicated parameter velocities suffice for the longest action,
the opposite Borel identity, the open cell test and the lattice
expansion. No nonvanishing of induced spaces is used here.
-/
namespace CharTwo.AffineGroup.Flag.Data.RootGroups.RootSpaces
open Symbol Symbol.Integral
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups} (h : p.RootSpaces)
include h

theorem expansion_of_dense (hd : F.DenseProduct) : d.Expansion := by
  obtain ⟨z,hu,hz⟩ := d.longest
  have hs : F.Implements (z*p.n) (d.w₀.toLinearMap * d.cascadeAction) :=
    Implements.mul hz p.implements
  have hm : ∀ u ∈ F.U, (z*p.n)⁻¹*u*(z*p.n) ∈ F.U := by
    intro u h'
    have he := h.lower (unipotents_conj h' ((hu u).mp h'.1))
    rw [mul_inv_rev]
    simpa only [mul_assoc] using he
  have hi : Function.Injective (d.w₀.toLinearMap * d.cascadeAction) := by
    intro x y he
    have hxy : d.cascadeAction x = d.cascadeAction y := d.w₀.injective he
    exact (d.cascade_involution x).symm.trans ((congrArg d.cascadeAction hxy).trans
      (d.cascade_involution y))
  apply d.expansion_iff.mpr
  apply LinearMap.ext
  intro x
  have he := hs.fixes_all hi hd (p.contracts h.support.positive) hm (d.cascadeAction x)
  rw [mul_apply_eq_comp,d.cascade_involution] at he
  exact he.symm

variable [Algebra.FiniteType K A] [IsDomain A] (hc : F.T.SelfCentralizing)
include hc

theorem lattice : d.Expansion := h.expansion_of_dense (h.dense_product hc)

theorem longest : F.Implements p.n d.w₀.toLinearMap := by
  rw [← d.expansion_iff.mp (h.lattice hc)]
  exact p.implements

def longestRepresentative : d.Representative :=
  (h.support.strong p).representative (h.conjugates hc) (h.longest hc)

theorem longestRepresentative_n : (h.longestRepresentative hc).n = p.n := rfl

theorem longestDense : (h.longestRepresentative hc).Dense :=
  h.dense_at (h.dense_product hc) (h.longestRepresentative hc) rfl

theorem opposition : d.Opposes := h.support.opposes (h.lattice hc)

def ordinaryOfLower (sections : ∀ i : d.Λ, G.Induced d.weights i.val ≠ ⊥)
    (lower : d.OrdinaryLower) : d.OrdinaryData where
  parameters := p
  positive := h.support.positive
  representative := h.longestRepresentative hc
  dense := h.longestDense hc
  opposes := h.opposition hc
  expansion := h.lattice hc
  sections := sections
  lower := lower

variable {B L ι : Type} [CommRing B] [Algebra ℚ B] [AddCommGroup L]
  {H : AffineGroup ℚ B} {S : H.Torus F.rank} {D : Model K L B A ι}
  (model : IntegralHopf D S F.T) (weyl : d.WeylInput S)

def geometricOrdinary : d.OrdinaryData :=
  weyl.ordinaryData (h.longestRepresentative hc) (h.opposition hc) (h.lattice hc) model p
    h.support.positive (h.longestDense hc)

theorem geometricOrdinary_n : (h.geometricOrdinary hc model weyl).representative.n = p.n := rfl

theorem geometricOrdinary_parameters : (h.geometricOrdinary hc model weyl).parameters = p := rfl

end
end CharTwo.AffineGroup.Flag.Data.RootGroups.RootSpaces
