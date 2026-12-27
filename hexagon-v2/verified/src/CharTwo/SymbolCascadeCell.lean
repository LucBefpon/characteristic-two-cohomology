import CharTwo.SymbolCascadeSwitch
import CharTwo.SymbolNormal

/-!
# The big cell at the product of the rank-one representatives

The translation from the product of opposite unipotent radicals and
the torus to the big cell needs only interchange of the two unipotent
sets. It precedes the identification with the given longest element.
-/
namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice Symbol
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def DenseProduct (F : G.Flag) : Prop :=
  ∀ z : A, (∀ u ∈ F.U, ∀ t ∈ F.T.τ.range, ∀ v ∈ F.Uminus, (u*t*v).eval z = 0) → z = 0

namespace Data.RootGroups.RootSpaces
variable [Infinite K] [CharP K 2] {p : d.RootGroups} (h : p.RootSpaces)

include h in
theorem torus {t : G.Point K} (ht : t ∈ F.T.τ.range) : p.n * t⁻¹ * p.n ∈ F.T.τ.range := by
  obtain ⟨s,hs⟩ := MonoidHom.mem_range.mp (F.T.τ.range.inv_mem ht)
  obtain ⟨u,hu,_⟩ := p.implements s
  rw [hs,(h.support.strong p).n_inv] at hu
  exact ⟨_,hu.symm⟩

include h in
theorem dense (hd : F.DenseProduct) (z : A)
    (hz : ∀ u ∈ F.U, ∀ t ∈ F.T.τ.range, ∀ v ∈ F.U, (u⁻¹*t⁻¹*p.n*v).eval z = 0) : z = 0 := by
  have he : G.regularR p.n z = 0 := by
    apply hd
    intro u hu t ht v hv
    have hu' := hz u⁻¹ (unipotents_inv hu) t⁻¹ (F.T.τ.range.inv_mem ht) _ (h.lower hv)
    rw [inv_inv,inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel_right] at hu'
    rw [← regular_apply,G.regular_right]
    exact hu'
  have hi := congrArg (G.regularR p.n⁻¹) he
  rwa [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at hi

def cell (hd : F.DenseProduct) : BigCell d.weights where
  unit := d.unitLaws
  add := d.sumLaw
  split := d.regular_split
  up := (p.contracts h.support.positive).raises _ (regular_coefficients G)
  down := (p.contracts h.support.positive).lowers _ (regular_coefficients G)
  diagonalUp := d.sumLaw.restrict_raises G.diagonal_biaction (bi_split d.regular_split d.unitLaws)
    (fun _ => d.height_add _ _) (bi_raises d.regular_split d.unitLaws
      ((p.contracts h.support.positive).raises _ (regular_coefficients G)))
  n := p.n
  inv := (h.support.strong p).n_inv
  upper_inv _ := unipotents_inv
  opposite _ hu := by
    have he := h.upper hu
    rw [(h.support.strong p).n_inv] at he
    exact he
  torus _ := h.torus
  normalizes _ ht _ hu := F.normalize ht hu
  dense := h.dense hd

include h in
theorem dense_at (hd : F.DenseProduct) (w : d.Representative) (hn : w.n = p.n) : w.Dense := by
  intro z hz
  apply h.dense hd
  rw [hn] at hz
  exact hz

end Data.RootGroups.RootSpaces
end
end CharTwo.AffineGroup.Flag
