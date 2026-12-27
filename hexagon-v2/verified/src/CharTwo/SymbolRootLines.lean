import CharTwo.SymbolOppositeLines

/-!
# Nonzero root parameter lines in the two Borels

Under the root rank and reducedness conditions every signed root
has an additive parameter with nonzero differential in the
corresponding Borel. These parameters require no normalization
relative to the opposite line.
-/
namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice Point Polynomial
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {a : F.P}

namespace Parameter
variable (p : F.Parameter a)

def stretch (c : K) : F.Parameter a where
  u x := p.u (c*x)
  zero := by rw [mul_zero,p.zero]
  add x y := by rw [mul_add,p.add]
  regular b := by
    obtain ⟨P,hP⟩ := p.regular b
    exact ⟨P.comp (C c * X),fun x => by rw [eval_comp,eval_mul,eval_C,eval_X,hP]⟩
  scales t x := by rw [p.scales,mul_left_comm]

theorem unipotent [CharP K 2] {B : Subgroup (G.Point K)} (hp : ∀ t, p.u t ∈ B) (x : K) :
    p.u x ∈ unipotents B :=
  ⟨hp x,1,by rw [pow_one,sq,← p.add,CharTwo.add_self_eq_zero,p.zero]⟩

end Parameter

namespace Data
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

structure RootLines (d : F.Data) where
  upper : ∀ a ∈ d.roots, F.Parameter a
  lower : ∀ a ∈ d.roots, F.Parameter (-a)
  upper_ne : ∀ a ha, (upper a ha).vector ≠ 0
  lower_ne : ∀ a ha, (lower a ha).vector ≠ 0
  positive : ∀ a ha t, (upper a ha).u t ∈ F.U
  negative : ∀ a ha t, (lower a ha).u t ∈ F.Uminus

theorem RootSupport.positive_parameter (hs : d.RootSupport) (hr : d.NoDouble) (ha : a ∈ d.roots) :
    ∃ p : F.Parameter a, p.vector ≠ 0 ∧ ∀ t, p.u t ∈ F.U := by
  obtain ⟨_,v,hv,hn,hw⟩ := (d.positive _).mp ha
  obtain ⟨p,hp,hu⟩ := hs.parameter hr (positive_signed ha) F.torus_plus F.positive.1.2.1
    F.positive.1.1 hv hw
  exact ⟨p,hp.symm ▸ hn,p.unipotent hu⟩

theorem RootRank.negative_parameter (h : d.RootRank) (hr : d.NoDouble) (ha : a ∈ d.roots) :
    ∃ p : F.Parameter (-a), p.vector ≠ 0 ∧ ∀ t, p.u t ∈ F.Uminus := by
  obtain ⟨v,hv,hn,hw⟩ := h.negative_vector hr ha
  obtain ⟨p,hp,hu⟩ := h.support.parameter hr (negative_signed ha) F.torus_minus F.negative.1.2.1
    F.negative.1.1 hv hw
  exact ⟨p,hp.symm ▸ hn,p.unipotent hu⟩

def RootRank.lines (h : d.RootRank) (hr : d.NoDouble) : d.RootLines where
  upper _ ha := (h.support.positive_parameter hr ha).choose
  lower _ ha := (h.negative_parameter hr ha).choose
  upper_ne _ ha := (h.support.positive_parameter hr ha).choose_spec.1
  lower_ne _ ha := (h.negative_parameter hr ha).choose_spec.1
  positive _ ha := (h.support.positive_parameter hr ha).choose_spec.2
  negative _ ha := (h.negative_parameter hr ha).choose_spec.2

end Data
end
end CharTwo.AffineGroup.Flag
