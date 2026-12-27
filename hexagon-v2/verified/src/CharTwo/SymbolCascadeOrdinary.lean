import CharTwo.SymbolCascadeLongest
import CharTwo.SymbolWeylInput
import CharTwo.CascadeCurve

/-!
# Ordinary data from root spaces and generic modules

The root character, coroot and longest choices are those of the
original flag. Only the ordinary torus and unipotent generation of
the two Borels is used to pass from the two unipotent sets to the
full Borel identity.
-/
namespace CharTwo.AffineGroup.Flag
open Symbol Symbol.Integral
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- Pointwise torus and unipotent generation of each Borel. -/
structure Generated (F : G.Flag) : Prop where
  upper : F.plus ≤ Subgroup.closure ((F.T.τ.range : Set (G.Point K)) ∪ F.U)
  lower : F.minus ≤ Subgroup.closure ((F.T.τ.range : Set (G.Point K)) ∪ F.Uminus)

namespace Data.RootGroups.RootSpaces
variable [Infinite K] [CharP K 2] {p : d.RootGroups} (h : p.RootSpaces) (gen : F.Generated)
  (hd : F.DenseProduct)
include h gen

theorem opposite (g : G.Point K) : g ∈ F.plus ↔ p.n⁻¹*g*p.n ∈ F.minus := by
  have ht (z : G.Point K) (hz : z ∈ F.T.τ.range) : p.n⁻¹*z*p.n ∈ F.T.τ.range := by
    obtain ⟨u,rfl⟩ := MonoidHom.mem_range.mp hz
    obtain ⟨v,hv,_⟩ := p.implements u
    exact ⟨v,hv.symm⟩
  let w := (MulAut.conj p.n⁻¹).toMonoidHom
  have hw (x : G.Point K) : w x = p.n⁻¹*x*p.n := by
    change p.n⁻¹ * x * p.n⁻¹⁻¹ = _
    rw [inv_inv]
  have hu : F.plus ≤ F.minus.comap w := by
    apply gen.upper.trans
    apply (Subgroup.closure_le _).mpr
    intro x hx
    change w x ∈ F.minus
    rw [hw]
    rcases hx with hx|hx
    · exact F.torus_minus (ht _ hx)
    · exact (h.upper hx).1
  have hl : F.minus ≤ F.plus.comap w := by
    apply gen.lower.trans
    apply (Subgroup.closure_le _).mpr
    intro x hx
    change w x ∈ F.plus
    rw [hw]
    rcases hx with hx|hx
    · exact F.torus_plus (ht _ hx)
    · exact (h.lower hx).1
  constructor
  · intro hg
    rw [← hw]
    exact hu hg
  · intro hg
    have he : w (p.n⁻¹*g*p.n) ∈ F.plus := hl hg
    have hn : p.n*p.n = 1 := by simpa only [(h.support.strong p).n_inv] using inv_mul_cancel p.n
    rw [hw,(h.support.strong p).n_inv,← mul_assoc,← mul_assoc,hn,one_mul,mul_assoc,hn,mul_one] at he
    exact he

variable {B L ι : Type} [CommRing B] [Algebra ℚ B] [AddCommGroup L]
  {H : AffineGroup ℚ B} {S : H.Torus F.rank} {D : Model K L B A ι}
  (model : IntegralHopf D S F.T) (weyl : d.WeylInput S)
  [Algebra.FiniteType K A]

def representative : d.Representative :=
  (h.support.strong p).representative (h.opposite gen)
    (h.implements hd (fun _ hi => weyl.induced_ne hi))

def ordinary : d.OrdinaryData :=
  let w := h.representative gen hd weyl
  let e := h.expansion hd (fun _ hi => weyl.induced_ne hi)
  weyl.ordinaryData w (h.support.opposes e) e model p h.support.positive
    (h.dense_at hd w rfl)

theorem ordinary_n : (h.ordinary gen hd model weyl).representative.n = p.n := rfl

theorem ordinary_parameters : (h.ordinary gen hd model weyl).parameters = p := rfl

end Data.RootGroups.RootSpaces
end
end CharTwo.AffineGroup.Flag
