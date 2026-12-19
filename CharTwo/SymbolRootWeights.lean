import CharTwo.SymbolCascadeInvolution
import CharTwo.LocalRootLimit

/-!
# Signs of roots from the weight spaces of the actual tangent action

The tangent support condition says that a nonzero adjoint character
occurs in the chosen positive system up to sign. Conjugating the
positive root vectors by the root reflections then realizes the
reflection closure used in the combinatorial argument.
-/
namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {a : F.P} {v : G.lie}

theorem Implements.adjoint {g : G.Point K} {w : Module.End ℤ F.P}
    (hg : F.Implements g w) (hv : F.T.Weight a v) : F.T.Weight (w a) (localAd g v) := by
  intro t
  obtain ⟨u,hu,he⟩ := hg t
  have ht : F.T.τ t * g = g * F.T.τ u := by
    rw [← hu,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  rw [← localAd_mul,ht,localAd_mul,hv,map_smul,he]

namespace Data
variable {d : F.Data}

/-- Every nonzero adjoint weight is one of the roots up to sign. -/
def RootSupport (d : F.Data) : Prop :=
  ∀ a : F.P, a ≠ 0 → ∀ v : G.lie, v ≠ 0 → F.T.Weight a v → a ∈ d.roots ∨ -a ∈ d.roots

theorem RootSupport.signed (h : d.RootSupport) : d.Signed := by
  intro x hx y hy
  obtain ⟨hy',v,_,hv,hv'⟩ := (d.positive y).mp hy
  obtain ⟨g,hg⟩ := d.reflection_normalizes x hx
  have hn : d.rootReflection x y ≠ 0 := by
    intro hz
    have he := congrArg (d.rootReflection x) hz
    rw [← mul_apply_eq_comp,d.reflection_involution x hx,one_apply_eq_self,map_zero] at he
    exact hy' he
  exact h _ hn _ ((localAdEquiv g).map_ne_zero_iff.mpr hv) (Implements.adjoint hg hv')

theorem RootSupport.positive [Infinite K] (h : d.RootSupport) : d.PositiveHeights :=
  h.signed.positive

theorem RootSupport.opposes (h : d.RootSupport) (e : d.Expansion) : d.Opposes :=
  h.signed.opposes e

end Data
end
end CharTwo.AffineGroup.Flag
