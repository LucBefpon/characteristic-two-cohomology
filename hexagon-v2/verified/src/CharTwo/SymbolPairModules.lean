import CharTwo.SymbolPairRepresentations
import CharTwo.SymbolPGLWeightTransfer

/-!
# Tate and cohomology modules over the actual inverse scalar twists

Use the canonical pullbacks, without choosing any splitting of a good
filtration. The degree on Ext is the shift of the endomorphisms in the
chosen resolution.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

def bar : H.H ≃ₐ[K] G.H := (H.barExt.trans i.cohomology).trans G.barExt.symm

theorem bar_apply (x : H.H) : i.bar x = i.hom.pullH x := by
  change G.barExt.symm (i.hom.pullExt (H.barExt x)) = _
  rw [i.hom.pullExt_barExt,AlgEquiv.symm_apply_apply]

theorem bar_degree (q : ℕ) (x : H.H) : i.bar x ∈ G.Hq q ↔ x ∈ H.Hq q := by
  rw [← G.barExt_mem_iff,← H.barExt_mem_iff]
  change G.barExt (G.barExt.symm (i.cohomology (H.barExt x))) ∈ _ ↔ _
  rw [AlgEquiv.apply_symm_apply,i.cohomology_degree]

abbrev extU := Untwist.equiv i.cohomology
abbrev tateU := Untwist.equiv i.tate
abbrev barU := Untwist.equiv i.bar

theorem extU_degree (q : ℕ) (x : Untwist K H.FirstExt) :
    i.extU x ∈ Untwist.sub (G.FirstExtq q) ↔ x ∈ Untwist.sub (H.FirstExtq q) :=
  i.cohomology_degree q x.val

theorem barU_degree (q : ℕ) (x : Untwist K H.H) :
    i.barU x ∈ Untwist.sub (G.Hq q) ↔ x ∈ Untwist.sub (H.Hq q) := i.bar_degree q x.val

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem tateU_order (q : ℤ) (x : Untwist K H.T) :
    i.tateU x ∈ Untwist.sub ((G.orderAt q).restrictScalars K) ↔
      x ∈ Untwist.sub ((H.orderAt q).restrictScalars K) :=
  i.tate_filtered q x.val

variable [IsAlgClosed K] (s : G.Reductive) (t : H.Reductive)

theorem ext_intertwines : i.Intertwines (G.extUntwist s.smooth).rep
    (H.extUntwist t.smooth).rep i.extU.toLinearEquiv :=
  PGL2.Transfer.commute i.hom.pullExt i.hom G.extAction H.extAction s.smooth t.smooth
    _ _ i.hom.ext_over

theorem tate_intertwines : i.Intertwines (G.tateUntwist s.smooth).rep
    (H.tateUntwist t.smooth).rep i.tateU.toLinearEquiv :=
  PGL2.Transfer.commute i.hom.pullT i.hom G.tateAction H.tateAction s.smooth t.smooth
    _ _ i.hom.tate_over

theorem bar_intertwines : i.Intertwines (G.cupUntwist s.smooth).rep
    (H.cupUntwist t.smooth).rep i.barU.toLinearEquiv := by
  have e : i.bar.toAlgHom = i.hom.pullH := AlgHom.ext i.bar_apply
  refine PGL2.Transfer.commute i.bar.toAlgHom i.hom G.cupAction H.cupAction s.smooth t.smooth
    (G.cup_factors s.smooth) (H.cup_factors t.smooth) ?_
  rw [e]
  exact i.hom.cup_over

namespace Alignment
variable {i} {F : G.Flag} {J : H.Flag} (c : i.Alignment F J) (b : F.Data) (d : J.Data)

theorem ext_weight (q : ℕ) (a : J.P) (x : Untwist K H.FirstExt) :
    i.extU x ∈ b.extWeightSpace s q (c.e a) ↔ x ∈ d.extWeightSpace t q a :=
  and_congr (i.extU_degree q x) (c.scheme_weight b d (i.ext_intertwines s t) a x)

def extWeight (q : ℕ) (a : J.P) :
    d.extWeightSpace t q a ≃ₗ[K] b.extWeightSpace s q (c.e a) :=
  i.extU.toLinearEquiv.ofSubmodules _ _ (subspace_equiv i.extU (c.ext_weight s t b d q a))

def barWeight (q : ℕ) (a : J.P) :
    d.barWeightSpace t q a ≃ₗ[K] b.barWeightSpace s q (c.e a) :=
  i.barU.toLinearEquiv.ofSubmodules _ _ (subspace_equiv i.barU (fun x =>
    and_congr (i.barU_degree q x) (c.scheme_weight b d (i.bar_intertwines s t) a x)))

def tateWeight (a : J.P) :
    d.schemeWeight (H.tateUntwist t.smooth).rep a ≃ₗ[K]
      b.schemeWeight (G.tateUntwist s.smooth).rep (c.e a) :=
  c.weightEquiv b d a (i.tate_intertwines s t)

include c

theorem ext_height (m : ℤ) (x : Untwist K H.FirstExt) :
    i.extU x ∈ b.W (G.extUntwist s.smooth).rep m ↔ x ∈ d.W (H.extUntwist t.smooth).rep m :=
  c.W b d (i.ext_intertwines s t) m x

theorem bar_height (m : ℤ) (x : Untwist K H.H) :
    i.barU x ∈ b.W (G.cupUntwist s.smooth).rep m ↔ x ∈ d.W (H.cupUntwist t.smooth).rep m :=
  c.W b d (i.bar_intertwines s t) m x

theorem tate_height (m : ℤ) (x : Untwist K H.T) :
    i.tateU x ∈ b.W (G.tateUntwist s.smooth).rep m ↔ x ∈ d.W (H.tateUntwist t.smooth).rep m :=
  c.W b d (i.tate_intertwines s t) m x

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
