import CharTwo.SymbolPGLWeightTransfer
import CharTwo.RationalPullback

/-!
# Scheme weight spaces of actual self-Ext under restriction
-/
namespace CharTwo.PGL2.Transfer
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice
variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [Algebra.FiniteType K A] [Algebra.FiniteType K B]
  {G : AffineGroup K A} {H : AffineGroup K B}
  (f : G.Hom H) (s : G.Reductive) (t : H.Reductive)
  (hi : Function.Injective f.pullExt)
  {F : G.Flag} {J : H.Flag} (b : F.Data) (d : J.Data) (a : F.P) (x : J.P)
  (hst : ∀ u, ∃ v, J.T.τ v = f.point (F.T.τ u))
  (hts : ∀ v, ∃ u, J.T.τ v = f.point (F.T.τ u))
  (hc : ∀ u v, J.T.τ v = f.point (F.T.τ u) → character x v = character a u)
  (n : ℕ) (he : ∀ y, f.pullExt y ∈ G.FirstExtq n ↔ y ∈ H.FirstExtq n)
  (ho : ∀ y ∈ G.FirstExtq n, ∃ z, f.pullExt z = y)

include hi hst hts hc he ho in
theorem derived :
    Module.finrank K (d.extWeightSpace t n x) = Module.finrank K (b.extWeightSpace s n a) :=
  multiplicity f.pullExt (H.FirstExtq n) (G.FirstExtq n) hi he ho f G.extAction H.extAction
    s.smooth t.smooth
    ((G.extAction.frobenius_factor_iff s.smooth).mpr (G.extAction_frobenius s.smooth))
    ((H.extAction.frobenius_factor_iff t.smooth).mpr (H.extAction_frobenius t.smooth))
    f.ext_over b d a x hst hts hc

include hi hst hts hc he in
theorem derived_iff (z : Untwist K H.FirstExt) :
    twist f.pullExt z ∈ b.extWeightSpace s n a ↔ z ∈ d.extWeightSpace t n x :=
  and_congr (twist_mem f.pullExt (H.FirstExtq n) (G.FirstExtq n) he z)
    (weight f.pullExt hi f G.extAction H.extAction s.smooth t.smooth
      ((G.extAction.frobenius_factor_iff s.smooth).mpr (G.extAction_frobenius s.smooth))
      ((H.extAction.frobenius_factor_iff t.smooth).mpr (H.extAction_frobenius t.smooth))
      f.ext_over b d a x hst hts hc z)

end
end CharTwo.PGL2.Transfer
