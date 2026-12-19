import CharTwo.DerivedCharacter
import CharTwo.ActionPullback

/-!
# Weight transfer along an injective rational pullback

This auxiliary result applies when the torus of the source maps onto
the target torus on geometric points. It uses the actual inverse scalar
twists and the test-algebra interpretation of weights.
-/
namespace CharTwo.PGL2.Transfer
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice

variable {K R T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
  (p : R →ₐ[K] T) (U : Submodule K R) (V : Submodule K T)
  (hi : Function.Injective p) (he : ∀ x, p x ∈ V ↔ x ∈ U)
  (ho : ∀ y ∈ V, ∃ x, p x = y)

include he ho in
theorem image : U.map p.toLinearMap = V := by
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact (he z).mpr hz
  intro y hy
  obtain ⟨z,rfl⟩ := ho y hy
  exact ⟨z,(he z).mp hy,rfl⟩

include hi he ho in
theorem rank : Module.finrank K U = Module.finrank K V := by
  rw [←image p U V he ho]
  exact (Submodule.equivMapOfInjective p.toLinearMap hi U).finrank_eq

variable [CharP K 2]

def twist : Untwist K R →ₐ[K] Untwist K T where
  __ := (Untwist.of K T).toRingHom.comp (p.toRingHom.comp (Untwist.of K R).symm.toRingHom)
  commutes' c := congrArg (Untwist.of K T) (p.commutes (c^2))

include hi in
theorem twist_injective : Function.Injective (twist p) :=
  fun _ _ h => (Untwist.of K R).symm.injective (hi (congrArg Untwist.val h))

include he in
theorem twist_mem (z : Untwist K R) :
    twist p z ∈ Untwist.sub V ↔ z ∈ Untwist.sub U := he z.val

include ho in
theorem twist_onto (y : Untwist K T) (hy : y ∈ Untwist.sub V) : ∃ z, twist p z = y := by
  obtain ⟨z,hz⟩ := ho y.val hy
  exact ⟨Untwist.of K R z,(Untwist.of K T).symm.injective hz⟩

variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {H : AffineGroup K B} (f : G.Hom H)
  [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
  (X : G.AlgebraAction T) (Y : H.AlgebraAction R)
  (s : G.Smooth) (t : H.Smooth)
  (hx : Representation.FactorsFrobenius X.rep) (hy : Representation.FactorsFrobenius Y.rep)
  (hp : X.Over Y f p)

include hp in
theorem commute (g : G.Point K) (z : Untwist K R) :
    (X.untwist s hx).rep.onPoints g (twist p z) =
      twist p ((Y.untwist t hy).rep.onPoints (f.point g) z) := by
  have e : X.act g (p z.val) = p (Y.act (f.point g) z.val) := by
    rw [AlgebraAction.act_apply,AlgebraAction.act_apply]
    exact AlgebraAction.over_action.mp hp (Dual.ofLin G g.eval.toLinearMap) _
  have h : (X.untwist s hx).act g (twist p z) =
      twist p ((Y.untwist t hy).act (f.point g) z) := by
    rw [AlgebraAction.untwist_act,AlgebraAction.untwist_act]
    exact congrArg (Untwist.of K T) e
  rw [AlgebraAction.act_apply,AlgebraAction.act_apply] at h
  exact h

variable {F : G.Flag} {J : H.Flag} (b : F.Data) (d : J.Data) (a : F.P) (x : J.P)
  (hst : ∀ u, ∃ v, J.T.τ v = f.point (F.T.τ u))
  (hts : ∀ v, ∃ u, J.T.τ v = f.point (F.T.τ u))
  (hc : ∀ u v, J.T.τ v = f.point (F.T.τ u) → character x v = character a u)

include hp hi hst hts hc in
theorem weight (z : Untwist K R) :
    twist p z ∈ b.schemeWeight (X.untwist s hx).rep a ↔
      z ∈ d.schemeWeight (Y.untwist t hy).rep x := by
  rw [b.schemeWeight_eq,d.schemeWeight_eq,Flag.Data.weight,Flag.Data.weight,b.eig_iff,d.eig_iff]
  constructor
  · intro h v
    obtain ⟨u,e⟩ := hts v
    apply twist_injective p hi
    rw [e,←commute p f X Y s t hx hy hp,map_smul,h,hc u v e]
  intro h u
  obtain ⟨v,e⟩ := hst u
  rw [commute p f X Y s t hx hy hp,←e,h,map_smul,hc u v e]

include hp hi hst hts hc he ho in
theorem multiplicity : Module.finrank K
      (Untwist.sub U ⊓ d.schemeWeight (Y.untwist t hy).rep x : Submodule K _) =
    Module.finrank K
      (Untwist.sub V ⊓ b.schemeWeight (X.untwist s hx).rep a : Submodule K _) := by
  apply rank (twist p) _ _ (twist_injective p hi)
  · intro z
    exact and_congr (twist_mem p U V he z) (weight p hi f X Y s t hx hy hp b d a x hst hts hc z)
  intro y hy
  exact twist_onto p V ho y hy.1

end
end CharTwo.PGL2.Transfer
