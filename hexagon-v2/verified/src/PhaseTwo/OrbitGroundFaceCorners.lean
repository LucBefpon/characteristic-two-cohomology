import PhaseTwo.OrbitGroundFaceRetraction
import PhaseTwo.CartanCanonical

/-! # Endomorphisms of a graded equivariant retract -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo GaloisAction GaloisBlock
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K E R S I : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : System K E R I} {f : R →ₐ[K] S} {P : Set I}
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction WeightBlock
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S}
    {U : ℤ → Submodule K R} {V : ℤ → Submodule K S}
variable {D : ℕ → Submodule K R} {F : ℕ → Submodule K S}
    (b : Retraction X Y U V D F f)


namespace Retraction

def upEnd (T : Module.End K S) : Module.End K R :=
  b.lift.toLinearMap.comp (T.comp f.toLinearMap)

def downEnd (T : Module.End K R) : Module.End K S :=
  f.toLinearMap.comp (T.comp b.lift.toLinearMap)

theorem up_apply (T : Module.End K S) (x : R) :
    b.upEnd T x = b.lift (T (f x)) := rfl

theorem down_apply (T : Module.End K R) (x : S) :
    b.downEnd T x = f (T (b.lift x)) := rfl

theorem up_zero : b.upEnd 0 = 0 :=
  LinearMap.ext fun _ => map_zero b.lift

theorem down_zero : b.downEnd 0 = 0 :=
  LinearMap.ext fun _ => map_zero f

theorem up_comp (T W : Module.End K S) :
    b.upEnd (T.comp W) = (b.upEnd T).comp (b.upEnd W) := by
  ext x
  rw [LinearMap.comp_apply,up_apply,up_apply,up_apply,LinearMap.comp_apply,b.right]

theorem down_up (T : Module.End K S) : b.downEnd (b.upEnd T) = T := by
  ext x
  rw [down_apply,up_apply,b.right,b.right]

theorem up_inj : Function.Injective b.upEnd :=
  Function.LeftInverse.injective (g := b.downEnd) b.down_up

theorem up_mem {T : Module.End K S} (h : T ∈ endomorphisms Y V) :
    b.upEnd T ∈ endomorphisms X U := by
  obtain ⟨ht,hv⟩ := (mem_endomorphisms _ _ _).mp h
  refine ⟨(Bar.FiniteGroup.intertwines_all _ _ _).mpr ?_,?_⟩
  · intro v x
    rw [up_apply,up_apply,Equivariant.on_rep b.equivariant,
      (Bar.FiniteGroup.intertwines_all _ _ _).mp ht,Equivariant.on_rep b.strict.rational]
  intro m x hx
  apply (b.grade m _).mpr
  apply hv
  rw [← b.strict.grade m]
  exact ⟨_,hx,rfl⟩

theorem down_mem {T : Module.End K R} (h : T ∈ endomorphisms X U) :
    b.downEnd T ∈ endomorphisms Y V := by
  obtain ⟨ht,hu⟩ := (mem_endomorphisms _ _ _).mp h
  refine ⟨(Bar.FiniteGroup.intertwines_all _ _ _).mpr ?_,?_⟩
  · intro v x
    rw [down_apply,down_apply,Equivariant.on_rep b.strict.rational,
      (Bar.FiniteGroup.intertwines_all _ _ _).mp ht,Equivariant.on_rep b.equivariant]
  intro m x hx
  rw [← b.strict.grade m]
  exact ⟨_,hu _ _ ((b.grade m x).mpr hx),rfl⟩

variable (c : Canonical X U D)
include c

theorem lift_commute {T : Module.End K R} (h : T ∈ endomorphisms X U) (x : R) :
    b.lift (f (T x)) = T (b.lift (f x)) :=
  LinearMap.congr_fun (c.commutes _ (b.strict.commutant b.sectionLaw) _ h) x

theorem down_map {T : Module.End K R} (h : T ∈ endomorphisms X U) (x : R) :
    b.downEnd T (f x) = f (T x) := by
  rw [down_apply,← b.lift_commute c h,b.right]

theorem down_comp {T : Module.End K R} (h : T ∈ endomorphisms X U) (W : Module.End K R) :
    b.downEnd (T.comp W) = (b.downEnd T).comp (b.downEnd W) := by
  ext x
  rw [LinearMap.comp_apply,down_apply,down_apply b W,LinearMap.comp_apply,b.down_map c h]

theorem up_down {T : Module.End K R} (h : T ∈ endomorphisms X U) :
    b.upEnd (b.downEnd T) = T.comp (b.lift.toLinearMap.comp f.toLinearMap) := by
  ext x
  rw [up_apply,b.down_map c h,b.lift_commute c h]
  rfl

end Retraction

end
end PhaseTwo.OrbitGroundFace
