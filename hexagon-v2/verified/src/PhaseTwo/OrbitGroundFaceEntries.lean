import PhaseTwo.OrbitGroundFaceLabels
import PhaseTwo.GaloisCommutant

/-! # The entries of a quotient endomorphism on the surviving orbits -/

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
variable [FiniteDimensional K E] [IsGalois K E]
    (hc : s.Commutant (endomorphisms X U))
    (sel : ∀ x, b.lift (f x) = s.select (active s P) x)


namespace Retraction
def upMember (T : endomorphisms Y V) : endomorphisms X U :=
  ⟨b.upEnd T.val,b.up_mem T.property⟩

def downMember (T : endomorphisms X U) : endomorphisms Y V :=
  ⟨b.downEnd T.val,b.down_mem T.property⟩

theorem upMember_add (T W : endomorphisms Y V) :
    b.upMember (T + W) = b.upMember T + b.upMember W := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact map_add b.lift (T.val (f x)) (W.val (f x))

theorem upMember_mul (T W : endomorphisms Y V) :
    b.upMember (T * W) = b.upMember T * b.upMember W :=
  Subtype.ext (b.up_comp T.val W.val)

include sel in
theorem lift_selected (a : active s P) (x : R) :
    b.lift (f (s.projection a.val x)) = s.projection a.val x :=
  (sel _).trans (Cut.selected a.property (show s.projection a.val x ∈ s.piece a.val from
    ⟨x,rfl⟩))

include sel in
theorem upMember_scalar (a : active s P) (r : K) :
    s.fieldEquiv hc (b.upMember (algebraMap K _ r)) a.val = algebraMap K _ r := by
  have he : s.fieldEquiv hc (algebraMap K _ r) a.val = algebraMap K _ r :=
    congrFun ((s.fieldEquiv hc).commutes r) a.val
  rw [← he,s.fieldEquiv_eq_iff]
  apply LinearMap.ext
  intro x
  change b.lift (r • f (s.projection a.val x)) = r • s.projection a.val x
  rw [map_smul,b.lift_selected sel a]

def entries (hc : s.Commutant (endomorphisms X U))
    (sel : ∀ x, b.lift (f x) = s.select (active s P) x) :
    endomorphisms Y V →ₐ[K] (∀ a : active s P, s.field (s.choose a.val)) where
  toFun T a := s.fieldEquiv hc (b.upMember T) a.val
  map_zero' := by
    funext a
    exact (congrArg (fun z => s.fieldEquiv hc z a.val)
      (show b.upMember 0 = 0 from Subtype.ext b.up_zero)).trans
        (congrFun (map_zero (s.fieldEquiv hc)) a.val)
  map_one' := by
    funext a
    have h := b.upMember_scalar hc sel a 1
    rw [map_one,map_one] at h
    exact h
  map_add' T W := by
    funext a
    rw [b.upMember_add,map_add]
    rfl
  map_mul' T W := by
    funext a
    rw [b.upMember_mul,map_mul]
    rfl
  commutes' r := funext fun a => b.upMember_scalar hc sel a r

theorem entries_apply (T : endomorphisms Y V) (a : active s P) :
    b.entries hc sel T a = s.fieldEquiv hc (b.upMember T) a.val := rfl

end Retraction

end
end PhaseTwo.OrbitGroundFace
