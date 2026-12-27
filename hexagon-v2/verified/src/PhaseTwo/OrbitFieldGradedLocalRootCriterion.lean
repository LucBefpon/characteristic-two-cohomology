import PhaseTwo.OrbitFieldGradedLocalRootPair
import PhaseTwo.OrbitFieldGradedLocalIntegration
import PhaseTwo.OrbitFieldChainBase

/-! # Extending either orbit map to an entire unnormalized closure -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair LineField OrbitField _root_.PhaseTwo.Span
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (f : Forms red I J x)

variable {u u' : (G.Involutions ⧸ J) →ₐ[K] G.Cone ⧸ I}
    {v v' : (G.Cone ⧸ I) →ₐ[K] G.Involutions ⧸ J}

def Exponential (red : G.Reductive)
    (u : (G.Involutions ⧸ J) →ₐ[K] G.Cone ⧸ I) : Prop :=
  Paired red (Ideal.Quotient.mkₐ K I) (u.comp (Ideal.Quotient.mkₐ K J))

def Logarithm (red : G.Reductive)
    (v : (G.Cone ⧸ I) →ₐ[K] G.Involutions ⧸ J) : Prop :=
  Paired red (v.comp (Ideal.Quotient.mkₐ K I)) (Ideal.Quotient.mkₐ K J)

theorem Exponential.unique (hu : Exponential red u) (hu' : Exponential red u')
    (hi : I.IsPrime) : u = u' := by
  let : IsDomain (G.Cone ⧸ I) := Ideal.Quotient.isDomain _
  apply AlgHom.ext
  intro b
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K J b
  exact DFunLike.congr_fun (Paired.right hu hu') b

theorem Logarithm.unique (hv : Logarithm red v) (hv' : Logarithm red v')
    (hj : J.IsPrime) : v = v' := by
  let : IsDomain (G.Involutions ⧸ J) := Ideal.Quotient.isDomain _
  apply AlgHom.ext
  intro a
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
  exact DFunLike.congr_fun (Paired.left hv hv') a

include f

theorem exponential_iff :
    (∃! u : (G.Involutions ⧸ J) →ₐ[K] G.Cone ⧸ I, Exponential red u) ↔
    ∀ b : G.Involutions, ∃ c : G.Cone ⧸ I, c^2 = Ideal.Quotient.mk I (forward red b) := by
  let := f.cone.prime
  let : IsDomain (G.Cone ⧸ I) := Ideal.Quotient.isDomain _
  constructor
  · rintro ⟨u,hu,_⟩ b
    exact ⟨_,(Paired.forward_eq hu b).symm⟩
  intro h
  obtain ⟨g,hg,_⟩ := (group_exists red (Ideal.Quotient.mkₐ K I)).mpr h
  have hz : ∀ b ∈ J, g b = 0 := fun b hb => IsNilpotent.eq_zero ⟨2,
    (hg.forward_eq b).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ((f.forward_mem b).mpr hb))⟩
  let u := Ideal.Quotient.liftₐ J g hz
  exact ⟨u,hg,fun _ hv => hv.unique hg f.cone.prime⟩

theorem logarithm_iff :
    (∃! v : (G.Cone ⧸ I) →ₐ[K] G.Involutions ⧸ J, Logarithm red v) ↔
    ∀ a : G.Cone, ∃ c : G.Involutions ⧸ J, c^2 = Ideal.Quotient.mk J (backward red a) := by
  let := f.group.prime
  let : IsDomain (G.Involutions ⧸ J) := Ideal.Quotient.isDomain _
  constructor
  · rintro ⟨v,hv,_⟩ a
    exact ⟨_,(Paired.backward_eq hv a).symm⟩
  intro h
  obtain ⟨g,hg,_⟩ := (cone_exists red (Ideal.Quotient.mkₐ K J)).mpr h
  have hz : ∀ a ∈ I, g a = 0 := fun a ha => IsNilpotent.eq_zero ⟨2,
    (hg.backward_eq a).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ((f.backward_mem a).mpr ha))⟩
  let v := Ideal.Quotient.liftₐ I g hz
  exact ⟨v,hg,fun _ hu => hu.unique hg f.group.prime⟩

theorem forward_relative (b : G.Involutions) :
    Ideal.Quotient.mk I (forward red b) ∈ squares K (G.Cone ⧸ I) ↔
      ∃ c : G.Cone ⧸ I, c^2 = Ideal.Quotient.mk I (forward red b) := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (OrbitFieldChain.squares_iff (L := L) _).mp h
    exact root_forward f b hz
  rintro ⟨c,hc⟩
  rw [← hc]
  exact sq_mem K _

theorem backward_relative (a : G.Cone) :
    Ideal.Quotient.mk J (backward red a) ∈ squares K (G.Involutions ⧸ J) ↔
      ∃ c : G.Involutions ⧸ J, c^2 = Ideal.Quotient.mk J (backward red a) := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (OrbitFieldChain.squares_iff (L := L) _).mp h
    exact root_backward f a hz
  rintro ⟨c,hc⟩
  rw [← hc]
  exact sq_mem K _

end
end PhaseTwo.OrbitFieldGradedLocal
