import PhaseTwo.OrbitGroundFaceSection
import PhaseTwo.CartanEnd

/-! # The graded section is unique even as a rational linear splitting preserving height -/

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


structure RationalSection (X : G.AlgebraAction R) (Y : G.AlgebraAction S)
    (U : ℤ → Submodule K R) (V : ℤ → Submodule K S)
    (f : R →ₐ[K] S) (v : S →ₗ[K] R) : Prop where
  right : Function.RightInverse v f
  rational : Y.rep.Intertwines X.rep v
  grade : ∀ m, ∀ x ∈ V m, v x ∈ U m

structure Strict (X : G.AlgebraAction R) (Y : G.AlgebraAction S)
    (U : ℤ → Submodule K R) (V : ℤ → Submodule K S)
    (f : R →ₐ[K] S) : Prop where
  onto : Function.Surjective f
  rational : X.Equivariant Y f
  grade : ∀ m, (U m).map f.toLinearMap = V m

variable {v w : S →ₗ[K] R} (hf : Strict X Y U V f)
include hf

theorem Strict.commutant (hv : RationalSection X Y U V f v) :
    v.comp f.toLinearMap ∈ endomorphisms X U := by
  refine ⟨(Bar.FiniteGroup.intertwines_all _ _ _).mpr ?_,fun m x hx => hv.grade m (f x) ?_⟩
  · intro u x
    change X.rep.action u (v (f x)) = v (f (X.rep.action u x))
    rw [(Bar.FiniteGroup.intertwines_all _ _ _).mp hv.rational,Equivariant.on_rep hf.rational]
  rw [← hf.grade m]
  exact ⟨_,hx,rfl⟩

theorem Strict.of_commutant (hv : Function.RightInverse v f)
    (h : v.comp f.toLinearMap ∈ endomorphisms X U) : RationalSection X Y U V f v := by
  obtain ⟨he,hm⟩ := (mem_endomorphisms _ _ _).mp h
  refine ⟨hv,(Bar.FiniteGroup.intertwines_all _ _ _).mpr ?_,?_⟩
  · intro u y
    obtain ⟨x,rfl⟩ := hf.onto y
    rw [Equivariant.on_rep hf.rational]
    exact (Bar.FiniteGroup.intertwines_all _ _ _).mp he u x
  intro m y hy
  rw [← hf.grade m] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  exact hm m x hx

variable [IsGalois K E] (hc : s.Commutant (endomorphisms X U))
include hc

theorem Strict.unique (hv : RationalSection X Y U V f v)
    (hw : RationalSection X Y U V f w) : v = w :=
  section_unique hc hv.right hw.right (hf.commutant hv) (hf.commutant hw)

variable [FiniteDimensional K E] [Add I]
    (h : Cut s f P) (hm : s.Multiplicative) (hp : ∀ i ∈ P, ∀ j ∈ P, i+j ∈ P)
    (ho : ∀ i ∉ P, s.pr i 1 = 0)
include h hm hp ho

theorem Strict.section_exists : ∃ t : S →ₐ[K] R,
    RationalSection X Y U V f t.toLinearMap ∧ ∀ x, t (f x) = s.select (active s P) x := by
  obtain ⟨t,ht,he⟩ := h.section_exists hm hp ho hf.onto
  have hT : t.toLinearMap.comp f.toLinearMap = s.select (active s P) := LinearMap.ext he
  exact ⟨t,hf.of_commutant ht (hT.symm ▸ s.select_mem hc (active s P)),he⟩

theorem Strict.selected (hv : RationalSection X Y U V f v) (x : R) :
    v (f x) = s.select (active s P) x := by
  obtain ⟨t,ht,he⟩ := hf.section_exists hc h hm hp ho
  rw [hf.unique hc hv ht]
  exact he x

end
end PhaseTwo.OrbitGroundFace
