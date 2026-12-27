import PhaseTwo.OrbitGroundFaceSupport

/-! # Canonical rational algebra sections and their two gradings -/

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


structure Retraction (X : G.AlgebraAction R) (Y : G.AlgebraAction S)
    (U : ℤ → Submodule K R) (V : ℤ → Submodule K S)
    (D : ℕ → Submodule K R) (F : ℕ → Submodule K S) (f : R →ₐ[K] S) where
  strict : Strict X Y U V f
  lift : S →ₐ[K] R
  sectionLaw : RationalSection X Y U V f lift.toLinearMap
  unique : ∀ v, RationalSection X Y U V f v → v = lift.toLinearMap
  degree : ∀ q y, lift y ∈ D q ↔ y ∈ F q
  onto : ∀ q, (D q).map f.toLinearMap = F q

variable {D : ℕ → Submodule K R} {F : ℕ → Submodule K S}
    (b : Retraction X Y U V D F f)

theorem Retraction.right (y : S) : f (b.lift y) = y := b.sectionLaw.right y

theorem Retraction.equivariant : Y.Equivariant X b.lift :=
  equivariant_action.mpr ((Bar.FiniteGroup.intertwines_all _ _ _).mp b.sectionLaw.rational)

theorem Retraction.grade (m : ℤ) (y : S) : b.lift y ∈ U m ↔ y ∈ V m := by
  refine ⟨fun h => ?_,b.sectionLaw.grade m y⟩
  rw [← b.strict.grade]
  exact ⟨_,h,b.right y⟩

include b in
theorem Retraction.joint (m : ℤ) (q : ℕ) :
    (U m ⊓ D q).map f.toLinearMap = V m ⊓ F q := by
  apply le_antisymm
  · rw [← b.strict.grade,← b.onto]
    exact le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)
  intro y hy
  exact ⟨_,⟨(b.grade m y).mpr hy.1,(b.degree q y).mpr hy.2⟩,b.right y⟩

instance retraction_unique : Subsingleton (Retraction X Y U V D F f) where
  allEq a b := by
    have he : a.lift = b.lift :=
      AlgHom.ext fun x => LinearMap.congr_fun (b.unique _ a.sectionLaw) x
    cases a
    cases b
    cases he
    rfl

variable [FiniteDimensional K E] [IsGalois K E] [Add I]
    {d : I → ℕ} (h : Supports s f P F d) (hc : s.Commutant (endomorphisms X U))
    (hm : s.Multiplicative)
include h hc hm

theorem Supports.retract (hf : Strict X Y U V f) (hd : s.Grade D d) :
    Nonempty (Retraction X Y U V D F f) := by
  obtain ⟨v,hv,he⟩ := hf.section_exists hc h.cut hm h.add h.one
  refine ⟨⟨hf,v,hv,fun _ ht => hf.unique hc ht hv,?_,fun q => h.degrees hd q hf.onto⟩⟩
  intro q y
  obtain ⟨x,rfl⟩ := hf.onto y
  rw [he,← h.degree_select hd]

theorem Retraction.select (x : R) :
    b.lift (f x) = s.select (active s P) x :=
  b.strict.selected hc h.cut hm h.add h.one b.sectionLaw x

end
end PhaseTwo.OrbitGroundFace
