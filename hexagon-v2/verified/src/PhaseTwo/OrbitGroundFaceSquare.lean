import PhaseTwo.OrbitGroundFaceRetraction
import PhaseTwo.OrbitFieldAction

/-! # Bigraded isomorphisms and commutative squares of graded restrictions -/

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
variable {R' S' : Type} [CommRing R'] [Algebra K R'] [CommRing S'] [Algebra K S']
    {X' : G.AlgebraAction R'} {Y' : G.AlgebraAction S'}
    {U' : ℤ → Submodule K R'} {V' : ℤ → Submodule K S'}
    {D' : ℕ → Submodule K R'} {F' : ℕ → Submodule K S'}
    {f' : R' →ₐ[K] S'} {e : R ≃ₐ[K] R'} {w : S ≃ₐ[K] S'}


structure Bigraded (X : G.AlgebraAction R) (Y : G.AlgebraAction S)
    (U : ℤ → Submodule K R) (V : ℤ → Submodule K S)
    (D : ℕ → Submodule K R) (F : ℕ → Submodule K S) (e : R ≃ₐ[K] S) : Prop where
  rational : RationalIso X Y e
  grade : ∀ m x, e x ∈ V m ↔ x ∈ U m
  degree : ∀ q x, e x ∈ F q ↔ x ∈ D q

theorem Bigraded.refl (X : G.AlgebraAction R) (U : ℤ → Submodule K R)
    (D : ℕ → Submodule K R) : Bigraded X X U U D D (AlgEquiv.refl : R ≃ₐ[K] R) :=
  ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

variable (a : Bigraded X X' U U' D D' e) (z : Bigraded Y Y' V V' F F' w)
    (h : ∀ x, f' (e x) = w (f x))

include h in
theorem transfer_map {P : Submodule K R} {Q : Submodule K S} {P' : Submodule K R'}
    {Q' : Submodule K S'} (he : ∀ x, e x ∈ P' ↔ x ∈ P) (hw : ∀ y, w y ∈ Q' ↔ y ∈ Q)
    (hm : P.map f.toLinearMap = Q) : P'.map f'.toLinearMap = Q' := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective x
    change f' (e x) ∈ Q'
    rw [h,hw,← hm]
    exact ⟨_,(he _).mp hx,rfl⟩
  intro y hy
  obtain ⟨y,rfl⟩ := w.surjective y
  rw [hw,← hm] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨_,(he x).mpr hx,h x⟩

include a z h

theorem transfer_strict (hf : Strict X Y U V f) : Strict X' Y' U' V' f' := by
  refine ⟨?_,equivariant_action.mpr ?_,
    fun m => transfer_map h (a.grade m) (z.grade m) (hf.grade m)⟩
  · intro y
    obtain ⟨y,rfl⟩ := w.surjective y
    obtain ⟨x,rfl⟩ := hf.onto y
    exact ⟨e x,h x⟩
  intro u x
  obtain ⟨x,rfl⟩ := e.surjective x
  have rx (t : R) : X'.rep.action u (e t) = e (X.rep.action u t) :=
    Equivariant.on_rep a.rational.forward u t
  have ry (t : S) : Y'.rep.action u (w t) = w (Y.rep.action u t) :=
    Equivariant.on_rep z.rational.forward u t
  rw [rx,h,h,ry,Equivariant.on_rep hf.rational]

theorem transfer_inverse (v : S' →ₗ[K] R') (hv : RationalSection X' Y' U' V' f' v) :
    RationalSection X Y U V f (e.symm.toLinearMap.comp (v.comp w.toLinearMap)) := by
  refine ⟨?_,(Bar.FiniteGroup.intertwines_all _ _ _).mpr ?_,?_⟩
  · intro y
    apply w.injective
    change w (f (e.symm (v (w y)))) = w y
    rw [← h,e.apply_symm_apply,hv.right]
  · intro u y
    change X.rep.action u (e.symm (v (w y))) = e.symm (v (w (Y.rep.action u y)))
    have rx (t : R') : X.rep.action u (e.symm t) = e.symm (X'.rep.action u t) :=
      Equivariant.on_rep a.rational.backward u t
    have ry (t : S) : Y'.rep.action u (w t) = w (Y.rep.action u t) :=
      Equivariant.on_rep z.rational.forward u t
    rw [rx,(Bar.FiniteGroup.intertwines_all _ _ _).mp hv.rational,ry]
  intro m y hy
  apply (a.grade m _).mp
  change e (e.symm (v (w y))) ∈ U' m
  rw [e.apply_symm_apply]
  exact hv.grade m _ ((z.grade m y).mpr hy)

end
end PhaseTwo.OrbitGroundFace
