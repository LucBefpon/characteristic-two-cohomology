import PhaseTwo.OrbitGroundFaceSquare

/-! # Transport and naturality of the canonical sections through bigraded squares -/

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


variable (a : Bigraded X X' U U' D D' e) (z : Bigraded Y Y' V V' F F' w)
    (h : ∀ x, f' (e x) = w (f x))

include a in
theorem Bigraded.symm : Bigraded X' X U' U D' D e.symm := by
  refine ⟨⟨a.rational.backward,a.rational.forward⟩,fun m x => ?_,fun q x => ?_⟩
  · rw [← a.grade,e.apply_symm_apply]
  rw [← a.degree,e.apply_symm_apply]

include a z h in
theorem Retraction.transfer_unique {v : S' →ₗ[K] R'} (hv : RationalSection X' Y' U' V' f' v)
    (y : S) : v (w y) = e (b.lift y) := by
  have he := LinearMap.congr_fun (b.unique _ (transfer_inverse a z h v hv)) y
  exact e.symm_apply_eq.mp he

def Retraction.transfer (a : Bigraded X X' U U' D D' e) (z : Bigraded Y Y' V V' F F' w)
    (h : ∀ x, f' (e x) = w (f x)) : Retraction X' Y' U' V' D' F' f' := by
  let v := e.toAlgHom.comp (b.lift.comp w.symm.toAlgHom)
  have hv (y : S) : v (w y) = e (b.lift y) := by
    change e (b.lift (w.symm (w y))) = _
    rw [w.symm_apply_apply]
  have he (x : R') : f (e.symm x) = w.symm (f' x) := by
    apply w.injective
    rw [← h,e.apply_symm_apply,w.apply_symm_apply]
  refine ⟨transfer_strict a z h b.strict,v,
    transfer_inverse a.symm z.symm he _ b.sectionLaw,?_,?_,
    fun q => transfer_map h (a.degree q) (z.degree q) (b.onto q)⟩
  · intro p hp
    apply LinearMap.ext
    intro y
    obtain ⟨y,rfl⟩ := w.surjective y
    exact (b.transfer_unique a z h hp y).trans (hv y).symm
  intro q y
  obtain ⟨y,rfl⟩ := w.surjective y
  rw [hv,a.degree,b.degree,z.degree]

include a z h in
theorem Retraction.transfer_lift (b' : Retraction X' Y' U' V' D' F' f') (y : S) :
    b'.lift (w y) = e (b.lift y) :=
  b.transfer_unique a z h b'.sectionLaw y

end
end PhaseTwo.OrbitGroundFace
