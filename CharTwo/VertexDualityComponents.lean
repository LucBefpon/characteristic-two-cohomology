import CharTwo.VertexDualityPiece

/-!
# The equivariant Ext formula on single internal components
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K A P R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing P] [Algebra K P]
    [CommRing R] [Algebra K R] [Algebra P R]
    {G : AffineGroup K A} {X : G.AlgebraAction P} {Y : G.AlgebraAction R}
    {U : IndexedAlgebra K P ℤ} {W : IndexedAlgebra K R ℤ}
    (h : Compatible X Y) (g : G.Point K) {n : ℕ} {j p : ℤ} {D s : ℕ}
    (hY : Graded W Y) (hd : G.separating)
open AffineGroup
variable {M : Type} [AddCommGroup M] [Module K M] {B : G.Representation M}

def Component (U : IndexedAlgebra K P ℤ) (hY : Graded W Y) (h : Compatible X Y)
    (B : G.Representation M) (D n s : ℕ) (j : ℤ) : Prop :=
  ∃ (Q : G.Representation (Omega W D j)) (V : G.Representation (degree U W n (j-s)))
    (e : Omega W D j ≃ₗ[K] degree U W n (j-s)),
    (∀ g z, Q.onPoints g z = hY.omegaAction D j g z) ∧
    (∀ g z, (V.onPoints g z).val = LinearMap.det (B.onPoints g) • extAction h n g z.val) ∧
    Q.TestMap V e.toLinearMap ∧ V.TestMap Q e.symm.toLinearMap

variable {h hY hd}

theorem Bridge.component (H : Bridge U hY h B hd D n s) (j : ℤ) :
    Component U hY h B D n s j := by
  obtain ⟨_,L,tl,T,tt,E,Q,V,μ,_,_,he,hq,hv,hf,_⟩ := H
  let e := E.restrictScalars K
  obtain ⟨f,hf'⟩ := restrict_equiv e he j
  have hp : ∀ g z, V.onPoints g (e z) = e (Q.onPoints g z) :=
    (Representation.intertwines_points hd _ _ _).mp
      ((Representation.intertwines_test _ _ _).mpr hf)
  have hpoint (g : G.Point K) (z : Omega W D j) :
      V.onPoints g (f z).val = (f (hY.omegaAction D j g z)).val := by
    rw [hf',hp,singleton_action g hY Q hq,hf']
  let T' := degree U W n (j-s)
  have hs : Symbol.Weights.Stable V.onPoints T' := by
    intro g z hz
    obtain ⟨x,hx⟩ := f.surjective ⟨z,hz⟩
    rw [← show (f x).val = z from congrArg Subtype.val hx,hpoint]
    exact (f _).property
  obtain ⟨V',⟨_,hv'⟩,_⟩ := Representation.restrict_points hd V T'.subtype
    T'.subtype_injective hs.restrict (fun _ _ => rfl)
  obtain ⟨Q',⟨_,hq'⟩,_⟩ := Representation.restrict_points hd Q
    (singleton W D j) singleton_injective (hY.omegaAction D j)
    (fun g => singleton_action g hY Q hq)
  have hf'' (g : G.Point K) (z : Omega W D j) :
      V'.onPoints g (f z) = f (Q'.onPoints g z) := by
    rw [hv',hq']
    exact Subtype.ext (hpoint g z)
  refine ⟨Q',V',f,fun _ _ => by rw [hq'],fun g z => ?_,
    Stage.test hd Q' V' _ hf'',Stage.test hd V' Q' _ ?_⟩
  · rw [hv']
    exact hv g z.val
  intro g z
  obtain ⟨x,rfl⟩ := f.surjective z
  change Q'.onPoints g (f.symm _) = f.symm _
  rw [hf'',LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

end
end CharTwo.Canonical.Ambient
