import TargetBridgeAffineMap
import TargetBridgeImmersion

/-! The charts used for the target are actual open immersions, with the
original sheaf on every interior open. This also compares the germ-based
chart test with the usual affine-open definition in both directions. -/
namespace TargetBridge.Chart
open TopologicalSpace PrimeSpectrum LRS Char2Atlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R Y : Type} [Field K] [CommRing R] [Algebra K R] [TopologicalSpace Y]
    {P : LRS K Y} {U V : Opens Y} (c : Chart P R U)

theorem atPrime_coord (q : PrimeSpectrum R) (r : R) :
    c.atPrime q (atCoord K q r) = c.eval (c.spec.symm q) r := by
  let x := c.spec.symm q
  let := (c.eval x).toRingHom.toAlgebra
  let : IsLocalization.AtPrime (P.stalk x.val) q.asIdeal := by
    have h : IsLocalization.AtPrime (P.stalk x.val) (c.spec x).asIdeal := c.loc x
    rwa [show c.spec x = q from c.spec.apply_symm_apply q] at h
  exact (IsLocalization.algEquiv q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal)
    (P.stalk x.val)).commutes r

theorem chart_map (q : PrimeSpectrum R) :
    (c.fromSpec (AlgHom.id K R)).map q = (c.atPrime q).symm.toAlgHom := by
  let e := c.atPrime q
  have hl : IsLocalHom e.symm.toAlgHom := by
    constructor
    intro t ht
    exact (congrArg IsUnit (e.apply_symm_apply t)).mp (ht.map e)
  refine (c.stalk_lift (AlgHom.id K R) q).unique
    ⟨(c.fromSpec _).loc q,c.from_coord _ q⟩ ⟨hl, ?_⟩
  intro r
  exact (congrArg e.symm (c.atPrime_coord q r).symm).trans (e.symm_apply_apply _)

theorem immersion : (c.fromSpec (AlgHom.id K R)).IsOpenImmersion := by
  refine ⟨U.isOpenEmbedding'.comp c.spec.symm.isOpenEmbedding,fun q => ?_⟩
  rw [c.chart_map]
  exact (c.atPrime q).symm.bijective

theorem image_open : c.immersion.image = U := by
  apply SetLike.ext
  intro y
  constructor
  · rintro ⟨q,rfl⟩
    exact c.from_mem _ q
  intro m
  exact ⟨c.spec ⟨y,m⟩,congrArg Subtype.val (c.spec.symm_apply_apply ⟨y,m⟩)⟩

def interior (i : V ≤ U) : P.obj V ≃ₐ[K]
    (Spec K R).obj (preimage (c.fromSpec (AlgHom.id K R)).cont V) :=
  c.immersion.interiorEquiv (i.trans c.image_open.ge)

theorem interior_natural {W : Opens Y} (i : V ≤ U) (j : W ≤ V) (s : P.obj V) :
    (Spec K R).res (preimage_le (c.fromSpec (AlgHom.id K R)).cont j) (c.interior i s) =
      c.interior (j.trans i) (P.res j s) :=
  (c.fromSpec (AlgHom.id K R)).natural j s

theorem interior_coord (i : V ≤ U) (r : R) :
    c.interior i (P.res i (c.coord r)) = Fractions.coord (fun p => p) K _ r := by
  let f := c.fromSpec (AlgHom.id K R)
  apply (Spec K R).ext
  intro q m
  exact (f.pull_germ q m (P.res i (c.coord r))).trans
    ((congrArg (f.map q) (P.germ_res i m _)).trans (c.from_coord _ q r))

#print axioms chart_map
#print axioms immersion
#print axioms image_open
#print axioms interior
#print axioms interior_natural
#print axioms interior_coord

end
end TargetBridge.Chart
