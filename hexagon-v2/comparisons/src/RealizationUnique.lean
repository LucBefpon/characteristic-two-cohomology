import RealizationSimple

/-!
# Comparison of irreducibles on a fixed target

The normalized coefficient of a highest vector has a prescribed value on
the whole big cell. Two simple rational representations with the same
highest weight therefore embed with equal image into the regular module.
The resulting isomorphism intertwines the actual coactions.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data} {a : D.P} {x y : B}
  {M N : Type} [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
  {V : H.Representation M} {W : H.Representation N} {v : M} {w : N}

theorem lowerContracts (h : E.PositiveHeights) {u : H.Point L} (hu : u ∈ BigCell.lower E) :
    D.Contracts (-E.twiceRho) u := by
  have hl : BigCell.lower E ≤ D.contracting (-E.twiceRho) := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨b,hb,p,t,rfl⟩
    apply p.contracted
    simpa only [Lattice.pair,Pi.neg_apply,neg_mul_neg] using
      (show 0 < Lattice.pair b E.twiceRho from h _ hb)
  exact hl hu

variable [Infinite L]

theorem principalCoefficient (g : Geometry E) (h : Highest E V a v) :
    ∃ f : Module.Dual L M, BigCell.Principal E a (V.coeff f v) := by
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one L h.nonzero
  let s := E.split V
  refine ⟨ℓ.comp (s.proj a),fun u hu t r hr => ?_⟩
  have ht := (lowerContracts g.support.positive hu).strict E s
    (rational_coefficients V) h.weight a le_rfl
  rw [map_sub,s.proj_same h.weight,sub_eq_zero] at ht
  rw [← H.regular_apply,V.regular_coeff,map_mul,mul_apply_eq_comp,h.fixed g.support.positive hr,
    map_mul,mul_apply_eq_comp,(E.eig_iff V).mp h.weight,map_smul,map_smul,
    LinearMap.comp_apply,ht,hℓ,smul_eq_mul,mul_one]

omit [Infinite L] in
theorem cyclicRange (hs : SimpleAction V.onPoints) (hn : v ≠ 0)
    (f : M →ₗ[L] B) (he : ∀ u z, f (V.onPoints u z) = H.regularR u (f z)) :
    f.range = BigCell.cyclic H (f v) := by
  have h : (BigCell.cyclic H (f v)).comap f = ⊤ := by
    apply hs.span hn
    intro u
    rw [Submodule.mem_comap,he]
    exact Submodule.subset_span ⟨u,rfl⟩
  refine le_antisymm ?_ (spanInside ?_ (LinearMap.mem_range_self _ _))
  · rintro _ ⟨z,rfl⟩
    exact Submodule.mem_comap.mp ((Submodule.eq_top_iff'.mp h) z)
  rintro u _ ⟨z,rfl⟩
  exact ⟨_,he u z⟩

theorem principalEmbedding (g : Geometry E) (h : Highest E V a v)
    (hs : SimpleAction V.onPoints) :
    ∃ f : M →ₗ[L] B, Function.Injective f ∧ BigCell.Principal E a (f v) ∧
      (∀ u z, f (V.onPoints u z) = H.regularR u (f z)) ∧
      f.range = BigCell.cyclic H (f v) := by
  obtain ⟨ℓ,hℓ⟩ := principalCoefficient g h
  let f := V.coeff ℓ
  have he : ∀ u z, f (V.onPoints u z) = H.regularR u (f z) :=
    fun u z => V.coeff_right ℓ z (fun _ _ eq => g.separating (congrFun eq)) u
  refine ⟨f,?_,hℓ,he,cyclicRange hs h.nonzero f he⟩
  apply LinearMap.ker_eq_bot.mp
  by_contra hn
  have ht := hs (LinearMap.ker f) (by
    intro u z hz
    rw [LinearMap.mem_ker,he,LinearMap.mem_ker.mp hz,map_zero]) hn
  have hz : f v = 0 := LinearMap.mem_ker.mp (Submodule.eq_top_iff'.mp ht _)
  exact one_ne_zero (hℓ.one.symm.trans (by rw [show V.coeff ℓ v = 0 from hz,map_zero]))

variable [Algebra.FiniteType L B] [IsDomain B]

theorem principalUnique (g : Geometry E) (hx : BigCell.Principal E a x)
    (hy : BigCell.Principal E a y) : x = y := by
  apply sub_eq_zero.mp
  apply BigCell.dense g
  intro u hu t r hr
  rw [map_sub,hx _ hu _ _ hr,hy _ hu _ _ hr,sub_self]

omit [Algebra.FiniteType L B] [IsDomain B] in
/-- Simplicity and a highest vector force finite dimensionality even
if the original representation had no finiteness annotation. -/
theorem finiteOfHighest (g : Geometry E) (h : Highest E V a v)
    (hs : SimpleAction V.onPoints) : Module.Finite L M := by
  obtain ⟨f,hi,_,_,hr⟩ := principalEmbedding g h hs
  let := BigCell.finite g.separating (f v)
  let u := (LinearEquiv.ofInjective f hi).trans (LinearEquiv.ofEq _ _ hr)
  exact Module.Finite.of_injective u.toLinearMap u.injective

/-- The equivalence is unique after fixing the image of the chosen
highest vector. Intertwining is an equality of rational coactions. -/
theorem uniqueIntertwiner (g : Geometry E) (hv : Highest E V a v) (hs : SimpleAction V.onPoints)
    (hw : Highest E W a w) (ht : SimpleAction W.onPoints) :
    ∃! u : M ≃ₗ[L] N, V.Intertwines W u.toLinearMap ∧ u v = w := by
  obtain ⟨f,hf,hx,he,hr⟩ := principalEmbedding g hv hs
  obtain ⟨k,hk,hy,hd,hr'⟩ := principalEmbedding g hw ht
  have h := principalUnique g hx hy
  have eq : f.range = k.range := by rw [hr,hr',h]
  let p := (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ eq)
  let q := LinearEquiv.ofInjective k hk
  let u := p.trans q.symm
  have hu (z : M) : k (u z) = f z :=
    congrArg (fun y : k.range => (y : B)) (q.apply_symm_apply (p z))
  have h1 (b : H.Point L) (z : M) : W.onPoints b (u z) = u (V.onPoints b z) := by
    apply hk
    rw [hd,hu,hu,he]
  have h2 : u v = w := hk ((hu v).trans h)
  refine ⟨u,⟨(Representation.intertwines_points g.separating _ _ _).mpr h1,h2⟩,?_⟩
  rintro t ⟨h3,h4⟩
  have h5 := (Representation.intertwines_points g.separating _ _ _).mp h3
  have h6 : LinearMap.ker (t.toLinearMap - u.toLinearMap) = ⊤ := by
    apply hs.span hv.nonzero
    intro b
    rw [LinearMap.mem_ker,LinearMap.sub_apply,← h5]
    change W.onPoints b (t v) - u (V.onPoints b v) = 0
    rw [← h1,h2,h4,sub_self]
  exact LinearEquiv.toLinearMap_injective (sub_eq_zero.mp (LinearMap.ker_eq_top.mp h6))

#print axioms uniqueIntertwiner
#print axioms finiteOfHighest

end PhaseTwo.Manuscript.Forms.Realization
