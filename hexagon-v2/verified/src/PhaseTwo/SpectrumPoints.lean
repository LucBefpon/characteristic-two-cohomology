import PhaseTwo.SpectrumProducts
import PhaseTwo.CAlgebra

/-!
# Marked points on invariant spectra

A rational point of either spectrum lifts to a unique point of the
ordinary closure. The restricted splitting identifies the two marks
over any pair related by the exponential correspondence.
-/
namespace PhaseTwo.Spectrum
open _root_.PhaseTwo.Interval CharTwo.Extension.OrbitGeometry
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}


variable {v : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {k : GroupCoord red x →ₐ[K] K}
variable {x₀ : Null G} {c : GroupCoord red x →ₐ[K] K} {y₀ : G.Point K}
    {v₀ : F.P ≃ₗ[ℤ] F.P} {k₀ : GroupCoord red x₀ →ₐ[K] K}
variable {Lx : Coord x.property →ₐ[K] K} {a : F.P} {p : d.RootGroups}
open CharTwo.Lattice
variable {r : ℕ} {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hr : Function.Surjective τ}
open CharTwo.Extension.TangentAndRees
variable {q : B →ₐ[K] K}

theorem mark_bijective {S : Subalgebra K B}
    (hs : Local.Squares S.val.toRingHom) :
    Function.Bijective (fun x : B →ₐ[K] K => x.comp S.val) := by
  constructor
  · intro x y he
    ext b
    apply frobenius_inj K 2
    obtain ⟨s,hs'⟩ := hs b
    change S.val s = b ^ 2 at hs'
    change (x b) ^ 2 = (y b) ^ 2
    rw [← map_pow,← map_pow,← hs']
    exact DFunLike.congr_fun he s
  intro p
  have : Nontrivial B := by
    refine ⟨0,1,fun h => zero_ne_one (α := K) ?_⟩
    rw [← p.map_zero,← p.map_one]
    exact congrArg p (Subtype.ext h)
  have : CharP B 2 := (Algebra.charP_iff K B 2).mp inferInstance
  let F := (frobenius B 2).codRestrict S fun b => by
    obtain ⟨s,hs'⟩ := hs b
    exact (show b ^ 2 ∈ S from (show (s : B) = b ^ 2 from hs') ▸ s.property)
  let e := frobeniusEquiv K 2
  let x := e.symm.toRingHom.comp (p.toRingHom.comp F)
  have hx (s : S) : x (S.val s) = p s := by
    change e.symm (p (F (S.val s))) = p s
    rw [show F (S.val s) = s ^ 2 from Subtype.ext rfl, map_pow]
    exact e.symm_apply_apply (p s)
  refine ⟨⟨x, fun a => ?_⟩, AlgHom.ext hx⟩
  change x (algebraMap K B a) = _
  rw [← S.val.commutes, hx,p.commutes]

theorem group_marks (red : G.Reductive) (x : Null G) :
    Function.Bijective (groupMark (red := red) (x := x)) :=
  mark_bijective (groupRing_squares red x)

theorem lie_marks (red : G.Reductive) (x : Null G) :
    Function.Bijective (lieMark (x := x) red) :=
  mark_bijective fun y => ⟨⟨y^2,(lieAct red x).squares_le (sq_mem K y)⟩,rfl⟩

theorem matching {e : lieRing red x ≃ₐ[K] groupRing red x}
    (he : RestrictedSplitting red x e)
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val) :
    (groupMark c).comp e.toAlgHom = lieMark red Lx := by
  obtain ⟨f,hf,h⟩ := invariant_marks h₀ hl
  have h' : e = f := by
    ext a
    obtain ⟨v,rfl⟩ := cupL_surj red x a
    rw [he.descends,h]
  rw [h',hf]

theorem matching_iff {e : lieRing red x ≃ₐ[K] groupRing red x}
    (he : RestrictedSplitting red x e) :
    (groupMark c).comp e.toAlgHom = lieMark red Lx ↔
      ∃ x₀ : Null G, c.comp (groupRestrict red x) = (expPoint red x₀).val.eval ∧
        Lx.comp (lieRestrict x) = G.model.atVector x₀.val := by
  constructor
  · intro h
    obtain ⟨x₀,hc,L',hl'⟩ := Slice.group_point c
    have eql : L' = Lx := (lie_marks red x).injective ((matching he hc hl').symm.trans h)
    exact ⟨x₀,hc,eql ▸ hl'⟩
  rintro ⟨x₀,hc,hl⟩
  exact matching he hc hl

def pairOf (e : lieRing red x ≃ₐ[K] groupRing red x) :
    (GroupCoord red x →ₐ[K] K) ≃ (Coord x.property →ₐ[K] K) :=
  (Equiv.ofBijective _ (group_marks red x)).trans
   ((show (groupRing red x →ₐ[K] K) ≃ (lieRing red x →ₐ[K] K) from
     ⟨fun f => f.comp e.toAlgHom, fun f => f.comp e.symm.toAlgHom,
       fun f => AlgHom.ext fun r => congrArg f (e.apply_symm_apply r),
       fun f => AlgHom.ext fun r => congrArg f (e.symm_apply_apply r)⟩).trans
    (Equiv.ofBijective _ (lie_marks red x)).symm)

theorem pairOf_marks (e : lieRing red x ≃ₐ[K] groupRing red x)
    (c : GroupCoord red x →ₐ[K] K) :
    lieMark red (pairOf e c) = (groupMark c).comp e.toAlgHom :=
  (Equiv.ofBijective _ (lie_marks red x)).apply_symm_apply _

theorem pairOf_iff {e : lieRing red x ≃ₐ[K] groupRing red x}
    (he : RestrictedSplitting red x e) :
    pairOf e c = Lx ↔
      ∃ x₀ : Null G, c.comp (groupRestrict red x) = (expPoint red x₀).val.eval ∧
        Lx.comp (lieRestrict x) = G.model.atVector x₀.val := by
  rw [← matching_iff he,← pairOf_marks]
  exact (lie_marks red x).injective.eq_iff.symm


end
end PhaseTwo.Spectrum
