import CharTwo.VertexSymmetricConeTests
import CharTwo.VertexSymmetricInitial
import CharTwo.SymbolNaturality

/-!
# Natural comparison over every characteristic-two field

For a homomorphism the cochain map is the symmetric algebra of the dual
of the tangent map. We compare this intrinsic construction to the actual
pullback on polynomials, initial forms, cohomology and the reduced cone.
-/

namespace CharTwo.AffineGroup.Cochains
open Symbol Frontier.Tate
noncomputable section
set_option autoImplicit false

variable {K A B C R S T : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {H : AffineGroup K B}
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C] {J : AffineGroup K C}
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (U : G.Cochains R) (V : H.Cochains S) (f : G.Hom H)

/-- Substitution by the dual tangent map, defined by the universal property. -/
def pull : S →ₐ[K] R := V.map U f.tangent.dualMap

section
omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] [Algebra.FiniteType K C]

theorem pull_linear (ℓ : Module.Dual K H.lie) :
    U.pull V f (V.linear ℓ) = U.linear (ℓ.comp f.tangent) :=
  V.map_linear U f.tangent.dualMap ℓ

theorem pull_jet (a : B) :
    U.pull V f (V.linear (H.jetCovector a)) = U.linear (G.jetCovector (f.pull a)) := by
  rw [pull_linear]
  exact congrArg U.linear (LinearMap.ext fun v => f.tangent_apply v a)

theorem pull_part {q : ℕ} {x : S} (hx : x ∈ V.part q) :
    U.pull V f x ∈ U.part q := V.map_mem U _ hx

theorem pull_atLie (v : G.lie) (x : S) :
    U.atLie v (U.pull V f x) = V.atLie (f.tangent v) x := by
  have h : (U.atLie v).comp (U.pull V f) = V.atLie (f.tangent v) := by
    apply V.hom_ext
    intro ℓ
    rw [AlgHom.comp_apply,pull_linear,atLie_linear,atLie_linear]
    rfl
  exact DFunLike.congr_fun h x

theorem pull_id : U.pull U (Hom.id G) = AlgHom.id K R := by
  apply U.hom_ext
  intro ℓ
  rw [pull_linear]
  rfl

theorem pull_comp (W : J.Cochains T) (g : H.Hom J) :
    U.pull W (g.comp f) = (U.pull V f).comp (V.pull W g) := by
  apply W.hom_ext
  intro ℓ
  rw [AlgHom.comp_apply, pull_linear, pull_linear, pull_linear]
  rfl

theorem pull_change {R' S' : Type} [CommRing R'] [Algebra K R'] [CommRing S'] [Algebra K S']
    (U' : G.Cochains R') (V' : H.Cochains S') (x : S) :
    U.change U' (U.pull V f x) = U'.pull V' f (V.change V' x) := by
  have h : (U.change U').toAlgHom.comp (U.pull V f) =
      (U'.pull V' f).comp (V.change V').toAlgHom := by
    apply V.hom_ext
    intro ℓ
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.coe_toAlgHom, pull_linear, SymmetricModel.change_linear,
      SymmetricModel.change_linear,pull_linear]
  exact DFunLike.congr_fun h x

end

theorem points_pull (p : R →ₐ[K] T) :
    (V.points T (p.comp (U.pull V f))).val =
      (U.points T p).val.comp f.pull.toLinearMap := by
  apply LinearMap.ext
  intro a
  rw [points_apply, AlgHom.comp_apply, pull_jet, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply,points_apply]

theorem pull_fromQ (x : H.Q) :
    U.pull V f (V.fromQ x) = U.fromQ (f.pullQ x) := by
  have h : (U.pull V f).comp V.fromQ.toAlgHom = U.fromQ.toAlgHom.comp f.pullQ := by
    apply H.polynomialModel.hom_ext
    intro ℓ
    obtain ⟨a,rfl⟩ := H.jetCovector_surjective ℓ
    change U.pull V f (V.fromQ (H.model.linear _)) = U.fromQ (f.pullQ (H.linearJet a))
    rw [fromQ_linear,pull_jet,f.pullQ_linearJet,G.linearJet_apply,fromQ_linear]
  exact DFunLike.congr_fun h x

theorem toQ_pull (x : S) : U.toQ (U.pull V f x) = f.pullQ (V.toQ x) := by
  obtain ⟨p,rfl⟩ := V.fromQ.surjective x
  rw [pull_fromQ, toQ_fromQ, toQ_fromQ]

theorem D_pull (x : S) : U.D.d (U.pull V f x) = U.pull V f (V.D.d x) := by
  obtain ⟨p,rfl⟩ := V.fromQ.surjective x
  rw [pull_fromQ, D_fromQ, D_fromQ, pull_fromQ, f.pullQ_d]

theorem toAdic_pull (x : S) : U.toAdic (U.pull V f x) = f.pullAdic (V.toAdic x) := by
  rw [toAdic, toAdic, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_toAlgHom, toQ_pull]
  exact DFunLike.congr_fun f.fromPolynomial_natural.symm (V.toQ x)

theorem pull_initial (s : G.Smooth) (t : H.Smooth) {q : ℕ} {a : B} (ha : a ∈ H.m ^ q) :
    U.pull V f (V.initial t a ha) = U.initial s (f.pull a) (f.pull_mem_pow ha) :=
  (U.pull_fromQ V f _).trans (congrArg U.fromQ (f.pullQ_initial s t ha))

def pullCohomology : V.D.H →ₐ[K] U.D.H := V.D.map U.D (U.pull V f) (U.D_pull V f)

theorem pull_initialClass (s : G.Smooth) (t : H.Smooth) {q : ℕ}
    (a : fixedRing H.σ.toRingHom) (ha : a.val ∈ H.m ^ q) :
    U.pullCohomology V f (V.D.cls (V.initialCycle t a ha)) =
      U.D.cls (U.initialCycle s (mapFixed f.pull.toRingHom f.inv a) (f.pull_mem_pow ha)) :=
  congrArg U.D.cls (Subtype.ext (U.pull_initial V f s t ha))

theorem pull_fromCohomology (x : H.polyD.H) :
    U.pullCohomology V f (V.fromCohomology x) =
      U.fromCohomology (H.polyD.map G.polyD f.pullQ f.pullQ_d x) := by
  obtain ⟨z,rfl⟩ := H.polyD.cls_surjective x
  exact congrArg U.D.cls (Subtype.ext (U.pull_fromQ V f z.val))

theorem pull_cohomology_part {q : ℕ} {x : V.D.H} (hx : x ∈ V.degree q) :
    U.pullCohomology V f x ∈ U.degree q := by
  obtain ⟨z,hz,rfl⟩ := V.D.mem_piece.mp hx
  exact U.D.mem_piece.mpr ⟨V.D.mapCycles U.D (U.pull V f) (U.D_pull V f) z,
    U.pull_part V f hz,rfl⟩

def pullCone : V.D.Cone →ₐ[K] U.D.Cone :=
  U.fromCone.toAlgHom.comp (f.pullN.comp V.fromCone.symm.toAlgHom)

theorem pull_fromCone (x : H.Cone) :
    U.pullCone V f (V.fromCone x) = U.fromCone (f.pullN x) := by
  change U.fromCone (f.pullN (V.fromCone.symm (V.fromCone x))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem pull_restrict (x : S) :
    U.pullCone V f (V.D.restrict x) = U.D.restrict (U.pull V f x) := by
  obtain ⟨p,rfl⟩ := V.fromQ.surjective x
  rw [← V.fromCone_restrict,pull_fromCone, f.pullN_restrict, fromCone_restrict, pull_fromQ]

theorem pull_cone_part {q : ℕ} {x : V.D.Cone} (hx : x ∈ V.coneDegree q) :
    U.pullCone V f x ∈ U.coneDegree q := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨U.pull V f y, U.pull_part V f hy, (U.pull_restrict V f y).symm⟩

theorem pull_eval (x : V.D.H) :
    U.pullCone V f (V.D.eval x) = U.D.eval (U.pullCohomology V f x) := by
  obtain ⟨z,rfl⟩ := V.D.cls_surjective x
  exact U.pull_restrict V f z.val

end
end CharTwo.AffineGroup.Cochains
