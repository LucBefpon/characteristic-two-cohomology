import CharTwo.ExampleG2SL4Group
import CharTwo.Contraction
import CharTwo.VertexOrbitPoints

/-!
# Finite free degree-2 projection of reduced nullcones (Example 10.6, Part 3b)

1. **General algebraic degree-2 basis lemma**:
   For an injective homomorphism `p : R →+* S` of domains with `[Frac S : Frac R] = 2` and an
   element `u : S` such that `S = p(R) + p(R)·u`, the pair `{1, u}` is linearly independent over
   `R`, giving a free `R`-module basis `Module.Basis (Fin 2) R S` (`b 0 = 1`, `b 1 = u`) and
   `p.Finite`.
2. **Group-level theorem (`degrees.tex` L280–286)**:
   For ANY connected reductive group `G` of type `G₂` (`SimplyConnected` or `IsAdjoint`) over an
   algebraically closed char-2 field `K`, equipped with ANY Lie algebra isomorphism
   `L : LieIsoPsl4 G` and ANY linear section `s : G.lie →ₗ[K] (SL4.group K).lie` of `L.sl4ToG`:
   - The `I_lie`-coordinate `u = L.uCone s hs ∈ k[N_{SL₄}]` satisfies `u² = L.pullCone c` where
     `c = L.cCone s hs ∈ k[N_G]` evaluates at `z ∈ N_G(K)` to the `I_lie`-component of `s(z)^{[2]}`.
   - `{1, u}` is a **free `k[N_G]`-module basis `Module.Basis (Fin 2) G.Cone (SL4.group K).Cone`**
     and `L.pullCone.toRingHom.Finite`!
3. **Unconditional concrete cone comparison (NO abstract `G₂` group!)**:
   - Over ANY char-2 field `K`: `pullConePsl4ToSl4 K : k[N_{psl₄}] →ₐ[K] k[N_{SL₄}]` and
     `pullConeG2ToSl4 K : k[N_{g₂}] →ₐ[K] k[N_{SL₄}]` are injective, with `(psl4D K).eval` and
     `(g2D K).eval` injective and canonical squaring maps `sqMapPsl4`, `sqMapG2`.
   - Over algebraically closed char-2 `K`: via the dense cascade orbit of `X = E₃₀ + E₂₁` in `N_{SL₄}`
     and the infinitesimal adjoint derivation along `Y = E₀₃ + E₁₂` (`[X, Y] = I₄`), `{1, u}` is
     linearly independent over `k[N_{psl₄}]` and `k[N_{g₂}]`, giving unconditional free rank-2
     module bases `psl4ConeFreeBasis K`, `g2ConeFreeBasis K`, field degrees `2` on the cones,
     and unconditional `[Frac H(g₂) : k(N_{g₂})²] = 4`!
-/
namespace CharTwo.G2SL4
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.AlgebraAction AffineGroup.Flag.Data MvPolynomial
open CharTwo.DegreeTable CharTwo.Lattice

attribute [local instance] SL4.finite_type

private theorem algHom_toRingHom_injective {K R S : Type} [CommSemiring K]
    [Semiring R] [Semiring S] [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    (hf : Function.Injective f) : Function.Injective f.toRingHom :=
  hf

private theorem algEquiv_toRingHom_injective' {K R S : Type} [CommSemiring K]
    [Semiring R] [Semiring S] [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) :
    Function.Injective e.toRingHom :=
  e.injective

private theorem comp_equiv_symm_injective {K R S T : Type} [CommSemiring K]
    [Semiring R] [Semiring S] [Semiring T] [Algebra K R] [Algebra K S] [Algebra K T]
    (f : S →ₐ[K] T) (hf : Function.Injective f) (e : S ≃ₐ[K] R) :
    Function.Injective (f.comp e.symm.toAlgHom) :=
  hf.comp e.symm.injective

/-! ### Section 1: General algebraic degree-2 free basis lemmas -/

section DegreeTwoBasis

/-- If `p : R →+* S` is an injective map of domains with `[Frac S : Frac R] = 2` and
`S = p(R) + p(R)·u`, then `{1, u}` is `R`-linearly independent in `S`. -/
theorem linearIndependent_one_u_of_degree_two {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] (p : R →+* S) (hp : Function.Injective p)
    (u : S) (hspan : ∀ y : S, ∃ a b : R, y = p a + p b * u)
    (hdeg : Degree.degree p hp = 2) :
    ∀ a b : R, p a + p b * u = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  by_cases hb : b = 0
  · subst hb
    rw [map_zero, zero_mul, add_zero] at hab
    exact ⟨hp (hab.trans (map_zero p).symm), rfl⟩
  · exfalso
    let ιR : R →+* FractionRing R := algebraMap R (FractionRing R)
    let ιS : S →+* FractionRing S := algebraMap S (FractionRing S)
    let f : FractionRing R →+* FractionRing S := Degree.fieldMap p hp
    have hιR_inj : Function.Injective ιR := IsFractionRing.injective R (FractionRing R)
    have hιS_inj : Function.Injective ιS := IsFractionRing.injective S (FractionRing S)
    have hpb0 : ιS (p b) ≠ 0 := by
      intro h0
      exact hb (hp ((hιS_inj (h0.trans (map_zero ιS).symm)).trans (map_zero p).symm))
    have hιb0 : ιR b ≠ 0 := fun h0 => hb (hιR_inj (h0.trans (map_zero ιR).symm))
    have hu_mem : ιS u ∈ f.fieldRange := by
      refine ⟨-(ιR a / ιR b), ?_⟩
      rw [map_neg, map_div₀, Degree.fieldMap_apply, Degree.fieldMap_apply]
      have hhab := congrArg ιS hab
      rw [map_add, map_mul, map_zero] at hhab
      have hmul : ιS (p b) * ιS u = -ιS (p a) := eq_neg_of_add_eq_zero_right hhab
      have hdiv : -(ιS (p a) / ιS (p b)) = -ιS (p a) / ιS (p b) := by ring
      rw [hdiv, div_eq_iff hpb0, mul_comm, hmul]
    have hS_mem : ∀ y : S, ιS y ∈ f.fieldRange := by
      intro y
      obtain ⟨c, d, rfl⟩ := hspan y
      rw [map_add, map_mul]
      have hc : ιS (p c) ∈ f.fieldRange := ⟨ιR c, Degree.fieldMap_apply p hp c⟩
      have hd : ιS (p d) ∈ f.fieldRange := ⟨ιR d, Degree.fieldMap_apply p hp d⟩
      exact f.fieldRange.add_mem hc (f.fieldRange.mul_mem hd hu_mem)
    have hsurj : Function.Surjective f := by
      intro z
      obtain ⟨y₁, y₂, _, rfl⟩ := IsFractionRing.div_surjective S z
      have hmem : ιS y₁ / ιS y₂ ∈ f.fieldRange :=
        f.fieldRange.div_mem (hS_mem y₁) (hS_mem y₂)
      exact hmem
    have hdeg1 : Degree.degree p hp = 1 :=
      (Degree.degree_one p hp).mpr ⟨f.injective, hsurj⟩
    omega

/-- Construct a `Module.Basis (Fin 2) R S` with `b 0 = 1` and `b 1 = u` from spanning and
linear independence of `{1, u}` over `R` (with the `R`-algebra structure `p.toAlgebra`). -/
def freeBasisFin2 {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) (u : S)
    (hspan : ∀ y : S, ∃ a b : R, y = p a + p b * u)
    (hindep : ∀ a b : R, p a + p b * u = 0 → a = 0 ∧ b = 0) :
    letI := p.toAlgebra
    Module.Basis (Fin 2) R S := by
  letI := p.toAlgebra
  let v : Fin 2 → S := fun i => if i = 0 then 1 else u
  have hli : LinearIndependent R v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have h0 : p (g 0) + p (g 1) * u = 0 := by
      change (algebraMap R S) (g 0) + (algebraMap R S) (g 1) * u = 0
      simpa only [v, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
        Algebra.smul_def, mul_one] using hg
    obtain ⟨hg0, hg1⟩ := hindep (g 0) (g 1) h0
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    intro y _
    obtain ⟨a, b, rfl⟩ := hspan y
    have h1 : (1 : S) ∈ Submodule.span R (Set.range v) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hu : u ∈ Submodule.span R (Set.range v) :=
      Submodule.subset_span ⟨1, rfl⟩
    have ha : p a = a • (1 : S) := by rw [Algebra.smul_def, mul_one]; rfl
    have hb : p b * u = b • u := by rw [Algebra.smul_def]; rfl
    rw [ha, hb]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b hu)
  exact Module.Basis.mk hli hsp

theorem freeBasisFin2_zero {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) (u : S)
    (hspan : ∀ y : S, ∃ a b : R, y = p a + p b * u)
    (hindep : ∀ a b : R, p a + p b * u = 0 → a = 0 ∧ b = 0) :
    (freeBasisFin2 p u hspan hindep) 0 = 1 := by
  let := p.toAlgebra
  simp [freeBasisFin2]

theorem freeBasisFin2_one {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) (u : S)
    (hspan : ∀ y : S, ∃ a b : R, y = p a + p b * u)
    (hindep : ∀ a b : R, p a + p b * u = 0 → a = 0 ∧ b = 0) :
    (freeBasisFin2 p u hspan hindep) 1 = u := by
  let := p.toAlgebra
  simp [freeBasisFin2]

theorem finite_of_freeBasisFin2 {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) (u : S)
    (hspan : ∀ y : S, ∃ a b : R, y = p a + p b * u)
    (hindep : ∀ a b : R, p a + p b * u = 0 → a = 0 ∧ b = 0) :
    p.Finite := by
  let := p.toAlgebra
  exact Module.Finite.of_basis (freeBasisFin2 p u hspan hindep)

theorem degree_two_of_freeBasisFin2 {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] (p : R →+* S) (hp : Function.Injective p) (u : S)
    (hspan : ∀ y : S, ∃ a b : R, y = p a + p b * u)
    (hindep : ∀ a b : R, p a + p b * u = 0 → a = 0 ∧ b = 0) :
    Degree.degree p hp = 2 := by
  rw [Degree.degree_eq_rank, Degree.rank]
  let := p.toAlgebra
  have hb := freeBasisFin2 p u hspan hindep
  simpa using Module.finrank_eq_card_basis hb

end DegreeTwoBasis

/-! ### Section 2: General central-toral section coordinates for `SL₄ → G` and `SL₄ → psl₄` -/

section SectionCoordinates
variable {K : Type} [Field K] [CharP K 2]

/-- Evaluation of `centralSectionQuad` at any point `z ∈ L ⧸ K · z₀` equals `u(s(z)^{[2]})`. -/
theorem polyAtVector_centralSectionQuad {L : Type} [AddCommGroup L] [Module K L]
    (RL : RestrictedLie K L) (z₀ : L)
    (hne : z₀ ≠ 0) {n : ℕ}
    (s : (L ⧸ Submodule.span K {z₀}) →ₗ[K] L)
    (hs : ∀ z, Submodule.mkQ (Submodule.span K {z₀}) (s z) = z)
    (bQ : Module.Basis (Fin n) K (L ⧸ Submodule.span K {z₀}))
    (z : L ⧸ Submodule.span K {z₀}) :
    RestrictedLie.polyAtVector bQ z (centralSectionQuad RL z₀ hne s hs bQ) =
      centralCoord z₀ hne s hs (RL.rsq (s z)) := by
  have hsz : s z = ∑ i : Fin n, bQ.repr z i • s (bQ i) := by
    conv_lhs => rw [← bQ.sum_repr z]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul s _ _
  rw [hsz, RL.rsq_fin_sum, map_add, map_sum, map_sum]
  rw [centralSectionQuad, map_add, map_sum, map_sum]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, RestrictedLie.polyAtVector_X, RestrictedLie.polyAtVector_C,
      RL.rsq_smul, map_smul, smul_eq_mul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ite_true, map_mul, RestrictedLie.polyAtVector_X, RestrictedLie.polyAtVector_C,
        map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    · simp [hij]

/-- Transport of `centralToral_cone_span` to `pullConePsl4ToSl4 : psl4Cone K → (SL4.group K).Cone`
for ANY linear section `s : psl4 K →ₗ[K] SL4.sl4 K` of `projPsl4 K`. -/
theorem psl4_section_cone_span
    (s : psl4 K →ₗ[K] SL4.sl4 K) (hs : ∀ z, projPsl4 K (s z) = z) :
    let uCoord : (SL4.group K).lie →ₗ[K] K :=
      (centralCoord (I4 K) (I4_ne_zero K) s hs).comp (SL4.lieEquiv K).toLinearMap
    let uCone : (SL4.group K).Cone :=
      (SL4.group K).polyD.restrict ((SL4.group K).model.linear uCoord)
    let cCone : psl4Cone K :=
      (psl4D K).restrict (centralSectionQuad (sl4RLie K) (I4 K) (I4_ne_zero K) s hs (psl4Basis K))
    uCone ^ 2 = pullConePsl4ToSl4 K cCone ∧
    ∀ y : (SL4.group K).Cone,
      ∃ a b : psl4Cone K, y = pullConePsl4ToSl4 K a + pullConePsl4ToSl4 K b * uCone := by
  intro uCoord uCone cCone
  have hspan := centralToral_cone_span (sl4RLie K) (I4 K) (I4_central K) (I4_toral K) (I4_ne_zero K)
    (sl4LieBasis K) (psl4Basis K) s hs
  let iso : ((sl4RLie K).polyD (sl4LieBasis K)).Cone ≃ₐ[K] (SL4.group K).Cone :=
    (RestrictedLie.equivPullCone (SL4.lieRestrictedEquiv K) (SL4.group K).lieBasis (sl4LieBasis K)).trans
      (groupPolyConeEquiv (SL4.group K))
  have hiso_pull (x : psl4Cone K) :
      iso (RestrictedLie.pullCone (projPsl4 K) (sl4LieBasis K) (psl4Basis K) x) =
        pullConePsl4ToSl4 K x := by
    change groupPolyConeEquiv (SL4.group K)
      (RestrictedLie.pullCone (SL4.lieRestrictedEquiv K).toHom (SL4.group K).lieBasis (sl4LieBasis K)
        (RestrictedLie.pullCone (projPsl4 K) (sl4LieBasis K) (psl4Basis K) x)) = _
    rw [RestrictedLie.pullCone_comp (projPsl4 K) (SL4.lieRestrictedEquiv K).toHom
      (SL4.group K).lieBasis (sl4LieBasis K) (psl4Basis K)]
    rfl
  have hiso_u :
      iso (((sl4RLie K).polyD (sl4LieBasis K)).restrict
        (RestrictedLie.polyLinear (sl4LieBasis K) (centralCoord (I4 K) (I4_ne_zero K) s hs))) =
        uCone := by
    change groupPolyConeEquiv (SL4.group K)
      (((restrictedLieOfGroup (SL4.group K)).polyD (SL4.group K).lieBasis).restrict
        (RestrictedLie.pullQ (SL4.lieRestrictedEquiv K).toHom (SL4.group K).lieBasis (sl4LieBasis K)
          (RestrictedLie.polyLinear (sl4LieBasis K) (centralCoord (I4 K) (I4_ne_zero K) s hs)))) =
        uCone
    rw [RestrictedLie.pullQ_linear, groupPolyConeEquiv_restrict]
    rfl
  dsimp only at hspan
  have h1 :
      (((sl4RLie K).polyD (sl4LieBasis K)).restrict
        (RestrictedLie.polyLinear (sl4LieBasis K) (centralCoord (I4 K) (I4_ne_zero K) s hs))) ^ 2 =
      RestrictedLie.pullCone (projPsl4 K) (sl4LieBasis K) (psl4Basis K) cCone :=
    hspan.1
  have h2 : ∀ y₀ : ((sl4RLie K).polyD (sl4LieBasis K)).Cone,
      ∃ a b : psl4Cone K,
        y₀ = RestrictedLie.pullCone (projPsl4 K) (sl4LieBasis K) (psl4Basis K) a +
          RestrictedLie.pullCone (projPsl4 K) (sl4LieBasis K) (psl4Basis K) b *
            (((sl4RLie K).polyD (sl4LieBasis K)).restrict
              (RestrictedLie.polyLinear (sl4LieBasis K) (centralCoord (I4 K) (I4_ne_zero K) s hs))) :=
    hspan.2
  constructor
  · rw [← hiso_u, ← map_pow, h1, hiso_pull]
  · intro y
    obtain ⟨y₀, rfl⟩ := iso.surjective y
    obtain ⟨a, b, hab⟩ := h2 y₀
    refine ⟨a, b, ?_⟩
    rw [hab, map_add, map_mul, hiso_pull, hiso_pull, hiso_u]

end SectionCoordinates

/-! ### Section 3: Group-level free rank-2 cone basis (`degrees.tex` L280–286) -/

namespace LieIsoPsl4
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} (L : LieIsoPsl4 G)

/-- Transport a linear section `s : G.lie →ₗ[K] (SL4.group K).lie` of `L.sl4ToG` to a linear
section `psl4 K →ₗ[K] SL4.sl4 K` of `projPsl4 K`. -/
def sectionToPsl4 (s : G.lie →ₗ[K] (SL4.group K).lie) : psl4 K →ₗ[K] SL4.sl4 K :=
  (SL4.lieEquiv K).toLinearMap.comp (s.comp L.restrictedEquiv.symm.toLinearEquiv.toLinearMap)

theorem sectionToPsl4_right_inv (s : G.lie →ₗ[K] (SL4.group K).lie)
    (hs : ∀ z, L.sl4ToG (s z) = z) (w : psl4 K) :
    projPsl4 K (L.sectionToPsl4 s w) = w := by
  have h := congrArg L.restrictedEquiv.toLinearEquiv (hs (L.restrictedEquiv.symm w))
  change L.restrictedEquiv.toLinearEquiv
      (L.restrictedEquiv.toLinearEquiv.symm (projPsl4 K (L.sectionToPsl4 s w))) =
    L.restrictedEquiv.toLinearEquiv (L.restrictedEquiv.toLinearEquiv.symm w) at h
  rw [L.restrictedEquiv.toLinearEquiv.apply_symm_apply,
    L.restrictedEquiv.toLinearEquiv.apply_symm_apply] at h
  exact h

/-- The `SL4.I_lie K`-coordinate functional `(SL4.group K).lie →ₗ[K] K` attached to ANY linear
section `s : G.lie →ₗ[K] (SL4.group K).lie` of `L.sl4ToG`. -/
def sectionCoord (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z) :
    (SL4.group K).lie →ₗ[K] K :=
  (centralCoord (I4 K) (I4_ne_zero K) (L.sectionToPsl4 s) (L.sectionToPsl4_right_inv s hs)).comp
    (SL4.lieEquiv K).toLinearMap

theorem sectionCoord_decomp (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z)
    (x : (SL4.group K).lie) :
    x = s (L.sl4ToG x) + L.sectionCoord s hs x • SL4.I_lie K := by
  apply (SL4.lieEquiv K).injective
  have hd := centralCoord_decomp (I4 K) (I4_ne_zero K) (L.sectionToPsl4 s)
    (L.sectionToPsl4_right_inv s hs) (SL4.lieEquiv K x)
  rw [map_add, map_smul, SL4.I_lie, (SL4.lieEquiv K).apply_symm_apply]
  exact hd

theorem sectionCoord_I_lie (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z) :
    L.sectionCoord s hs (SL4.I_lie K) = 1 := by
  change centralCoord (I4 K) (I4_ne_zero K) (L.sectionToPsl4 s) (L.sectionToPsl4_right_inv s hs)
      ((SL4.lieEquiv K) ((SL4.lieEquiv K).symm (I4 K))) = 1
  rw [(SL4.lieEquiv K).apply_symm_apply]
  exact centralCoord_z0 (I4 K) (I4_ne_zero K) _ _

theorem sectionCoord_section (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z)
    (z : G.lie) : L.sectionCoord s hs (s z) = 0 := by
  have hd := L.sectionCoord_decomp s hs (s z)
  rw [hs z] at hd
  have h : L.sectionCoord s hs (s z) • SL4.I_lie K = 0 := by
    have h0 := congrArg (fun v => v - s z) hd
    simpa using h0.symm
  exact (smul_eq_zero.mp h).resolve_right (SL4.I_lie_ne_zero K)

/-- Existence of a linear section `G.lie →ₗ[K] (SL4.group K).lie` of `L.sl4ToG` (transported from
the explicit `(3,3) = 0` section `secPsl4 K`). -/
def stdSection : G.lie →ₗ[K] (SL4.group K).lie :=
  (SL4.lieEquiv K).symm.toLinearMap.comp
    ((secPsl4 K).comp L.restrictedEquiv.toLinearEquiv.toLinearMap)

theorem stdSection_right_inv (z : G.lie) : L.sl4ToG (L.stdSection z) = z := by
  change L.restrictedEquiv.symm.toLinearEquiv
      (projPsl4 K ((SL4.lieEquiv K) ((SL4.lieEquiv K).symm (secPsl4 K (L.restrictedEquiv z))))) = z
  rw [(SL4.lieEquiv K).apply_symm_apply, projPsl4_secPsl4]
  exact L.restrictedEquiv.toLinearEquiv.symm_apply_apply z

variable [Algebra.FiniteType K A]

/-- The `I_lie`-coordinate `u ∈ k[N_{SL₄}]` attached to a linear section `s` of `L.sl4ToG`. -/
def uCone (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z) :
    (SL4.group K).Cone :=
  (SL4.group K).polyD.restrict ((SL4.group K).model.linear (L.sectionCoord s hs))

/-- The quadratic function `c ∈ k[N_G]` measuring the `I_lie`-component of `s(z)^{[2]}`. -/
def cCone (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z) : G.Cone :=
  groupPolyConeEquiv G
    ((RestrictedLie.equivPullCone L.restrictedEquiv.symm (psl4Basis K) G.lieBasis).symm
      ((psl4D K).restrict
        (centralSectionQuad (sl4RLie K) (I4 K) (I4_ne_zero K)
          (L.sectionToPsl4 s) (L.sectionToPsl4_right_inv s hs) (psl4Basis K))))

/-- On every geometric point `z ∈ N_G(K)`, `cCone` evaluates to the `I_lie`-coordinate of `s(z)^{[2]}`
(so `s(z)^{[2]} = c(z) · I_lie` on `N_G`, matching `degrees.tex` L281–284). -/
theorem coneEval_cCone (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z)
    (z : G.lie) (hz : G.rsq z = 0) :
    coneEval z hz (L.cCone s hs) = L.sectionCoord s hs ((SL4.group K).rsq (s z)) := by
  let qPoly := centralSectionQuad (sl4RLie K) (I4 K) (I4_ne_zero K)
    (L.sectionToPsl4 s) (L.sectionToPsl4_right_inv s hs) (psl4Basis K)
  have heq : L.cCone s hs =
      G.polyD.restrict (RestrictedLie.pullQ L.restrictedEquiv.toHom G.lieBasis (psl4Basis K) qPoly) := by
    change groupPolyConeEquiv G
      (RestrictedLie.pullCone L.restrictedEquiv.toHom G.lieBasis (psl4Basis K) ((psl4D K).restrict qPoly)) = _
    rw [RestrictedLie.pullCone_restrict, groupPolyConeEquiv_restrict]
  rw [heq, coneEval_poly]
  change RestrictedLie.polyAtVector G.lieBasis z
      (RestrictedLie.pullQ L.restrictedEquiv.toHom G.lieBasis (psl4Basis K) qPoly) = _
  rw [RestrictedLie.polyAtVector_pullQ]
  have hval := polyAtVector_centralSectionQuad (sl4RLie K) (I4 K) (I4_ne_zero K)
    (L.sectionToPsl4 s) (L.sectionToPsl4_right_inv s hs) (psl4Basis K) (L.restrictedEquiv z)
  change RestrictedLie.polyAtVector (psl4Basis K) (L.restrictedEquiv z)
      (centralSectionQuad (sl4RLie K) (I4 K) (I4_ne_zero K)
        (L.sectionToPsl4 s) (L.sectionToPsl4_right_inv s hs) (psl4Basis K)) = _
  rw [hval]
  have hrsq : (sl4RLie K).rsq (L.sectionToPsl4 s (L.restrictedEquiv z)) =
      SL4.lieEquiv K ((SL4.group K).rsq (s z)) := by
    have h1 := (SL4.lieRestrictedEquiv K).map_rsq' (s z)
    change SL4.lieEquiv K ((SL4.group K).rsq (s z)) = (sl4RLie K).rsq (SL4.lieEquiv K (s z)) at h1
    rw [h1]
    congr 1
    change SL4.lieEquiv K (s (L.restrictedEquiv.toLinearEquiv.symm (L.restrictedEquiv.toLinearEquiv z))) = _
    rw [L.restrictedEquiv.toLinearEquiv.symm_apply_apply]
  rw [hrsq]
  rfl

/-- Over ANY char-2 field `K`, for ANY linear section `s` of `L.sl4ToG`:
`u² = L.pullCone c` and `{1, u}` spans `k[N_{SL₄}]` over `k[N_G]`. -/
theorem cone_u_sq_and_span (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z) :
    (L.uCone s hs) ^ 2 = L.pullCone (L.cCone s hs) ∧
    ∀ y : (SL4.group K).Cone, ∃ a b : G.Cone, y = L.pullCone a + L.pullCone b * L.uCone s hs := by
  have hpsl := psl4_section_cone_span (L.sectionToPsl4 s) (L.sectionToPsl4_right_inv s hs)
  let e : psl4Cone K ≃ₐ[K] G.Cone :=
    (RestrictedLie.equivPullCone L.restrictedEquiv.symm (psl4Basis K) G.lieBasis).symm.trans
      (groupPolyConeEquiv G)
  have he_pull (x : psl4Cone K) : L.pullCone (e x) = pullConePsl4ToSl4 K x := by
    rw [L.pullCone_eq_comp_psl4]
    change pullConePsl4ToSl4 K
      (RestrictedLie.equivPullCone L.restrictedEquiv.symm (psl4Basis K) G.lieBasis
        ((groupPolyConeEquiv G).symm (groupPolyConeEquiv G
          ((RestrictedLie.equivPullCone L.restrictedEquiv.symm (psl4Basis K) G.lieBasis).symm x)))) = _
    rw [(groupPolyConeEquiv G).symm_apply_apply, AlgEquiv.apply_symm_apply]
  dsimp only at hpsl
  constructor
  · rw [← he_pull] at hpsl
    exact hpsl.1
  · intro y
    obtain ⟨a₀, b₀, hab⟩ := hpsl.2 y
    exact ⟨e a₀, e b₀, by rw [he_pull, he_pull]; exact hab⟩

theorem cone_u_sq (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z) :
    (L.uCone s hs) ^ 2 = L.pullCone (L.cCone s hs) :=
  (L.cone_u_sq_and_span s hs).1

theorem cone_span (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z)
    (y : (SL4.group K).Cone) :
    ∃ a b : G.Cone, y = L.pullCone a + L.pullCone b * L.uCone s hs :=
  (L.cone_u_sq_and_span s hs).2 y

/-- For ANY connected reductive group `G` of type `G₂` over algebraically closed char-2 `K`
equipped with ANY Lie algebra isomorphism `L : LieIsoPsl4 G` and ANY linear section `s` of
`L.sl4ToG`, `{1, u}` is linearly independent over `k[N_G]` (`degrees.tex` L280–286). -/
theorem cone_linearIndependent [IsAlgClosed K] (redG : G.Reductive)
    {F : G.Flag} {d : F.Data} (ht : HasType d typeG2) (sc : SimplyConnected ht)
    (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z) :
    ∀ a b : G.Cone, L.pullCone a + L.pullCone b * L.uCone s hs = 0 → a = 0 ∧ b = 0 := by
  let := reductive_cone_isDomain G redG F d
  let := SL4.cone_isDomain K
  exact linearIndependent_one_u_of_degree_two L.pullCone.toRingHom
    (algHom_toRingHom_injective L.pullCone (L.pullCone_injective redG))
    (L.uCone s hs) (L.cone_span s hs) (L.pullCone_field_degree redG ht sc)

/-- Free `k[N_G]`-module basis `{1, u}` of `k[N_{SL₄}]` for ANY connected reductive `G` of type `G₂`
and ANY linear section `s` of `L.sl4ToG` (`degrees.tex` L280–286). -/
def coneFreeBasis [IsAlgClosed K] (redG : G.Reductive)
    {F : G.Flag} {d : F.Data} (ht : HasType d typeG2) (sc : SimplyConnected ht)
    (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z) :
    letI := L.pullCone.toRingHom.toAlgebra
    Module.Basis (Fin 2) G.Cone (SL4.group K).Cone :=
  freeBasisFin2 L.pullCone.toRingHom (L.uCone s hs)
    (L.cone_span s hs) (L.cone_linearIndependent redG ht sc s hs)

theorem coneFreeBasis_zero [IsAlgClosed K] (redG : G.Reductive)
    {F : G.Flag} {d : F.Data} (ht : HasType d typeG2) (sc : SimplyConnected ht)
    (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z) :
    (L.coneFreeBasis redG ht sc s hs) 0 = 1 :=
  freeBasisFin2_zero _ _ _ _

theorem coneFreeBasis_one [IsAlgClosed K] (redG : G.Reductive)
    {F : G.Flag} {d : F.Data} (ht : HasType d typeG2) (sc : SimplyConnected ht)
    (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z) :
    (L.coneFreeBasis redG ht sc s hs) 1 = L.uCone s hs :=
  freeBasisFin2_one _ _ _ _

/-- `k[N_{SL₄}]` is finite over `k[N_G]` via `L.pullCone` (`degrees.tex` L280–286). -/
theorem pullCone_finite [IsAlgClosed K] (redG : G.Reductive)
    {F : G.Flag} {d : F.Data} (ht : HasType d typeG2) (sc : SimplyConnected ht)
    (s : G.lie →ₗ[K] (SL4.group K).lie) (hs : ∀ z, L.sl4ToG (s z) = z) :
    L.pullCone.toRingHom.Finite :=
  finite_of_freeBasisFin2 L.pullCone.toRingHom (L.uCone s hs)
    (L.cone_span s hs) (L.cone_linearIndependent redG ht sc s hs)

end LieIsoPsl4

/-! ### Section 4: Unconditional concrete cone comparison (`k[N_{g₂}] ≃ k[N_{psl₄}] ↪ k[N_{SL₄}]`) -/

section ConcreteConeAnyField
variable (K : Type) [Field K] [CharP K 2]

/-- Over ANY char-2 field `K`, evaluation `(psl4D K).eval : H(psl₄) → k[N_{psl₄}]` is injective. -/
theorem eval_psl4D_injective : Function.Injective (psl4D K).eval := by
  intro x y hxy
  apply (cohomPsl4ToSl4 K).injective
  apply evalH_injective_of_reductive (SL4.group K) (SL4.reductive K)
  rw [evalH_cohomPsl4ToSl4, evalH_cohomPsl4ToSl4, hxy]

/-- Over ANY char-2 field `K`, evaluation `(g2D K).eval : H(g₂) → k[N_{g₂}]` is injective. -/
theorem eval_g2D_injective : Function.Injective (g2D K).eval := by
  intro x y hxy
  apply (cohomG2ToSl4 K).injective
  apply evalH_injective_of_reductive (SL4.group K) (SL4.reductive K)
  rw [evalH_cohomG2ToSl4, evalH_cohomG2ToSl4, hxy]

/-- Over ANY char-2 field `K`, `pullConePsl4ToSl4 : k[N_{psl₄}] →ₐ[K] k[N_{SL₄}]` is injective. -/
theorem pullConePsl4ToSl4_injective : Function.Injective (pullConePsl4ToSl4 K) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, hx⟩ := (psl4D K).square_in_range y
  have hx0 : x = 0 := by
    apply (cohomPsl4ToSl4 K).injective
    apply evalH_injective_of_reductive (SL4.group K) (SL4.reductive K)
    rw [map_zero, map_zero, evalH_cohomPsl4ToSl4, hx, map_pow, hy,
      zero_pow (by decide : 2 ≠ 0)]
  have hsq : y ^ 2 = 0 := by rw [← hx, hx0, map_zero]
  let := (psl4D K).cone_reduced
  exact IsReduced.eq_zero y ⟨2, hsq⟩

/-- Over ANY char-2 field `K`, `pullConeG2ToSl4 : k[N_{g₂}] →ₐ[K] k[N_{SL₄}]` is injective. -/
theorem pullConeG2ToSl4_injective : Function.Injective (pullConeG2ToSl4 K) :=
  comp_equiv_symm_injective (pullConePsl4ToSl4 K) (pullConePsl4ToSl4_injective K) (conePsl4ToG2 K)

/-- Canonical squaring map `k[N_{psl₄}] →+* H(psl₄)` over ANY char-2 field `K`. -/
def sqMapPsl4 : psl4Cone K →+* (psl4D K).H :=
  sqMapDiff (psl4D K) (eval_psl4D_injective K)

theorem eval_sqMapPsl4 (b : psl4Cone K) : (psl4D K).eval (sqMapPsl4 K b) = b ^ 2 :=
  eval_sqMapDiff (psl4D K) (eval_psl4D_injective K) b

theorem sqMapPsl4_injective : Function.Injective (sqMapPsl4 K) :=
  sqMapDiff_injective (psl4D K) (eval_psl4D_injective K)

theorem sqMapPsl4_comm (b : psl4Cone K) :
    sqMapH (SL4.group K) (SL4.reductive K) (pullConePsl4ToSl4 K b) =
      cohomPsl4ToSl4 K (sqMapPsl4 K b) := by
  apply evalH_injective_of_reductive (SL4.group K) (SL4.reductive K)
  rw [evalH_sqMapH, evalH_cohomPsl4ToSl4, eval_sqMapPsl4, map_pow]

/-- Canonical squaring map `k[N_{g₂}] →+* H(g₂)` over ANY char-2 field `K`. -/
def sqMapG2 : g2Cone K →+* (g2D K).H :=
  sqMapDiff (g2D K) (eval_g2D_injective K)

theorem eval_sqMapG2 (b : g2Cone K) : (g2D K).eval (sqMapG2 K b) = b ^ 2 :=
  eval_sqMapDiff (g2D K) (eval_g2D_injective K) b

theorem sqMapG2_injective : Function.Injective (sqMapG2 K) :=
  sqMapDiff_injective (g2D K) (eval_g2D_injective K)

theorem sqMapG2_comm (b : g2Cone K) :
    sqMapH (SL4.group K) (SL4.reductive K) (pullConeG2ToSl4 K b) =
      cohomG2ToSl4 K (sqMapG2 K b) := by
  apply evalH_injective_of_reductive (SL4.group K) (SL4.reductive K)
  rw [evalH_sqMapH, evalH_cohomG2ToSl4, eval_sqMapG2, map_pow]

/-- The `(3,3)`-entry linear functional on `(SL4.group K).lie` (`I₄`-coordinate for `secPsl4`). -/
def uCoordSL4 : (SL4.group K).lie →ₗ[K] K :=
  (centralCoord (I4 K) (I4_ne_zero K) (secPsl4 K) (projPsl4_secPsl4 K)).comp
    (SL4.lieEquiv K).toLinearMap

theorem uCoordSL4_I_lie : uCoordSL4 K (SL4.I_lie K) = 1 := by
  change centralCoord (I4 K) (I4_ne_zero K) (secPsl4 K) (projPsl4_secPsl4 K)
      ((SL4.lieEquiv K) ((SL4.lieEquiv K).symm (I4 K))) = 1
  rw [(SL4.lieEquiv K).apply_symm_apply]
  exact centralCoord_z0 (I4 K) (I4_ne_zero K) _ _

/-- The `(3,3)`-entry coordinate `u ∈ k[N_{SL₄}]`. -/
def uSL4 : (SL4.group K).Cone :=
  (SL4.group K).polyD.restrict ((SL4.group K).model.linear (uCoordSL4 K))

/-- The quadratic function `c ∈ k[N_{psl₄}]` for `secPsl4`. -/
def cPsl4 : psl4Cone K :=
  (psl4D K).restrict
    (centralSectionQuad (sl4RLie K) (I4 K) (I4_ne_zero K) (secPsl4 K) (projPsl4_secPsl4 K)
      (psl4Basis K))

/-- The quadratic function `c ∈ k[N_{g₂}]` corresponding to `cPsl4`. -/
def cG2 : g2Cone K := conePsl4ToG2 K (cPsl4 K)

theorem uSL4_sq_psl4 : (uSL4 K) ^ 2 = pullConePsl4ToSl4 K (cPsl4 K) :=
  (psl4_section_cone_span (secPsl4 K) (projPsl4_secPsl4 K)).1

theorem uSL4_span_psl4 (y : (SL4.group K).Cone) :
    ∃ a b : psl4Cone K, y = pullConePsl4ToSl4 K a + pullConePsl4ToSl4 K b * uSL4 K :=
  (psl4_section_cone_span (secPsl4 K) (projPsl4_secPsl4 K)).2 y

theorem uSL4_sq_g2 : (uSL4 K) ^ 2 = pullConeG2ToSl4 K (cG2 K) := by
  rw [uSL4_sq_psl4, cG2, pullConeG2ToSl4, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    (conePsl4ToG2 K).symm_apply_apply]

theorem uSL4_span_g2 (y : (SL4.group K).Cone) :
    ∃ a b : g2Cone K, y = pullConeG2ToSl4 K a + pullConeG2ToSl4 K b * uSL4 K := by
  obtain ⟨a, b, hab⟩ := uSL4_span_psl4 K y
  refine ⟨conePsl4ToG2 K a, conePsl4ToG2 K b, ?_⟩
  rw [pullConeG2ToSl4, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    (conePsl4ToG2 K).symm_apply_apply, (conePsl4ToG2 K).symm_apply_apply]
  exact hab

end ConcreteConeAnyField

/-! ### Section 5: Unconditional linear independence & free rank-2 basis via cascade orbit -/

section ConcreteConeAlgClosed
variable {K : Type} [Field K] [CharP K 2]

private theorem sum_lt_symm_pair' {M : Type} [AddCommMonoid M] {r : ℕ}
    (g : Fin r → Fin r → M) (hdiag : ∀ i, g i i = 0) :
    (∑ i : Fin r, ∑ j : Fin r, if i < j then g i j + g j i else 0) =
      ∑ i : Fin r, ∑ j : Fin r, g i j := by
  have h1 : (∑ i : Fin r, ∑ j : Fin r, if i < j then g i j + g j i else 0) =
      (∑ i : Fin r, ∑ j : Fin r, if i < j then g i j else 0) +
      (∑ i : Fin r, ∑ j : Fin r, if i < j then g j i else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h1]
  have h2 : (∑ i : Fin r, ∑ j : Fin r, if i < j then g j i else 0) =
      ∑ i : Fin r, ∑ j : Fin r, if j < i then g i j else 0 := Finset.sum_comm
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt.mpr (le_of_lt hij)]
  · simp [hdiag]
  · simp [hji, not_lt.mpr (le_of_lt hji)]

/-- For ANY affine group `G`, the infinitesimal adjoint derivation `G.adjoint.deriv v` on a linear
coordinate `G.model.linear f`, evaluated at `x ∈ G.lie`, equals `f([v, x])`. -/
theorem adjoint_deriv_linear_atVector {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A) (v x : G.lie) (f : G.lie →ₗ[K] K) :
    G.model.atVector x (G.adjoint.deriv v (G.model.linear f)) =
      f ((restrictedLieOfGroup G).bracket v x) := by
  rw [G.cartan_identity v (G.model.linear f)]
  have hcon_lin : G.contract v (G.model.linear f) = C (f v) := by
    rw [Restricted.linear, map_sum]
    simp only [Derivation.leibniz, C_eq_algebraMap, Derivation.map_algebraMap, smul_eq_mul,
      mul_zero, zero_add, G.contract_X, ← map_mul, ← map_sum]
    congr 1
    have hv := congrArg f (G.lieBasis.sum_repr v)
    simp only [map_sum, map_smul, smul_eq_mul] at hv
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hv
  rw [hcon_lin, C_eq_algebraMap, Derivation.map_algebraMap, zero_add]
  have hd_lin : G.polyD.d (G.model.linear f) =
      (restrictedLieOfGroup G).polyQuad G.lieBasis f := by
    rw [← RestrictedLie.polyD_of_group_d G (G.model.linear f)]
    exact (restrictedLieOfGroup G).polyDer_linear G.lieBasis f
  rw [hd_lin, RestrictedLie.polyQuad, map_add, map_add]
  have hsq0 : G.contract v (∑ i : G.Index,
      X i ^ 2 * C (f ((restrictedLieOfGroup G).rsq (G.lieBasis i)))) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, C_eq_algebraMap, Derivation.map_algebraMap, smul_zero, zero_add,
      pow_two, Derivation.leibniz, G.contract_X, smul_eq_mul, smul_eq_mul, CharTwo.twice K,
      mul_zero]
  rw [hsq0, map_zero, zero_add, map_sum, map_sum]
  have hterm (i : G.Index) :
      G.model.atVector x (G.contract v (∑ j : G.Index,
        if i < j then X i * X j * C (f ((restrictedLieOfGroup G).bracket (G.lieBasis i) (G.lieBasis j)))
        else 0)) =
      ∑ j : G.Index,
        if i < j then
          (G.lieBasis.repr v i * G.lieBasis.repr x j + G.lieBasis.repr v j * G.lieBasis.repr x i) *
            f ((restrictedLieOfGroup G).bracket (G.lieBasis i) (G.lieBasis j))
        else 0 := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ite_true]
      rw [Derivation.leibniz, C_eq_algebraMap, Derivation.map_algebraMap, smul_zero, zero_add,
        Derivation.leibniz, G.contract_X, G.contract_X, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        map_mul, map_add, map_mul, map_mul, Restricted.atVector_X, Restricted.atVector_X,
        Restricted.atVector_C, Restricted.atVector_C, ← C_eq_algebraMap, Restricted.atVector_C]
      change f ((restrictedLieOfGroup G).bracket (G.lieBasis i) (G.lieBasis j)) *
          (G.lieBasis.repr x i * G.lieBasis.repr v j + G.lieBasis.repr x j * G.lieBasis.repr v i) = _
      ring
    · simp [hij]
  simp_rw [hterm]
  have hsym :
      (∑ i : G.Index, ∑ j : G.Index,
        if i < j then
          (G.lieBasis.repr v i * G.lieBasis.repr x j + G.lieBasis.repr v j * G.lieBasis.repr x i) *
            f ((restrictedLieOfGroup G).bracket (G.lieBasis i) (G.lieBasis j))
        else 0) =
      ∑ i : G.Index, ∑ j : G.Index,
        G.lieBasis.repr v i * G.lieBasis.repr x j *
          f ((restrictedLieOfGroup G).bracket (G.lieBasis i) (G.lieBasis j)) := by
    rw [← sum_lt_symm_pair'
      (fun i j => G.lieBasis.repr v i * G.lieBasis.repr x j *
        f ((restrictedLieOfGroup G).bracket (G.lieBasis i) (G.lieBasis j)))
      (fun i => by rw [(restrictedLieOfGroup G).bracket_self, map_zero, mul_zero])]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ite_true, (restrictedLieOfGroup G).bracket_comm (G.lieBasis j) (G.lieBasis i)]
      ring
    · simp [hij]
  rw [hsym]
  conv_rhs => rw [← G.lieBasis.sum_repr v, ← G.lieBasis.sum_repr x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The negative root vectors `E₃₀` (weight `-α₀₁₂`) and `E₂₁` (weight `-α₁`) on the cascade
`{α₀₁₂, α₁}` of `SL4.stdData K`. -/
def cascadeNegVecs [Infinite K] : (SL4.stdData K).cascade → (SL4.group K).lie :=
  fun i =>
    if i.val = SL4.α₀₁₂ then SL4.rootLie K (by decide : (3 : Fin 4) ≠ 0)
    else SL4.rootLie K (by decide : (2 : Fin 4) ≠ 1)

theorem cascadeNegVecs_valid [Infinite K] :
    (SL4.stdData K).NegativeVectors (cascadeNegVecs (K := K)) := by
  intro i
  have hi : i.val = SL4.α₀₁₂ ∨ i.val = SL4.α₁ := by
    simpa [SL4.stdData] using i.property
  rcases hi with h1 | h2
  · have hval : cascadeNegVecs (K := K) i = SL4.rootLie K (by decide : (3 : Fin 4) ≠ 0) := by
      simp [cascadeNegVecs, h1]
    rw [hval, h1]
    refine ⟨SL4.rootLie_ne_zero K _, fun t => ?_⟩
    change (conjugate ((SL4.stdTorus K).τ t)⁻¹).tangent _ = _
    rw [SL4.rootLie_conj_torus]
    congr 1
    have h0 := (t 0).ne_zero; have h1' := (t 1).ne_zero; have h2' := (t 2).ne_zero
    simp only [SL4.diagMat_apply, ite_true, character, Fin.prod_univ_three, SL4.α₀₁₂,
      Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zpow_neg, zpow_one, zpow_two,
      Units.val_mul, Units.val_inv_eq_inv_val, Pi.inv_apply]
    field_simp [h0, h1', h2']
  · have hne : SL4.α₁ ≠ SL4.α₀₁₂ := by decide
    have hval : cascadeNegVecs (K := K) i = SL4.rootLie K (by decide : (2 : Fin 4) ≠ 1) := by
      simp [cascadeNegVecs, h2, hne]
    rw [hval, h2]
    refine ⟨SL4.rootLie_ne_zero K _, fun t => ?_⟩
    change (conjugate ((SL4.stdTorus K).τ t)⁻¹).tangent _ = _
    rw [SL4.rootLie_conj_torus]
    congr 1
    have h0 := (t 0).ne_zero; have h1' := (t 1).ne_zero; have h2' := (t 2).ne_zero
    simp only [SL4.diagMat_apply, ite_true, character, Fin.prod_univ_three, SL4.α₁,
      Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zpow_zero, zpow_neg, zpow_one,
      Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one, Pi.inv_apply]
    field_simp [h0, h1', h2']

theorem cascadeNegVecs_sum [Infinite K] :
    (∑ i : (SL4.stdData K).cascade, cascadeNegVecs (K := K) i) =
      (SL4.lieEquiv K).symm (cascadeX K) := by
  have hne : SL4.α₀₁₂ ≠ SL4.α₁ := by decide
  have hpair :
      (∑ i : (SL4.stdData K).cascade, cascadeNegVecs (K := K) i) =
        SL4.rootLie K (by decide : (3 : Fin 4) ≠ 0) +
          SL4.rootLie K (by decide : (2 : Fin 4) ≠ 1) := by
    let e : (SL4.stdData K).cascade ≃ Fin 2 :=
      { toFun := fun i => if i.val = SL4.α₀₁₂ then 0 else 1
        invFun := fun k =>
          if k = 0 then ⟨SL4.α₀₁₂, by simp [SL4.stdData]⟩
          else ⟨SL4.α₁, by simp [SL4.stdData]⟩
        left_inv := fun i => by
          have hi : i.val = SL4.α₀₁₂ ∨ i.val = SL4.α₁ := by simpa [SL4.stdData] using i.property
          rcases hi with h1 | h2
          · ext; simp [h1]
          · ext; simp [h2, hne.symm]
        right_inv := fun k => by fin_cases k <;> simp [hne.symm] }
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
    simp [e, cascadeNegVecs, hne.symm]
  rw [hpair]
  apply (SL4.lieEquiv K).injective
  apply Subtype.ext
  rw [map_add, (SL4.lieEquiv K).apply_symm_apply]
  change (SL4.lieEquiv K (SL4.rootLie K (by decide : (3 : Fin 4) ≠ 0))).val +
      (SL4.lieEquiv K (SL4.rootLie K (by decide : (2 : Fin 4) ≠ 1))).val = (cascadeX K).val
  rw [SL4.lieEquiv_rootLie, SL4.lieEquiv_rootLie]
  rfl

private theorem sl4_localAd_bracket (g : (SL4.group K).Point K) (u v : (SL4.group K).lie) :
    (restrictedLieOfGroup (SL4.group K)).bracket (localAd g u) (localAd g v) =
      localAd g ((restrictedLieOfGroup (SL4.group K)).bracket u v) := by
  apply (SL4.lieEquiv K).injective
  apply Subtype.ext
  have hbr (a b : (SL4.group K).lie) :
      (SL4.lieEquiv K ((restrictedLieOfGroup (SL4.group K)).bracket a b)).val =
        (SL4.lieEquiv K a).val * (SL4.lieEquiv K b).val +
        (SL4.lieEquiv K b).val * (SL4.lieEquiv K a).val :=
    congrArg Subtype.val ((SL4.lieRestrictedEquiv K).map_bracket' a b)
  rw [hbr, localAd, SL4.lie_conj_inv, SL4.lie_conj_inv, SL4.lie_conj_inv, hbr]
  set G : Matrix (Fin 4) (Fin 4) K := (SL4.points K K g).val
  set Gi : Matrix (Fin 4) (Fin 4) K := (SL4.points K K g⁻¹).val
  have hGiG : Gi * G = 1 := by
    change (SL4.points K K g⁻¹ * SL4.points K K g).val = 1
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  set A : Matrix (Fin 4) (Fin 4) K := (SL4.lieEquiv K u).val
  set B : Matrix (Fin 4) (Fin 4) K := (SL4.lieEquiv K v).val
  calc
    G * A * Gi * (G * B * Gi) + G * B * Gi * (G * A * Gi)
        = G * A * (Gi * G) * B * Gi + G * B * (Gi * G) * A * Gi := by
          simp only [Matrix.mul_assoc]
    _ = G * A * B * Gi + G * B * A * Gi := by rw [hGiG, Matrix.mul_one, Matrix.mul_one]
    _ = G * (A * B + B * A) * Gi := by
          rw [Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc]

private theorem sl4_localAd_I_lie (g : (SL4.group K).Point K) :
    localAd g (SL4.I_lie K) = SL4.I_lie K := by
  apply (SL4.lieEquiv K).injective
  apply Subtype.ext
  rw [localAd, SL4.lie_conj_inv]
  have hI : (SL4.lieEquiv K (SL4.I_lie K)).val = (1 : Matrix (Fin 4) (Fin 4) K) := by
    change ((SL4.lieEquiv K) ((SL4.lieEquiv K).symm (I4 K))).val = 1
    rw [(SL4.lieEquiv K).apply_symm_apply]; rfl
  rw [hI, Matrix.mul_one]
  change (SL4.points K K g * SL4.points K K g⁻¹).val = 1
  rw [← map_mul, mul_inv_cancel, map_one]; rfl

private theorem coneDeriv_pullConePsl4_eq_zero (x' y' : (SL4.group K).lie)
    (hx' : (SL4.group K).rsq x' = 0)
    (hbr : (restrictedLieOfGroup (SL4.group K)).bracket y' x' = SL4.I_lie K)
    (f : psl4Cone K) :
    coneEval x' hx'
      (((SL4.group K).coneAction (SL4.reductive K).smooth).deriv y' (pullConePsl4ToSl4 K f)) = 0 := by
  obtain ⟨q, rfl⟩ := (psl4D K).restrict_surjective f
  let δ : (SL4.group K).Cone → K :=
    fun w => coneEval x' hx' (((SL4.group K).coneAction (SL4.reductive K).smooth).deriv y' w)
  have hδ_add (a b : (SL4.group K).Cone) : δ (a + b) = δ a + δ b := by
    simp only [δ, map_add]
  have hδ_mul (a b : (SL4.group K).Cone) :
      δ (a * b) = coneEval x' hx' a * δ b + coneEval x' hx' b * δ a := by
    simp only [δ, Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  have hδ_restrict (p : (SL4.group K).Q) :
      δ ((SL4.group K).polyD.restrict p) =
        (SL4.group K).model.atVector x' ((SL4.group K).adjoint.deriv y' p) := by
    simp only [δ,
      AlgebraAction.Equivariant.on_deriv ((SL4.group K).cone_equivariant (SL4.reductive K).smooth),
      coneEval_poly]
  have hpull (p : MvPolynomial (Fin 14) K) :
      pullConePsl4ToSl4 K ((psl4D K).restrict p) =
        (SL4.group K).polyD.restrict
          (RestrictedLie.pullQ (sl4GroupToPsl4 K) (SL4.group K).lieBasis (psl4Basis K) p) := by
    rw [pullConePsl4ToSl4, AlgHom.comp_apply, RestrictedLie.pullCone_restrict,
      AlgEquiv.coe_toAlgHom, groupPolyConeEquiv_restrict]
  suffices ∀ p : MvPolynomial (Fin 14) K, δ (pullConePsl4ToSl4 K ((psl4D K).restrict p)) = 0 from
    this q
  intro p
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [hpull, C_eq_algebraMap, AlgHom.commutes, hδ_restrict, Derivation.map_algebraMap, map_zero]
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, map_add, hδ_add, h₁, h₂, add_zero]
  | mul_X p₁ j h₁ =>
    rw [map_mul, map_mul, hδ_mul, h₁, mul_zero, add_zero]
    have hj : δ (pullConePsl4ToSl4 K ((psl4D K).restrict (X j))) = 0 := by
      rw [hpull, RestrictedLie.pullQ_X, hδ_restrict]
      change (SL4.group K).model.atVector x'
        ((SL4.group K).adjoint.deriv y'
          ((SL4.group K).model.linear (((psl4Basis K).coord j).comp (sl4GroupToPsl4 K).toLinearMap))) = 0
      rw [adjoint_deriv_linear_atVector, LinearMap.comp_apply, hbr]
      have h0 : sl4GroupToPsl4 K (SL4.I_lie K) = 0 := by
        change projPsl4 K ((SL4.lieEquiv K) ((SL4.lieEquiv K).symm (I4 K))) = 0
        rw [(SL4.lieEquiv K).apply_symm_apply]
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _)
      change ((psl4Basis K).coord j) (sl4GroupToPsl4 K (SL4.I_lie K)) = 0
      rw [h0, map_zero]
    rw [hj, mul_zero]

private theorem coneDeriv_uSL4_eq_one (x' y' : (SL4.group K).lie)
    (hx' : (SL4.group K).rsq x' = 0)
    (hbr : (restrictedLieOfGroup (SL4.group K)).bracket y' x' = SL4.I_lie K) :
    coneEval x' hx'
      (((SL4.group K).coneAction (SL4.reductive K).smooth).deriv y' (uSL4 K)) = 1 := by
  rw [uSL4,
    AlgebraAction.Equivariant.on_deriv ((SL4.group K).cone_equivariant (SL4.reductive K).smooth),
    coneEval_poly, adjoint_deriv_linear_atVector, hbr, uCoordSL4_I_lie]

end ConcreteConeAlgClosed

section ConcreteConeUnconditional

theorem psl4Cone_isDomain (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    IsDomain (psl4Cone K) := by
  let := SL4.cone_isDomain K
  exact Function.Injective.isDomain (pullConePsl4ToSl4 K).toRingHom
    (algHom_toRingHom_injective (pullConePsl4ToSl4 K) (pullConePsl4ToSl4_injective K))

theorem g2Cone_isDomain (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    IsDomain (g2Cone K) := by
  let := SL4.cone_isDomain K
  exact Function.Injective.isDomain (pullConeG2ToSl4 K).toRingHom
    (algHom_toRingHom_injective (pullConeG2ToSl4 K) (pullConeG2ToSl4_injective K))

theorem psl4H_isDomain (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    IsDomain (psl4D K).H := by
  let := SL4.H_isDomain K
  exact Function.Injective.isDomain (cohomPsl4ToSl4 K).toRingHom
    (algEquiv_toRingHom_injective' (cohomPsl4ToSl4 K))

theorem g2H_isDomain (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    IsDomain (g2D K).H := by
  let := SL4.H_isDomain K
  exact Function.Injective.isDomain (cohomG2ToSl4 K).toRingHom
    (algEquiv_toRingHom_injective' (cohomG2ToSl4 K))

/-- **Unconditional** linear independence of `{1, uSL4 K}` over `k[N_{psl₄}]` inside `k[N_{SL₄}]`,
proved directly from the dense cascade orbit of `X = E₃₀ + E₂₁` and the adjoint derivation along
`Y = E₀₃ + E₁₂` (`[X, Y] = I₄`) — requiring NO abstract group of type `G₂`! -/
theorem psl4Cone_linearIndependent (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    ∀ a b : psl4Cone K, pullConePsl4ToSl4 K a + pullConePsl4ToSl4 K b * uSL4 K = 0 →
      a = 0 ∧ b = 0 := by
  intro a b hab
  by_cases hb : b = 0
  · subst hb
    rw [map_zero, zero_mul, add_zero] at hab
    exact ⟨pullConePsl4ToSl4_injective K (hab.trans (map_zero _).symm), rfl⟩
  · exfalso
    have hdeg := propositionDegrees.degrees.degrees K (SL4.group K) (SL4.reductive K)
      (SL4.stdFlag K) (SL4.stdData K)
    obtain ⟨r⟩ := hdeg.existence
    obtain ⟨_, hx, o, _, _, _⟩ := hdeg.both r (cascadeNegVecs_valid (K := K))
    have hpb_ne : pullConePsl4ToSl4 K b ≠ 0 := fun h0 =>
      hb (pullConePsl4ToSl4_injective K (h0.trans (map_zero _).symm))
    have hex : ∃ g ∈ (SL4.stdFlag K).plus,
        g.eval (((SL4.group K).coneAction (SL4.reductive K).smooth).orbitAt
          (coneEval _ hx) (pullConePsl4ToSl4 K b)) ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hpb_ne (o.lie.detects (pullConePsl4ToSl4 K b) h0)
    obtain ⟨g, _, hg⟩ := hex
    set x₀ : (SL4.group K).lie := ∑ i : (SL4.stdData K).cascade, cascadeNegVecs (K := K) i with hx₀
    have hx₀_eq : x₀ = (SL4.lieEquiv K).symm (cascadeX K) := cascadeNegVecs_sum
    set x' : (SL4.group K).lie := localAd g x₀
    have hx' : (SL4.group K).rsq x' = 0 := by
      rw [localAd_sq, hx, map_zero]
    have hev_eq :
        g.eval (((SL4.group K).coneAction (SL4.reductive K).smooth).orbitAt
          (coneEval x₀ hx) (pullConePsl4ToSl4 K b)) =
        coneEval x' hx' (pullConePsl4ToSl4 K b) := by
      have h1 := AlgebraAction.orbitAt_comp (X := (SL4.group K).coneAction (SL4.reductive K).smooth)
        (y := coneEval x₀ hx) (R := K) g
      have h2 := AlgebraAction.point_at (X := (SL4.group K).coneAction (SL4.reductive K).smooth)
        (y := coneEval x₀ hx) (R := K) g⁻¹
      have h3 := coneEval_translate (SL4.reductive K).smooth x₀ hx g hx' rfl
      have h1' := AlgHom.congr_fun h1 (pullConePsl4ToSl4 K b)
      have h2' := AlgHom.congr_fun h2 (pullConePsl4ToSl4 K b)
      have h3' := AlgHom.congr_fun h3 (pullConePsl4ToSl4 K b)
      have hbase : base K g⁻¹ = g⁻¹ := by
        apply Point.ext; apply AlgHom.ext; intro c; rfl
      rw [hbase] at h2'
      calc
        g.eval (((SL4.group K).coneAction (SL4.reductive K).smooth).orbitAt
            (coneEval x₀ hx) (pullConePsl4ToSl4 K b))
            = ((SL4.group K).coneAction (SL4.reductive K).smooth).point
                ((Algebra.ofId K K).comp (coneEval x₀ hx)) g⁻¹ (pullConePsl4ToSl4 K b) := h1'
        _ = coneEval x₀ hx (((SL4.group K).coneAction (SL4.reductive K).smooth).act g⁻¹
              (pullConePsl4ToSl4 K b)) := h2'
        _ = coneEval x' hx' (pullConePsl4ToSl4 K b) := h3'.symm
    rw [hev_eq] at hg
    set y₀ : (SL4.group K).lie := (SL4.lieEquiv K).symm (cascadeY K) with hy₀
    set y' : (SL4.group K).lie := localAd g y₀
    have hbr0 : (restrictedLieOfGroup (SL4.group K)).bracket y₀ x₀ = SL4.I_lie K := by
      rw [hx₀_eq]
      apply (SL4.lieRestrictedEquiv K).toLinearEquiv.injective
      have h1 := (SL4.lieRestrictedEquiv K).map_bracket' y₀ ((SL4.lieEquiv K).symm (cascadeX K))
      change (SL4.lieEquiv K) ((restrictedLieOfGroup (SL4.group K)).bracket y₀
          ((SL4.lieEquiv K).symm (cascadeX K))) =
        (sl4RLie K).bracket ((SL4.lieEquiv K) y₀)
          ((SL4.lieEquiv K) ((SL4.lieEquiv K).symm (cascadeX K))) at h1
      change (SL4.lieEquiv K) _ = (SL4.lieEquiv K) (SL4.I_lie K)
      rw [h1, hy₀, (SL4.lieEquiv K).apply_symm_apply, (SL4.lieEquiv K).apply_symm_apply,
        (sl4RLie K).bracket_comm, cascadeX_bracket_cascadeY, SL4.I_lie,
        (SL4.lieEquiv K).apply_symm_apply]
    have hbr' : (restrictedLieOfGroup (SL4.group K)).bracket y' x' = SL4.I_lie K := by
      rw [sl4_localAd_bracket, hbr0, sl4_localAd_I_lie]
    have hderiv := congrArg
      (fun w => coneEval x' hx' (((SL4.group K).coneAction (SL4.reductive K).smooth).deriv y' w))
      hab
    simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul, map_zero] at hderiv
    rw [coneDeriv_pullConePsl4_eq_zero x' y' hx' hbr' a,
      coneDeriv_pullConePsl4_eq_zero x' y' hx' hbr' b,
      coneDeriv_uSL4_eq_one x' y' hx' hbr',
      zero_add, mul_one, mul_zero, add_zero] at hderiv
    exact hg hderiv

/-- **Unconditional** linear independence of `{1, uSL4 K}` over `k[N_{g₂}]` inside `k[N_{SL₄}]`. -/
theorem g2Cone_linearIndependent (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    ∀ a b : g2Cone K, pullConeG2ToSl4 K a + pullConeG2ToSl4 K b * uSL4 K = 0 →
      a = 0 ∧ b = 0 := by
  intro a b hab
  obtain ⟨ha, hb⟩ := psl4Cone_linearIndependent K ((conePsl4ToG2 K).symm a)
    ((conePsl4ToG2 K).symm b) hab
  exact ⟨(conePsl4ToG2 K).symm.injective (ha.trans (map_zero _).symm),
    (conePsl4ToG2 K).symm.injective (hb.trans (map_zero _).symm)⟩

/-- **Unconditional** free `k[N_{psl₄}]`-module basis `{1, uSL4 K}` of `k[N_{SL₄}]`. -/
def psl4ConeFreeBasis (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    letI := (pullConePsl4ToSl4 K).toRingHom.toAlgebra
    Module.Basis (Fin 2) (psl4Cone K) (SL4.group K).Cone :=
  freeBasisFin2 (pullConePsl4ToSl4 K).toRingHom (uSL4 K)
    (uSL4_span_psl4 K) (psl4Cone_linearIndependent K)

theorem psl4ConeFreeBasis_zero (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    (psl4ConeFreeBasis K) 0 = 1 :=
  freeBasisFin2_zero _ _ _ _

theorem psl4ConeFreeBasis_one (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    (psl4ConeFreeBasis K) 1 = uSL4 K :=
  freeBasisFin2_one _ _ _ _

/-- **Unconditional** free `k[N_{g₂}]`-module basis `{1, uSL4 K}` of `k[N_{SL₄}]`. -/
def g2ConeFreeBasis (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    letI := (pullConeG2ToSl4 K).toRingHom.toAlgebra
    Module.Basis (Fin 2) (g2Cone K) (SL4.group K).Cone :=
  freeBasisFin2 (pullConeG2ToSl4 K).toRingHom (uSL4 K)
    (uSL4_span_g2 K) (g2Cone_linearIndependent K)

theorem g2ConeFreeBasis_zero (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    (g2ConeFreeBasis K) 0 = 1 :=
  freeBasisFin2_zero _ _ _ _

theorem g2ConeFreeBasis_one (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    (g2ConeFreeBasis K) 1 = uSL4 K :=
  freeBasisFin2_one _ _ _ _

theorem pullConePsl4ToSl4_finite (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    (pullConePsl4ToSl4 K).toRingHom.Finite :=
  finite_of_freeBasisFin2 (pullConePsl4ToSl4 K).toRingHom (uSL4 K)
    (uSL4_span_psl4 K) (psl4Cone_linearIndependent K)

theorem pullConeG2ToSl4_finite (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    (pullConeG2ToSl4 K).toRingHom.Finite :=
  finite_of_freeBasisFin2 (pullConeG2ToSl4 K).toRingHom (uSL4 K)
    (uSL4_span_g2 K) (g2Cone_linearIndependent K)

/-- **Unconditional** field degree `[Frac k[N_{SL₄}] : Frac k[N_{psl₄}]] = 2`. -/
theorem pullConePsl4ToSl4_field_degree (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    letI : IsDomain (psl4Cone K) := psl4Cone_isDomain K
    letI : IsDomain (SL4.group K).Cone := SL4.cone_isDomain K
    Degree.degree (pullConePsl4ToSl4 K).toRingHom
      (algHom_toRingHom_injective (pullConePsl4ToSl4 K) (pullConePsl4ToSl4_injective K)) = 2 := by
  let := psl4Cone_isDomain K
  let := SL4.cone_isDomain K
  exact degree_two_of_freeBasisFin2 (pullConePsl4ToSl4 K).toRingHom
    (algHom_toRingHom_injective (pullConePsl4ToSl4 K) (pullConePsl4ToSl4_injective K))
    (uSL4 K) (uSL4_span_psl4 K) (psl4Cone_linearIndependent K)

/-- **Unconditional** field degree `[Frac k[N_{SL₄}] : Frac k[N_{g₂}]] = 2`. -/
theorem pullConeG2ToSl4_field_degree (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    letI : IsDomain (g2Cone K) := g2Cone_isDomain K
    letI : IsDomain (SL4.group K).Cone := SL4.cone_isDomain K
    Degree.degree (pullConeG2ToSl4 K).toRingHom
      (algHom_toRingHom_injective (pullConeG2ToSl4 K) (pullConeG2ToSl4_injective K)) = 2 := by
  let := g2Cone_isDomain K
  let := SL4.cone_isDomain K
  exact degree_two_of_freeBasisFin2 (pullConeG2ToSl4 K).toRingHom
    (algHom_toRingHom_injective (pullConeG2ToSl4 K) (pullConeG2ToSl4_injective K))
    (uSL4 K) (uSL4_span_g2 K) (g2Cone_linearIndependent K)

private theorem degree_sqMapDiff_eq_four {K Q B₂ H₂ : Type} [Field K] [CharP K 2]
    [CommRing Q] [Algebra K Q] [CommRing B₂] [Algebra K B₂] [CommRing H₂] [Algebra K H₂]
    (D : Differential K Q) (heval : Function.Injective D.eval)
    [IsDomain D.Cone] [IsDomain D.H] [IsDomain B₂] [IsDomain H₂]
    (p : D.Cone →ₐ[K] B₂) (hp : Function.Injective p)
    (s₂ : B₂ →+* H₂) (hs₂ : Function.Injective s₂)
    (e : D.H ≃ₐ[K] H₂)
    (hcomm : ∀ b, s₂ (p b) = e (sqMapDiff D heval b))
    (hdp : Degree.degree p.toRingHom hp = 2) (hd₂ : Degree.degree s₂ hs₂ = 2) :
    Degree.degree (sqMapDiff D heval) (sqMapDiff_injective D heval) = 4 := by
  have h1 := Degree.degree_comp p.toRingHom hp s₂ hs₂
  have h2 := Degree.degree_comp (sqMapDiff D heval) (sqMapDiff_injective D heval)
    e.toRingHom e.injective
  have hcong :
      Degree.degree (s₂.comp p.toRingHom) (hs₂.comp hp) =
      Degree.degree (e.toRingHom.comp (sqMapDiff D heval))
        (e.injective.comp (sqMapDiff_injective D heval)) :=
    Degree.degree_congr _ _ _ fun b => hcomm b
  have hbij : Degree.degree e.toRingHom e.injective = 1 :=
    Degree.degree_bijective e.toRingHom e.injective e.surjective
  rw [hdp, hd₂] at h1
  rw [hbij, mul_one] at h2
  exact h2.trans (hcong.symm.trans h1.symm)

/-- **Unconditional** field degree `[Frac H(psl₄) : k(N_{psl₄})²] = 4`. -/
theorem psl4_sqMap_field_degree (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    letI : IsDomain (psl4Cone K) := psl4Cone_isDomain K
    letI : IsDomain (psl4D K).H := psl4H_isDomain K
    Degree.degree (R := psl4Cone K) (S := (psl4D K).H)
      (sqMapDiff (psl4D K) (eval_psl4D_injective K))
      (sqMapDiff_injective (psl4D K) (eval_psl4D_injective K)) = 4 := by
  let := psl4Cone_isDomain K
  let := psl4H_isDomain K
  let := SL4.cone_isDomain K
  let := SL4.H_isDomain K
  exact degree_sqMapDiff_eq_four (psl4D K) (eval_psl4D_injective K)
    (pullConePsl4ToSl4 K) (pullConePsl4ToSl4_injective K)
    (sqMapH (SL4.group K) (SL4.reductive K)) (sqMapH_injective (SL4.group K) (SL4.reductive K))
    (cohomPsl4ToSl4 K) (sqMapPsl4_comm K)
    (pullConePsl4ToSl4_field_degree K)
    (SL4.sqMapH_field_degree K)

/-- **Unconditional** field degree `[Frac H(g₂) : k(N_{g₂})²] = 4`. -/
theorem g2_sqMap_field_degree (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    letI : IsDomain (g2Cone K) := g2Cone_isDomain K
    letI : IsDomain (g2D K).H := g2H_isDomain K
    Degree.degree (R := g2Cone K) (S := (g2D K).H)
      (sqMapDiff (g2D K) (eval_g2D_injective K))
      (sqMapDiff_injective (g2D K) (eval_g2D_injective K)) = 4 := by
  let := g2Cone_isDomain K
  let := g2H_isDomain K
  let := SL4.cone_isDomain K
  let := SL4.H_isDomain K
  exact degree_sqMapDiff_eq_four (g2D K) (eval_g2D_injective K)
    (pullConeG2ToSl4 K) (pullConeG2ToSl4_injective K)
    (sqMapH (SL4.group K) (SL4.reductive K)) (sqMapH_injective (SL4.group K) (SL4.reductive K))
    (cohomG2ToSl4 K) (sqMapG2_comm K)
    (pullConeG2ToSl4_field_degree K)
    (SL4.sqMapH_field_degree K)

end ConcreteConeUnconditional

end
end CharTwo.G2SL4
