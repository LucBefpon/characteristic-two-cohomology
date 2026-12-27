import SchemeMarkedSymbols
import SchemeMarkedStrict
import CharTwo.LocalCongruence

/-!
# The graded square for the actual isomorphism of invariant stalks

The filtration on each invariant stalk is the inverse image from the
ordinary stalk. We use the existing transport of filtered isomorphisms
and compare it with the ordinary cone reduction on the actual maps.
-/
namespace SchemeMarked
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.Extension.TangentAndRees
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Multiplicity PhaseTwo.Spectrum
open PhaseTwo.Manuscript.Local.Germ IsLocalRing
set_option autoImplicit false
set_option maxHeartbeats 1150000

section
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {U : Subalgebra K R} {V : Subalgebra K S}
    {p : R →ₐ[K] K} {r : S →ₐ[K] K} {I : Ideal R} {J : Ideal S}

private theorem induced_base (hp : RingHom.ker p = I) (U : Subalgebra K R) (q : ℕ) (a : U) :
    η (p.comp U.val) a ∈ inducedOrder p U I q ↔ a ∈ subFilt I U q := by
  rw [inducedOrder_eq p U hp]
  change orderGerm p U (η (p.comp U.val) a) ∈ maximalIdeal (Stalk p) ^ q ↔ _
  rw [orderGerm, germMap_base, eta_power, hp]
  rfl

theorem localized_strict (hp : RingHom.ker p = I) (hr : RingHom.ker r = J)
    (e : U ≃ₐ[K] V) (hs : ∀ q a, a ∈ subFilt I U q ↔ e a ∈ subFilt J V q)
    (E : Stalk (p.comp U.val) ≃ₐ[K] Stalk (r.comp V.val))
    (hE : ∀ a, E (η (p.comp U.val) a) = η (r.comp V.val) (e a))
    (q : ℕ) (z : Stalk (p.comp U.val)) :
    z ∈ inducedOrder p U I q ↔ E z ∈ inducedOrder r V J q := by
  obtain ⟨d, a, hd, ha⟩ := numerator (p.comp U.val) z
  have hu := (η_unit (p.comp U.val) (hd.trans_ne one_ne_zero)).pow 2
  rw [← Ideal.unit_mul_mem_iff_mem _ hu, ← Ideal.unit_mul_mem_iff_mem _ (hu.map E),
    ← map_mul E, ha, hE, induced_base hp, induced_base hr, hs]

theorem localized_grCongr (hp : RingHom.ker p = I) (hr : RingHom.ker r = J)
    (e : U ≃ₐ[K] V) (hs : ∀ q a, a ∈ subFilt I U q ↔ e a ∈ subFilt J V q)
    (E : Stalk (p.comp U.val) ≃ₐ[K] Stalk (r.comp V.val))
    (hE : ∀ a, E (η (p.comp U.val) a) = η (r.comp V.val) (e a))
    (H : ∀ q z, z ∈ inducedOrder p U I q ↔ E z ∈ inducedOrder r V J q)
    (z : Gr (subFilt I U)) :
    CharTwo.Local.grCongr _ _ E H (localizeOrder _ _ hp z) =
      localizeOrder _ _ hr (CharTwo.Local.grCongr _ _ e hs z) := by
  induction z using gr_induction _ with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | hom q a ha =>
    rw [localizeOrder_term, CharTwo.Local.grCongr_term, CharTwo.Local.grCongr_term,
      localizeOrder_term]
    exact term_congr _ (hE a)
end

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {red : G.Reductive} {x : Null G} {e : lieRing red x ≃ₐ[K] groupRing red x}

theorem ordinary_strict (he : RestrictedSplitting red x e) (q : ℕ) (a : lieRing red x) :
    a ∈ subFilt (lieVertex red x) (lieRing red x) q ↔ e a ∈ orderAtOne red x q :=
  (restricted_strict he q a).symm

theorem ordinary_square (he : RestrictedSplitting red x e)
    (z : Gr (subFilt (lieVertex red x) (lieRing red x))) :
    (actualSymbols red x (CharTwo.Local.grCongr _ _ e (ordinary_strict he) z)).val =
      lieTangentEquiv red x (grIncl (lieVertex red x) (lieRing red x) z) := by
  induction z using gr_induction _ with
  | zero => simp only [map_zero, Subalgebra.coe_zero]
  | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]
  | hom q a ha =>
    rw [CharTwo.Local.grCongr_term, grIncl_term]
    exact restricted_initial he q a ha

def lieLocalization (red : G.Reductive) (x : Null G) :
    Tangent (lieVertex red x) ≃ₐ[K] Tangent (maximalIdeal (Stalk (lieOrigin red x))) :=
  (changeGr K (congrArg adic (lie_ideal_eq red x).symm)).trans (coneAt _)

def vertexReduction (red : G.Reductive) (x : Null G) :
    Tangent (maximalIdeal (Stalk (groupOne red x))) →ₐ[K]
      Tangent (maximalIdeal (Stalk (lieOrigin red x))) :=
  (lieLocalization red x).toAlgHom.comp ((lieTangentEquiv red x).symm.toAlgHom.comp
    ((tangentMap red x).comp (vertexLocalization red x).symm.toAlgHom))

theorem reduction_on_invariants (red : G.Reductive) (x : Null G)
    (z : Gr (groupOrder red x)) :
    vertexReduction red x (orderInCone _ (groupRing red x) (group_ideal_eq red x) z) =
      lieLocalization red x ((lieTangentEquiv red x).symm (vertexSymbols red x z).val) := by
  rw [vertexSymbols_val]
  rfl

private theorem transfer_base (he : RestrictedSplitting red x e)
    (b : Gr (subFilt (lieVertex red x) (lieRing red x))) :
    vertexReduction red x (orderInCone _ (groupRing red x) (group_ideal_eq red x)
        (localizeOrder _ (groupRing red x) (group_ideal_eq red x)
          (CharTwo.Local.grCongr _ _ e (ordinary_strict he) b))) =
      orderInCone _ (lieRing red x) (lie_ideal_eq red x)
        (localizeOrder _ (lieRing red x) (lie_ideal_eq red x) b) := by
  let v := CharTwo.Local.grCongr _ _ e (ordinary_strict he) b
  let w := localizeOrder _ (groupRing red x) (group_ideal_eq red x) v
  have hc : (vertexSymbols red x w).val =
      lieTangentEquiv red x (grIncl (lieVertex red x) (lieRing red x) b) :=
    (congrArg Subtype.val (vertexSymbols_localize red x v)).trans (ordinary_square he b)
  have hd := (congrArg (lieTangentEquiv red x).symm hc).trans
    ((lieTangentEquiv red x).symm_apply_apply _)
  exact (reduction_on_invariants red x w).trans
    ((congrArg (lieLocalization red x) hd).trans
      (orderInCone_square _ (lieRing red x) (lie_ideal_eq red x) b).symm)

theorem transfer_square (he : RestrictedSplitting red x e)
    (E : Stalk ((lieOrigin red x).comp (lieRing red x).val) ≃ₐ[K] Stalk ((groupOne red x).comp (groupRing red x).val))
    (hE : ∀ a, E (η ((lieOrigin red x).comp (lieRing red x).val) a) = η ((groupOne red x).comp (groupRing red x).val) (e a))
    (H : ∀ q z, z ∈ lieOrder red x q ↔ E z ∈ groupOrder red x q)
    (z : Gr (lieOrder red x)) :
    vertexReduction red x (orderInCone _ (groupRing red x) (group_ideal_eq red x)
        (CharTwo.Local.grCongr (lieOrder red x) (groupOrder red x) E H z)) =
      orderInCone _ (lieRing red x) (lie_ideal_eq red x) z := by
  obtain ⟨b, rfl⟩ := (localizeOrder _ (lieRing red x) (lie_ideal_eq red x)).surjective z
  have hs := localized_grCongr (lie_ideal_eq red x) (group_ideal_eq red x) e
    (ordinary_strict he) E hE H b
  exact (congrArg (fun t => vertexReduction red x
    (orderInCone _ (groupRing red x) (group_ideal_eq red x) t)) hs).trans (transfer_base he b)

end
end SchemeMarked

#print axioms SchemeMarked.localized_strict
#print axioms SchemeMarked.localized_grCongr
#print axioms SchemeMarked.ordinary_square
#print axioms SchemeMarked.reduction_on_invariants
#print axioms SchemeMarked.transfer_square
