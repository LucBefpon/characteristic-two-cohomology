import CharTwo.VertexSchemeB
import CharTwo.SymbolIndexWeights

/-!
# Height stages as greatest rational submodules

Here both subrepresentation and eigenspace are tested on arbitrary
commutative algebras. In particular there is no finite dimensionality
assumption on either the given ambient representation or the competitors.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
variable {K A M : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag}
    (d : F.Data)

variable [Infinite K] (V : G.Representation M) (hd : G.separating)

include hd in
theorem schemeWeight_subobject (S : Submodule K M) (U : G.Representation S)
    (hu : U.TestMap V S.subtype) (a : F.P) (x : S) :
    x ∈ d.schemeWeight U a ↔ x.val ∈ d.schemeWeight V a := by
  have he := (Representation.intertwines_points hd U V S.subtype).mp
    ((Representation.intertwines_test U V S.subtype).mpr hu)
  rw [d.schemeWeight_eq,d.schemeWeight_eq,d.eig_iff,d.eig_iff]
  apply forall_congr'
  intro t
  rw [← S.subtype_injective.eq_iff,← he,map_smul]
  rfl

/-- The rational submodules all of whose weights have height at most m. -/
def belowHeight (m : ℤ) : Set (Submodule K M) := { S |
  ∃ U : G.Representation S, U.TestMap V S.subtype ∧
    ∀ (a : F.P) (x : S), x ∈ d.schemeWeight U a → x ≠ 0 → d.height a ≤ m }

include hd in
theorem belowHeight_eq (m : ℤ) :
    d.belowHeight V m = {S : Submodule K M |
      (∀ u : G.Dual, ∀ x ∈ S, V.action u x ∈ S) ∧
      (∀ i : F.P, ∀ x ∈ S, x ∈ d.weight V i → x ≠ 0 → d.height i ≤ m)} := by
  ext S
  constructor
  · rintro ⟨U,ht,hw⟩
    have he := (Bar.FiniteGroup.intertwines_all _ _ _).mp
      ((Representation.intertwines_test U V S.subtype).mpr ht)
    constructor
    · intro u x hx
      have h := he u (⟨x,hx⟩ : S)
      change _ ∈ S
      exact (show V.action u x = (U.action u (⟨x,hx⟩ : S)).val from h) ▸
        (U.action u (⟨x,hx⟩ : S)).property
    intro a x hx hwx hn
    apply hw a ⟨x,hx⟩ _ (fun e => hn (congrArg Subtype.val e))
    rw [d.schemeWeight_subobject V hd S U ht,d.schemeWeight_eq]
    exact hwx
  · rintro ⟨hs,hw⟩
    obtain ⟨U,hu⟩ := Representation.induce V S.subtype S.subtype_injective (fun u x => by
      rw [Submodule.range_subtype]
      exact hs u x x.property)
    have ht := (Representation.intertwines_test _ _ _).mp hu
    refine ⟨U,ht,fun a x hx hn => ?_⟩
    have he := (d.schemeWeight_subobject V hd S U ht a x).mp hx
    rw [d.schemeWeight_eq] at he
    exact hw a x.val x.property he (fun e => hn (Subtype.ext e))

include hd in
theorem W_greatest_scheme (m : ℤ) : IsGreatest (d.belowHeight V m) (d.W V m) := by
  rw [d.belowHeight_eq V hd m]
  exact d.W_greatest hd V m

end
end CharTwo.AffineGroup.Flag.Data

