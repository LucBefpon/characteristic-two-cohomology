import CharTwo.VertexSchemeUnipotent

/-!
# The geometric unipotent radical via smooth closed subgroup schemes

Over a geometric field, the rational-points criterion is equivalent to
the triviality of every smooth connected normal closed subgroup scheme
of unipotent matrices. The ambient group is assumed reduced when going
from scheme normality tests to the criterion on rational points.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

/-- Every smooth connected normal unipotent closed subgroup scheme
is trivial. Normality, unipotence and triviality are tested over all
commutative K-algebras. Finite type of a closed subgroup follows from
finite type of G. -/
def SchemeRadical (G : AffineGroup K A) : Prop :=
  ∀ {B : Type} [CommRing B] [Algebra K B] (D : AffineGroup K B) (f : D.Hom G),
    f.ClosedImmersion → D.Smooth → D.SchemeConnected → f.SchemeNormal →
      f.SchemeUnipotent → D.TrivialScheme

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem Hull.RationalRadical.scheme (h : Hull.RationalRadical G) : G.SchemeRadical := by
  intro B _ _ D f hf hs hc hn hu
  let := hf.finite_type
  have hd := D.separating_of_smooth hs
  exact (hf.trivial_iff hd).mpr (h _ (hn K) hf.image_closed
    (f.image_connected ((hc.geometric hs) K)) hu.ground)

theorem SchemeRadical.ground [IsReduced A] (h : G.SchemeRadical) : Hull.RationalRadical G := by
  intro U hn hU hc hu
  have hg := G.separating_of_reduced
  have hd := Hull.separating U
  have hi := Hull.immersion U
  have he := Hull.rational U hU
  have hm : (Hull.incl U).SchemeUnipotent :=
    ((Hull.incl U).schemeUnipotent_iff hg hd).mpr (by rwa [he])
  have ht := h (Hull.scheme U) (Hull.incl U) hi (Hull.smooth U hc)
    (Hull.geometric U hc).scheme ((Hull.schemeNormal_iff U hg hU).mpr hn) hm
  exact he.symm.trans ((hi.trivial_iff hd).mp ht)

theorem rationalRadical_iff_scheme [IsReduced A] (G : AffineGroup K A) :
    Hull.RationalRadical G ↔ G.SchemeRadical :=
  ⟨Hull.RationalRadical.scheme,SchemeRadical.ground⟩

theorem schemeRadical_iff_intrinsic [IsReduced A] (G : AffineGroup K A) :
    G.SchemeRadical ↔
      ∀ {B : Type} [CommRing B] [Algebra K B] (D : AffineGroup K B) (f : D.Hom G),
        f.ClosedImmersion → D.Smooth → D.SchemeConnected → f.SchemeNormal →
          (Hom.id D).SchemeUnipotent → D.TrivialScheme := by
  constructor
  · intro h B _ _ D f hf hs hc hn hu
    let := hf.finite_type
    exact h D f hf hs hc hn
      ((hf.intrinsic_iff G.separating_of_reduced (D.separating_of_smooth hs)).mpr hu)
  intro h B _ _ D f hf hs hc hn hu
  let := hf.finite_type
  exact h D f hf hs hc hn
    ((hf.intrinsic_iff G.separating_of_reduced (D.separating_of_smooth hs)).mp hu)

end
end CharTwo.AffineGroup
