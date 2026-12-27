import CharTwo.SymbolBiOrderSeries
import CharTwo.SymbolBiOrderDetection
import CharTwo.SymbolBiOrderIntersection

/-! # Rational actions on the subquotients of one height stage -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false

variable {K A B : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag}
  (d : F.Data) (X : G.AlgebraAction B) (m : ℤ)

/-- The actual rational quotient action, specified by its effect on classes. -/
def OnHeight (Y : G.Representation ((d.heightFiltration X).stepQuotient m)) : Prop :=
  ∀ (g : G.Point K) (x : d.W X.rep m), Y.onPoints g ((d.heightFiltration X).stepClass m x) =
    (d.heightFiltration X).stepClass m ⟨X.act g x.val,d.W_act X x.property g⟩

variable {d X m} {Y : G.Representation ((d.heightFiltration X).stepQuotient m)}
  {P : Submodule K B} {S : Finset d.Λ}

theorem HeightIso.height_rep (e : d.HeightIso X) (hd : G.separating) (m : ℤ) :
    ∃ Y : G.Representation ((d.heightFiltration X).stepQuotient m), d.OnHeight X m Y := by
  obtain ⟨_,_,_,_,_,_,_,W,Q,hW,hQ,_⟩ := e.direct_rational hd
  have hi := (Representation.intertwines_points hd _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr (hW m))
  have hq := (Representation.intertwines_points hd _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr (hQ m))
  refine ⟨Q m,fun g x => (hq g x).trans (congrArg _ (Subtype.ext ?_))⟩
  exact (hi g x).symm.trans (X.act_rep g x.val)

namespace OnHeight
variable (hy : d.OnHeight X m Y)
include hy

theorem unique (hd : G.separating) {T : G.Representation ((d.heightFiltration X).stepQuotient m)}
    (ht : d.OnHeight X m T) : Y = T := by
  apply Representation.equals_on_points hd
  intro g x
  obtain ⟨x,rfl⟩ := (d.heightFiltration X).stepClass_surjective m x
  exact (hy g x).trans (ht g x).symm

theorem class_test (hd : G.separating) :
    ∃ U : G.Representation (d.W X.rep m),
      Representation.TestMap U X.rep (d.W X.rep m).subtype ∧
      Representation.TestMap U Y ((d.heightFiltration X).stepClass m) := by
  obtain ⟨U,_,hu,hp⟩ := Representation.stable_rep hd ((d.split X.rep).level_stable m)
  refine ⟨U,hu,(Representation.intertwines_test _ _ _).mp
    ((Representation.intertwines_points hd _ _ _).mpr fun g x => ?_)⟩
  exact (hy g x).trans (congrArg _ (Subtype.ext
    ((X.act_rep g x.val).symm.trans (hp g x).symm)))

theorem image_stable (hs : Symbol.Weights.Stable X.rep.onPoints P) :
    Symbol.Weights.Stable Y.onPoints ((d.heightFiltration X).stepImage P m) := by
  rintro g _ ⟨x,hx,rfl⟩
  have hm : X.act g x.val ∈ P := (X.act_rep g x.val) ▸ hs g x.val hx
  exact ⟨⟨_,d.W_act X x.property g⟩,hm,(hy g x).symm⟩

theorem sections (e : d.HeightIso X) (g : G.Point K)
    (x : (d.heightFiltration X).stepQuotient m) (i : d.Λ) :
    e.sectionsAt m (Y.onPoints g x) i = inducedAct d.weights i.val g (e.sectionsAt m x i) := by
  obtain ⟨x,rfl⟩ := (d.heightFiltration X).stepClass_surjective m x
  rw [hy g x]
  exact e.readAt_action m i x g

theorem rows_test (e : d.HeightIso X) (hd : G.separating)
    {Z : G.AlgebraAction d.SectionSum} (hz : SectionAction hd Z) :
    Representation.TestMap Y Z.rep (e.sectionsAt m) := by
  apply (Representation.intertwines_test _ _ _).mp
  apply (Representation.intertwines_points hd _ _ _).mpr
  intro g x
  rw [Z.act_rep]
  apply DirectSum.ext
  intro i
  rw [hy.sections e]
  exact Subtype.ext (funext fun a => SectionAction.field hz g (e.sectionsAt m x) i a)

end OnHeight

namespace HeightIso
variable (e : d.HeightIso X) (m : ℤ)

def imageBlock (Y : G.Representation ((d.heightFiltration X).stepQuotient m))
    (hy : d.OnHeight X m Y) (hs : Symbol.Weights.Stable X.rep.onPoints P)
    (hr : ((d.heightFiltration X).stepImage P m).map (e.sectionsAt m) =
      d.sectionSupport S) :
    d.SectionBlock Y ⊥ ((d.heightFiltration X).stepImage P m) S where
  le := bot_le
  stable := hy.image_stable hs
  row := (e.sectionsAt m).domRestrict _
  range := by rw [LinearMap.range_domRestrict,hr]
  kernel x := by
    change e.sectionsAt m x.val = 0 ↔ x.val ∈ (⊥ : Submodule K _)
    rw [map_eq_zero_iff _ (e.sectionsAt_injective m),Submodule.mem_bot]
  action g x i := hy.sections e g x.val i

/-- The same block pulled back to the submodule before quotienting by
the preceding height. -/
def filteredBlock (U : G.Representation P)
    (hu : ∀ g x, (U.onPoints g x).val = X.rep.onPoints g x.val)
    (hr : ((d.heightFiltration X).stepImage P m).map (e.sectionsAt m) =
      d.sectionSupport S) :
    d.SectionBlock U ((d.W X.rep (m-1)).comap P.subtype) ((d.W X.rep m).comap P.subtype) S :=
  let T := (d.W X.rep m).comap P.subtype
  let r : T →ₗ[K] d.W X.rep m :=
    (P.subtype.comp T.subtype).codRestrict _ fun x => x.property
  let f := (e.sectionsAt m).comp (((d.heightFiltration X).stepClass m).comp r)
  { le := Submodule.comap_mono (d.W_mono _ (by omega))
    stable := fun g x hx => by
      change (U.onPoints g x).val ∈ d.W X.rep m
      rw [hu]
      exact (d.split X.rep).level_stable m g x.val hx
    row := f
    range := by
      rw [← hr]
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨_,⟨r x,x.val.property,rfl⟩,rfl⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
        exact ⟨⟨⟨x.val,hx⟩,x.property⟩,rfl⟩
    kernel := fun x => by
      change e.sectionsAt m ((d.heightFiltration X).stepClass m (r x)) = 0 ↔ _
      rw [map_eq_zero_iff _ (e.sectionsAt_injective m)]
      exact (d.heightFiltration X).stepClass_zero_iff (r x)
    action := fun g x i => by
      refine Eq.trans ?_ (e.readAt_action m i (r x) g)
      apply congrArg (e.readAt m i)
      exact Subtype.ext ((hu g x.val).trans (X.act_rep _ _)) }

end HeightIso
end CharTwo.AffineGroup.Flag.Data
