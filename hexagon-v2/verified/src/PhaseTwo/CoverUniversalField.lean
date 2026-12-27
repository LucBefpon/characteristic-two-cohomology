import PhaseTwo.CoverUniversalFieldDescent
import PhaseTwo.CoverUnique

/-!
# Universal property and comparison over an arbitrary ground field

Simple connectivity is tested after scalar extension. Perfectness of
the geometric source makes the unique geometric lift descend through
the double tensor even over an imperfect ground field.
-/

noncomputable section
namespace PhaseTwo.CoverField
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open _root_.PhaseTwo.DerivedCover Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K L A B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {H : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C}
    {π : Y.Hom H} {ρ : Z.Hom H}

theorem iso_hom_injective {u v : Y.Isomorphism Z} (h : u.hom = v.hom) : u = v := by
  have hinv : u.inv = v.inv := calc
    u.inv = u.inv.comp (v.hom.comp v.inv) := by rw [v.right]; rfl
    _ = (u.inv.comp u.hom).comp v.inv := by rw [h]; rfl
    _ = v.inv := by rw [u.left]; rfl
  cases u
  cases v
  cases h
  cases hinv
  rfl

variable [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType K B] [Algebra.FiniteType K C]

theorem universal_geometric (hπ : SchemeCover (π.scalarExtension L))
    (hp : _root_.commutator ((Y.extendField L).Point L) = ⊤)
    (hz : (Z.extendField L).Reductive) (hρ : CentralIsogeny (ρ.scalarExtension L)) :
    ∃! f : Y.Hom Z, ρ.comp f = π := by
  obtain ⟨f,hf,hu⟩ := Cover.universal hπ hz hρ
  obtain ⟨u,he⟩ := lift_descends (Rep.centralIsogeny_of_extension L hρ) hf hp
    ((Y.extendField L).separating_of_smooth hπ.reductive.smooth)
  refine ⟨u,field_hom_injective L ?_,fun v hv => field_hom_injective L ?_⟩
  · change (ρ.comp u).scalarExtension L = π.scalarExtension L
    rw [field_comp,he,hf]
  change v.scalarExtension L = u.scalarExtension L
  rw [he]
  exact hu (v.scalarExtension L) ((field_comp L v ρ).symm.trans
    (congrArg (fun e => e.scalarExtension L) hv))

theorem universal (hπ : SchemeCover (π.scalarExtension L))
    (hp : _root_.commutator ((Y.extendField L).Point L) = ⊤)
    (hz : Z.Reductive) (hρ : CentralIsogeny ρ) :
    ∃! f : Y.Hom Z, ρ.comp f = π :=
  universal_geometric hπ hp (hz.extendField L) (Clauses.centralIsogeny_scalarExtension L hρ)

theorem compare (hπ : SchemeCover (π.scalarExtension L))
    (hp : _root_.commutator ((Y.extendField L).Point L) = ⊤)
    (hρ : SchemeCover (ρ.scalarExtension L))
    (hq : _root_.commutator ((Z.extendField L).Point L) = ⊤) :
    ∃! e : Y.Isomorphism Z, ρ.comp e.hom = π := by
  obtain ⟨u,hu,hU⟩ := universal_geometric hπ hp hρ.reductive hρ.isogeny
  obtain ⟨v,hv,_⟩ := universal_geometric hρ hq hπ.reductive hπ.isogeny
  have hl : v.comp u = Hom.id Y := by
    apply (universal_geometric hπ hp hπ.reductive hπ.isogeny).unique
    · change (π.comp v).comp u = _
      rw [hv,hu]
    rfl
  have hr : u.comp v = Hom.id Z := by
    apply (universal_geometric hρ hq hρ.reductive hρ.isogeny).unique
    · change (ρ.comp u).comp v = _
      rw [hu,hv]
    rfl
  exact ⟨⟨u,v,hl,hr⟩,hu,fun e he => iso_hom_injective (hU e.hom he)⟩

end PhaseTwo.CoverField
