import PhaseTwo.RepDEtaleEqual

/-!
# Étaleness is detected after any field extension

The lifting criterion descends for arbitrary affine algebras. Finite
type over the base fields supplies relative finite presentation.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A B R S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [CommRing S] [CommRing T]

open _root_.PhaseTwo.Clauses
open Algebra.TensorProduct
variable (L : Type) [Field L] [Algebra K L]

open _root_.PhaseTwo.Etale
variable {f : A →ₐ[K] B} [Algebra K R] [Algebra K S] [Algebra K T]


theorem lifts_of_extensionMap (h : Lifts (extensionMap L f)) : Lifts f := by
  intro R S _ _ _ _ z hz hn a b he
  let i : R →ₐ[K] L ⊗[K] R := includeRight
  let l : L →ₐ[K] L ⊗[K] R := includeLeft
  have hi : Function.Injective i := extension_injective L R
  obtain ⟨U,_,_,j,w,sq,hw,hw'⟩ := nil_square i hz hn
  have hj := extension_square_inj L sq
  have hc : w.comp (i.comp a) = (j.comp b).comp f := by
    rw [← AlgHom.comp_assoc,← sq.square,AlgHom.comp_assoc,he,AlgHom.comp_assoc]
  obtain ⟨c,⟨hb,ha⟩,hu⟩ := lifts_over_extension h l hw hw' _ _ hc
  have ht : Compatible i c := extension_lift_compatible h l hz hn sq c ha hb
  obtain ⟨u,hf⟩ := compatible_descent (show FaithfullyFlat i.toRingHom from
    faithful_extension L R) c ht
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · have e : j.comp (z.comp u) = j.comp b := by
      rw [← AlgHom.comp_assoc,sq.square,AlgHom.comp_assoc,hf,hb]
    exact AlgHom.ext fun x => hj (DFunLike.congr_fun e x)
  · have e : i.comp (u.comp f) = i.comp a := by
      rw [← AlgHom.comp_assoc,hf,ha]
    exact AlgHom.ext fun x => hi (DFunLike.congr_fun e x)
  rintro v ⟨hv,hv'⟩
  have e : i.comp v = c := hu _ ⟨by
    rw [← AlgHom.comp_assoc,← sq.square,AlgHom.comp_assoc,hv],by
    rw [AlgHom.comp_assoc,hv']⟩
  exact AlgHom.ext fun x => hi (DFunLike.congr_fun (e.trans hf.symm) x)

theorem lifting_extension_iff (f : A →ₐ[K] B) :
    Lifts (extensionMap L f) ↔ Lifts f :=
  ⟨lifts_of_extensionMap L,lifts_extensionMap L⟩

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem etale_extension_iff (f : A →ₐ[K] B) :
    Certificate (extensionMap L f) ↔ Certificate f :=
  ⟨fun h => Lifts.certificate (lifts_of_extensionMap L h.lifts),
   fun h => Lifts.certificate (lifts_extensionMap L h.lifts)⟩

theorem etale_isogeny_extension_iff {X : AffineGroup K B} {G : AffineGroup K A} (π : X.Hom G) :
    Certificate (π.scalarExtension L).pull ↔ Certificate π.pull :=
  etale_extension_iff L π.pull

end PhaseTwo.Rep
