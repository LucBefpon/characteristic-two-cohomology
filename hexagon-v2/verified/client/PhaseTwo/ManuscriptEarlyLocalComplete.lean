import PhaseTwo.ManuscriptEarlyLocalArrows
import PhaseTwo.OrbitFieldGradedLocalCompletion

/-! # Functorial maps and isomorphisms of actual adic completions -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Formal
open PhaseTwo.OrbitFieldGradedLocal

variable {x : A →ₐ[K] K} {y : B →ₐ[K] K} {f : A →ₐ[K] B}
    {S : Type} [CommRing S] [Algebra K S] {z : S →ₐ[K] K} {g : B →ₐ[K] S}

def jets (h : y.comp f = x) (r : ℕ) : Jets x r →ₐ[K] Jets y r :=
  Ideal.Quotient.liftₐ _ ((jet y r).comp f)
    (fun _ ha => (jet_eq_zero _ _ _).mpr (preserves_power h (r+1) ha))

theorem jets_apply (h : y.comp f = x) (r : ℕ) (a : A) :
    jets h r (jet x r a) = jet y r (f a) := rfl

theorem jets_cut (h : y.comp f = x) {r t : ℕ} (hrt : r ≤ t) (a : Jets x t) :
    cut y hrt (jets h t a) = jets h r (cut x hrt a) := by
  obtain ⟨b,rfl⟩ := jet_surj _ _ a
  rfl

def pull (h : y.comp f = x) : completion x →ₐ[K] completion y where
  toFun a := ⟨fun r => jets h r (a.val r),fun hrt =>
    (jets_cut h hrt _).trans (congrArg (jets h _) (a.property hrt))⟩
  map_one' := Subtype.ext (funext fun r => map_one (jets h r))
  map_zero' := Subtype.ext (funext fun r => map_zero (jets h r))
  map_add' a b := Subtype.ext (funext fun r => map_add (jets h r) (a.val r) (b.val r))
  map_mul' a b := Subtype.ext (funext fun r => map_mul (jets h r) (a.val r) (b.val r))
  commutes' c := Subtype.ext (funext fun r => (jets h r).commutes c)

theorem pull_project (h : y.comp f = x) (r : ℕ) (a : completion x) :
    projectJet y r (pull h a) = jets h r (projectJet x r a) := rfl

theorem pull_complete (h : y.comp f = x) (a : A) :
    pull h (complete x a) = complete y (f a) := rfl

theorem pull_bijective (h : y.comp f = x) (hf : JetAt f y) : Function.Bijective (pull h) := by
  have hb (r : ℕ) : Function.Bijective (jets h r) := by
    subst x
    obtain ⟨e,he⟩ := hf.jets r
    have eq : jets (f := f) (y := y) rfl r = e.toAlgHom := by
      apply AlgHom.ext
      intro t
      obtain ⟨a,rfl⟩ := jet_surj _ _ t
      exact (he a).symm
    rw [eq]
    exact e.bijective
  constructor
  · intro a b e
    exact Subtype.ext (funext fun r => (hb r).1 (congrArg (projectJet y r) e))
  intro b
  choose a ha using fun r => (hb r).2 (b.val r)
  refine ⟨⟨a,?_⟩,Subtype.ext (funext ha)⟩
  intro m n hmn
  apply (hb m).1
  rw [← jets_cut,ha,ha]
  exact b.property hmn

def iso (a : Arrow x y) : completion x ≃ₐ[K] completion y :=
  AlgEquiv.ofBijective (pull a.point) (pull_bijective _ a.jet)

end Formal

end
end PhaseTwo.Manuscript.Local
