import IndBChartCover

/-!
The usual chart description of global sections. The input consists
only of regular functions on the finitely many U charts satisfying the
scalar transition rule on overlaps. A global right inverse over every
affine base is constructed by gluing these local functions.
-/
noncomputable section
namespace IndB.Cell.Atlas
open CharTwo CharTwo.AffineGroup Principal
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B C R S T : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  {G : AffineGroup K A} {U : AffineGroup K C} {D : AffineGroup K B}
  {i : U.Hom G} {j : D.Hom G} {hj : j.ClosedImmersion}
  (L : Atlas i hj) (χ : D.NaturalCharacter)

/-- Čech equalizer for the line in the given trivializations. -/
def regular (R : Type) [CommRing R] [Algebra K R] :
    Submodule R (L.tags → R ⊗[K] C) where
  carrier := {x | ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S)
    (t s : L.tags) (u v : U.Point S) (e : chart i hj t.val u = chart i hj s.val v),
      eval f v (x s) = (transitionUnit χ e : S) * eval f u (x t)}
  zero_mem' := by
    intro S _ _ f t s u v e
    simp [eval]
  add_mem' := by
    intro x y hx hy S _ _ f t s u v e
    rw [Pi.add_apply, Pi.add_apply]
    unfold eval at *
    rw [map_add,map_add,hx f t s u v e,hy f t s u v e,mul_add]
  smul_mem' := by
    intro r x hx S _ _ f t s u v e
    rw [Pi.smul_apply,Pi.smul_apply,eval_smul,eval_smul,hx f t s u v e,mul_left_comm]

variable {L χ} (x : L.regular χ R)

def localValue (f : R →ₐ[K] S) (t : L.tags) (u : U.Point S) : Total hj χ S :=
  lineChart i hj χ t.val (u,eval f u (x.val t))

theorem local_map (f : R →ₐ[K] S) (a : S →ₐ[K] T) (t : L.tags) (u : U.Point S) :
    (localValue x f t u).res a = localValue x (a.comp f) t (Point.extend a u) := by
  rw [localValue,lineChart_map,localValue,eval,product_apply]
  rfl

theorem local_eq (f : R →ₐ[K] S) (t s : L.tags) (u v : U.Point S)
    (e : chart i hj t.val u = chart i hj s.val v) :
    localValue x f t u = localValue x f s v :=
  (transition_formula χ e _ _).mpr (x.property f t s u v e)

/-- Agreement is required after all further restrictions. -/
def Fits (f : R →ₐ[K] S) (q : FlagSpace hj S) (y : Total hj χ S) : Prop :=
  ∀ {T : Type} [CommRing T] [Algebra K T] (a : S →ₐ[K] T)
    (t : L.tags) (u : U.Point T), q.res a = chart i hj t.val u →
      y.res a = localValue x (a.comp f) t u

theorem glue (f : R →ₐ[K] S) (q : FlagSpace hj S) :
    ∃! y : Total hj χ S, Fits x f q y := by
  obtain ⟨s,hs,h⟩ := L.refine q
  choose tag u hu using h
  let a := fun r : s => loc K r.val
  let p := fun r : s => localValue x ((a r).comp f) (tag r) (u r)
  obtain ⟨y,hy,_⟩ := line_sheaf hj χ (fun r : s => Localization.Away r.val) a
    (fppf _ hs) p (by
      intro V _ _ r r' v w e
      unfold p
      rw [local_map,local_map,←AlgHom.comp_assoc,←AlgHom.comp_assoc,e]
      apply local_eq
      rw [←chart_map,←chart_map,←hu,←hu,Presentation.Space.res_comp,Presentation.Space.res_comp]
      exact congrArg (fun k => q.res k) e)
  refine ⟨y,?_,?_⟩
  · intro T _ _ b t v hv
    apply Principal.ext_map (line_sheaf hj χ) hs b
    intro r l hl
    rw [Presentation.Space.res_comp,←hl,←Presentation.Space.res_comp,hy]
    unfold p
    rw [local_map,local_map,←AlgHom.comp_assoc,←AlgHom.comp_assoc,hl]
    apply local_eq
    rw [←chart_map,←chart_map,←hu,←hv,Presentation.Space.res_comp,Presentation.Space.res_comp,hl]
  intro z hz
  apply Principal.ext (line_sheaf hj χ) hs
  intro r
  exact (hz _ (tag r) (u r) (hu r)).trans (hy r).symm

def assemble : H0 hj χ R where
  morphism := {
    app := fun f q => (glue x f q).choose
    natural := by
      intro S T _ _ _ _ f b q
      apply (glue x (b.comp f) (q.res b)).choose_spec.2
      intro V _ _ a t u he
      exact (glue x f q).choose_spec.1 (a.comp b) t u he }
  section_eq := by
    intro S _ _ f q
    obtain ⟨s,hs,h⟩ := L.refine q
    apply Principal.ext (flag_sheaf hj) hs
    intro r
    obtain ⟨t,u,hu⟩ := h r
    change (π hj χ (glue x f q).choose).res (loc K r.val) = _
    rw [π_res,(glue x f q).choose_spec.1 _ t u hu,localValue,lineChart_π,hu]

#print axioms glue
#print axioms assemble
end IndB.Cell.Atlas
