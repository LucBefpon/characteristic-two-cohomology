import RatRestrict

/-!
# Homogeneous termwise maps on a given honest sequence

The result records the action on every term, including with output
degree named by an equality. No choices of splittings are needed here.
-/

noncomputable section
namespace CharTwo.RatCoh.TermsFixed
open AffineGroup Bar.Alternate Bar.FiniteGroup
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [Module.Finite K A] (J : RationalTerms G) (q : ℕ)
  (f : ∀ i j, i+q = j → Mor (J.obj i) (J.obj j))

def packAt (i : ℕ) : J.model.term i →ₗ[G.Dual] J.model.space :=
  (J.terms.incl (i+q)).comp ((f i (i+q) rfl).comp
    ((projection J i).comp (J.model.term i).subtype))

def pack : Module.End G.Dual J.model.space := J.model.assemble (packAt J q f)

theorem pack_incl {i j : ℕ} (h : i+q = j) (x : (J.obj i).space) :
    pack J q f (J.inclusion i x) = J.inclusion j (f i j h x) := by
  subst j
  have hx : J.inclusion i x ∈ J.model.term i := J.terms.incl_mem i x
  refine (J.model.assemble_apply (packAt J q f) i hx).trans ?_
  exact congrArg (fun v => J.inclusion (i+q) (f i (i+q) rfl v)) (projection_incl J i x)

theorem pack_degree : J.model.Raises J.model (pack J q f) q := by
  intro i v hv
  obtain ⟨x, rfl⟩ : ∃ x, J.inclusion i x = v := hv
  exact ⟨_, (pack_incl J q f (j := i+q) rfl x).symm⟩

theorem pack_chain
    (c : ∀ i j (h : i+q = j) x,
      J.d j (f i j h x) =
        f (i+1) (j+1) ((Nat.succ_add i q).trans (congrArg Nat.succ h)) (J.d i x)) :
    J.model.Chain J.model (pack J q f) := by
  have e : J.model.d.comp (pack J q f) = (pack J q f).comp J.model.d := by
    apply J.model.linear_ext
    intro i v hv
    obtain ⟨x, rfl⟩ : ∃ x, J.inclusion i x = v := hv
    change J.model.d (pack J q f (J.inclusion i x)) = pack J q f (J.model.d (J.inclusion i x))
    rw [pack_incl J q f (j := i+q) rfl, J.inclusion_d, J.inclusion_d,
      pack_incl J q f (Nat.succ_add i q)]
    exact congrArg (J.inclusion (i+q+1)) (c i (i+q) rfl x)
  exact LinearMap.congr_fun e
end CharTwo.RatCoh.TermsFixed
