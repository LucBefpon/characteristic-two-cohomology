import CharTwo.Contraction
import CharTwo.TateInvariant

/-!
# Both canonical evaluation maps land in the infinitesimal invariants

This proves the image inclusions of Theorem A for arbitrary smooth
finite type affine group schemes in characteristic two. The reverse
inclusions and reducedness of the two source rings are separate matters.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  (G : AffineGroup K A) (s : G.Smooth)

theorem cone_cycle_deriv (v : G.lie) (z : G.polyD.cycles) :
    (G.coneAction s).deriv v (G.polyD.restrict z.val) = 0 := by
  rw [AlgebraAction.Equivariant.on_deriv (G.cone_equivariant s), infinitesimal_boundary,
    Differential.restrict_boundary]

theorem evalH_invariant (b : G.H) : G.evalH b ∈ (G.coneAction s).firstInvariants := by
  rw [AlgebraAction.first_deriv, G.evalH_compare]
  obtain ⟨z, hz⟩ := G.polyD.cls_surjective (G.comparison b)
  rw [← hz, G.polyD.eval_cls]
  exact fun v => G.cone_cycle_deriv s v z

def evalHFirst : G.H →ₐ[K] (G.coneAction s).firstInvariants :=
  G.evalH.codRestrict _ (G.evalH_invariant s)

theorem evalH_coeffs (b : G.H) (u : G.Cone →ₗ[K] K) :
    Representation.coeff (G.coneAction s).rep u (G.evalH b) ∈ squares K A :=
  ((G.coneAction s).fixed_coeffs s _).mp (G.evalH_invariant s b) u

/-- The two kernels in the invariant rings are still the nilradicals. -/
theorem evalHFirst_ker : RingHom.ker (G.evalHFirst s) = nilradical G.H := by
  rw [← G.evalH_ker]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker]
  exact Subtype.ext_iff

theorem evalTFirst_ker : RingHom.ker (G.evalTFirst s) = nilradical G.T := by
  rw [← G.evalT_ker]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker]
  exact Subtype.ext_iff

theorem evalHFirst_injective :
    Function.Injective (G.evalHFirst s) ↔ IsReduced G.H := by
  rw [← G.evalH_injective_iff]
  exact ⟨fun h _ _ e => h (Subtype.ext e), fun h _ _ e => h (congrArg Subtype.val e)⟩

theorem evalTFirst_injective :
    Function.Injective (G.evalTFirst s) ↔ IsReduced G.T := by
  rw [← Inversion.eval_injective_iff G.σ G.involutive]
  exact ⟨fun h _ _ e => h (Subtype.ext e), fun h _ _ e => h (congrArg Subtype.val e)⟩

theorem evalHFirst_squares (x : (G.coneAction s).firstInvariants) :
    ∃ b, G.evalHFirst s b = x ^ 2 := by
  obtain ⟨b, h⟩ := G.evalH_squares x
  exact ⟨b, Subtype.ext h⟩

theorem evalTFirst_squares (x : (G.involutionAction s).firstInvariants) :
    ∃ b, G.evalTFirst s b = x ^ 2 := by
  obtain ⟨b, h⟩ := G.evalT_squares x
  exact ⟨b, Subtype.ext h⟩

namespace Hom
variable {G} {J : AffineGroup K B} (f : G.Hom J) (t : J.Smooth)

def pullNFirst : (J.coneAction t).firstInvariants →ₐ[K] (G.coneAction s).firstInvariants :=
  (f.pullN.comp (J.coneAction t).firstInvariants.val).codRestrict _
    (fun x => f.pullN_invariant s t x.property)

def pullIFirst : (J.involutionAction t).firstInvariants →ₐ[K] (G.involutionAction s).firstInvariants :=
  (f.pullI.comp (J.involutionAction t).firstInvariants.val).codRestrict _
    (fun x => f.pullI_invariant s t x.property)

theorem evalHFirst_natural (x : J.H) :
    G.evalHFirst s (f.pullH x) = f.pullNFirst s t (J.evalHFirst t x) :=
  Subtype.ext (f.evalH_natural x)

theorem evalTFirst_natural (x : J.T) :
    G.evalTFirst s (f.pullT x) = f.pullIFirst s t (J.evalTFirst t x) :=
  Subtype.ext (f.evalT_natural x)

end Hom
end
end CharTwo.AffineGroup
