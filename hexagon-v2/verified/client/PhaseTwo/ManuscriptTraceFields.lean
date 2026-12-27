import PhaseTwo.ManuscriptCentralApplication
import PhaseTwo.ACAdDetect

/-!
# An invariant function with nondegenerate second derivative gives parameters

We differentiate the right regular translations and center the resulting
functions. The torus detection theorem applies to the kernel of the
resulting invariant bilinear form.
-/
namespace PhaseTwo.ManuscriptTrace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Cartier
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}

open CharTwo.PhaseTwo.AC CharTwo.Symbol CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.ManuscriptCentral
variable {F : G.Flag} {d : F.Data} {f : A}

def ClassFunction (G : AffineGroup K A) (f : A) : Prop :=
  ∀ g h : G.Point K, (g*h*g⁻¹).eval f = h.eval f

def form (G : AffineGroup K A) (f : A) : G.lie →ₗ[K] Module.Dual K G.lie :=
  G.jetCovector.comp ((Cartier.field G).flip f)

theorem form_apply (v w : G.lie) :
    form G f v w = w.val.lin (Cartier.field G v f) := rfl

theorem translate (sep : G.separating) (g : G.Point K) (a : A) :
    G.conjugation.act g a = G.regularL g (G.regularR g a) := by
  apply sep
  intro t
  rw [G.conjugation_act,← G.regular_apply (G.regularL _ _),G.regular_left,G.regular_right]
  simpa only [inv_inv,G.regular_apply] using localAd_pull (g⁻¹) t a

theorem fixed (sep : G.separating) (hf : ClassFunction G f) (g : G.Point K) :
    G.conjugation.act g f = f := by
  apply sep
  intro t
  rw [translate sep,← G.regular_apply,G.regular_left,G.regular_right]
  simpa only [inv_inv,G.regular_apply] using hf g⁻¹ t

theorem field_equivariant (sep : G.separating) (hf : ClassFunction G f) (g : G.Point K)
    (v : G.lie) : G.conjugation.act g (Cartier.field G v f) = Cartier.field G (localAd g v) f := by
  rw [translate sep,Cartier.conjugate,←Cartier.commute sep,←translate sep,fixed sep hf]

theorem centered_equivariant (g : G.Point K) (a : A) :
    G.conjugation.act g (G.centered a) = G.centered (G.conjugation.act g a) := by
  rw [G.conjugation_act,centered_apply,centered_apply,map_sub,AlgHom.commutes,Hom.counit]

theorem stable_kernel (sep : G.separating) (hf : ClassFunction G f) (g : G.Point K)
    {v : G.lie} (hv : v ∈ (form G f).ker) : localAd g v ∈ (form G f).ker := by
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro w
  rw [form_apply,← field_equivariant sep hf,G.conjugation_act]
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp hv) ((AffineGroup.conjugate g).tangent w)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem parameters (red : G.Reductive) (hs : SimpleSaturated d) (hf : ClassFunction G f)
    (ht : ∀ x : Fin F.rank → K, (∀ y : Fin F.rank → K,
      form G f (F.T.orbitAxes x) (F.T.orbitAxes y) = 0) → x = 0) :
    Nonempty (Parameters G) := by
  let := G.finite_lie
  have sep := G.separating_of_smooth red.smooth
  have hc : ChecksTorus d (form G f).ker := by
    refine ⟨stable_kernel sep hf,?_⟩
    intro v hv hm
    rw [←F.T.orbitAxes_range] at hm
    obtain ⟨x,rfl⟩ := hm
    have hx := ht x (fun y => LinearMap.congr_fun (LinearMap.mem_ker.mp hv) (F.T.orbitAxes y))
    rw [hx,map_zero]
  have hi : Function.Injective (form G f) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun _ h => hc.zero red hs h))
  have ho := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (@Subspace.dual_finrank_eq K G.lie _ _ _).symm).mp hi
  let e := G.centered.comp ((Cartier.field G).flip f)
  have he (v : G.lie) : G.jetCovector (e v) = form G f v :=
    G.jetCovector_centered _
  refine ⟨⟨e.range,?_,?_,?_,?_⟩⟩
  · rintro _ ⟨v,rfl⟩
    exact (G.mem_m _).mp (G.centered_mem _)
  · rintro g _ ⟨v,rfl⟩
    refine ⟨localAd g v,?_⟩
    change G.centered (Cartier.field G (localAd g v) f) =
      G.conjugation.act g (G.centered (Cartier.field G v f))
    rw [centered_equivariant,field_equivariant sep hf]
  · rintro ⟨_,v,rfl⟩ ⟨_,w,rfl⟩ h
    change G.jetCovector (e v) = G.jetCovector (e w) at h
    rw [he,he] at h
    exact Subtype.ext (congrArg e (hi h))
  intro w
  obtain ⟨v,rfl⟩ := ho w
  exact ⟨⟨e v,v,rfl⟩,he v⟩

end
end PhaseTwo.ManuscriptTrace
