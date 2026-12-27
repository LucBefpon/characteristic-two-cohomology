import PhaseTwo.ManuscriptNormalContract
import PhaseTwo.ManuscriptNormalDivides
import PhaseTwo.ManuscriptNormalSimple

/-!
# Normality across the central isogeny

The averaged function on the ambient group lifts through the central
isogeny. The equation cutting out a principal ideal then descends by
testing the resulting functions on the reduced involution locus.
-/
namespace PhaseTwo.ManuscriptNormal
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.DerivedCover
open Algebra.TensorProduct
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {D : AffineGroup K C}
    {F : G.Flag} {d : F.Data} {π : Y.Hom G}
variable {A₀ : Type} [CommRing A₀] [Algebra K A₀] {G₀ : AffineGroup K A₀}
    {F₀ : G₀.Flag} {d₀ : F₀.Data}
open _root_.PhaseTwo.Rep

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K B] [Finite (KernelChars d₀)]
    [Algebra.FiniteType K A]

theorem Kernel.contract (q : Kernel (RootKernel.group d₀) π) (hπ : SchemeCover π)
    (hs : Semisimple Y) (a v : G.Involutions) (h : π.pullI a ∣ π.pullI v) : a ∣ v := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨b,rfl⟩ := Inversion.restrict_surjective Y.σ f
  obtain ⟨z,hz⟩ := mask_square (d := d₀)
  obtain ⟨l,hl⟩ := q.factor hπ.isogeny z
  obtain ⟨c,hc⟩ := avg_mem hπ.isogeny q.j q.range (integral d₀) (l*b)
  refine ⟨Inversion.restrict G.σ c,pull_injective hs.reductive hπ.isogeny ?_⟩
  apply detected
  intro x hx
  change π.pull c = avg q.j (coeffZero K (KernelChars d₀)) (l*b) at hc
  change ((RootKernel.group d₀).generic^2).eval z = mask K (KernelChars d₀) at hz
  rw [map_mul,Hom.pullI_restrict,hc,map_mul,involutionEval_restrict,ground,map_mul,hl x hx,hz]
  exact (q.recover hπ hs x hx b a v hf).symm

theorem Kernel.normal (q : Kernel (RootKernel.group d₀) π) (hπ : SchemeCover π)
    (hs : Semisimple Y) (red : G.Reductive) : IsIntegrallyClosed G.Involutions := by
  let := (paired_domains red).2
  let := (paired_domains hs.reductive).2
  let := simply_connected hs hπ.simply
  exact normal_dvd π.pullI.toRingHom (pull_injective hs.reductive hπ.isogeny) (q.contract hπ hs)

end
end PhaseTwo.ManuscriptNormal
