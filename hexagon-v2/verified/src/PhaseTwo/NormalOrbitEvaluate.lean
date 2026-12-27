import PhaseTwo.NormalOrbitDiagonal

/-! # Evaluation of the full rational commutant on a single highest weight -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer NormalSplit

variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.Isomorphism (H.extendField E)}
    {s : Split d W m} {a : Decomposition V P Q}

def commutant (V : H.Representation M) : Subalgebra K (Module.End K M) :=
  Subalgebra.centralizer K (Set.range V.action)

theorem mem_commutant {f : Module.End K M} :
    f ∈ commutant V ↔ V.Intertwines V f := by
  rw [commutant,Subalgebra.mem_centralizer_iff,Bar.FiniteGroup.intertwines_all]
  constructor
  · exact fun h θ => LinearMap.congr_fun (show (V.action θ).comp f = f.comp (V.action θ) from
      h _ ⟨θ,rfl⟩)
  rintro h _ ⟨θ,rfl⟩
  exact LinearMap.ext (h θ)

theorem mem_commutant_test {f : Module.End K M} :
    f ∈ commutant V ↔ V.TestMap V f :=
  mem_commutant.trans (Representation.intertwines_test _ _ _)

namespace Grouped
variable (g : Grouped j s a) (u : a.I)
open HeightField
variable {T : H.Representation (a.space u)}
    (hT : T.TestMap a.pair.layer (a.space u).subtype)
    (i : g.Fibre u)

def evaluate (f : commutant T) : g.field u i :=
  let h := g.acts u hT (mem_commutant.mp f.property) i
  ⟨h.choose,g.fixed u h.choose_spec⟩

theorem evaluate_acts (f : commutant T) :
    g.Acts u f.val i (g.evaluate u hT i f).val :=
  (g.acts u hT (mem_commutant.mp f.property) i).choose_spec

theorem evaluate_injective : Function.Injective (g.evaluate u hT i) := by
  intro f k h
  have he := g.evaluate_acts u hT i f
  rw [h] at he
  exact Subtype.ext (g.acts_ext u he (g.evaluate_acts u hT i k))

theorem evaluate_surjective [IsGalois K E] : Function.Surjective (g.evaluate u hT i) := by
  intro c
  obtain ⟨f,hf,hc⟩ := g.diagonal_descends u hT i c
  let k : commutant T := ⟨f,mem_commutant.mpr hf⟩
  exact ⟨k,Subtype.ext (g.acts_unique u (g.evaluate_acts u hT i k) hc)⟩

end Grouped
end PhaseTwo.NormalOrbit
