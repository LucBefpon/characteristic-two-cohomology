import PhaseTwo.ManuscriptTableGChart
import PhaseTwo.ManuscriptTableGSemisimpleDense

/-!
# A principal open witness on the semisimple class

Apply the chart argument to the Borel orbit map. Density identifies
its vanishing ideal with that of the full class. A Borel translate
puts the chosen representative inside the principal open.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 50000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span
open CharTwo.DegreeTable CharTwo.G2SL4
open _root_.PhaseTwo.ManuscriptOrbit

variable (ht : HasType d typeG2)

namespace SemisimpleClass

variable {p : d.RootGroups} {z : Kˣ} {a : F.P} {x : G.lie}

variable {y : G.Point K}

def action (y : G.Point K) : A →ₐ[K] A := (G.generic * base A y * G.generic⁻¹).eval

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem evaluation (y g : G.Point K) (a : A) :
    g.eval (action y a) = (g*y*g⁻¹).eval a := by
  have he : Point.extend g.eval (G.generic * base A y * G.generic⁻¹) = g*y*g⁻¹ := by
    simp only [map_mul,map_inv,AffineGroup.extend_generic,extend_base]
    rfl
  rw [← he]
  rfl

omit [CharP K 2] in
theorem chart (hd : ∀ f : A, (∀ b ∈ F.plus, (b*y*b⁻¹).eval f = 0) →
    ∀ g : G.Point K, (g*y*g⁻¹).eval f = 0) :
    ∃ a : A, (∃ b ∈ F.plus, (b*y*b⁻¹).eval a ≠ 0) ∧
      ∀ v : G.Point K, IsConj y v → v.eval a ≠ 0 →
        ∃ b ∈ F.plus, b*y*b⁻¹ = v := by
  let := Hull.domain F.plus F.positive.1.2.1
  let i := (Hull.π F.plus).comp (action y)
  have hi (a : A) : i a = 0 ↔ ∀ b ∈ F.plus, (b*y*b⁻¹).eval a = 0 := by
    simp only [i,AlgHom.comp_apply,Hull.zero_iff,evaluation]
  obtain ⟨a,ha,h⟩ := image_chart i
  refine ⟨a,?_,?_⟩
  · by_contra! he
    exact ha ((hi _).mpr he)
  intro v hv hne
  have he : ∀ f, i f = 0 → v.eval f = 0 := by
    obtain ⟨g,rfl⟩ := isConj_iff.mp hv
    exact fun f hf => hd f ((hi f).mp hf) g
  obtain ⟨p,hp⟩ := h v.eval he hne
  let b := (Hull.incl F.plus).point (⟨p⟩ : (Hull.scheme F.plus).Point K)
  have hb : b ∈ F.plus := by
    rw [← Hull.rational F.plus F.positive.1.1]
    exact ⟨_,rfl⟩
  refine ⟨b,hb,Point.ext (AlgHom.ext fun f => ?_)⟩
  rw [← evaluation]
  exact DFunLike.congr_fun hp f

omit [CharP K 2] in
theorem open_at (hd : ∀ f : A, (∀ b ∈ F.plus, (b*y*b⁻¹).eval f = 0) →
    ∀ g : G.Point K, (g*y*g⁻¹).eval f = 0) : OpenAt F y := by
  obtain ⟨a,⟨b,hb,ha⟩,hv⟩ := chart hd
  let f := G.regularL b⁻¹ (G.regularR b⁻¹ a)
  have he (z : G.Point K) : z.eval f = (b*z*b⁻¹).eval a := by
    rw [← G.regular_apply]
    unfold f
    rw [G.regular_left,inv_inv,G.regular_right,G.regular_apply]
  refine ⟨f,by rwa [he],?_⟩
  intro v hc hne
  rw [he] at hne
  obtain ⟨c,hm,hc⟩ := hv _ (hc.trans (isConj_iff.mpr ⟨b,rfl⟩)) hne
  refine ⟨b⁻¹*c,F.plus.mul_mem (F.plus.inv_mem hb) hm,?_⟩
  calc
    _ = b⁻¹ * (c*y*c⁻¹) * b := by group
    _ = v := by rw [hc]; group

end SemisimpleClass
end PhaseTwo.ManuscriptTable.GTwo
