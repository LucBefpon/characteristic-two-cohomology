import PhaseTwo.SpanContain

/-! # Transport of the principal minor to the opposite chamber -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


variable (w : d.Representative)

def oppPoint (g : G.Point K) := w.n*g⁻¹*w.n⁻¹

def oppFunction (f : A) := G.σ (G.regularL w.n⁻¹ (G.regularR w.n⁻¹ f))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem opp_eval (f : A) (g : G.Point K) : g.eval (oppFunction w f) = (oppPoint w g).eval f := by
  rw [oppFunction,← Point.inv_eval,← G.regular_apply,G.regular_left,inv_inv,G.regular_right]
  rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem opp_mul (g h : G.Point K) : oppPoint w (g*h) = oppPoint w h * oppPoint w g := by
  unfold oppPoint
  group

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem opp_twice (g : G.Point K) : oppPoint w (oppPoint w g) = g := by
  have h : w.n*w.n = 1 := by simpa only [w.inv] using inv_mul_cancel w.n
  rw [oppPoint,oppPoint,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,w.inv,← mul_assoc,← mul_assoc,h,
    one_mul,mul_assoc,h,mul_one]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem opp_lower {g : G.Point K} (hg : g ∈ F.Uminus) : oppPoint w g ∈ F.U := by
  have h : w.n⁻¹*g⁻¹*w.n ∈ F.U := by
    apply unipotents_conj (unipotents_inv hg)
    apply (w.opposite _).mpr
    have hn : w.n*w.n = 1 := by simpa only [w.inv] using inv_mul_cancel w.n
    rw [w.inv,← mul_assoc,← mul_assoc,hn,one_mul,mul_assoc,hn,mul_one]
    exact (unipotents_inv hg).1
  rw [oppPoint,w.inv]
  rwa [w.inv] at h

theorem opposite_minor (red : G.Reductive) (hd : d.Dominant lam) {f : A} (hf : F.Minor lam f) :
    F.Minor (-d.w₀ lam) (oppFunction w f) := by
  have sep := G.separating_of_smooth red.smooth
  constructor
  · have he := opp_eval w f 1
    rw [oppPoint,inv_one,mul_one,mul_inv_cancel,Point.one_eval,Point.one_eval,
      Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,hf.norm] at he
    exact he
  · intro u hu
    apply sep
    intro g
    rw [← G.regular_apply,G.regular_left,G.regular_apply,opp_eval,opp_mul,opp_eval]
    apply minor_lower hf
    rw [oppPoint,inv_inv,w.inv]
    exact w.upper hu
  · intro t
    apply sep
    intro g
    obtain ⟨s,hs,he⟩ := w.acts t⁻¹
    have hs' : oppPoint w (F.T.τ t) = F.T.τ s := by
      rw [oppPoint,← map_inv,w.inv]
      rwa [w.inv] at hs
    rw [← G.regular_apply,G.regular_right,G.regular_apply,opp_eval,opp_mul,hs',
      minor_torus_left red hd hf,← he,map_neg,character_inv,← character_neg,neg_neg,
      map_smul,opp_eval,smul_eq_mul]
  intro u hu
  apply sep
  intro g
  rw [← G.regular_apply,G.regular_right,G.regular_apply,opp_eval,opp_mul,opp_eval]
  exact minor_upper hf (opp_lower w hu) _

omit [CharP K 2] [Algebra.FiniteType K A] in
include w in
theorem Fourth.opposite (o : d.Opposes) (hs : Stable G W) (h : Fourth d W lam) :
    Fourth d W (-d.w₀ lam) := by
  intro a ha h'
  obtain ⟨b,hb,hm,he⟩ := h'
  have hh := o.pair w lam (-d.w₀ a) (o a ha)
  rw [map_neg,w.involution,neg_neg] at hh
  rw [hh]
  apply h _ (o a ha)
  refine ⟨_,o b hb,?_,?_⟩
  · exact (Active.neg_iff hs (o b hb)).mp
      (by rw [neg_neg]; exact hm.move hs (show F.Implements w.n d.w₀.toLinearMap from w.acts))
  rw [o.pair w b a ha]
  exact he

end
end PhaseTwo.Span
