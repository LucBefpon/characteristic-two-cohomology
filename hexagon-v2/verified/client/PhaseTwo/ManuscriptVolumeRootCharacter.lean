import PhaseTwo.ManuscriptVolumeRootFrame

/-!
# The determinant character and its infinitesimal action
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P} {J P : Finset F.P}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

open Module CharTwo.Symbol
variable {I W : Type} [Fintype I] [AddCommGroup W] [Module K W]
    {H T : Subgroup (G.Point K)} {D : G.lie →ₗ[K] W} {v : I → G.lie}

def Trivial (H T : Subgroup (G.Point K)) : Prop :=
  ∀ a : A, (∀ g ∈ H, ∀ h ∈ H, (g*h).eval a = g.eval a * h.eval a) →
    (∀ g ∈ T, g.eval a = 1) → ∀ g ∈ H, g.eval a = 1

omit [IsAlgClosed K] in
theorem fixed_det (hd : Frame D v) (ht : Trivial H T) (hle : T ≤ H)
    (hT : ∀ g ∈ T, ∃ M, Represents D.ker v (localAd g ∘ v) M ∧ M.det = 1)
    {x : I → stationary H D.ker} (hx : G.ε (jac v x) = 1) :
    ∀ (u : I → stationary H D.ker) (g : G.Point K), g ∈ H →
      G.rightPull g (jac v u) = jac v u := by
  have calc_det {g : G.Point K} (hg : g ∈ H) {M : Matrix I I K}
      (hm : Represents D.ker v (localAd g ∘ v) M) : g.eval (jac v x) = M.det := by
    have he : G.ε (G.rightPull g (jac v x)) = (1*g).eval (jac v x) :=
      G.regular_right (jac v x) g 1
    rw [one_mul,translate_fixed hg,hm.det,map_smul,hx,smul_eq_mul,mul_one] at he
    exact he.symm
  have hp (g : G.Point K) (_ : g ∈ H) (h : G.Point K) (hh : h ∈ H) :
      (g*h).eval (jac v x) = g.eval (jac v x) * h.eval (jac v x) := by
    obtain ⟨M,hm⟩ := hd.matrix (localAd h ∘ v)
    have he : g.eval (G.rightPull h (jac v x)) = (g*h).eval (jac v x) :=
      G.regular_right _ _ _
    rw [← he,translate_fixed hh,hm.det,map_smul,calc_det hh hm,smul_eq_mul,mul_comm]
  have hp' (g : G.Point K) (hg : g ∈ T) : g.eval (jac v x) = 1 := by
    obtain ⟨M,hm,he⟩ := hT g hg
    exact (calc_det (hle hg) hm).trans he
  intro u g hg
  obtain ⟨M,hm⟩ := hd.matrix (localAd g ∘ v)
  rw [translate_fixed hg,hm.det,← calc_det hg hm,ht _ hp hp' g hg,one_smul]

omit [IsAlgClosed K] in
theorem fixed_deriv (sep : G.separating) {a : A}
    (ha : ∀ g ∈ H, G.rightPull g a = a) {t : G.lie} (ht : t ∈ subgroupLie H) :
    field G t a = 0 := by
  apply sep
  intro g
  have he : t.val.lin (G.regularL g⁻¹ a - algebraMap K A (g.eval a)) = 0 := by
    apply ht
    intro h hh
    rw [map_sub,AlgHom.commutes,← G.regular_apply,G.regular_left,inv_inv,sub_eq_zero]
    exact (G.regular_right a h g).symm.trans (congrArg g.eval (ha h hh))
  rw [map_sub,Algebra.algebraMap_eq_smul_one,map_smul,
    show t.val.lin 1 = 0 from ((AffineGroup.mem_lie _).mp t.property).one,smul_zero,sub_zero] at he
  rw [← G.regular_apply,Cartier.value sep,he,map_zero]

omit [IsAlgClosed K] in
theorem nil_deriv [CharP K 2] [Algebra.FiniteType K A] (hd : Frame D v)
    (x : I → stationary H D.ker) {t : G.lie} (ht : t ∈ D.ker) (hn : G.rsq t = 0) :
    field G t (jac v x) = 0 := by
  obtain ⟨M,hM⟩ := hd.matrix (G.model.ad t ∘ v)
  have he := differentiate ht hM x
  have hsq : field G t (field G t (jac v x)) = 0 := by
    have h' : t.val * t.val = 0 := congrArg Subtype.val hn
    change G.rightRegular.rep.action t.val (G.rightRegular.rep.action t.val _) = _
    rw [← mul_apply_eq_comp,← map_mul,h',map_zero]
    rfl
  rw [he,map_smul] at hsq
  rcases smul_eq_zero.mp hsq with hc|hc
  · rw [he,hc,zero_smul]
  exact hc

end
end PhaseTwo.ManuscriptVolume
