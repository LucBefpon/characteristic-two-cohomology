import PhaseTwo.ManuscriptLateSimpleCoordinates
import PhaseTwo.ResidualRootReflection
import PhaseTwo.ResidualRootSimple
import CharTwo.DegreeTableBridge

/-! # Theorem 12.6, the weight lattice of the middle group

When exactly one simple node moves, the kernel of restriction to the
fixed torus is supported at that node in fundamental weight coordinates.
This forces injectivity on the remaining coordinates. Their surjectivity
follows by extending a list of coordinates by zero.
-/
namespace PhaseTwo.ManuscriptLate.Perpendicular
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.Residual PhaseTwo.Rep PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 1020000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B} {ι : M.Hom G}
    {F : G.Flag} {D : M.Flag} {d : F.Data} {e : D.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {u : F.P →ₗ[ℤ] D.P} {hu : Function.Surjective u}
    [IsAlgClosed K]

variable {i₀ : Node d}

theorem coordinates (h : Anti F w n hs) (p : Plus F w n hu)
    (z : FixedEmbedding F n hs ι) (b : FixedBase d w ι e u)
    (hp : d.PositiveHeights) (hsign : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    (hf : ∀ i : Node d, w i.val = i.val ↔ i ≠ i₀)
    (hc : Function.Bijective (restriction d)) : Function.Bijective (restriction e) := by
  let f (i : Node d) (hi : w i.val = i.val) : Node e :=
    ⟨u i.val,(b.simple p hp hsign hi).mpr i.property⟩
  have he (x : F.P) (i : Node d) (hi : w i.val = i.val) :
      restriction d x i = restriction e (u x) (f i hi) :=
    b.pair h p z (node_root i) hi x
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro y
    obtain ⟨a,rfl⟩ := hu y
    intro ha
    let x := w i₀.val - i₀.val
    have hx : u x = 0 := by unfold x; rw [map_sub,p.restrict,sub_self]
    have hm (i : Node d) (hi : i ≠ i₀) : restriction d x i = 0 := by
      rw [he x i ((hf i).mpr hi),hx,map_zero]
      rfl
    have hn : restriction d x i₀ ≠ 0 := by
      intro hh
      have h0 : x = 0 := hc.1 (by
        rw [map_zero]
        funext i
        by_cases hi : i = i₀
        · rw [hi]; exact hh
        exact hm i hi)
      exact (hf _).mp (sub_eq_zero.mp h0) rfl
    have heq : restriction d x i₀ • a = restriction d a i₀ • x := by
      apply hc.1
      rw [map_smul,map_smul]
      funext i
      rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      by_cases hi : i = i₀
      · rw [hi,mul_comm]
      rw [hm i hi,he a i ((hf i).mpr hi),ha,Pi.zero_apply,mul_zero,mul_zero]
    have hg := congrArg u heq
    rw [map_smul,map_smul,hx,smul_zero] at hg
    funext i
    exact (mul_eq_zero.mp (show restriction d x i₀ * (u a) i = 0 from congrFun hg i)).resolve_left hn
  intro t
  let s (i : Node d) : ℤ := if hi : w i.val = i.val then t (f i hi) else 0
  obtain ⟨a,ha⟩ := hc.2 s
  refine ⟨u a,?_⟩
  funext j
  obtain ⟨x,_,hx,hj⟩ := (b.positive _).mp (node_root j)
  let i : Node d := ⟨x,(b.simple p hp hsign hx).mp (hj.symm ▸ j.property)⟩
  have hfi : f i hx = j := Subtype.ext hj
  rw [← hfi,← he a i hx,ha]
  exact dite_eq_left hx

end
end PhaseTwo.ManuscriptLate.Perpendicular
