import PhaseTwo.ManuscriptSteinbergDimension

/-! # A flag stabilizer containing the positive half meets the negative contraction trivially -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol CharTwo.Projective
namespace Flags
variable {T : G.Torus r} {η : Lattice r} {π : CharTwo.Symbol.Action K (G.Point K) M}
  {D : Set M} {H J : Subgroup (G.Point K)}

variable [Infinite K] [Algebra.FiniteType K A]

theorem trivial (hc : G.Connected (H : Set (G.Point K))) (ht : ∀ v ∈ subgroupLie H, v = 0)
    {x : G.Point K} (hx : x ∈ H) : x = 1 := by
  let := Hull.domain H hc
  have hz (v : (Hull.scheme H).lie) : v = 0 := by
    have he := ht ((Hull.incl H).tangent v) (by rw [← Hull.tangent]; exact ⟨_,rfl⟩)
    apply Subtype.ext
    apply Dual.ext
    intro a
    obtain ⟨a,rfl⟩ := Hull.onto H a
    exact congrArg (fun v : G.lie => v.val.lin a) he
  let S := ({1} : Set ((Hull.scheme H).Point K))
  have hs (v : (Hull.scheme H).lie) : Along S v := by rw [hz v]; exact Along.zero rfl
  apply Point.ext
  apply AlgHom.ext
  intro a
  have he : Hull.π H (a - algebraMap K A (G.ε a)) = 0 := by
    apply PhaseTwo.Manuscript.Forms.dense hs
    rintro y (hy : y = 1)
    rw [hy,Point.one_eval,Algebra.algebraMap_self_apply,Hull.ε,map_sub,AlgHom.commutes,
      Algebra.algebraMap_self_apply,sub_self]
  have hb := (Hull.zero_iff H _).mp he x hx
  rwa [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_eq_zero] at hb

omit [Infinite K] in
theorem negative [IsAlgClosed K] (g : Geometry d) (h : LineOrbit π D) {x : M} (hx : x ∈ D)
    (hn : x ≠ 0) (hH : F.T.half d.twiceRho ≤ Projective.line π x) {u : G.Point K}
    (hu : u ∈ Projective.line π x) (hr : u ∈ F.T.rising (-d.twiceRho)) : u = 1 := by
  let B := Projective.line π x
  let S := B ⊓ F.T.rising (-d.twiceRho)
  have ht : F.T.τ.range ≤ B := (F.T.torus_half _).trans hH
  have hc : G.Connected (S : Set (G.Point K)) := by
    apply F.T.contracted_connected S.one_mem _ (show S ≤ F.T.rising (-d.twiceRho) from inf_le_right)
    intro t h' z hz
    exact ⟨B.mul_mem (B.mul_mem (ht h') hz.1) (B.inv_mem (ht h')),F.T.rising_normal _ _ h' _ hz.2⟩
  apply trivial hc _ (show u ∈ S from ⟨hu,hr⟩)
  intro v hv
  refine tangent_intersection ?_ (Hull.lie_le (show S ≤ F.T.rising (-d.twiceRho) from inf_le_right) hv)
  rw [← neutral_lie g h hx hn hH]
  exact Hull.lie_le (subset_neutral (show S ≤ B from inf_le_left) hc S.one_mem) hv


end Flags

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
