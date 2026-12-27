import PhaseTwo.ChartGroup

/-!
# Restriction of the principal product over a closed subvariety

The divisor is the pullback of the same quotient coordinate times
the product of torus coordinates. The square of products after
restriction has the universal property on all test algebras.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 180000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.ExtensionA204.IntegrationDischarge
variable {S C : Type} [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]

open MvPolynomial
variable {r : ℕ} {T : N.Torus r} {ι : Type} (d : Frame T)
    (f : N.rightInvariants T.τ.range →ₐ[K] C)

variable {d f} (p : C →ₐ[K] D)

def changeBase (ι : Type) (r : ℕ) : Space ι r C →ₐ[K] Space ι r D :=
  poly ((constants K _ D).comp p) X

theorem change_C (a : C) :
    changeBase p ι r (MvPolynomial.C a) = MvPolynomial.C (p a) := poly_C _ _ _

theorem change_X (i : ι ⊕ Fin r) : changeBase p ι r (X i) = X i := poly_X _ _ _

theorem change_surj (hp : Function.Surjective p) : Function.Surjective (changeBase p ι r) := by
  intro x
  induction x using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨b,rfl⟩ := hp a
    exact ⟨_,change_C p b⟩
  | add a b ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨_,map_add _ _ _⟩
  | mul_X a i ha =>
    obtain ⟨a,rfl⟩ := ha
    exact ⟨a*X i,by rw [map_mul,change_X]⟩

theorem change_divisor :
    changeBase p ι r (divisor d f ι) = divisor d (p.comp f) ι := by
  simp only [divisor,map_mul,map_prod,map_add,map_one,change_C,change_X,AlgHom.comp_apply]

def down (p : C →ₐ[K] D) (d : Frame T) (f : N.rightInvariants T.τ.range →ₐ[K] C) (ι : Type) : Piece d f ι →ₐ[K] Piece d (p.comp f) ι :=
  awayLiftAlgHom ((embed d (p.comp f) ι).comp (changeBase p ι r))
    (by rw [AlgHom.comp_apply,change_divisor];exact loc_unit K _)

theorem down_embed :
    (down p d f ι).comp (embed d f ι) = (embed d (p.comp f) ι).comp (changeBase p ι r) := loc_eval _

theorem down_base :
    (down p d f ι).comp (baseMap d f ι) = (baseMap d (p.comp f) ι).comp p := by
  rw [baseMap,← AlgHom.comp_assoc,down_embed,AlgHom.comp_assoc,
    changeBase,poly_constants,← AlgHom.comp_assoc]
  rfl

theorem down_surj (hp : Function.Surjective p) : Function.Surjective (down p d f ι) := by
  let i := (embed d (p.comp f) ι).comp (changeBase p ι r)
  have h : Covers i (divisor d f ι) := by
    apply covers_of_range (d := divisor d (p.comp f) ι)
    · change embed d (p.comp f) ι (changeBase p ι r (divisor d f ι)) = _
      rw [change_divisor]
    rintro _ ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := change_surj p hp x
    exact ⟨a,rfl⟩
  exact h.surj

theorem down_mark {y : C →ₐ[K] K} {z : D →ₐ[K] K}
    (hy : y.comp f = N.ε.comp (N.rightInvariants T.τ.range).val) (hz : z.comp p = y) :
    (mark (f := p.comp f) (p := z) (by rw [← AlgHom.comp_assoc,hz,hy]) d ι).comp
      (down p d f ι) = mark hy d ι := by
  apply loc_ext
  change (_ : Piece d f ι →ₐ[K] K).comp (embed d f ι) = (mark hy d ι).comp (embed d f ι)
  rw [AlgHom.comp_assoc,down_embed,← AlgHom.comp_assoc,mark_embed,mark_embed]
  apply poly_ext
  · intro c
    rw [AlgHom.comp_apply,change_C,originAt,originAt,poly_C,poly_C]
    exact DFunLike.congr_fun hz c
  · intro i
    rw [AlgHom.comp_apply,change_X,originAt,originAt,poly_X,poly_X]

theorem down_lift (v : Piece d f ι →ₐ[K] R) (w : D →ₐ[K] R)
    (h : v.comp (baseMap d f ι) = w.comp p) :
    ∃ z : Piece d (p.comp f) ι →ₐ[K] R, z.comp (down p d f ι) = v := by
  let a := poly w (fun i => v (embed d f ι (X i)))
  have he : a.comp (changeBase p ι r) = v.comp (embed d f ι) := by
    apply poly_ext
    · intro c
      rw [AlgHom.comp_apply,change_C,show a (MvPolynomial.C _) = _ from poly_C _ _ (p c)]
      exact DFunLike.congr_fun h.symm c
    · intro i
      rw [AlgHom.comp_apply,change_X]
      exact poly_X _ _ _
  have hu : IsUnit (a (divisor d (p.comp f) ι)) := by
    rw [← change_divisor,← AlgHom.comp_apply,he]
    exact (loc_unit K _).map v
  let z := awayLiftAlgHom a hu
  have hz : z.comp (embed d (p.comp f) ι) = a := loc_eval hu
  refine ⟨z,loc_ext ?_⟩
  rw [AlgHom.comp_assoc,down_embed,← AlgHom.comp_assoc,hz]
  exact he

theorem piece_domain [IsDomain C] {y : C →ₐ[K] K}
    (hy : y.comp f = N.ε.comp (N.rightInvariants T.τ.range).val) :
    IsDomain (Piece d f ι) := by
  have hn : divisor d f ι ≠ 0 := fun h => zero_ne_one
    ((map_zero (originAt y ι r)).symm.trans (by rw [← h]; exact divisor_at hy))
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (divisor d f ι))
  rintro _ ⟨k,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hn)

end
end PhaseTwo.Chart
