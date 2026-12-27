import RealizationMatrixAd
import CharTwo.VertexTorusMaximal
import CharTwo.VertexTorusLaurent

/-! # The closed torus and the nonzero tangent weights of the matrix group -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction.Operators
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice MatrixHull
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {L M : Type} [Field L] [CharZero L]
  [AddCommGroup M] [Module L M] [Module.Finite L M] (S : Operators d L M)
  {X : Module.End L M} {a : F.P}

def tau : TorusPoints L F.rank →* S.algebraic.Point L :=
  (point S.group).comp (S.torus.codRestrict S.group S.torus_mem)

theorem on_tau (t : TorusPoints L F.rank) : onPoints S.group (S.tau t) = S.torus t :=
  on_point S.group ⟨_,S.torus_mem t⟩

theorem realize (x : M) (hn : x ≠ 0) (hx : PureWeight S.D a x) :
    ∃ z : Coord S.group, ∀ t, (S.tau t).eval z = (character a t : L) := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one L hn
  let l : Module.Dual L (Module.End L M) :=
    { toFun := fun X => f (X x)
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun _ _ => map_smul _ _ _ }
  refine ⟨entry S.group true l,fun t => ?_⟩
  rw [entry_eval,on_tau]
  change f ((S.torus t).val x) = _
  rw [S.torus_apply t hx,map_smul,hf,smul_eq_mul,mul_one]

theorem coords (i : Fin F.rank) :
    ∃ z : Coord S.group, ∀ t, (S.tau t).eval z = (t i : L) := by
  obtain ⟨a,x,y,hx,hy,px,py⟩ := S.full i
  obtain ⟨b,hb⟩ := S.realize x hx px
  obtain ⟨c,hc⟩ := S.realize y hy py
  refine ⟨S.algebraic.σ b * c,fun t => ?_⟩
  rw [map_mul,← Point.inv_eval,← map_inv,hb,hc,character_add,character_inv,
    ← Units.val_mul,inv_mul_cancel_left,character_unit]

open CharTwo.Lattice.Diagonal in
theorem entry_band (s : Bool) (f : Module.Dual L (Module.End L M)) :
    ∃ D, (fun t => (S.tau t).eval (entry S.group s f)) ∈ band L D := by
  classical
  obtain ⟨b,w,hw⟩ := S.pure_basis
  let P i := (b.coord i).smulRight (b i)
  let a i := if s then w i else -w i
  have he : (fun t => (S.tau t).eval (entry S.group s f)) =
      ∑ i, f (P i) • mon L (a i) := by
    funext t
    let U := if s then S.torus t else (S.torus t)⁻¹
    have hx : (S.tau t).eval (entry S.group s f) = f U.val := by
      unfold U
      cases s
      · rw [entry_inv,on_tau];rfl
      rw [entry_eval,on_tau];rfl
    have hu (i) : U.val (b i) = (character (a i) t : L) • b i := by
      unfold U a
      cases s
      · simp only [Bool.false_eq_true,↓reduceIte,← map_inv,S.torus_apply _ (hw _),
          character_neg,character_inv]
      exact S.torus_apply t (hw i)
    have hc : U.val = ∑ i, (character (a i) t : L) • P i := by
      apply b.ext
      intro j
      rw [hu,LinearMap.sum_apply,Finset.sum_eq_single j]
      · simp [P,Module.Basis.coord_apply]
      · intro i _ hi
        simp [P,Module.Basis.coord_apply,Ne.symm hi]
      exact fun h => (h (Finset.mem_univ _)).elim
    rw [hx,hc,map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm];rfl
  rw [he]
  refine ⟨Finset.univ.image a,Submodule.sum_mem _ fun i hi => ?_⟩
  exact Submodule.smul_mem _ _ (mon_mem (Finset.mem_image_of_mem a hi))

open CharTwo.Lattice.Diagonal in
theorem regular_tau : Torus.LaurentFamily S.tau := by
  intro z
  suffices ∃ D, (fun t => (S.tau t).eval z) ∈ band L D by
    obtain ⟨D,h⟩ := this
    exact ⟨D,band_expansion h⟩
  induction z using entry_induction S.group with
  | gen s f => exact S.entry_band s f
  | scalar c =>
    simp only [AlgHom.commutes,Algebra.algebraMap_self_apply]
    exact ⟨_,constant_mem _⟩
  | add x y hx hy =>
    obtain ⟨D,hD⟩ := hx
    obtain ⟨E,hE⟩ := hy
    simp only [map_add]
    exact ⟨D ∪ E,Submodule.add_mem _ (band_mono L Finset.subset_union_left hD)
      (band_mono L Finset.subset_union_right hE)⟩
  | mul x y hx hy =>
    obtain ⟨_,hD⟩ := hx
    obtain ⟨_,hE⟩ := hy
    simp only [map_mul]
    exact ⟨_,band_mul hD hE⟩

def T : S.algebraic.Torus F.rank := Torus.ofCoordinates S.tau S.regular_tau S.coords

theorem on_T (t : TorusPoints L F.rank) : onPoints S.group (S.T.τ t) = S.torus t := S.on_tau _

theorem weight_iff {v : S.algebraic.lie} :
    S.T.Weight a v ↔ S.Shift a (tangent S.group v) := by
  constructor
  · intro h
    apply S.shift_of_character
    intro t
    rw [← S.on_T,← MatrixHull.tangent_ad,h,map_smul]
  intro h t
  apply tangent_injective S.group
  rw [MatrixHull.tangent_ad,S.on_T,h.character,map_smul]

theorem support [Infinite K] (hs : d.RootSupport) (hd : d.NoDouble) {v : S.algebraic.lie}
    (hn : v ≠ 0) (ha : a ≠ 0) (hw : S.T.Weight a v) : a ∈ d.roots ∨ -a ∈ d.roots := by
  have he := S.weight_iff.mp hw
  exact S.matrix_support hs hd (S.tangent_mem ha he) he ha
    (fun h => hn (tangent_injective S.group (h.trans (map_zero _).symm)))

#print axioms T
#print axioms support
end PhaseTwo.Manuscript.Forms.Construction.Operators
