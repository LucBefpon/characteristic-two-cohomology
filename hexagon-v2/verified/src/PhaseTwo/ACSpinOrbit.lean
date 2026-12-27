import PhaseTwo.ACFoldColumns

/-! # Orbit span and normalization for the spin columns -/

namespace CharTwo.PhaseTwo.AC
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


variable {i m j k : Node d} {p : d.RootGroups} {f : Vec A}

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem sample_eq_zero {ℓ : A →ₗ[K] K} : sample ℓ f = 0 ↔ ∀ n, ℓ (f n) = 0 :=
  ⟨fun h n => congrFun h n,fun h => funext h⟩

theorem SpinFamily.orbit (h : SpinFamily p i m j k lam f) (red : G.Reductive)
    (fr : SpinFrame d i m j k) : ColumnOrbit G f := by
  intro ℓ hℓ g
  have he := sample_eq_zero.mpr hℓ
  suffices sample (ℓ.comp (G.regularL g⁻¹)) f = 0 from congrFun this 7
  apply orbit_induction red p (fun ℓ => sample ℓ f = 0) _ _ he
  · intro t y hy
    apply sample_eq_zero.mpr
    intro n
    rw [LinearMap.comp_apply,(h.extreme n).scale,map_smul,sample_eq_zero.mp hy n,smul_zero]
  intro z t y hy
  obtain ⟨u,hu⟩ := h.table.rule fr z
  rw [hu.up,hu.down,hy,Piece.zero,Piece.zero]
  exact ⟨rfl,rfl⟩

theorem spin_lesser (red : G.Reductive) (n : Fin 8) (hne : n ≠ 7) :
    spinWeights i m j k lam n ≠ lam := by
  intro he
  have hh := congrArg d.height he
  have hsub (x y : F.P) : d.height (x-y) = d.height x - d.height y :=
    sub_pair _ _ _
  fin_cases n <;>
    simp [spinWeights,hsub,d.simple_height red i.property,d.simple_height red j.property,
      d.simple_height red k.property,d.simple_height red m.property] at hh hne <;> omega

theorem SpinFamily.initial (h : SpinFamily p i m j k lam f) (red : G.Reductive) :
    evaluate (1 : G.Point K) f = lastVector K := by
  funext n
  by_cases he : n = 7
  · subst n
    rw [evaluate,Point.one_eval,Algebra.algebraMap_self_apply,h.minor.norm]
    rfl
  have hh := (h.extreme n).at_one (spin_lesser red n he)
  rw [evaluate,hh]
  fin_cases n <;> simp [lastVector] at he ⊢

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem SectionWeight.left_scale {μ : F.P} {u : A} (h : SectionWeight d lam μ u)
    (t : TorusPoints K F.rank) (x : G.Point K) :
    (F.T.τ t * x).eval u = (character μ t⁻¹ : K) * x.eval u := by
  rw [← G.regular_apply,← inv_inv (F.T.τ t),← G.regular_left,← map_inv,h.scale,
    map_smul,Pi.smul_apply,smul_eq_mul]
  rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem SpinFamily.torus (h : SpinFamily p i m j k lam f) (t : TorusPoints K F.rank)
    (x : G.Point K) (hx : form (evaluate x f) = 0) : form (evaluate (F.T.τ t * x) f) = 0 := by
  let w := spinWeights i m j k lam
  let c := (character (w 0 + w 7) t⁻¹ : K)
  have hm (r s : Fin 8) (he : w r + w s = w 0 + w 7) :
      evaluate (F.T.τ t * x) f r * evaluate (F.T.τ t * x) f s =
      c * (evaluate x f r * evaluate x f s) := by
    rw [evaluate,evaluate,(h.extreme r).left_scale,(h.extreme s).left_scale]
    unfold c
    rw [← he,character_add,Units.val_mul]
    exact mul_mul_mul_comm _ _ _ _
  have h16 : w 1 + w 6 = w 0 + w 7 := by simp [w,spinWeights]; abel
  have h25 : w 2 + w 5 = w 0 + w 7 := by simp [w,spinWeights]; abel
  have h34 : w 3 + w 4 = w 0 + w 7 := by simp [w,spinWeights]; abel
  rw [form,hm 0 7 rfl,hm 1 6 h16,hm 2 5 h25,hm 3 4 h34,← mul_add,← mul_add,← mul_add]
  exact (congrArg (c * ·) hx).trans (mul_zero _)

theorem SpinFamily.isotropic (h : SpinFamily p i m j k lam f) (red : G.Reductive)
    (fr : SpinFrame d i m j k) : form f = 0 := by
  apply G.separating_of_smooth red.smooth
  intro x
  have hx : form (evaluate x f) = 0 := by
    refine by_simple red p (fun g => form (evaluate g f) = 0) ?_ h.torus ?_ x
    · rw [h.initial red]; simp [form,lastVector]
    intro z t g hg
    obtain ⟨u,hu⟩ := h.table.rule fr z
    rw [hu.plus,hu.minus,Piece.form,Piece.form,hg]
    exact ⟨rfl,rfl⟩
  rw [map_zero]
  simpa only [form,evaluate,map_add,map_mul] using hx

theorem spin_realization (red : G.Reductive) (p : d.RootGroups)
    {L : List (Node d)} (hw : SpinWeight d m L lam) :
    ∃ f, Realization (generators p m L) F lam f := by
  obtain ⟨i,j,k,fr,ho,hl⟩ := hw
  obtain ⟨f,h⟩ := fr.family red p hl
  exact ⟨f,h.minor,h.table.column ho,h.initial red,h.isotropic red fr,h.orbit red fr⟩

theorem SpinData.test (h : SpinData d) (red : G.Reductive) (hsat : SimpleSaturated d) :
    Nonempty (_root_.PhaseTwo.Parity.RationalTest G) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨m,L,hex,hsep⟩ := h
  exact from_columns red hsat (rank.rootGroups hd) m L hex hsep
    (fun _ hw => spin_realization red _ hw)

end
end CharTwo.PhaseTwo.AC
