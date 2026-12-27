import PhaseTwo.ManuscriptSteinbergTranslate

/-! # Extremal vectors in the cyclic span of a principal determinant -/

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

variable [Infinite K]

namespace Highest
variable (V : Highest F)

theorem root_fixed (g : Geometry d) (j : V.I)
    (h : ∀ i, d.height (V.wt i) ≤ d.height (V.wt j))
    {a : F.P} (ha : a ∈ d.roots) (q : F.Parameter a) (z : K) :
    V.ρ.onPoints (q.u z) (V.b j) = V.b j := by
  apply V.b.repr.injective
  ext i
  change V.b.coord i (V.ρ.onPoints (q.u z) (V.b j)) = V.b.repr (V.b j) i
  rw [← V.ρ.regular_coeff,Module.Basis.repr_self,Finsupp.single_apply]
  change V.mat (q.u z) i j = _
  have hp := g.support.positive _ ha
  by_cases hij : i = j
  · subst i
    rw [V.diag_root q hp.ne',ite_eq_left rfl]
  rw [ite_eq_right (Ne.symm hij)]
  by_contra hn
  obtain ⟨n,hp',he⟩ := V.off_diagonal q hij z hn
  have ht := h i
  rw [he,d.height_add] at ht
  have hs : 0 < d.height (n • a) := by
    rw [height,Lattice.smul_pair]
    exact mul_pos hp' hp
  omega

theorem upper_fixed (g : Geometry d) (j : V.I)
    (h : ∀ i, d.height (V.wt i) ≤ d.height (V.wt j))
    (v : G.Point K) (hv : v ∈ upper d) : V.ρ.onPoints v (V.b j) = V.b j := by
  unfold upper at hv
  induction hv using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a,ha,q,z,rfl⟩ := hx
    exact V.root_fixed g j h ha q z
  | one => rw [map_one,one_apply_eq_self]
  | mul x y _ _ hx hy => rw [map_mul,mul_apply_eq_comp,hy,hx]

end Highest

namespace BigCell

variable [Algebra.FiniteType K A] [IsDomain A] {a : F.P} {x : A}

theorem Principal.extremal (h : Principal d a x) (g : Geometry d)
    {V : Highest F} (e : V.V →ₗ[K] A) (hi : Function.Injective e)
    (hc : ∀ y, e y ∈ cyclic G x) (he : ∀ u y, G.regularR u (e y) = e (V.ρ.onPoints u y))
    (j : V.I) (hmax : ∀ i, d.height (V.wt i) ≤ d.height (V.wt j)) :
    V.wt j = a ∧ ∃ c : K, c ≠ 0 ∧ e (V.b j) = c • x := by
  have hh := h.fixed g (hc (V.b j)) (fun v hv => by rw [he,V.upper_fixed g _ hmax v hv])
  have hn : G.ε (e (V.b j)) ≠ 0 := by
    intro h0
    rw [h0,zero_smul,← map_zero e] at hh
    exact V.b.ne_zero j (hi hh)
  refine ⟨?_,_,hn,hh⟩
  by_contra hw
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hw
  have hf := h.functional g 1 (lower d).one_mem t (hc (V.b j))
  rw [← G.regular_apply,← G.regular_right,he,V.diag,map_smul,G.regular_one,map_smul,
    smul_eq_mul] at hf
  exact ht (Units.ext (mul_right_cancel₀ hn hf))

end BigCell

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
