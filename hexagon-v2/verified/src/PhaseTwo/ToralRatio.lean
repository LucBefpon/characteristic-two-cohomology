import PhaseTwo.ToralRelative

/-! # Residual characters as ratios of two principal minors -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K]
  [CommRing A] [Algebra K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Rigidity PhaseTwo.Residual
variable {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {hs : Function.Surjective π} 
open CharTwo.OrbitLattice Module
variable {B : Type} [CommRing B] [Algebra K B] {M : AffineGroup K B}
  {D : M.Flag} {dM : D.Data} {u : D.P ≃ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
  {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ}
open PhaseTwo.Interval
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
   {m : M.Point K} {e : M.Hom G}


def slice (F : G.Flag) (e : M.Hom G) (n : G.Point K) (m z : M.Point K)
    (t : TorusPoints K F.rank) : G.Point K :=
  F.T.τ t * e.point z * (n⁻¹ * F.T.τ t * n)⁻¹ * (e.point m)⁻¹

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem Relative.slice_eq (hp : Relative F D π ρ v u e n m)
    (b : M.Point K) (t : TorusPoints K F.rank) :
    slice F e n m (b*m*b⁻¹) t =
      F.T.τ t * e.point b * (e.point m*n) * (F.T.τ t * e.point b)⁻¹ * (e.point m*n)⁻¹ := by
  unfold slice
  have hi : n⁻¹ * F.T.τ t * n = n * F.T.τ t * n⁻¹ := by rw [hp.inv]
  rw [hi]
  calc
    _ = F.T.τ t * (e.point (b*m*b⁻¹)*n) * (F.T.τ t)⁻¹ * (e.point m*n)⁻¹ := by group
    _ = _ := by rw [hp.place.along]; group

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem slice_regular (F : G.Flag) (e : M.Hom G) (n : G.Point K) (m : M.Point K)
    (t : TorusPoints K F.rank) (f : A) :
    ∃ g : B, ∀ z : M.Point K, z.eval g = (slice F e n m z t).eval f := by
  refine ⟨(base B (F.T.τ t) * e.point M.generic * base B (n⁻¹ * F.T.τ t * n)⁻¹ *
    base B (e.point m)⁻¹).eval f,fun z => ?_⟩
  rw [← Point.extend_eval,map_mul,map_mul,map_mul,Hom.point_extend,extend_base,extend_base,extend_base]
  rfl

variable {f g : A}

theorem Relative.borel_ratio (red : G.Reductive) (redM : M.Reductive) (dM : D.Data)
    (hp : Relative F D π ρ v u e n m) (ha : u (ρ a) = ρ a)
    (h₁ : d.Dominant (a+lam)) (h₂ : d.Dominant lam) (hf : F.Minor (a+lam) f) (hg : F.Minor lam g)
    (t : TorusPoints K F.rank) (b : M.Point K) (hb : b ∈ D.plus) :
    (character (a-v a) t : K) * (slice F e n m (b*m*b⁻¹) t).eval f =
      (slice F e n m (b*m*b⁻¹) t).eval g := by
  rw [(dM.halves redM).1] at hb
  obtain ⟨_,⟨s,rfl⟩,y,hy,rfl⟩ := D.T.half_mem.mp hb
  have hy' : y ∈ D.U := by rw [(dM.radicals redM).1]; exact hy
  have hy'' : e.point y ∈ F.U := by
    obtain ⟨i,hi⟩ := hy'.2
    exact ⟨hp.place.positive y hy'.1,i,by rw [← map_pow,hi,map_one]⟩
  have hc : character (a-v a) (t * pullPoints K ρ s) = character (a-v a) t := by
    rw [character_mul,character_pull,map_sub,hp.nested.restrict,ha,sub_self,character_zero,mul_one]
  rw [hp.slice_eq,map_mul,hp.torus,← mul_assoc (F.T.τ t),← map_mul,
    commutator_minor red h₁ hf hp.imp hp.inv' hy'',commutator_minor red h₂ hg hp.imp hp.inv' hy'',
    ← hc,← Units.val_mul,← character_add,map_add,
    show (a-v a)+(v a+v lam-(a+lam))=v lam-lam by abel]

variable {C : Type} [CommRing C] [Algebra K C] {q : B →ₐ[K] C}

theorem Relative.ratio (red : G.Reductive) (redM : M.Reductive) (dM : D.Data)
    (hp : Relative F D π ρ v u e n m) (hor : OrbitRing m q) (ha : u (ρ a) = ρ a)
    (h₁ : d.Dominant (a+lam)) (h₂ : d.Dominant lam) (hf : F.Minor (a+lam) f) (hg : F.Minor lam g)
    (t : TorusPoints K F.rank) (p : C →ₐ[K] K) :
    (character (a-v a) t : K) * (slice F e n m ⟨p.comp q⟩ t).eval f =
      (slice F e n m ⟨p.comp q⟩ t).eval g := by
  obtain ⟨r,hr⟩ := slice_regular F e n m t f
  obtain ⟨s,hs'⟩ := slice_regular F e n m t g
  have hh : q ((character (a-v a) t : K) • r - s) = 0 := by
    apply (hor.zero _).mpr
    apply group_borel_dense redM hp.openM
    intro b hb
    rw [map_sub,map_smul,smul_eq_mul,hr,hs',hp.borel_ratio red redM dM ha h₁ h₂ hf hg t b hb,
      sub_self]
  have he := congrArg p hh
  rw [map_zero,← AlgHom.comp_apply] at he
  rw [← hr,← hs',← sub_eq_zero]
  simpa only [map_sub,map_smul,smul_eq_mul] using he

end
end PhaseTwo.Toral
