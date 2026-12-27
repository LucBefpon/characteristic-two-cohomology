import CharTwo.GeoRescale
import CharTwo.GeoTransport

/-!
# Transport and matching of root directions

A single conjugation matches odd torsion. After that conjugation,
every transported negative root parameter agrees with a dilation
of the original one. The same conjugation works for all roots.
-/
namespace CharTwo.Geometric
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Point
open scoped TensorProduct
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}


open Polynomial CharTwo.Lattice
variable {L : Type} [Field L] [Algebra K L] [Algebra L R] [IsScalarTower K L R]
    {F : (G.extendField L).Flag} {d : F.Data} {a : F.P}
    {g : L →ₐ[K] R}


def constant : G.Point R →* G.Point R[X] := Point.extend CAlgHom

theorem constant_eval (x : G.Point R) (a : A) : (constant x).eval a = C (x.eval a) := rfl

theorem constant_zero (x : G.Point R) : Point.extend (atZero K) (constant x) = x := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [extend_eval,constant_eval,atZero_apply,eval_C]

theorem constant_stretch (x : G.Point R) (c : R) :
    Point.extend (stretch K c) (constant x) = constant x := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [extend_eval,constant_eval,stretch_C]

theorem constant_base (x : G.Point K) : constant (base R x) = base R[X] x :=
  extend_base _ _

theorem transfer_constant (g : L →ₐ[K] R) (x : (G.extendField L).Point L) :
    transfer G (mapAlgHom g) (constant x) = constant (transfer G g x) := by
  apply Point.ext
  apply Scalar.ext L
  intro a
  rw [transfer_eval,constant_eval,constant_eval,transfer_eval]
  exact map_C g.toRingHom

theorem transfer_zero (g : L →ₐ[K] R) (q : (G.extendField L).Point L[X]) :
    Point.extend (atZero L) (transfer G (mapAlgHom g) q) =
      transfer G g (Point.extend (atZero L) q) := by
  apply Point.ext
  apply Scalar.ext L
  intro a
  rw [transfer_eval,extend_eval,extend_eval,transfer_eval,atZero_apply,atZero_apply]
  exact eval_zero_map g.toRingHom _

theorem transfer_stretch (g : L →ₐ[K] R) (q : (G.extendField L).Point L[X]) (c : L) :
    Point.extend (stretch L (g c)) (transfer G (mapAlgHom g) q) =
      transfer G (mapAlgHom g) (Point.extend (stretch L c) q) := by
  apply Point.ext
  apply Scalar.ext L
  intro a
  rw [transfer_eval,extend_eval,extend_eval,transfer_eval,stretch_apply,stretch_apply]
  change (Polynomial.map g.toRingHom _).comp (C (g c) * X) =
    Polynomial.map g.toRingHom (_root_.Polynomial.comp _ _)
  rw [map_comp,Polynomial.map_mul,map_C,map_X]
  rfl

def aligned (G : AffineGroup K A) (g : L →ₐ[K] R) (u : (G.extendField L).Point R) :
    (G.extendField L).Point L[X] →* (G.extendField L).Point R[X] :=
  (MulAut.conj (constant u)).toMonoidHom.comp (transfer G (mapAlgHom g))

theorem aligned_apply (q : (G.extendField L).Point L[X]) (u : (G.extendField L).Point R) :
    aligned G g u q = constant u * transfer G (mapAlgHom g) q * (constant u)⁻¹ := rfl

theorem aligned_constant (u : (G.extendField L).Point R) (t : (G.extendField L).Point L) :
    aligned G g u (base L[X] t) = constant (u * transfer G g t * u⁻¹) := by
  have he : base L[X] t = constant t := rfl
  rw [aligned_apply,he,transfer_constant,map_mul,map_mul,map_inv]

variable [CharP L 2] [Nontrivial R] {u : (G.extendField L).Point R}

theorem Nearby.scaled (h : Nearby g)
    (hu : ∀ t : OddPoint L F.rank, u * transfer G g (F.T.τ t.val) * u⁻¹ = base R (F.T.τ t.val))
    {q : (G.extendField L).Point L[X]} (hq : Scaled F a q) :
    Scaled F a (aligned G g u q) where
  center := by
    rw [aligned_apply,map_mul,map_mul,map_inv,constant_zero,transfer_zero,hq.center,map_one,
      mul_one,mul_inv_cancel]
  scaling t := by
    obtain ⟨n,ho,he⟩ := t.order a
    have ht := congrArg (aligned G g u) (hq.scaling t)
    rw [map_mul,map_mul,map_inv,aligned_constant,hu,constant_base,Algebra.algebraMap_self_apply] at ht
    rw [ht,aligned_apply,aligned_apply,map_mul,map_mul,map_inv,constant_stretch,
      ← h.same_odd ho he,transfer_stretch]

variable [Algebra.FiniteType K A] [IsAlgClosed L]

theorem Nearby.cascade (h : Nearby g) {p : d.RootGroups} (hs : p.RootSpaces) (hr : d.NoDouble) :
    ∃ (u : (G.extendField L).Point R) (z : d.cascade → R),
      ∀ i : d.cascade, aligned G g u (p.member i).minus.path =
        rescale (p.member i).minus.path (z i) := by
  obtain ⟨v,hv⟩ := h.matches F.T
  have he (i : d.cascade) : ∃ c : R, aligned G g v (p.member i).minus.path =
      rescale (p.member i).minus.path c :=
    (h.scaled hv (parameter_scaled (p.member i).minus)).rescaled_minus hs hr
      (d.recursion.subset i.property)
  choose z hz using he
  exact ⟨v,z,hz⟩

end
end CharTwo.Geometric
