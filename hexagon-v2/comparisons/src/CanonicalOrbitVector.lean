import CanonicalOrbitFrame
import CanonicalOrbitEquivariance

/-!
# A nowhere vanishing invariant top multiderivation

The order of the squared Cartier operator is determined on the dense
orbit. Its symbol spans all top multiderivations, is invariant, and
lowers ordinary degree by the degree of the canonical generator.
-/

namespace CanonicalOrbit.Commutator
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {T : R →+ R} {t : K} (e : R →ₐ[K] R)
    (he : ∀ z, T (e z) = t • e (T z))

include he in
theorem move_iter (l : List R) (z : R) :
    iter T (l.map e) (e z) = t • e (iter T l z) := by
  induction l generalizing z with
  | nil => exact he z
  | cons x l ih =>
    rw [List.map_cons,iter_cons,iter_cons,delta_apply,delta_apply,← map_mul,ih,ih,
      mul_smul_comm,← smul_sub,map_sub,map_mul e]

include he in
theorem move_symbol {n : ℕ} (x : Fin n → R) :
    symbol T n (e ∘ x) = t • e (symbol T n x) := by
  have h := move_iter e he (dirs Finset.univ x) 1
  rw [map_one,dirs,List.map_map] at h
  exact h

end
end CanonicalOrbit.Commutator

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.TheoremD
open CharTwo.AstraSprint.Lines (Null)
open CharTwo.AstraSprint.Levi CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Extension
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart _root_.PhaseTwo.ManuscriptVolume
open _root_.PhaseTwo.OrbitFieldStabilizer
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (x : Null G)

open CharTwo.Vertex.FRegular Commutator
open _root_.PhaseTwo.ManuscriptPicard (poly)

theorem ring_char : CharP (S red x) 2 := by
  let := (normal red x).target
  exact CharP.of_ringHom_of_ne_zero (algebraMap K (S red x)) 2 (by decide)

attribute [local instance] ring_char

variable (d : F.Data) {D : ℕ} {j : ℤ} {C : S red x →+ S red x}
    (hc : FLinear 1 C)
    (hp : ∀ u : S red x →+ S red x, FLinear 1 u → ∃! a : S red x, ∀ z, C (a*z) = u z)
    (hd : ∀ c z, squared C (scale red x c z) = (↑(c^j) : K) • scale red x c (squared C z))

include d hc hp hd in
theorem invariant_square : ∀ g z, squared C ((ringAction red x).act g z) =
    (ringAction red x).act g (squared C z) := by
  let := (normal red x).target
  refine invariant_operator (ringAction red x) hc hp (scale_act red x) ?_ hd ?_
  · intro z hz
    exact ordinaryConnected red x z fun c => by rw [hz,zpow_zero,Units.val_one,one_smul]
  intro χ hχ
  exact (d.adjoint_characters red).1 χ fun g hg => hχ g (central_trivial red x g hg)

include hc hp in
theorem actual_order (hD : ringKrullDim (S red x) = ↑D) :
    Order (squared C) D ∧ ∃ u : Fin D → S red x, symbol (squared C) D u ≠ 0 := by
  let := (normal red x).target
  let := finite_type red x
  obtain ⟨n,hn,s,hs⟩ := top_symbol K (squared_linear hc) (squared_nonzero hc hp)
  obtain ⟨u,hu⟩ := seen red x hs
  have he := tangent_dim (p := u.eval.comp (S red x).val) (x := s) hc hn hu
  have ht := smooth_point red x u
  rw [hD,he] at ht
  have h : D = n := by exact_mod_cast ht
  rw [h]
  exact ⟨hn,s,hs⟩

include d hc hp hd in
theorem vector_basis (hD : ringKrullDim (S red x) = ↑D) :
    ∃ J : poly K (Fin D) (S red x), J.val = symbol (squared C) D ∧
      Function.Bijective (fun a : S red x => a • J) ∧
      (∀ (g : G.Point K) s, J.val ((ringAction red x).act g ∘ s) =
        (ringAction red x).act g (J.val s)) ∧
      (∀ (c : Kˣ) s, J.val (scale red x c ∘ s) =
        (↑(c^j) : K) • scale red x c (J.val s)) := by
  obtain ⟨h,hn⟩ := actual_order red x hc hp hD
  let J := vector K (squared_linear hc) h
  have hg (g : G.Point K) (s : Fin D → S red x) :
      J.val ((ringAction red x).act g ∘ s) = (ringAction red x).act g (J.val s) := by
    have ht := invariant_square red x d hc hp hd g
    have he := move_symbol ((ringAction red x).act g) (T := squared C) (t := 1)
      (fun z => (ht z).trans (one_smul K _).symm) s
    rw [one_smul] at he
    exact he
  exact ⟨J,rfl,spans_poly red x (open_frame red x hD hn hg),hg,
    fun c s => move_symbol (scale red x c).toAlgHom (T := squared C) (hd c) s⟩

#print axioms CanonicalOrbit.invariant_square
#print axioms CanonicalOrbit.actual_order
#print axioms CanonicalOrbit.vector_basis

end
end CanonicalOrbit
