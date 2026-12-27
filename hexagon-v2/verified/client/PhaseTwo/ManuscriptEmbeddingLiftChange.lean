import PhaseTwo.ManuscriptEmbeddingLiftMatrix

/-!
# Change of evaluation points on both factors of the double flag
-/
namespace PhaseTwo.ManuscriptEmbedding.Lift
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular CharTwo.Symbol CharTwo.Highest
open _root_.PhaseTwo.ManuscriptProduct
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {q : d.SectionData} {ρ : F.P} {r s z x : A}


variable {a : F.P} {l : ℕ} {V : Type} [AddCommGroup V] [Module K V]

def Section (d : F.Data) (a : F.P) (f : G.Point K → V) : Prop :=
  ∀ ℓ : Module.Dual K V, ∃ x ∈ d.inducedSpace a, ∀ g, g.eval x = ℓ (f g)

def Nodes.changeMatrix (L : Nodes d a l) (g : G.Point K) : Matrix (Fin l) (Fin l) K :=
  Matrix.of fun i j => L.b.repr
    ((g * L.u i).eval.toLinearMap.comp (d.inducedSpace a).subtype) j

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Nodes.expand (L : Nodes d a l) (g : G.Point K) (i : Fin l)
    {f : G.Point K → V} (hf : Section d a f) :
    f (g * L.u i) = ∑ j, L.changeMatrix g i j • f (L.u j) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro ℓ
  obtain ⟨x,hx,he⟩ := hf ℓ
  rw [map_sub,map_sum,sub_eq_zero]
  simp_rw [map_smul,←he]
  let y : d.inducedSpace a := ⟨x,hx⟩
  let m : Module.Dual K (d.inducedSpace a) :=
    (g * L.u i).eval.toLinearMap.comp (d.inducedSpace a).subtype
  have ht := congrArg (fun p : Module.Dual K (d.inducedSpace a) => p y) (L.b.sum_repr m)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,L.at_node] at ht
  exact ht.symm

def table (f : G.Point K → G.Point K → R) (u : Fin l → G.Point K) :
    Matrix (Fin l) (Fin l) R := Matrix.of fun i j => f (u i) (u j)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Nodes.change (L : Nodes d a l) (g : G.Point K)
    {f : G.Point K → G.Point K → R}
    (hL : ∀ y, Section d a (fun x => f x y)) (hR : ∀ x, Section d a (f x)) :
    (table f (fun i => g * L.u i)).det =
      (L.changeMatrix g).det ^ 2 • (table f L.u).det := by
  let M := (algebraMap K R).mapMatrix (L.changeMatrix g)
  let N := Matrix.of fun i j => f (L.u i) (g * L.u j)
  have he : table f (fun i => g * L.u i) = M * N := by
    ext i j
    rw [Matrix.mul_apply]
    exact (L.expand g i (hL (g * L.u j))).trans
      (Finset.sum_congr rfl fun k _ => Algebra.smul_def _ _)
  have hn : N = (table f L.u) * M.transpose := by
    ext i j
    rw [Matrix.mul_apply]
    exact (L.expand g j (hR (L.u i))).trans
      (Finset.sum_congr rfl fun k _ => (Algebra.smul_def _ _).trans (mul_comm ..))
  have hm : M.det = algebraMap K R (L.changeMatrix g).det :=
    (RingHom.map_det _ _).symm
  rw [he,hn,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hm,Algebra.smul_def,map_pow]
  ring

end
end PhaseTwo.ManuscriptEmbedding.Lift
