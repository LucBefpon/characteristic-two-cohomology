import PhaseTwo.SpanProduct

/-! # Simultaneous correction on a flat component -/

namespace PhaseTwo.Span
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
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


variable {I : Type}

omit [Algebra.FiniteType K A] in
theorem LogWeight.unit (d : F.Data) : LogWeight d 0 1 := by
  constructor
  · intro t
    change G.rightPull _ (1 : A) = _
    rw [map_one,character_zero,Units.val_one,one_smul]
  intro _ _ q
  have hh := field_product q.vector (1 : A) 1
  rw [one_mul,one_mul,add_comm] at hh
  exact (add_eq_left.mp hh.symm)

omit [Algebra.FiniteType K A] in
theorem LogWeight.prod {u : I → F.P} {f : I → A} (h : ∀ i, LogWeight d (u i) (f i))
    (S : Finset I) : LogWeight d (∑ i ∈ S, u i) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact LogWeight.unit _
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih

def Block.mark (B : Block d W) := ∑ i : B.nodes, i.val

variable {red : G.Reductive} (P : Packet red d x) {C : Block d (orbitSpan x.val)} {v : G.lie}

include P in
theorem AtVertex.record (hv : AtVertex red x v F) (hf : C.flat) :
    Recorded d (expPoint red x).val v C.mark := by
  obtain ⟨D⟩ := long_data C
  obtain ⟨M⟩ := long_frame D
  have ht (a : C.nodes) : C.long a.val := (C.node_iff.mp a.property).2
  have hm (a : C.nodes) : LogWeight d a.val (M.entry a) :=
    D.log hf (ht a) (M.axis a).pos (M.j a)
  have hc (a : C.nodes) : F.T.dChar a.val v = 0 := AtVertex.long P hv (ht a)
  let i : C.nodes := ⟨C.z,C.node_iff.mpr ⟨C.mixed.root,C.z_long⟩⟩
  have hk : Stationary v (M.entry i) := by
    refine ⟨M.norm i,?_⟩
    rw [← hc i]
    symm
    apply F.T.dChar_eq hv.toral
    intro t
    rw [eigen_evaluate (hm i).torus,M.norm,mul_one]
  have h (a : C.nodes) : ∃ r : A, M.entry a * M.entry i = r^2 := by
    apply ((hm a).mul (hm i)).square red
    obtain ⟨c,hc⟩ := C.flat_congr hf (ht a) (ht i)
    intro y hy
    rw [hc,F.T.dChar_add hy,F.T.dChar_add hy,F.T.dChar_add hy,twice K,add_zero,twice K]
  choose r hr using h
  refine ⟨?_,?_,∏ a, M.entry a,LogWeight.prod hm _,?_,
    rooted_of_trace hv.tangent _ r _ hk M.norm hr (fun _ he => P.trace M hf he)⟩
  · intro a ha
    rw [Block.mark,sum_pair,even_iff_two_dvd]
    apply Finset.dvd_sum
    intro j _
    have he := C.flat_even hf (ht j) ((d.mem_signedRoots _).mpr (.inl ha))
    rwa [signedCoroot_of_mem_roots d ha,even_iff_two_dvd] at he
  · change F.T.differentialAt v hv.toral (∑ a : C.nodes, a.val) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero (fun a _ => hc a)
  simp only [map_prod,M.norm,Finset.prod_const_one]

end
end PhaseTwo.Span
