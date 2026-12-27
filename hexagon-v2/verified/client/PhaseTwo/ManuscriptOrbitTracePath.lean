import PhaseTwo.ManuscriptOrbitTraceRoots

/-!
# Weights along an isolated simple chain

Starting with an odd multiple of the first fundamental weight, successively
subtract the same multiple of each successive simple root. At each simple
coroot exactly two of these weights have nonzero value. Their difference
is the corresponding multiple of the simple root.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Trace

open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open CharTwo.ExtensionA204.IntegrationDischarge
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K]

abbrev test (b : F.P) (j : Node d) := Lattice.pair b (d.coroot j.val)

def Edge (m : ℤ) (S : Finset F.P) (i : Node d) : Prop :=
  ∃ b ∈ S, ∃ c ∈ S, b ≠ c ∧ c = b - m • i.val ∧ test b i = m ∧ test c i = -m ∧
    ∀ a ∈ S, a ≠ b → a ≠ c → test a i = 0

structure Path (m : ℤ) (v : F.P) (i : Node d) (l : List (Node d)) (S : Finset F.P) : Prop where
  first : v ∈ S
  edges : ∀ j ∈ i::l, Edge m S j
  rest : ∀ j, (∀ k ∈ l, cartan d k j = 0) → ∀ b ∈ S, b ≠ v →
    test b j = test (v - m • i.val) j

variable {i j : Node d} {m : ℤ} {l : List (Node d)} {S : Finset F.P} {v : F.P}

theorem Edge.extend (h : Edge m S i) (hv : test v i = 0) : Edge m (insert v S) i := by
  obtain ⟨b,hb,c,hc,hne,he,hb',hc',hu⟩ := h
  refine ⟨b,Finset.mem_insert_of_mem hb,c,Finset.mem_insert_of_mem hc,hne,he,hb',hc',?_⟩
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact fun _ _ => hv
  exact hu a ha

theorem step_pair (b : F.P) (m : ℤ) (i j : Node d) :
    test (b - m • i.val) j = test b j - m * cartan d i j := by
  rw [test,sub_pair,smul_pair]
  rfl

theorem step_self (hv : test v i = m) : test (v - m • i.val) i = -m := by
  rw [step_pair,hv,cartan_diag]
  omega

theorem step_ne (hm : 0 < m) (hv : test v i = m) : v ≠ v - m • i.val := by
  intro h
  have he := step_self hv
  rw [← h,hv] at he
  omega

def Ready (d : F.Data) (m : ℤ) : List (Node d) → Prop
  | [] => True
  | i::l => (i::l).Nodup → ∀ (v : F.P), test v i = m → (∀ j ∈ l, test v j = 0) →
      ∃ S : Finset F.P, Path m v i l S

theorem start (hm : 0 < m) (i : Node d) : Ready d m [i] := by
  intro _ v hv _
  let u := v - m • i.val
  refine ⟨{v,u},Finset.mem_insert_self _ _,?_,?_⟩
  · intro j hj
    have h : j = i := by simpa using hj
    subst j
    refine ⟨v,by simp,u,by simp,step_ne hm hv,rfl,hv,step_self hv,?_⟩
    intro b hb hn hn'
    simp [hn,hn'] at hb
  intro j _ b hb hn
  have he : b = u := by simpa [hn] using hb
  rw [he]

theorem prepend [IsAlgClosed K] (hm : 0 < m)
    (hij : off d i j = 1) (hji : off d j i = 1)
    (hf : ∀ k ∈ l, off d i k = 0) (hr : Ready d m (j::l)) : Ready d m (i::j::l) := by
  intro hn v hv hz
  obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
  have hne : i ≠ j := fun h => hi (List.mem_cons.mpr (.inl h))
  have he : cartan d i j = -1 := by rw [off_entry,ite_eq_right hne,hij]; decide
  have he' : cartan d j i = -1 := by rw [off_entry,ite_eq_right (Ne.symm hne),hji]; decide
  have hfar (k) (hk : k ∈ l) : cartan d i k = 0 := by
    have hn' : i ≠ k := fun h => hi (List.mem_cons.mpr (.inr (h.symm ▸ hk)))
    rw [off_entry,ite_eq_right hn',hf k hk,sub_zero]
  let u := v - m • i.val
  have hu : test u j = m := by
    rw [step_pair,hz j List.mem_cons_self,he]
    ring
  have hu' (k) (hk : k ∈ l) : test u k = 0 := by
    rw [step_pair,hz k (List.mem_cons_of_mem _ hk),hfar k hk,mul_zero,sub_zero]
  obtain ⟨S,hS⟩ := hr ht u hu hu'
  refine ⟨insert v S,Finset.mem_insert_self _ _,?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · refine ⟨v,Finset.mem_insert_self _ _,u,Finset.mem_insert_of_mem hS.first,
        step_ne hm hv,rfl,hv,step_self hv,?_⟩
      intro b hb hn₁ hn₂
      have hbi := hS.rest a (fun k hk => (cartan_zero _ _).mp (hfar k hk)) b
        ((Finset.mem_insert.mp hb).resolve_left hn₁) hn₂
      rw [hbi,step_pair,he',show test u a = -m from step_self hv]
      ring
    exact (hS.edges a ha).extend (hz a ha)
  intro a ha b hb hb'
  have hmem := (Finset.mem_insert.mp hb).resolve_left hb'
  by_cases e : b = u
  · rw [e]
  rw [hS.rest a (fun k hk => ha k (List.mem_cons_of_mem _ hk)) b hmem e,
    step_pair,ha j List.mem_cons_self,mul_zero,sub_zero]

theorem construct [IsAlgClosed K] (hm : 0 < m)
    (h : CartanChain d 1 l) : Ready d m l := by
  induction h with
  | one i => exact start hm i
  | two h k => exact prepend hm h k (by simp) (start hm _)
  | cons h k f _ ih => exact prepend hm h k f ih

end PhaseTwo.ManuscriptOrbit.Trace
