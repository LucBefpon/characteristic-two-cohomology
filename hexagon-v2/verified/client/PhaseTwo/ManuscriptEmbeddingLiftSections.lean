import PhaseTwo.ManuscriptEmbeddingLiftUpper
import PhaseTwo.ManuscriptEmbeddingLiftPair

/-!
# Lifting functions on the upper group to a common twist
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


omit [CharP K 2] [Algebra.FiniteType K A] in
theorem raise_section {m n : ℕ} (b : F.Minor ρ r) (sep : G.separating)
    (hx : x ∈ d.inducedSpace (m • ρ)) (hn : m ≤ n) :
    x * r^(n-m) ∈ d.inducedSpace (n • ρ) := by
  have hh := inducedSpace_mul hx (section_pow (b.induced sep) (n-m))
  rwa [←add_smul,Nat.add_sub_of_le hn] at hh

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem at_upper (b : F.Minor ρ r) (u : G.Point K) (hu : u ∈ F.U) :
    u.eval r = 1 := by
  have he := b.at_product hu 1 (unipotents_one _)
  simpa only [map_one,mul_one,character_one,Units.val_one] using he

theorem chart_one (b : Pairing q ρ r s) : q.parameters.upperChart r = 1 := by
  apply Polar.polynomial_ext
  intro v
  rw [q.parameters.upperChart_at,map_one]
  exact at_upper b.minor _ (q.parameters.factors_upper q.positive _ _)

def ray (b : Pairing q ρ r s) : Subalgebra K (MvPolynomial ↥d.roots K) where
  carrier := {z | ∃ (m : ℕ) (x : A), x ∈ d.inducedSpace (m • ρ) ∧ q.parameters.upperChart x = z}
  zero_mem' := ⟨0,0,Submodule.zero_mem _,map_zero _⟩
  one_mem' := ⟨0,1,by rw [zero_smul];exact inducedSpace_one,map_one _⟩
  algebraMap_mem' c := ⟨0,algebraMap K A c,by
    rw [zero_smul,Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (inducedSpace_one (d := d)),q.parameters.upperChart.commutes c⟩
  add_mem' := by
    rintro _ _ ⟨m,x,hx,rfl⟩ ⟨n,y,hy,rfl⟩
    refine ⟨m+n,x*r^n+y*r^m,Submodule.add_mem _ ?_ ?_,?_⟩
    · rw [add_smul]; exact inducedSpace_mul hx (section_pow (b.minor.induced q.separates) n)
    · rw [add_comm m n,add_smul]; exact inducedSpace_mul hy (section_pow (b.minor.induced q.separates) m)
    rw [map_add,map_mul,map_mul,map_pow,map_pow,chart_one b,one_pow,one_pow,mul_one,mul_one]
  mul_mem' := by
    rintro _ _ ⟨m,x,hx,rfl⟩ ⟨n,y,hy,rfl⟩
    exact ⟨m+n,x*y,by rw [add_smul];exact inducedSpace_mul hx hy,map_mul _ _ _⟩

theorem Pairing.extend (b : Pairing q ρ r s) (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hc : F.T.SelfCentralizing) (hd : d.NoDouble) (x : A) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ y ∈ d.inducedSpace (m • ρ), ∀ u ∈ F.U, u.eval y = u.eval x := by
  have hf : ray b = ⊤ := by
    apply q.chart_full h hd hc red.smooth
    exact fun y hy => ⟨2,y,by rw [two_smul,b.twice];exact hy,rfl⟩
  have hx : q.parameters.upperChart x ∈ ray b := hf.symm ▸ Algebra.mem_top
  obtain ⟨n,y,hy,he⟩ := hx
  refine ⟨n,fun m hm => ⟨_,raise_section b.minor q.separates hy hm,fun u hu => ?_⟩⟩
  rw [map_mul,map_pow,at_upper b.minor u hu,one_pow,mul_one,upper_equal red h he u hu]

end
end PhaseTwo.ManuscriptEmbedding.Lift
