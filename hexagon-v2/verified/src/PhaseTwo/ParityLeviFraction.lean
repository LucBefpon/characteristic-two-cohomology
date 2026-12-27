import PhaseTwo.ParityLeviCompression

/-!
# Extending a function on the Levi to the opposite product

The orbit span of any regular function is finite. Clear denominators
in its weight decomposition and normalize the resulting denominator
by a lift of its inverse on the closed Levi subgroup.
-/
namespace PhaseTwo.Parity.Levi
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.Symbol
open CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {M : AffineGroup K B}
    {ι : M.Hom G} {r : ℕ} {T : G.Torus r} {η : CharTwo.Lattice r}

open CharTwo.Vertex

def Fraction (T : G.Torus r) (η : CharTwo.Lattice r) (f : G.Point K → K) : Prop :=
  ∃ z d : A, (∀ m ∈ T.central ⊤, m.eval d ≠ 0) ∧
    ∀ l ∈ T.rising (-η), ∀ m ∈ T.central ⊤, ∀ u ∈ T.rising η,
      (l*m*u).eval z = (l*m*u).eval d * f m

theorem fraction_sum {I : Type} (S : Finset I) (f : I → G.Point K → K)
    (hf : ∀ i ∈ S, Fraction T η (f i)) :
    Fraction T η (fun m => ∑ i ∈ S, f i m) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0,1,fun _ _ => by simp,fun _ _ _ _ _ _ => by simp⟩
  | @insert i S hi ih =>
    obtain ⟨z,d,hd,hz⟩ := hf i (Finset.mem_insert_self _ _)
    obtain ⟨w,e,he,hw⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    refine ⟨z*e+w*d,d*e,fun m hm => by rw [map_mul]; exact mul_ne_zero (hd _ hm) (he _ hm),?_⟩
    intro l hl m hm u hu
    dsimp only
    rw [Finset.sum_insert hi,map_add,map_mul,map_mul,map_mul,hz l hl m hm u hu,hw l hl m hm u hu]
    ring

variable [Infinite K]

theorem regular_fraction (T : G.Torus r) (η : CharTwo.Lattice r) (a : A) :
    Fraction T η (fun m => m.eval a) := by
  let W := orbitSpan G a
  let : Module.Finite K W := orbit_finite G a
  let π := (orbitSpan_stable G a).restrict
  have reg : RegularCoefficients π := (regular_coefficients G).restrict (orbitSpan_stable G a)
  let s := T.split_regular reg
  let f := G.ε.toLinearMap.comp W.subtype
  let x : W := ⟨a,orbit_mem G a⟩
  have he : (fun m : G.Point K => m.eval a) =
      fun m => ∑ i ∈ s.support x, f (π m⁻¹ (s.proj i x)) := by
    funext m
    rw [← map_sum,← map_sum,s.sum_proj]
    change m.eval a = G.ε (G.regularL m⁻¹ a)
    rw [← G.regular_one,G.regular_left,inv_inv,mul_one,G.regular_apply]
  rw [he]
  exact fraction_sum _ _ fun i _ => weight_fraction s reg η (s.weight_proj i x) f

omit [Infinite K] in
theorem inverse_on_points [IsAlgClosed K] [Algebra.FiniteType K B] {a : B}
    (h : ∀ m : M.Point K, m.eval a ≠ 0) : ∃ b : B, a*b = 1 := by
  have hu : IsUnit a := by
    apply Ideal.span_singleton_eq_top.mp
    by_contra hn
    obtain ⟨I,hI,hi⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨p,hp⟩ := Vertex.maximal_character K I
    apply h ⟨p⟩
    change a ∈ RingHom.ker p
    rw [hp]
    exact hi (Ideal.subset_span (Set.mem_singleton _))
  exact hu.exists_right_inv

omit [Infinite K] in
theorem normalized_fraction [IsAlgClosed K] [Algebra.FiniteType K B]
    (hc : ι.ClosedImmersion) (hT : (ι.point (R := K)).range = T.central ⊤)
    (η : CharTwo.Lattice r) (b : B) :
    ∃ z d : A, ι.pull d = 1 ∧
      ∀ l ∈ T.rising (-η), ∀ m : M.Point K, ∀ u ∈ T.rising η,
        (l*ι.point m*u).eval z = (l*ι.point m*u).eval d * m.eval b := by
  obtain ⟨a,rfl⟩ := hc b
  obtain ⟨z,d,hd,hz⟩ := regular_fraction T η a
  have hm (m : M.Point K) : ι.point m ∈ T.central ⊤ := by rw [← hT]; exact ⟨m,rfl⟩
  obtain ⟨b',hb'⟩ := inverse_on_points (M := M) (a := ι.pull d)
    (fun m => hd _ (hm m))
  obtain ⟨c,rfl⟩ := hc b'
  refine ⟨z*c,d*c,by rw [map_mul,hb'],?_⟩
  intro l hl m u hu
  rw [map_mul,map_mul,hz _ hl _ (hm m) _ hu]
  dsimp only
  rw [Hom.point_eval]
  ring

end
end PhaseTwo.Parity.Levi
