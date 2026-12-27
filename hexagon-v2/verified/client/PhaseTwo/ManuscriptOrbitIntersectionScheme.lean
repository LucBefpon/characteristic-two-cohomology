import CharTwo.BarStabilizerLift
import CharTwo.LocalSmoothGroup
import CharTwo.LocalHullStabilizer
import CharTwo.VertexCharacters

/-!
# A criterion for the scheme intersection of reduced stabilizers

For two reduced subgroups with connected intersection, test the sum
of the ideals modulo the square of its radical. Lift the universal
point from the reduced intersection by smoothness. Its ratio with the
original point is infinitesimal, so the tangent-space condition puts
the original point in the reduced intersection as well.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.Stabilizer

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H J : Subgroup (G.Point K)} {x : G.Point R}

theorem intersection_near_one (ht : subgroupLie H ⊓ subgroupLie J ≤ subgroupLie (H ⊓ J))
    {p : R →ₐ[K] S} (hs : ∀ a b, p a = 0 → p b = 0 → a*b = 0)
    (hx : InSubgroup H x) (hy : InSubgroup J x) (he : Point.extend p x = 1) :
    InSubgroup (H ⊓ J) x := by
  have he' : p.comp x.eval = constant S G.ε := congrArg Point.eval he
  have hd := tangent_deviation hs he'
  intro a ha
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  let v := Dual.ofLin G (l.comp (deviation G.ε x.eval))
  have hv : v ∈ G.lie := by
    intro b c
    change l (deviation G.ε x.eval (b*c)) = G.ε b * l (deviation G.ε x.eval c) +
      G.ε c * l (deviation G.ε x.eval b)
    rw [hd b c,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hval {D : Subgroup (G.Point K)} {b : A} (hb : b ∈ Hull.ideal D) :
      v.lin b = l (x.eval b) := by
    change l (deviation G.ε x.eval b) = _
    rw [deviation_apply,constant_apply,(G.mem_m b).mp (vanishIdeal_le D hb),map_zero,sub_zero]
  have hmem {D : Subgroup (G.Point K)} (h : InSubgroup D x) :
      (⟨v,hv⟩ : G.lie) ∈ subgroupLie D := by
    intro b hb
    exact (hval (D := D) hb).trans (by rw [h b hb,map_zero])
  exact (hval (D := H ⊓ J) ha).symm.trans (ht ⟨hmem hx,hmem hy⟩ a ha)

theorem intersection_lift (ht : subgroupLie H ⊓ subgroupLie J ≤ subgroupLie (H ⊓ J))
    (hd : (Hull.scheme (H ⊓ J)).Smooth) {p : R →ₐ[K] S} (hp : Function.Surjective p)
    (hs : ∀ a b, p a = 0 → p b = 0 → a*b = 0)
    (hx : InSubgroup H x) (hy : InSubgroup J x)
    (he : InSubgroup (H ⊓ J) (Point.extend p x)) : InSubgroup (H ⊓ J) x := by
  let D := H ⊓ J
  obtain ⟨f,hf⟩ := hd p hp hs (Hull.lift D he).eval
  let z := (Hull.incl D).point (⟨f⟩ : (Hull.scheme D).Point R)
  have hz : InSubgroup D z := Hull.in_subgroup _ _
  have he' : Point.extend p z = Point.extend p x := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    exact DFunLike.congr_fun hf (Hull.π D a)
  have hzH : InSubgroup H z := fun a ha => hz a (fun g hg => ha g hg.1)
  have hzJ : InSubgroup J z := fun a ha => hz a (fun g hg => ha g hg.2)
  have h₁ : InSubgroup D (x*z⁻¹) :=
    intersection_near_one ht hs (hx.mul hzH.inv) (hy.mul hzJ.inv)
      (by rw [map_mul,map_inv,he',mul_inv_cancel])
  simpa only [inv_mul_cancel_right] using h₁.mul hz

theorem kill_radical [IsNoetherianRing A] {I D : Ideal A} (hd : D ≤ I.radical)
    (h : D ≤ I ⊔ D^2) : D ≤ I := by
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hd (IsNoetherian.noetherian _)
  suffices D ≤ I ⊔ D^n from this.trans (sup_le le_rfl hn)
  clear hn
  induction n with
  | zero => rw [pow_zero,Ideal.one_eq_top,sup_top_eq]; exact le_top
  | succ n ih =>
    refine h.trans (sup_le le_sup_left ?_)
    rw [sq,pow_succ']
    refine (Ideal.mul_mono_right ih).trans ?_
    rw [Ideal.mul_sup]
    exact sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem intersection_scheme (hH : G.Closed (H : Set (G.Point K)))
    (hJ : G.Closed (J : Set (G.Point K))) (hc : G.Connected (↑(H ⊓ J) : Set (G.Point K)))
    (ht : subgroupLie H ⊓ subgroupLie J ≤ subgroupLie (H ⊓ J)) :
    Hull.ideal H ⊔ Hull.ideal J = Hull.ideal (H ⊓ J) := by
  let := Algebra.FiniteType.isNoetherianRing K A
  let I := Hull.ideal H ⊔ Hull.ideal J
  let D := Hull.ideal (H ⊓ J)
  have h : I ≤ D := sup_le (fun _ ha g hg => ha g hg.1) (fun _ ha g hg => ha g hg.2)
  refine le_antisymm h (kill_radical ?_ ?_)
  · intro a ha
    apply (Vertex.vanishes_iff_radical K _ _).mp
    intro f hf
    have h₁ : (⟨f⟩ : G.Point K) ∈ H := hH.test (fun _ hb => hf (Submodule.mem_sup_left hb))
    have h₂ : (⟨f⟩ : G.Point K) ∈ J := hJ.test (fun _ hb => hf (Submodule.mem_sup_right hb))
    exact ha _ ⟨h₁,h₂⟩
  let E := I ⊔ D^2
  let p := Ideal.Quotient.factorₐ K (show E ≤ D from sup_le h (Ideal.pow_le_self (by decide)))
  let x : G.Point (A ⧸ E) := ⟨Ideal.Quotient.mkₐ K E⟩
  have hp : Function.Surjective p := by
    intro b
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K D b
    exact ⟨x.eval a,rfl⟩
  have hs : ∀ a b, p a = 0 → p b = 0 → a*b = 0 := by
    intro a b
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K E a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K E b
    intro ha hb
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Submodule.mem_sup_right
    rw [sq]
    exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      (Ideal.Quotient.eq_zero_iff_mem.mp hb)
  have hx : InSubgroup H x := fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
    (Submodule.mem_sup_left (Submodule.mem_sup_left ha))
  have hy : InSubgroup J x := fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
    (Submodule.mem_sup_left (Submodule.mem_sup_right ha))
  have he : InSubgroup (H ⊓ J) (Point.extend p x) :=
    fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have hz := intersection_lift ht (Hull.smooth _ hc) hp hs hx hy he
  exact fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mp (hz _ ha)

end PhaseTwo.ManuscriptOrbit
