import PhaseTwo.ACArcPower

/-!
# The principal-minor formula for the canonical exponential

Identify the exponential on one dense cascade orbit. By equivariance and the regular
square formula, an odd-power identity there implies the same identity on all lines.
-/

namespace CharTwo.PhaseTwo.AC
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

open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.ExtensionA204.FaceAndDoubleRees

/-- Select the actual reference arc from the canonical construction. -/
theorem lower_reference (red : G.Reductive) (d : F.Data) :
    ∃ c : G.Arc K, Function.Injective (pull red (velocity c)) ∧
      (∀ t, line red (velocity c) t = c.specialize t) ∧
      c.Dilates d ∧ ∀ t : K, c.specialize t ∈ F.Uminus := by
  let := red.domain
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p, hs, he⟩ := rc.extend red
  have hex := hs.lattice hrank.central
  have hp := hs.support.signed.positive
  have hw := (hs.longestRepresentative hrank.central).involutive
  have himp := hs.longest hrank.central
  have hopp := hs.conjugates hrank.central
  let fr := buildNCompatFrame p hs hnod hrank himp
  let q := fr.toRootGroups hs hnod hrank
  let c := correctedArc hex hs.support hp hw q (hs.support.strong q)
  obtain ⟨_, hx, _, o⟩ := (d.orbits red).manuscript rc
  obtain ⟨_, _, hX⟩ := rc.realizes he
  have ht : c.tangent = (p.curve (hs.support.strong p)).tangent := by
    unfold c
    rw [correctedArc_tangent]
    have hsum (u : d.RootGroups) :
        (u.curve (hs.support.strong u)).tangent = ∑ i : d.cascade, (u.member i).minus.vector := by
      rw [← u.tangent_sum (hs.support.strong u), ← Finset.sum_attach d.cascade u.vectors,
        Finset.attach_eq_univ]
      exact Finset.sum_congr rfl fun i _ => u.vectors_eq (d.recursion.subset i.property)
    rw [hsum, hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold q
    rw [fr.toRootGroups_member hs hnod hrank hex hw i]
  refine ⟨c,?_,?_,correctedArc_dilates hex hs.support hp hw q (hs.support.strong q),?_⟩
  · rw [show velocity c = ⟨rc.X,hx⟩ from Subtype.ext (ht.trans (hX _))]
    exact o.lie.locus_embedding
  · rw [show velocity c = velocity (p.curve (hs.support.strong p)) from Subtype.ext ht]
    exact expPoint_line_X fr red rc hs he hnod hrank hex hp hw himp hopp
  intro t
  refine ⟨?_,1,?_⟩
  · unfold c
    rw [correctedArc_at,correctedPoint]
    apply F.minus.mul_mem
    · apply Subgroup.list_prod_mem
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact ((q.member i).negative t).1
    · apply Subgroup.list_prod_mem
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact ((q.root (-i.val) _).negative _).1
  · rw [pow_one,sq]
    simpa only [c.specialize_inv t] using inv_mul_cancel (c.specialize t)

variable {f : A} {r : ℕ}

theorem extend_power (red : G.Reductive) (v : Null G)
    (hd : Function.Injective (pull red v)) (t : K)
    (h : ∀ u : G.Point K, (line red (tr v u) t).eval f * G.ε f ^ (2*r) =
      (G.ε f + t * (tr v u).val.val.lin f) ^ (2*r+1)) (x : Null G) :
    (line red x t).eval f * G.ε f ^ (2*r) =
      (G.ε f + t * x.val.val.lin f) ^ (2*r+1) := by
  obtain ⟨b,hb⟩ := line_square red t f
  let L : G.Cone := b * algebraMap K G.Cone ((G.ε f ^ (2*r))^2)
  let R : G.Cone := ((algebraMap K G.Cone (G.ε f) + algebraMap K G.Cone t * jet G f)
    ^ (2*r+1))^2
  have hl (w : Null G) : coneEval w.val w.property L =
      ((line red w t).eval f * G.ε f ^ (2*r)) ^ 2 := by
    unfold L
    rw [map_mul,hb,AlgHom.commutes,Algebra.algebraMap_self_apply,mul_pow]
  have hr (w : Null G) : coneEval w.val w.property R =
      ((G.ε f + t * w.val.val.lin f) ^ (2*r+1))^2 := by
    simp only [R,map_pow,map_add,map_mul,jet_eval,AlgHom.commutes,Algebra.algebraMap_self_apply]
  have he : L = R := by
    apply hd
    apply G.separating_of_smooth red.smooth
    intro u
    rw [pull_apply,pull_apply,hl,hr,h]
  apply frobenius_inj K 2
  rw [frobenius_def,frobenius_def,← hl,← hr,he]

theorem minor_line_power (red : G.Reductive) (hi : CascadeCorootsMod2Indep red)
    (hf : F.Minor lam f) (hn : Natural d lam r)
    (g h : G.Point K) (x : Null G) (t : K) :
    (line red x t).eval (shift f g h) * G.ε (shift f g h) ^ (2*r) =
      (G.ε (shift f g h) + t * x.val.val.lin (shift f g h)) ^ (2*r+1) := by
  obtain ⟨c,hd,he,hc,hl⟩ := lower_reference red d
  refine extend_power red (velocity c) hd t (fun u => ?_) x
  let y := tr (velocity c) u
  let b := shift f (g*u) (u⁻¹*h)
  have hu (s : K) : (line red y s).eval (shift f g h) = (c.specialize s).eval b := by
    unfold y b
    rw [line_translate,he,shift_eval,shift_eval]
    simp only [mul_assoc]
  have hz := hu 0
  rw [line_zero,c.specialize_zero,Point.one_eval,Point.one_eval,
    Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply] at hz
  have hp : path red y (shift f g h) = c.family b := by
    apply Polynomial.funext
    intro s
    rw [path_eval,hu,Arc.specialize_eval]
  have hv : y.val.val.lin (shift f g h) = c.tangent.val.lin b := by
    rw [← path_linear red,hp,c.tangent_apply]
  change (line red y t).eval _ * _ = (_ + t * y.val.val.lin _) ^ _
  rw [hu,hz,hv]
  exact minor_arc_power red hi hf hn hc hl _ _ t

theorem minor_power_test (red : G.Reductive) (hi : CascadeCorootsMod2Indep red)
    (hf : F.Minor lam f) (hn : Natural d lam r)
    (g h : G.Point K) (hne : G.ε (shift f g h) ≠ 0) :
    PowerTest red (shift f g h) := ⟨hne,r,minor_line_power red hi hf hn g h⟩

/-- On *each* chart, the differential annihilates every translate of every natural
minor as soon as it annihilates the usable tests. -/
theorem kill_minor (red : G.Reductive) (hi : CascadeCorootsMod2Indep red)
    (y : G.Point K) (v : G.lie)
    (hv : ∀ a : A, PowerTest red a → y.eval a ≠ 0 → v.val.lin a = 0)
    (hf : F.Minor lam f) (hn : Natural d lam r) (g h : G.Point K) :
    v.val.lin (shift f g h) = 0 := by
  let := red.domain
  have he : field G v (G.regularR h f) = 0 := by
    apply dense_cancel red (mul_ne_zero (shift_nonzero hf.nonzero h) (shift_nonzero hf.nonzero (y*h)))
    intro u hu
    rw [map_mul] at hu
    rw [map_zero,← shift_jet red]
    apply hv _ (minor_power_test red hi hf hn u h (by rw [shift_const]; exact left_ne_zero_of_mul hu))
    rw [shift_point]
    exact right_ne_zero_of_mul hu
  rw [shift_jet red,he,map_zero]

end
end CharTwo.PhaseTwo.AC
