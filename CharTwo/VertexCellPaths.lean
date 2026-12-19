import CharTwo.VertexMixedDerivative

/-!
# Differentiating a product of root parameters

Taking the partials from the rightmost factor to the leftmost gives
the ordered alternating product of right translations by the cell
coordinates and their infinitesimal generators.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data.RootGroups

open CharTwo.AffineGroup.Cartier Vertex Vertex.FRegular MvPolynomial
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (r : d.RootGroups)
    {l : List ↥d.roots} {x : A} {w : ↥d.roots → K} {p : Poly ↥d.roots K}

abbrev coord (r : d.RootGroups) (w : ↥d.roots → K) (i : d.roots) :=
  (r.root _ i.property).plus.u (w i)

def shifted (r : d.RootGroups) (w : ↥d.roots → K) (l : List ↥d.roots) : Module.End K A :=
  (l.map fun i => G.regularR (r.coord w i) * r.E i).prod

omit [CharP K 2] [IsAlgClosed K] in
theorem snoc_axis (i : d.roots) (hi : i ∉ l) (z : ↥d.roots → K) (t : K) :
    r.factors (l++[i]) (Function.update z i (z i+t)) =
      r.factors l z * r.coord z i * (r.root _ i.property).plus.u t := by
  let u := Function.update z i (z i+t)
  have he : r.factors l u = r.factors l z :=
    r.factors_congr (fun j hj => Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _)
  rw [factors,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
    Function.update_self,Parameter.add,← mul_assoc]
  exact congrArg (fun g => g * r.coord z i * (r.root _ i.property).plus.u t) he

def showsOn (r : d.RootGroups) (l : List ↥d.roots) (w : ↥d.roots → K)
    (p : Poly ↥d.roots K) (x : A) : Prop :=
  ∀ z : ↥d.roots → K, (∀ j ∉ l, z j = w j) → aeval z p = G.regular x (r.factors l z)

variable (sep : G.separating)
include sep

theorem snoc_derivative (i : d.roots) (hi : i ∉ l)
    (hp : r.showsOn (l++[i]) w p x) :
    r.showsOn l w (pderiv i p) (G.regularR (r.coord w i) (r.E i x)) := by
  intro z hz
  obtain ⟨q,hq,hd⟩ := axis_derivative p z i
  let g := r.factors l z * r.coord z i
  have he : q = (r.root _ i.property).plus.path.eval (G.regularL g⁻¹ x) := by
    apply Polynomial.funext
    intro t
    rw [hq,hp _ (by
      intro j hj
      have hj' : j ≠ i := fun he => hj (he.symm ▸ List.mem_append_right _ (List.mem_singleton_self i))
      rw [Function.update_of_ne hj',hz _ (fun h => hj (List.mem_append_left _ h))]),
      r.snoc_axis i hi,← Point.specializeAt_eval,Parameter.path_at,
      ← G.regular_apply,regular_left,inv_inv]
  have hc : r.coord w i = r.coord z i := congrArg (r.root _ i.property).plus.u (hz _ hi).symm
  rw [← hd,he,regular_right,hc,E,parameter_value sep]

theorem mixed_value (hl : l.Nodup) (hp : r.showsOn l w p x) :
    aeval w (mixed l p) = G.regular (r.shifted w l x) 1 := by
  induction l using List.reverseRecOn generalizing x p with
  | nil => exact hp w (fun _ _ => rfl)
  | append_singleton l i ih =>
    obtain ⟨hl',_,hd⟩ := List.nodup_append'.mp hl
    rw [mixed_snoc,ih hl' (r.snoc_derivative sep i (List.disjoint_singleton.mp hd) hp),
      shifted,shifted,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
    rfl

theorem shifted_value (x : A) (z : ↥d.roots → K) :
    aeval z (cartier K ↥d.roots (r.upperChart x) ^ 2) =
      G.regular (r.shifted z Finset.univ.toList x) 1 := by
  rw [← mixed_cartier (Finset.nodup_toList Finset.univ) (Finset.toList_toFinset _)]
  exact r.mixed_value sep (Finset.nodup_toList _) (fun u _ => r.upperChart_at x u)

end CharTwo.AffineGroup.Flag.Data.RootGroups
