import CharTwo.HeightFiltration
import CharTwo.VertexInducedAction
import ExtensionA204.SplittingUpgrades

/-!
# Restricting an exhaustive good filtration

Pull finite chains in coordinate spaces of induced sections back through
the successive quotient maps. Splice the resulting chains so that every
original stage occurs. This works for arbitrarily large ambient algebras
and includes repeated stages and empty chains.
-/

namespace LeviCheck.Refine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.SplittingUpgrades

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K A B C M : Type} [Field K]
  [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  {L : AffineGroup K A} {G : AffineGroup K B} {FL : L.Flag} {FG : G.Flag}
  {dL : FL.Data} {dG : FG.Data} [AddCommGroup M] [Module K M] {S T : Submodule K M}

/-- The inverse image, viewed in the ambient space containing the domain of `q`. -/
private def preimage (q : T →ₗ[K] B) (U : Submodule K B) : Submodule K M :=
  (U.comap q).map T.subtype

private theorem mem_preimage (q : T →ₗ[K] B) (U : Submodule K B) (x : M) :
    x ∈ preimage q U ↔ ∃ hx : x ∈ T, q ⟨x,hx⟩ ∈ U := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩
  · rintro ⟨hx,he⟩
    exact ⟨⟨x,hx⟩,he,rfl⟩

private theorem preimage_le (q : T →ₗ[K] B) (U : Submodule K B) : preimage q U ≤ T :=
  fun x hx => ((mem_preimage q U x).mp hx).choose

private theorem preimage_mono (q : T →ₗ[K] B) {U V : Submodule K B} (h : V ≤ U) :
    preimage q V ≤ preimage q U := by
  intro x hx
  obtain ⟨ht,hv⟩ := (mem_preimage q V x).mp hx
  exact (mem_preimage q U x).mpr ⟨ht,h hv⟩

private theorem preimage_bot (q : T →ₗ[K] B) (hst : S ≤ T)
    (hker : ∀ x : T, q x = 0 ↔ x.val ∈ S) : preimage q ⊥ = S := by
  ext x
  rw [mem_preimage]
  constructor
  · rintro ⟨hx,he⟩
    exact (hker ⟨x,hx⟩).mp ((Submodule.mem_bot K).mp he)
  · intro hx
    exact ⟨hst hx,(Submodule.mem_bot K).mpr ((hker ⟨x,hst hx⟩).mpr hx)⟩

private theorem preimage_range (q : T →ₗ[K] B) : preimage q (LinearMap.range q) = T := by
  refine le_antisymm (preimage_le _ _) (fun x hx => ?_)
  exact (mem_preimage _ _ _).mpr ⟨hx,⟨⟨x,hx⟩,rfl⟩⟩

private def lifted (q : T →ₗ[K] B) (U : Submodule K B) : preimage q U →ₗ[K] U :=
  (q.comp (Submodule.inclusion (preimage_le q U))).codRestrict _ fun x =>
    ((mem_preimage q U _).mp x.property).choose_spec

private theorem lifted_surjective (q : T →ₗ[K] B) {U : Submodule K B}
    (hu : U ≤ LinearMap.range q) : Function.Surjective (lifted q U) := by
  intro y
  obtain ⟨x,hx⟩ := hu y.property
  exact ⟨⟨x.val,(mem_preimage q U _).mpr ⟨x.property,hx.symm ▸ y.property⟩⟩,Subtype.ext hx⟩

/-- On rational points, restriction is composition with the group homomorphism. -/
theorem along_act (X : G.AlgebraAction C) (ι : L.Hom G) (g : L.Point K) :
    (X.alongHom ι).act g = X.act (ι.point g) := by
  rw [AlgebraAction.act,AlgebraAction.alongHom_point,AlgebraAction.act]
  have hb : ι.point (base C g) = base C (ι.point g) := Point.ext (AlgHom.ext fun _ => rfl)
  rw [hb]

section General
variable [Infinite K]

/-- Common pointwise form of the good-step conditions for algebra actions
and for rational representations on arbitrary vector spaces. -/
def Step (dL : FL.Data) (act : L.Point K → M → M) (S T : Submodule K M) : Prop :=
  S ≤ T ∧ ∃ ht : ∀ g : L.Point K, ∀ x ∈ T, act g x ∈ T,
    S = T ∨ ∃ a : FL.P, dL.Dominant a ∧ ∃ f : T →ₗ[K] dL.nabla a, Function.Surjective f ∧
      (∀ x : T, f x = 0 ↔ x.val ∈ S) ∧
        ∀ (g : L.Point K) (x : T), f ⟨act g x.val,ht g _ x.property⟩ = inducedAct dL.weights a g (f x)

private theorem pull_step (act : L.Point K → M → M) (Y : L.AlgebraAction B)
    (ht : ∀ g : L.Point K, ∀ x ∈ T, act g x ∈ T) (q : T →ₗ[K] B)
    (heq : ∀ (g : L.Point K) (x : T), q ⟨act g x.val,ht g _ x.property⟩ = Y.act g (q x))
    {V U : Submodule K B} (h : dL.GoodStep Y V U) (hr : U ≤ LinearMap.range q) :
    Step dL act (preimage q V) (preimage q U) := by
  obtain ⟨hvu,hu,hf⟩ := h
  have hpre (g : L.Point K) (x : M) (hx : x ∈ preimage q U) : act g x ∈ preimage q U := by
    obtain ⟨hxt,hxq⟩ := (mem_preimage q U _).mp hx
    refine (mem_preimage q U _).mpr ⟨ht g x hxt,?_⟩
    rw [heq g ⟨x,hxt⟩]
    exact hu g _ hxq
  refine ⟨preimage_mono _ hvu,hpre,?_⟩
  rcases hf with h | ⟨a,ha,f,hs,hker,hequiv⟩
  · exact Or.inl (congrArg (preimage q) h)
  refine Or.inr ⟨a,ha,f.comp (lifted q U),hs.comp (lifted_surjective q hr),fun x => ?_,
    fun g x => ?_⟩
  · rw [LinearMap.comp_apply,hker,mem_preimage]
    exact ⟨fun h => ⟨preimage_le q U x.property,h⟩,fun ⟨_,he⟩ => he⟩
  · have he : lifted q U ⟨act g x.val,hpre g _ x.property⟩ =
        ⟨Y.act g (lifted q U x).val,hu g _ (lifted q U x).property⟩ :=
      Subtype.ext (heq g ⟨x.val,preimage_le q U x.property⟩)
    rw [LinearMap.comp_apply,he,hequiv]
    rfl

/-- Refine one quotient by pulling a finite chain back along an equivariant map. -/
theorem pull_chain (dL : FL.Data) (act : L.Point K → M → M) (Y : L.AlgebraAction B)
    (hst : S ≤ T) (ht : ∀ g : L.Point K, ∀ x ∈ T, act g x ∈ T) (q : T →ₗ[K] B)
    (hker : ∀ x : T, q x = 0 ↔ x.val ∈ S)
    (heq : ∀ (g : L.Point K) (x : T), q ⟨act g x.val,ht g _ x.property⟩ = Y.act g (q x))
    (c : Chain (dL.GoodStep Y) ⊥ (LinearMap.range q)) :
    Chain (Step dL act) S T := by
  obtain ⟨n,f,h₀,hn,hstep⟩ := c
  have hmono (i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n) : f i ≤ f j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact le_trans (ih (by omega)) (hstep j hjn).1
  refine ⟨n,fun i => preimage q (f i),?_,?_,fun i hi => ?_⟩
  · exact (congrArg (preimage q) h₀).trans (preimage_bot q hst hker)
  · exact (congrArg (preimage q) hn).trans (preimage_range q)
  · exact pull_step act Y ht q heq (hstep i hi) (hn ▸ hmono (i+1) n hi le_rfl)

/-- Identifying a quotient of sections with its realization in the coordinate algebra. -/
theorem coordinate_range (hd : G.separating) (dG : FG.Data) (i : FG.P)
    (f : T →ₗ[K] dG.nabla i) (hf : Function.Surjective f) :
    LinearMap.range ((Induced.coordinate hd dG.weights i).comp f) = dG.inducedSpace i := by
  ext b
  constructor
  · rintro ⟨t,rfl⟩
    rw [dG.mem_inducedSpace,LinearMap.comp_apply,Induced.regular_coordinate]
    exact (f t).property
  · intro hb
    obtain ⟨t,ht⟩ := hf ⟨G.regular b,dG.mem_inducedSpace.mp hb⟩
    refine ⟨t,?_⟩
    apply Induced.regular_inj hd
    change G.regular (Induced.coordinate hd dG.weights i (f t)) = G.regular b
    rw [ht,Induced.regular_coordinate]

/-- Refine a single good step. This uses only the values of the two
actions and their compatibility with the inclusion on points. -/
theorem restrict_step (hd : G.separating) (ι : L.Hom G) (dG : FG.Data) (dL : FL.Data)
    (actG : G.Point K → M → M) (actL : L.Point K → M → M)
    (along : ∀ g x, actL g x = actG (ι.point g) x)
    (h : ∀ i : FG.P, dG.Dominant i → Chain (dL.GoodStep (G.leftRegular.alongHom ι))
      (⊥ : Submodule K B) (dG.inducedSpace i))
    (hstep : Step dG actG S T) : Chain (Step dL actL) S T := by
  obtain ⟨hst,ht,hf⟩ := hstep
  rcases hf with he | ⟨i,hi,f,hs,hk,heq⟩
  · rw [he]
    exact Chain.refl _
  have ht' (g : L.Point K) (x : M) (hx : x ∈ T) : actL g x ∈ T := by
    rw [along]
    exact ht _ _ hx
  refine pull_chain dL actL (G.leftRegular.alongHom ι) hst ht'
    ((Induced.coordinate hd dG.weights i).comp f) (fun x => ?_) (fun g x => ?_) ?_
  · rw [LinearMap.comp_apply,map_eq_zero_iff _ (Induced.inj hd dG.weights i),hk]
  · have hg : (⟨actL g x.val,ht' g _ x.property⟩ : T) =
        ⟨actG (ι.point g) x.val,ht _ _ x.property⟩ := Subtype.ext (along g x.val)
    rw [hg,along_act,LinearMap.comp_apply,LinearMap.comp_apply,heq,
      ← G.leftRegular.act_rep,Induced.translate]
  · rw [coordinate_range hd dG i f hs]
    exact h i hi

/-- The restricted good filtration refines the given filtration stage by stage. -/
theorem refine_filtration (hd : G.separating) (ι : L.Hom G) (dG : FG.Data) (dL : FL.Data)
    (X : G.AlgebraAction C) (J : dG.GoodFiltration X)
    (h : ∀ i : FG.P, dG.Dominant i → Chain (dL.GoodStep (G.leftRegular.alongHom ι))
      (⊥ : Submodule K B) (dG.inducedSpace i)) :
    ∃ J' : dL.GoodFiltration (X.alongHom ι), ∀ n, ∃ m, J'.stage m = J.stage n := by
  have c (n : ℕ) : Chain (dL.GoodStep (X.alongHom ι)) (J.stage n) (J.stage (n+1)) :=
    restrict_step hd ι dG dL (fun g => X.act g) (fun g => (X.alongHom ι).act g)
      (fun g x => DFunLike.congr_fun (along_act X ι g) x) h ⟨J.mono (Nat.le_succ n),J.stable _,J.factor n⟩
  have stay (n : ℕ) : dL.GoodStep (X.alongHom ι) (J.stage n) (J.stage n) := by
    refine ⟨le_rfl,fun g x hx => ?_,Or.inl rfl⟩
    rw [along_act]
    exact J.stable n _ _ hx
  obtain ⟨f,h₀,hf,hr⟩ := Chain.join J.stage c stay
  have bot : f 0 = ⊥ := h₀.trans J.zero
  have hstable : ∀ n (g : L.Point K), ∀ x ∈ f n, (X.alongHom ι).act g x ∈ f n := by
    intro n
    cases n with
    | zero => rw [h₀]; exact (stay 0).2.choose
    | succ n => exact (hf n).2.choose
  refine ⟨⟨f,bot,monotone_nat_of_le_succ (fun n => (hf n).1),fun x => ?_,hstable,
    fun n => (hf n).2.choose_spec⟩,hr⟩
  obtain ⟨n,hn⟩ := J.exhaustive x
  obtain ⟨m,hm⟩ := hr n
  exact ⟨m,hm ▸ hn⟩

/-- For a group with dense points the refined filtration is rational, and the
exact quotient sequences remain equivariant and exact after arbitrary base change. -/
theorem refine_rational (hd : G.separating) (hl : L.separating) (ι : L.Hom G)
    (dG : FG.Data) (dL : FL.Data) (X : G.AlgebraAction C) (J : dG.GoodFiltration X)
    (h : ∀ i : FG.P, dG.Dominant i → Chain (dL.GoodStep (G.leftRegular.alongHom ι))
      (⊥ : Submodule K B) (dG.inducedSpace i)) :
    ∃ J' : dL.GoodFiltration (X.alongHom ι), J'.Rational hl ∧
      ∀ n, ∃ m, J'.stage m = J.stage n := by
  obtain ⟨J',hr⟩ := refine_filtration hd ι dG dL X J h
  exact ⟨J',J'.rational hl,hr⟩

end General

section Applications
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]

/-- Application to the actual untwisted self-Ext algebra. -/
theorem leviGoodRestriction (redG : G.Reductive) (ι : L.Hom G) (dG : FG.Data) (dL : FL.Data)
    (h : ∀ i : FG.P, dG.Dominant i → Chain (dL.GoodStep (G.leftRegular.alongHom ι))
      (⊥ : Submodule K B) (dG.inducedSpace i)) :
    LeviGoodRestriction redG ι dL := by
  obtain ⟨J,_⟩ := (dG.weights_and_degrees redG).ext.good
  obtain ⟨J',_⟩ := refine_filtration (G.separating_of_smooth redG.smooth) ι dG dL _ J h
  exact ⟨J'⟩

/-- The same restriction argument applies to the untwisted inversion Tate algebra. -/
theorem tateGoodRestriction (redG : G.Reductive) (ι : L.Hom G) (dG : FG.Data) (dL : FL.Data)
    (h : ∀ i : FG.P, dG.Dominant i → Chain (dL.GoodStep (G.leftRegular.alongHom ι))
      (⊥ : Submodule K B) (dG.inducedSpace i)) :
    Nonempty (dL.GoodFiltration ((G.tateUntwist redG.smooth).alongHom ι)) := by
  obtain ⟨J,_⟩ := (dG.weights_and_degrees redG).tate.good
  obtain ⟨J',_⟩ := refine_filtration (G.separating_of_smooth redG.smooth) ι dG dL _ J h
  exact ⟨J'⟩

end Applications

-- Private declarations are audited here while in scope.
#check @preimage
#print axioms preimage
#check @mem_preimage
#print axioms mem_preimage
#check @preimage_le
#print axioms preimage_le
#check @preimage_mono
#print axioms preimage_mono
#check @preimage_bot
#print axioms preimage_bot
#check @preimage_range
#print axioms preimage_range
#check @lifted
#print axioms lifted
#check @lifted_surjective
#print axioms lifted_surjective
#check @pull_step
#print axioms pull_step

end
end LeviCheck.Refine
