import CharTwo.BarAlternateTerms

/-!
# Chain maps and chain homotopies of arbitrary resolutions

For a map of degree q the homotopy has degree q−1. At q=0 it
vanishes on the zeroth term. The unsigned formulas apply in
characteristic two.
-/

namespace CharTwo.Bar.Alternate.Model
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {ε : A →ₐ[K] K}
    (R S T : Model ε)

def Raises (f : R.Arrow S) (q : ℕ) : Prop :=
  ∀ n, ∀ x ∈ R.term n, f x ∈ S.term (n+q)

def HomotopyDegree (u : R.Arrow S) (q : ℕ) : Prop :=
  (∀ x ∈ R.term 0, q = 0 → u x = 0) ∧
  (∀ x ∈ R.term 0, u x ∈ S.term (q-1)) ∧
  ∀ n, ∀ x ∈ R.term (n+1), u x ∈ S.term (n+q)

def Chain (f : R.Arrow S) : Prop := ∀ x, S.d (f x) = f (R.d x)

def delta (f : R.Arrow S) : R.Arrow S := S.d.comp f + f.comp R.d

theorem delta_apply (f : R.Arrow S) (x : R.space) :
    R.delta S f x = S.d (f x) + f (R.d x) := rfl

def Homotopic (f g : R.Arrow S) : Prop := ∃ u, R.delta S u = f-g

def GradedHomotopic (q : ℕ) (f g : R.Arrow S) : Prop :=
  ∃ u, R.HomotopyDegree S u q ∧ R.delta S u = f-g

theorem chain_iff [CharP K 2] (f : R.Arrow S) : R.delta S f = 0 ↔ R.Chain S f := by
  constructor
  · intro h x
    have he := LinearMap.congr_fun h x
    exact add_right_cancel (he.trans (Resolution.add_self (K := K) (f (R.d x))).symm)
  intro h
  exact LinearMap.ext fun x => by
    rw [delta_apply,h x,Resolution.add_self (K := K)]; rfl

/-- A comparison morphism lifts the identity on the augmented object. -/
structure Comparison where
  map : R.Arrow S
  chain : R.Chain S map
  degree : R.Raises S map 0
  start : ∀ c, map (R.start c) = S.start c

variable {R S T} {f g k : R.Arrow S} {a b : S.Arrow T} {p q : ℕ}

theorem Raises.add (hf : R.Raises S f q) (hg : R.Raises S g q) : R.Raises S (f+g) q :=
  fun n x hx => (S.term _).add_mem (hf n x hx) (hg n x hx)

theorem Raises.sub (hf : R.Raises S f q) (hg : R.Raises S g q) : R.Raises S (f-g) q :=
  fun n x hx => (S.term _).sub_mem (hf n x hx) (hg n x hx)

theorem Raises.comp (ha : S.Raises T a p) (hf : R.Raises S f q) :
    R.Raises T (a.comp f) (p+q) := by
  intro n x hx
  rw [add_comm p q,← add_assoc]
  exact ha (n+q) _ (hf n x hx)

theorem Chain.add (hf : R.Chain S f) (hg : R.Chain S g) : R.Chain S (f+g) :=
  fun x => by rw [LinearMap.add_apply,map_add,hf x,hg x,LinearMap.add_apply]

theorem Chain.sub (hf : R.Chain S f) (hg : R.Chain S g) : R.Chain S (f-g) :=
  fun x => by rw [LinearMap.sub_apply,map_sub,hf x,hg x,LinearMap.sub_apply]

theorem Chain.comp (ha : S.Chain T a) (hf : R.Chain S f) : R.Chain T (a.comp f) :=
  fun x => (ha (f x)).trans (congrArg a (hf x))

theorem Chain.smul (hf : R.Chain S f) (c : K) : R.Chain S (c • f) := by
  intro x
  rw [LinearMap.smul_apply,LinearMap.smul_apply,S.d.map_smul_of_tower,hf x]

theorem Homotopic.refl (f : R.Arrow S) : R.Homotopic S f f :=
  ⟨0,LinearMap.ext fun x => by simp [delta_apply]⟩

theorem Homotopic.symm (h : R.Homotopic S f g) : R.Homotopic S g f := by
  obtain ⟨u,hu⟩ := h
  refine ⟨-u,?_⟩
  calc
    R.delta S (-u) = -R.delta S u := by ext x; simp [delta_apply,add_comm]
    _ = g - f := by rw [hu,neg_sub]

theorem Homotopic.trans (h : R.Homotopic S f g) (h' : R.Homotopic S g k) :
    R.Homotopic S f k := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  refine ⟨u+v,?_⟩
  calc
    R.delta S (u+v) = R.delta S u + R.delta S v := by
      ext x
      simp only [delta_apply,LinearMap.add_apply,map_add,add_add_add_comm]
    _ = f-k := by rw [hu,hv,sub_add_sub_cancel]

theorem Homotopic.post (h : R.Homotopic S f g) (ha : S.Chain T a) :
    R.Homotopic T (a.comp f) (a.comp g) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨a.comp u,?_⟩
  calc
    R.delta T (a.comp u) = a.comp (R.delta S u) := by
      ext x
      rw [delta_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
        ha,delta_apply,map_add]
    _ = _ := by rw [hu,LinearMap.comp_sub]

theorem Homotopic.pre (h : S.Homotopic T a b) (hf : R.Chain S f) :
    R.Homotopic T (a.comp f) (b.comp f) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u.comp f,?_⟩
  calc
    R.delta T (u.comp f) = (S.delta T u).comp f := by
      ext x
      simp only [delta_apply,LinearMap.comp_apply,hf x]
    _ = _ := by rw [hu,LinearMap.sub_comp]

theorem GradedHomotopic.forget (h : R.GradedHomotopic S q f g) : R.Homotopic S f g := by
  obtain ⟨u,_,hu⟩ := h
  exact ⟨u,hu⟩

def Comparison.id (R : Model ε) : R.Comparison R :=
  ⟨LinearMap.id,fun _ => rfl,fun _ _ hx => hx,fun _ => rfl⟩

def Comparison.comp (e : S.Comparison T) (u : R.Comparison S) : R.Comparison T where
  map := e.map.comp u.map
  chain := e.chain.comp u.chain
  degree := e.degree.comp u.degree
  start c := by rw [LinearMap.comp_apply,u.start,e.start]

end
end CharTwo.Bar.Alternate.Model
