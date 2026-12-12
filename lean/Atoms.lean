import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card

/-!  Dagstuhl 25041, §4.3: Chordal Vertex Deletion.
Use the simplicial elimination characterization of finite chordal graphs:
every nonempty induced subgraph has a simplicial vertex.
Induced subgraphs are represented by subsets of an ambient graph. -/

namespace Atoms

variable {V : Type*} (G : SimpleGraph V)

def Clique (W : Set V) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, a ≠ b → G.Adj a b

def Simplicial (W : Set V) (v : V) : Prop :=
  ∀ a ∈ W, G.Adj v a → ∀ b ∈ W, G.Adj v b → a ≠ b → G.Adj a b

def Chordal (W : Set V) : Prop :=
  ∀ A ⊆ W, A.Nonempty → ∃ x ∈ A, Simplicial G A x

def CVD (W : Set V) (k : ℕ) : Prop :=
  ∃ D : Finset V, D.card ≤ k ∧ Chordal G (W \ (D : Set V))

theorem chordal_mono {A W : Set V} (h : Chordal G W) (s : A ⊆ W) :
    Chordal G A :=
  fun B hs ne => h B (hs.trans s) ne

theorem clique_chordal {W : Set V} (h : Clique G W) : Chordal G W := by
  rintro A hs ⟨v,hv⟩
  exact ⟨v,hv,fun a ha _ b hb _ hne => h a (hs ha) b (hs hb) hne⟩

/-- The same deletion set, even one wasting budget on v, works on either side. -/
theorem peel_deleted {W : Set V} {v : V} (h : Simplicial G W v) (D : Set V) :
    Chordal G (W \ D) ↔ Chordal G ((W \ {v}) \ D) := by
  constructor
  · exact fun H => chordal_mono G H fun _ ha => ⟨ha.1.1, ha.2⟩
  intro H A hs ne
  by_cases hv : v ∈ A
  · exact ⟨v,hv,fun a ha h1 b hb h2 => h a (hs ha).1 h1 b (hs hb).1 h2⟩
  apply H A _ ne
  intro a ha
  exact ⟨⟨(hs ha).1,fun eq => hv ((show a = v from eq) ▸ ha)⟩,(hs ha).2⟩

theorem peel {W : Set V} {v : V} (h : Simplicial G W v) (k : ℕ) :
    CVD G W k ↔ CVD G (W \ {v}) k :=
  exists_congr fun D => and_congr_right fun _ => peel_deleted G h (D : Set V)

theorem chordal_union {A B : Set V} (sep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    Chordal G (A ∪ B) ↔ Chordal G A ∧ Chordal G B := by
  constructor
  · exact fun H => ⟨chordal_mono G H Set.subset_union_left,
                      chordal_mono G H Set.subset_union_right⟩
  rintro ⟨H,K⟩ W hs ne
  by_cases hn : (W ∩ A).Nonempty
  · obtain ⟨v,⟨hv,hA⟩,hv'⟩ := H (W ∩ A) Set.inter_subset_right hn
    have step : ∀ x ∈ W, G.Adj v x → x ∈ W ∩ A := by
      intro x hx he
      exact ⟨hx,(hs hx).resolve_right fun hB => sep v hA x hB he⟩
    exact ⟨v,hv,fun x hx h1 y hy h2 => hv' x (step x hx h1) h1 y (step y hy h2) h2⟩
  exact K W (fun x hx => (hs hx).resolve_left fun hu => hn ⟨x,hx,hu⟩) ne

/-- Feasibility for a disjoint union is convolution of the two budgets. -/
theorem cvd_union {A B : Set V} (disj : Disjoint A B)
    (sep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (k : ℕ) :
    CVD G (A ∪ B) k ↔ ∃ i j : ℕ, i + j ≤ k ∧ CVD G A i ∧ CVD G B j := by
  classical
  constructor
  · rintro ⟨D,hd,hh⟩
    let P := D.filter (· ∈ A)
    let Q := D.filter (· ∉ A)
    refine ⟨P.card,Q.card,?_,⟨P,le_rfl,chordal_mono G hh ?_⟩,
       ⟨Q,le_rfl,chordal_mono G hh ?_⟩⟩
    · dsimp [P,Q]
      rw [Finset.filter_card_add_filter_neg_card_eq_card]
      exact hd
    · intro x hx
      exact ⟨Or.inl hx.1,fun h => hx.2 (Finset.mem_filter.mpr ⟨h,hx.1⟩)⟩
    · intro x hx
      exact ⟨Or.inr hx.1,fun h => hx.2 (Finset.mem_filter.mpr
        ⟨h,fun ha => Set.disjoint_left.mp disj ha hx.1⟩)⟩
  · rintro ⟨i,j,le,⟨P,hp,hA⟩,⟨Q,hq,hB⟩⟩
    refine ⟨P ∪ Q, (Finset.card_union_le P Q).trans ((Nat.add_le_add hp hq).trans le),?_⟩
    have u : Chordal G ((A \ (P : Set V)) ∪ (B \ (Q : Set V))) :=
      (chordal_union G (fun a ha b hb => sep a ha.1 b hb.1)).mpr ⟨hA,hB⟩
    apply chordal_mono G u
    rintro x ⟨h,hx⟩
    exact h.imp (fun ha => ⟨ha,fun hh => hx (Finset.mem_union_left _ hh)⟩)
      (fun hb => ⟨hb,fun hh => hx (Finset.mem_union_right _ hh)⟩)

/-! ## Global reduction to connected induced graphs without simplicial vertices -/

theorem affordable (W : Finset V) : CVD G W W.card := by
  refine ⟨W,le_rfl,?_⟩
  rintro A hs ⟨x,hx⟩
  exact ((hs hx).2 (hs hx).1).elim

open scoped Classical in
noncomputable def cost (W : Finset V) : ℕ :=
  Nat.find (show ∃ k, CVD G W k from ⟨W.card,affordable G W⟩)

theorem cost_ok (W : Finset V) : CVD G W (cost G W) := by
  classical
  exact Nat.find_spec (show ∃ k, CVD G W k from ⟨W.card,affordable G W⟩)

theorem cost_min {W : Finset V} {k : ℕ} (h : CVD G W k) : cost G W ≤ k := by
  classical
  exact Nat.find_min' (show ∃ i, CVD G W i from ⟨W.card,affordable G W⟩) h

theorem cost_iff {W : Finset V} {k : ℕ} : CVD G W k ↔ cost G W ≤ k := by
  refine ⟨cost_min G,?_⟩
  intro le
  obtain ⟨D,h,s⟩ := cost_ok G W
  exact ⟨D,h.trans le,s⟩

theorem cost_peel [DecidableEq V] (W : Finset V) {v : V}
    (h : Simplicial G W v) : cost G W = cost G (W.erase v) := by
  apply Nat.le_antisymm
  · apply cost_min G
    rw [peel G h,← Finset.coe_erase]
    exact cost_ok G _
  · apply cost_min G
    rw [Finset.coe_erase,← peel G h]
    exact cost_ok G _

/-- Disconnection by a nonempty bipartition with no crossing edge. -/
def Split (W A B : Finset V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ (W : Set V) = (A : Set V) ∪ (B : Set V) ∧
    Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

def Terminal (W : Finset V) : Prop :=
  W.Nonempty ∧ (¬ ∃ A B, Split G W A B) ∧ ∀ x ∈ W, ¬ Simplicial G W x

theorem cost_split {W A B : Finset V} (h : Split G W A B) :
    cost G W = cost G A + cost G B := by
  obtain ⟨_,_,eq,dis,sep⟩ := h
  have e (k : ℕ) : CVD G W k ↔
      ∃ i j : ℕ, i + j ≤ k ∧ CVD G A i ∧ CVD G B j := by
    rw [eq]
    exact cvd_union G (Finset.disjoint_coe.mpr dis) sep k
  apply Nat.le_antisymm
  · exact cost_min G ((e _).mpr ⟨_,_,le_rfl,cost_ok G A,cost_ok G B⟩)
  obtain ⟨i,j,le,ca,cb⟩ := (e _).mp (cost_ok G W)
  exact (Nat.add_le_add (cost_min G ca) (cost_min G cb)).trans le

/-- The oracle instances are nonempty, connected, induced and have no
simplicial vertex; their aggregate number of vertices is at most the
input order. The sum of the oracle optima is exactly the input optimum. -/
theorem reduce_to_terminal (W : Finset V) :
    ∃ L : List (Finset V), (∀ A ∈ L, A ⊆ W ∧ Terminal G A) ∧
       (L.map Finset.card).sum ≤ W.card ∧ (L.map (cost G)).sum = cost G W := by
  classical
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases Finset.eq_empty_or_nonempty W with rfl|ne
    · have z : cost G ∅ = 0 := Nat.eq_zero_of_le_zero (cost_min G (affordable G ∅))
      exact ⟨[],by simp [z]⟩
    by_cases p : ∃ v ∈ W, Simplicial G W v
    · obtain ⟨v,hv,s⟩ := p
      obtain ⟨L,ok,le,sum⟩ := ih (W.erase v) (Finset.erase_ssubset hv)
      exact ⟨L,fun A ha => ⟨Finset.Subset.trans (ok A ha).1 (Finset.erase_subset _ _),
             (ok A ha).2⟩,le.trans Finset.card_erase_le,sum.trans (cost_peel G W s).symm⟩
    by_cases q : ∃ A B, Split G W A B
    · obtain ⟨A,B,h⟩ := q
      have ceq := cost_split G h
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩,eq,dis,_⟩ := h
      have w : W = A ∪ B := Finset.coe_injective (eq.trans (Finset.coe_union A B).symm)
      subst W
      have preA : A ⊂ A ∪ B := (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
        ⟨b,Finset.mem_union_right A hb,fun h' => Finset.disjoint_left.mp dis h' hb⟩
      have preB : B ⊂ A ∪ B := (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
        ⟨a,Finset.mem_union_left B ha,fun h' => Finset.disjoint_left.mp dis ha h'⟩
      obtain ⟨L,okL,leL,sumL⟩ := ih A preA
      obtain ⟨R,okR,leR,sumR⟩ := ih B preB
      refine ⟨L ++ R,?_,?_,?_⟩
      · intro U hU
        rcases List.mem_append.mp hU with l | r
        · exact ⟨Finset.Subset.trans (okL U l).1 Finset.subset_union_left,(okL U l).2⟩
        · exact ⟨Finset.Subset.trans (okR U r).1 Finset.subset_union_right,(okR U r).2⟩
      · rw [List.map_append,List.sum_append,Finset.card_union_of_disjoint dis]
        exact Nat.add_le_add leL leR
      · rw [List.map_append,List.sum_append,sumL,sumR,ceq]
    have fin : Terminal G W := ⟨ne,q,fun v hv s => p ⟨v,hv,s⟩⟩
    exact ⟨[W],by simp [fin]⟩

inductive Node (V E : Type*) where
  | core : V → Node V E
  | left : E → Node V E
  | right : E → Node V E
  deriving DecidableEq

open Node

variable {E : Type*} (l r : E → V)

def link : Node V E → Node V E → Prop
  | core u, core v => u ≠ v
  | core u, left e | left e, core u => u = l e
  | core u, right e | right e, core u => u = r e
  | left e, right f | right f, left e => e = f
  | _, _ => False

def liftGraph : SimpleGraph (Node V E) where
  Adj := link l r
  symm := by
    intro x y
    cases x <;> cases y <;> simp [link,ne_comm]
  loopless := by
    intro x
    cases x <;> simp [link]

def square (e : E) : Set (Node V E) :=
  {x | x = core (l e) ∨ x = core (r e) ∨ x = left e ∨ x = right e}

def Private (x : Node V E) : Prop :=
  ∃ e, x = left e ∨ x = right e

theorem central_clique {W : Set (Node V E)}
    (h : ∀ x ∈ W, ¬ Private x) : Clique (liftGraph l r) W := by
  intro a ha b hb hne
  have f : ∀ x ∈ W, ∃ v, x = core v := by
    intro x hx
    cases x with
    | core v => exact ⟨v,rfl⟩
    | left e => exact (h _ hx ⟨e,Or.inl rfl⟩).elim
    | right e => exact (h _ hx ⟨e,Or.inr rfl⟩).elim
  obtain ⟨u,rfl⟩ := f a ha
  obtain ⟨v,rfl⟩ := f b hb
  exact fun eq => hne (congrArg core eq)

theorem both_neighbors {W : Set V} {v a b : V}
    (deg : ∀ x, G.Adj v x → x = a ∨ x = b)
    (ns : ¬ Simplicial G W v) : a ∈ W ∧ b ∈ W := by
  constructor
  · by_contra ha
    apply ns
    intro x hx hx' y hy hy' hne
    have xb := (deg x hx').resolve_left fun eq => ha (eq ▸ hx)
    have yb := (deg y hy').resolve_left fun eq => ha (eq ▸ hy)
    exact (hne (xb.trans yb.symm)).elim
  · by_contra hb
    apply ns
    intro x hx hx' y hy hy' hne
    have xa := (deg x hx').resolve_right fun eq => hb (eq ▸ hx)
    have ya := (deg y hy').resolve_right fun eq => hb (eq ▸ hy)
    exact (hne (xa.trans ya.symm)).elim

theorem left_deg (e : E) : ∀ x, (liftGraph l r).Adj (left e) x →
    x = core (l e) ∨ x = right e := by
  intro x; cases x <;> simp [liftGraph,link,eq_comm]

theorem right_deg (e : E) : ∀ x, (liftGraph l r).Adj (right e) x →
    x = core (r e) ∨ x = left e := by
  intro x; cases x <;> simp [liftGraph,link,eq_comm]

/-- An induced subgraph with no simplicial vertex contains an intact gadget. -/
theorem obstruction {W : Set (Node V E)} (ne : W.Nonempty)
    (no : ∀ x ∈ W, ¬ Simplicial (liftGraph l r) W x) :
    ∃ e, square l r e ⊆ W := by
  classical
  have p : ∃ x ∈ W, Private x := by
    by_contra h
    have cl := central_clique l r (W := W) (fun x hx hp => h ⟨x,hx,hp⟩)
    obtain ⟨x,hx,hs⟩ := clique_chordal _ cl W (Set.Subset.refl _) ne
    exact no x hx hs
  obtain ⟨x,hx,e,hx'⟩ := p
  have fromL (hl : left e ∈ W) := both_neighbors _ (left_deg l r e) (no _ hl)
  have fromR (hr : right e ∈ W) := both_neighbors _ (right_deg l r e) (no _ hr)
  have hl : left e ∈ W := by
    rcases hx' with rfl | rfl
    · exact hx
    · exact (fromR hx).2
  obtain ⟨hu,hr⟩ := fromL hl
  obtain ⟨hv,_⟩ := fromR hr
  refine ⟨e,?_⟩
  rintro x (rfl|rfl|rfl|rfl)
  · exact hu
  · exact hv
  · exact hl
  · exact hr

theorem square_not_chordal {e : E} (hne : l e ≠ r e) :
    ¬ Chordal (liftGraph l r) (square l r e) := by
  intro H
  let W := square l r e
  have hl : left e ∈ W := Or.inr (Or.inr (Or.inl rfl))
  have hr : right e ∈ W := Or.inr (Or.inr (Or.inr rfl))
  have hu : core (l e) ∈ W := Or.inl rfl
  have hv : core (r e) ∈ W := Or.inr (Or.inl rfl)
  obtain ⟨x,hx,s⟩ := H W (Set.Subset.refl _) ⟨_,hl⟩
  rcases hx with rfl|rfl|rfl|rfl
  · exact hne.symm (s _ hv hne _ hl rfl (by simp))
  · exact hne (s _ hu hne.symm _ hr rfl (by simp))
  · exact hne (s _ hu rfl _ hr rfl (by simp))
  · exact hne.symm (s _ hv rfl _ hl rfl (by simp))

/-- Exact characterization on every induced subgraph, not only full instances. -/
theorem chordal_iff (hne : ∀ e, l e ≠ r e) (W : Set (Node V E)) :
    Chordal (liftGraph l r) W ↔ ∀ e, ¬ square l r e ⊆ W := by
  constructor
  · exact fun H e h => square_not_chordal l r (hne e) (chordal_mono _ H h)
  intro no A sub ne
  by_contra nh
  obtain ⟨e,he⟩ := obstruction l r ne (fun x hx ns => nh ⟨x,hx,ns⟩)
  exact no e (he.trans sub)

/-- Both orientations represent the same ordinary Vertex Cover constraint. -/
def VC (k : ℕ) : Prop :=
  ∃ C : Finset V, C.card ≤ k ∧ ∀ e, l e ∈ C ∨ r e ∈ C

def project : Node V E → V
  | core u => u
  | left e | right e => l e

/-- Polynomial gadget transformation, preserving the budget exactly. -/
theorem vc_iff_cvd (hne : ∀ e, l e ≠ r e) (k : ℕ) :
    VC l r k ↔ CVD (liftGraph l r) Set.univ k := by
  classical
  constructor
  · rintro ⟨C,le,h⟩
    let D := C.image (core : V → Node V E)
    refine ⟨D, Finset.card_image_le.trans le, (chordal_iff l r hne _).mpr ?_⟩
    intro e hh
    rcases h e with hu|hv
    · exact (hh (show core (l e) ∈ square l r e from Or.inl rfl)).2
        (Finset.mem_image_of_mem core hu)
    · exact (hh (show core (r e) ∈ square l r e from Or.inr (Or.inl rfl))).2
        (Finset.mem_image_of_mem core hv)
  · rintro ⟨D,le,h⟩
    refine ⟨D.image (project l),Finset.card_image_le.trans le,?_⟩
    intro e
    by_contra bad
    apply (chordal_iff l r hne _).mp h e
    intro x hx
    refine ⟨Set.mem_univ _,fun H => bad ?_⟩
    have hmem := Finset.mem_image_of_mem (project l) (show x ∈ D from H)
    rcases hx with rfl|rfl|rfl|rfl
    · exact Or.inl hmem
    · exact Or.inr hmem
    · exact Or.inl hmem
    · exact Or.inl hmem


/-- Every nontrivial bipartition outside an induced clique has a crossing
edge. Taking K empty also enforces connectedness for nonempty W. -/
def Atom (W : Set V) : Prop :=
  W.Nonempty ∧ ∀ K ⊆ W, Clique G K → ∀ P : V → Prop,
    (∃ x ∈ W \ K, P x) → (∃ y ∈ W \ K, ¬P y) →
    ∃ x ∈ W \ K, ∃ y ∈ W \ K, P x ∧ ¬P y ∧ G.Adj x y

/-- A noncomplete atom has no simplicial vertex: its neighbourhood
would be a clique cut, unless it were universal. -/
theorem atom_no_simp {W : Set V} (atom : Atom G W) (nc : ¬ Clique G W) :
    ∀ x ∈ W, ¬ Simplicial G W x := by
  intro v hv h
  let K := {x | x ∈ W ∧ G.Adj v x}
  have sub : K ⊆ W := fun _ q => q.1
  have cl : Clique G K := fun a ha b hb => h a ha.1 ha.2 b hb.1 hb.2
  have all : ∀ x ∈ W, v ≠ x → G.Adj v x := by
    intro x hx neq
    by_contra no
    have mv : v ∈ W \ K := ⟨hv,fun a => G.loopless v a.2⟩
    have mx : x ∈ W \ K := ⟨hx,fun a => no a.2⟩
    obtain ⟨a,_,b,hb,rfl,_,hadj⟩ :=
      atom.2 K sub cl (· = v) ⟨v,mv,rfl⟩ ⟨x,mx,neq.symm⟩
    exact hb.2 ⟨hb.1,hadj⟩
  apply nc
  intro a ha b hb ab
  by_cases e : v = a
  · subst a; exact all b hb ab
  by_cases f : v = b
  · subst b; exact G.symm (all a ha ab.symm)
  exact h a ha (all a ha e) b hb (all b hb f) ab

/-- The hereditary closure needs no label/oracle describing the original graph.
Every atom is a clique or exactly one of the inserted four-cycles. -/
theorem atom_classification {W : Set (Node V E)} (h : Atom (liftGraph l r) W) :
    Clique (liftGraph l r) W ∨ ∃ e, W = square l r e := by
  by_cases cl : Clique (liftGraph l r) W
  · exact Or.inl cl
  obtain ⟨e,he⟩ := obstruction l r h.1 (atom_no_simp _ h cl)
  refine Or.inr ⟨e,Set.Subset.antisymm ?_ he⟩
  let K : Set (Node V E) := {x | x = core (l e) ∨ x = core (r e)}
  have sub : K ⊆ W := by
    rintro x (rfl|rfl)
    · exact he (Or.inl rfl)
    · exact he (Or.inr (Or.inl rfl))
  have kc : Clique (liftGraph l r) K := by
    apply central_clique
    rintro a (rfl|rfl) ⟨f,hf⟩ <;> simp at hf
  let P : Node V E → Prop := fun x => x = left e ∨ x = right e
  intro y hy
  by_contra out
  have ym : y ∈ W \ K := ⟨hy,fun q => q.elim
    (fun a => out (Or.inl a)) (fun b => out (Or.inr (Or.inl b)))⟩
  have lm : left e ∈ W \ K :=
    ⟨he (Or.inr (Or.inr (Or.inl rfl))),by simp [K]⟩
  obtain ⟨a,_,b,hb,pa,pb,adj⟩ := h.2 K sub kc P ⟨_,lm,Or.inl rfl⟩
    ⟨_,ym,fun py => out (Or.inr (Or.inr py))⟩
  rcases pa with rfl|rfl
  · rcases left_deg l r e b adj with eq|eq
    · exact hb.2 (Or.inl eq)
    · exact pb (Or.inr eq)
  · rcases right_deg l r e b adj with eq|eq
    · exact hb.2 (Or.inr eq)
    · exact pb (Or.inl eq)


/-- Exact constant-time-after-clique-test decision rule on the atoms. -/
theorem cvd_on_atoms (hne : ∀ e, l e ≠ r e) {W : Set (Node V E)}
    (a : Atom (liftGraph l r) W) (k : ℕ) :
    CVD (liftGraph l r) W k ↔ Clique (liftGraph l r) W ∨ 1 ≤ k := by
  classical
  constructor
  · rintro ⟨D,le,h⟩
    by_cases pos : 1 ≤ k
    · exact Or.inr pos
    have emp : D = ∅ := Finset.card_eq_zero.mp (by omega)
    subst D
    have ch : Chordal (liftGraph l r) W := by simpa using h
    obtain ⟨v,hv,hs⟩ := ch W (Set.Subset.refl _) a.1
    left
    by_contra nc
    exact atom_no_simp _ a nc v hv hs
  intro h
  rcases atom_classification l r a with cl | ⟨e,rfl⟩
  · exact ⟨∅,Nat.zero_le k,chordal_mono _ (clique_chordal _ cl) (fun _ hx => hx.1)⟩
  have le : 1 ≤ k := h.resolve_left (fun cl =>
    square_not_chordal l r (hne e) (clique_chordal _ cl))
  refine ⟨{left e},by simpa, (chordal_iff l r hne _).mpr ?_⟩
  intro f sub
  have mem := sub (show left f ∈ square l r f from Or.inr (Or.inr (Or.inl rfl)))
  have fe : f = e := by simpa [square] using mem.1
  subst f
  exact mem.2 (by simp)

#print axioms peel
#print axioms cvd_union
#print axioms cost_iff
#print axioms reduce_to_terminal
#print axioms chordal_iff
#print axioms vc_iff_cvd
#print axioms atom_no_simp
#print axioms atom_classification
#print axioms cvd_on_atoms
end Atoms
