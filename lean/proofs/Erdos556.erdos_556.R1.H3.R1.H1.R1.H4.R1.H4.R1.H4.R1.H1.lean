import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
section
open SimpleGraph Finset
open Sum (inl inr)
open Classical (choose choose_spec)
open scoped Classical
namespace Erdos556EvenFinH1
private abbrev SG := SimpleGraph
private abbrev cG := cycleGraph
lemma fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]
lemma fin_sub_one_eq_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x y : Fin n)
    (h : (y - x).val = 1) : y = x + 1 := by
  have h1 : y - x = 1 := by
    apply Fin.ext
    rw [h, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  exact eq_add_of_sub_eq' h1
lemma cycleGraph_of_seq {V : Type*} {G : SG V} {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k)
    (f : Fin (2 * k) → V) (hinj : Function.Injective f)
    (hstep : ∀ t : Fin (2 * k), G.Adj (f t) (f (t + 1))) :
    cG (2 * k) ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro u v huv
  rcases SimpleGraph.cycleGraph_adj'.mp huv with h | h
  · have hu : u = v + 1 := fin_sub_one_eq_add_one (by omega : 2 ≤ 2 * k) v u h
    rw [hu]; exact (hstep v).symm
  · have hv : v = u + 1 := fin_sub_one_eq_add_one (by omega : 2 ≤ 2 * k) u v h
    rw [hv]; exact hstep u
lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union, mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
lemma unpC {a b L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (G : SG (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hcyc : cG (2 * L) ⊑ G) :
    ∃ (x : Fin L → Fin a) (y : Fin L → Fin b),
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i : Fin L, G.Adj (inl (x i)) (inr (y i))) ∧
      (∀ i : Fin L, G.Adj (inr (y i)) (inl (x (i + 1)))) := by
  letI : NeZero (2 * L) := ⟨by omega⟩
  letI : NeZero L := ⟨by omega⟩
  obtain ⟨copy⟩ := hcyc
  have hstep0 : ∀ t : Fin (2 * L), G.Adj (copy t) (copy (t + 1)) := by
    intro t
    apply copy.toHom.map_rel
    rw [SimpleGraph.cycleGraph_adj']
    right
    have : t + 1 - t = 1 := by abel
    rw [this, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * L)]
  have hshift : ∃ f : Fin (2 * L) → Fin a ⊕ Fin b,
      Function.Injective f ∧ (∀ t : Fin (2 * L), G.Adj (f t) (f (t + 1))) ∧ (f 0).isLeft := by
    by_cases h0 : (copy 0).isLeft
    · exact ⟨copy, copy.injective, hstep0, h0⟩
    · refine ⟨fun t => copy (t + 1), ?_, ?_, ?_⟩
      · intro u v huv; exact add_right_cancel (copy.injective huv)
      · intro t; exact hstep0 (t + 1)
      · have hadj := hstep0 0
        rcases hbip _ _ hadj with ⟨hl, _⟩ | ⟨_, hr⟩
        · exact (h0 hl).elim
        · simpa using hr
  obtain ⟨f, hfinj, hfstep, hf0⟩ := hshift
  have hpar : ∀ k : ℕ, (hk : k < 2 * L) →
      (k % 2 = 0 → (f ⟨k, hk⟩).isLeft) ∧ (k % 2 = 1 → (f ⟨k, hk⟩).isRight) := by
    intro k
    induction k with
    | zero => intro hk; refine ⟨fun _ => hf0, fun h => by omega⟩
    | succ k ih =>
      intro hk
      have hk' : k < 2 * L := by omega
      have hprev := ih hk'
      have hsucc : (⟨k, hk'⟩ : Fin (2 * L)) + 1 = ⟨k + 1, hk⟩ := by
        apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ 2 * L)]; simp [hk]
      have hadj := hfstep ⟨k, hk'⟩
      rw [hsucc] at hadj
      refine ⟨fun he => ?_, fun ho => ?_⟩
      · have hr : (f ⟨k, hk'⟩).isRight := hprev.2 (by omega)
        rcases hbip _ _ hadj with ⟨hl, _⟩ | ⟨_, hl⟩
        · cases hfk : f ⟨k, hk'⟩ <;> simp [hfk] at hr hl
        · exact hl
      · have hl : (f ⟨k, hk'⟩).isLeft := hprev.1 (by omega)
        rcases hbip _ _ hadj with ⟨_, hr⟩ | ⟨hr, _⟩
        · exact hr
        · cases hfk : f ⟨k, hk'⟩ <;> simp [hfk] at hr hl
  have hx_ex : ∀ i : Fin L, ∃ a₀ : Fin a, f ⟨2 * i.val, by omega⟩ = inl a₀ := by
    intro i; have hl := (hpar (2 * i.val) (by omega)).1 (by omega)
    cases hfv : f ⟨2 * i.val, by omega⟩ with
    | inl a₀ => exact ⟨a₀, rfl⟩
    | inr b₀ => simp [hfv] at hl
  have hy_ex : ∀ i : Fin L, ∃ b₀ : Fin b, f ⟨2 * i.val + 1, by omega⟩ = inr b₀ := by
    intro i; have hr := (hpar (2 * i.val + 1) (by omega)).2 (by omega)
    cases hfv : f ⟨2 * i.val + 1, by omega⟩ with
    | inl a₀ => simp [hfv] at hr
    | inr b₀ => exact ⟨b₀, rfl⟩
  let x : Fin L → Fin a := fun i => choose (hx_ex i)
  let y : Fin L → Fin b := fun i => choose (hy_ex i)
  have hx_eq : ∀ i : Fin L, f ⟨2 * i.val, by omega⟩ = inl (x i) :=
    fun i => choose_spec (hx_ex i)
  have hy_eq : ∀ i : Fin L, f ⟨2 * i.val + 1, by omega⟩ = inr (y i) :=
    fun i => choose_spec (hy_ex i)
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 : f ⟨2 * i.val, by omega⟩ = f ⟨2 * j.val, by omega⟩ := by rw [hx_eq i, hx_eq j, hij]
    have h2 : 2 * i.val = 2 * j.val := congrArg Fin.val (hfinj h1)
    exact Fin.ext (by omega)
  · intro i j hij
    have h1 : f ⟨2 * i.val + 1, by omega⟩ = f ⟨2 * j.val + 1, by omega⟩ := by
      rw [hy_eq i, hy_eq j, hij]
    have h2 : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val (hfinj h1)
    exact Fin.ext (by omega)
  · intro i
    have hadj := hfstep ⟨2 * i.val, by omega⟩
    have hsucc : (⟨2 * i.val, by omega⟩ : Fin (2 * L)) + 1 = ⟨2 * i.val + 1, by omega⟩ := by
      apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ 2 * L)]
      have hlt : 2 * i.val + 1 < 2 * L := by omega
      simp [hlt]
    rw [hsucc, hx_eq i, hy_eq i] at hadj; exact hadj
  · intro i
    have hi1 : (i + 1).val < L := (i + 1).isLt
    have hadj := hfstep ⟨2 * i.val + 1, by omega⟩
    have hsucc : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * L)) + 1 =
        ⟨2 * (i + 1).val, by omega⟩ := by
      apply Fin.ext; dsimp only
      rw [fin_val_add_one (by omega : 2 ≤ 2 * L), fin_val_add_one hL]
      dsimp only; split_ifs <;> omega
    rw [hsucc, hy_eq i, hx_eq (i + 1)] at hadj; exact hadj
def pbB {a b a' b' : ℕ} (G : SG (Fin a ⊕ Fin b))
    (fL : Fin a' → Fin a) (fR : Fin b' → Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    SG (Fin a' ⊕ Fin b') :=
  { Adj := fun u v => match u, v with
      | inl x, inl y => G.Adj (inl (fL x)) (inl (fL y))
      | inl x, inr y => G.Adj (inl (fL x)) (inr (fR y))
      | inr x, inl y => G.Adj (inr (fR x)) (inl (fL y))
      | inr x, inr y => G.Adj (inr (fR x)) (inr (fR y))
    symm := ⟨fun u v h => by cases u <;> cases v <;> exact h.symm⟩
    loopless := ⟨fun u h => by cases u <;> exact h.ne rfl⟩ }
lemma pbB_b {a b a' b' : ℕ} (G : SG (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (fL : Fin a' → Fin a) (fR : Fin b' → Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    ∀ u v, (pbB G fL fR hfL hfR).Adj u v →
      (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  intro u v huv; cases u <;> cases v <;> exact hbip _ _ huv
lemma pbB_c {a b a' b' : ℕ} (G : SG (Fin a ⊕ Fin b))
    (fL : Fin a' → Fin a) (fR : Fin b' → Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    pbB G fL fR hfL hfR ⊑ G := by
  refine ⟨⟨⟨Sum.map fL fR, fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
  intro u v huv; cases u <;> cases v <;> dsimp only [Sum.map] at huv
  · exact congrArg inl (hfL (inl.inj huv))
  · cases huv
  · cases huv
  · exact congrArg inr (hfR (inr.inj huv))
structure CObj {a b : ℕ} (B : SG (Fin a ⊕ Fin b)) (m d : ℕ) where
  x : Fin (m + d) → Fin a
  y : Fin (m + d) → Fin b
  hx : Function.Injective x
  hy : Function.Injective y
  hxy : ∀ i : Fin (m + d), B.Adj (inl (x i)) (inr (y i))
  hyx : ∀ i : Fin (m + d), B.Adj (inr (y i))
    (inl (x ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by have := i.isLt; omega)⟩))
def CObj.lSet {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) : Finset (Fin a) := univ.image C.x
def CObj.rSet {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) : Finset (Fin b) := univ.image C.y
lemma CObj.lSet_card {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) : C.lSet.card = m + d := by
  rw [CObj.lSet, card_image_of_injective _ C.hx, card_fin]
lemma CObj.rSet_card {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) : C.rSet.card = m + d := by
  rw [CObj.rSet, card_image_of_injective _ C.hy, card_fin]
def zFin {L : ℕ} [NeZero L] (z : ZMod L) : Fin L := ⟨z.val, ZMod.val_lt z⟩
lemma zFin_injective {L : ℕ} [NeZero L] : Function.Injective (@zFin L _) :=
  fun _ _ h => ZMod.val_injective L (congrArg Fin.val h)
noncomputable def attS {a b m d : ℕ} [NeZero (m + d)]
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) (v : Fin a ⊕ Fin b) :
    Finset (ZMod (m + d)) :=
  match v with
  | inl u => univ.filter fun j : ZMod (m + d) => B.Adj (inl u) (inr (C.y (zFin j)))
  | inr w => univ.filter fun i : ZMod (m + d) => B.Adj (inl (C.x (zFin i))) (inr w)
def inC {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) (v : Fin a ⊕ Fin b) : Prop :=
  match v with
  | inl u => u ∈ C.lSet
  | inr w => w ∈ C.rSet
lemma attS_forb_step {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x ∈ attS C v, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 →
      (((x.val + t) % (m + d) : ℕ) : ZMod (m + d)) ∉ attS C v := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro x hx t ht2 htd hx2
  let k := L - t + 1
  have hk_ge : m ≤ k := by omega
  have hk_lt : k < L := by omega
  have hk2 : 2 ≤ k := by omega
  let S : Set (Fin a ⊕ Fin b) := {z | inC C z ∨ z = v}
  have hmemC_x : ∀ i : Fin L, inl (C.x i) ∈ S := fun i => Or.inl (mem_image_of_mem _ (mem_univ i))
  have hmemC_y : ∀ i : Fin L, inr (C.y i) ∈ S := fun i => Or.inl (mem_image_of_mem _ (mem_univ i))
  have hmem_v : v ∈ S := Or.inr rfl
  have hneq_x : ∀ i : Fin L, inl (C.x i) ≠ v := fun i h => hv (h ▸ mem_image_of_mem _ (mem_univ i))
  have hneq_y : ∀ i : Fin L, inr (C.y i) ≠ v := fun i h => hv (h ▸ mem_image_of_mem _ (mem_univ i))
  apply hnoMid k hk_ge hk_lt
  cases v with
  | inl u =>
    have hx_adj : B.Adj (inl u) (inr (C.y (zFin x))) := (mem_filter.mp hx).2
    have hx2_adj : B.Adj (inl u) (inr (C.y ⟨(x.val + t) % L, Nat.mod_lt _ (by omega)⟩)) := by
      have h2 := (mem_filter.mp hx2).2
      convert h2 using 3
      apply Fin.ext; dsimp only [zFin]
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
    let f : Fin (2 * k) → S := fun idx =>
      if idx.val = 0 then ⟨inl u, hmem_v⟩
      else if idx.val % 2 = 1 then
        ⟨inr (C.y ⟨(x.val + t + idx.val / 2) % L, Nat.mod_lt _ (by omega)⟩), hmemC_y _⟩
      else
        ⟨inl (C.x ⟨(x.val + t + idx.val / 2) % L, Nat.mod_lt _ (by omega)⟩), hmemC_x _⟩
    letI : NeZero (2 * k) := ⟨by omega⟩
    refine cycleGraph_of_seq hk2 f ?_ ?_
    · intro i j hij
      have hval : (f i).val = (f j).val := congrArg Subtype.val hij
      dsimp only [f] at hval
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hjo
        exact absurd hval.symm (hneq_x _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hio
        exact absurd hval (hneq_x _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        have hi := i.isLt; have hj := j.isLt
        by_cases hio : i.val % 2 = 1 <;> by_cases hjo : j.val % 2 = 1
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hy (inr.inj hval))
          have h1 : i.val / 2 < L := by omega
          have h2 : j.val / 2 < L := by omega
          have hmod : (i.val / 2) % L = (j.val / 2) % L := by
            have : ((x.val + t) + i.val / 2) % L = ((x.val + t) + j.val / 2) % L := heq
            have hsub : ∀ a b c : ℕ, a < L → b < L → (c + a) % L = (c + b) % L → a = b := by
              intro a b c ha hb hab
              have hmod1 : (c % L + a) % L = (c % L + b) % L := by
                rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
              have hcl := Nat.mod_lt c (by omega : 0 < L)
              have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
                split_ifs with hlt
                · exact Nat.mod_eq_of_lt hlt
                · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
              have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
                split_ifs with hlt
                · exact Nat.mod_eq_of_lt hlt
                · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
              rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
            rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
            exact hsub _ _ (x.val + t) h1 h2 this
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
          exact Fin.ext (by omega)
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hx (inl.inj hval))
          have h1 : i.val / 2 < L := by omega
          have h2 : j.val / 2 < L := by omega
          have hsub : ∀ a b c : ℕ, a < L → b < L → (c + a) % L = (c + b) % L → a = b := by
            intro a b c ha hb hab
            have hcl := Nat.mod_lt c (by omega : 0 < L)
            have hmod1 : (c % L + a) % L = (c % L + b) % L := by
              rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
            have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
            have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
            rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
          have := hsub _ _ (x.val + t) h1 h2 heq
          exact Fin.ext (by omega)
    · intro i
      have hi := i.isLt
      have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * k) i
      change B.Adj (f i).val (f (i + 1)).val
      dsimp only [f]
      by_cases hi0 : i.val = 0
      · have hi1 : (i + 1).val = 1 := by rw [hsucc, if_pos (by omega)]; omega
        simp only [hi0, hi1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
          show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        exact hx2_adj
      · by_cases hilast : i.val = 2 * k - 1
        · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          have hio : i.val % 2 = 1 := by omega
          simp only [hi0, hio, hi1, ↓reduceIte]
          have hidx : (⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin x := by
            apply Fin.ext; dsimp only [zFin]
            have hsum : x.val + t + i.val / 2 = x.val + L := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (ZMod.val_lt x)]
          rw [hidx]; exact hx_adj.symm
        · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          have hi1_ne0 : (i + 1).val ≠ 0 := by omega
          by_cases hio : i.val % 2 = 1
          · have hi1_even : (i + 1).val % 2 ≠ 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_even, ↓reduceIte]
            let idx0 : Fin L := ⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (i + 1).val / 2 = i.val / 2 + 1 := by omega
            rw [hdiv, Nat.mod_add_mod]; congr 1
          · have hi1_odd : (i + 1).val % 2 = 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_odd, ↓reduceIte]
            have hdiv : (i + 1).val / 2 = i.val / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩
  | inr w =>
    have hx_adj : B.Adj (inl (C.x (zFin x))) (inr w) := (mem_filter.mp hx).2
    have hx2_adj : B.Adj (inl (C.x ⟨(x.val + t) % L, Nat.mod_lt _ (by omega)⟩)) (inr w) := by
      have h2 := (mem_filter.mp hx2).2
      convert h2 using 3
      apply Fin.ext; dsimp only [zFin]
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
    let f : Fin (2 * k) → S := fun idx =>
      if idx.val = 0 then ⟨inr w, hmem_v⟩
      else if idx.val % 2 = 1 then
        ⟨inl (C.x ⟨(x.val + t + idx.val / 2) % L, Nat.mod_lt _ (by omega)⟩), hmemC_x _⟩
      else
        ⟨inr (C.y ⟨(x.val + t + (idx.val / 2 - 1)) % L, Nat.mod_lt _ (by omega)⟩), hmemC_y _⟩
    letI : NeZero (2 * k) := ⟨by omega⟩
    refine cycleGraph_of_seq hk2 f ?_ ?_
    · intro i j hij
      have hval : (f i).val = (f j).val := congrArg Subtype.val hij
      dsimp only [f] at hval
      have hsub : ∀ a b c : ℕ, a < L → b < L → (c + a) % L = (c + b) % L → a = b := by
        intro a b c ha hb hab
        have hcl := Nat.mod_lt c (by omega : 0 < L)
        have hmod1 : (c % L + a) % L = (c % L + b) % L := by
          rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
        have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hjo
        exact absurd hval.symm (hneq_y _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hio
        exact absurd hval (hneq_y _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        have hi := i.isLt; have hj := j.isLt
        by_cases hio : i.val % 2 = 1 <;> by_cases hjo : j.val % 2 = 1
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hx (inl.inj hval))
          have := hsub (i.val / 2) (j.val / 2) (x.val + t) (by omega) (by omega) heq
          exact Fin.ext (by omega)
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hy (inr.inj hval))
          have := hsub (i.val / 2 - 1) (j.val / 2 - 1) (x.val + t) (by omega) (by omega) heq
          exact Fin.ext (by omega)
    · intro i
      have hi := i.isLt
      have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * k) i
      change B.Adj (f i).val (f (i + 1)).val
      dsimp only [f]
      by_cases hi0 : i.val = 0
      · have hi1 : (i + 1).val = 1 := by rw [hsucc, if_pos (by omega)]; omega
        simp only [hi0, hi1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
          show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        exact hx2_adj.symm
      · by_cases hilast : i.val = 2 * k - 1
        · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          have hio : i.val % 2 = 1 := by omega
          simp only [hi0, hio, hi1, ↓reduceIte]
          have hidx : (⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin x := by
            apply Fin.ext; dsimp only [zFin]
            have hsum : x.val + t + i.val / 2 = x.val + L := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (ZMod.val_lt x)]
          rw [hidx]; exact hx_adj
        · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          have hi1_ne0 : (i + 1).val ≠ 0 := by omega
          by_cases hio : i.val % 2 = 1
          · have hi1_even : (i + 1).val % 2 ≠ 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_even, ↓reduceIte]
            have hdiv : (i + 1).val / 2 - 1 = i.val / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩
          · have hi1_odd : (i + 1).val % 2 = 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_odd, ↓reduceIte]
            let idx0 : Fin L := ⟨(x.val + t + (i.val / 2 - 1)) % L, Nat.mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (i + 1).val / 2 = (i.val / 2 - 1) + 1 := by omega
            rw [hdiv, Nat.mod_add_mod]; congr 1
lemma attS_forb2 {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x ∈ attS C v, x + (2 : ZMod (m + d)) ∉ attS C v := by
  letI : NeZero (m + d) := ⟨by omega⟩
  intro x hx hx2
  have hstep := attS_forb_step hm hd C v hv hnoMid x hx 2 (by omega) (by omega)
  have heq : (((x.val + 2) % (m + d) : ℕ) : ZMod (m + d)) = x + (2 : ZMod (m + d)) := by
    apply ZMod.val_injective (m + d)
    have h2 : (2 : ZMod (m + d)).val = 2 % (m + d) := by
      simpa using (ZMod.val_natCast (n := m + d) 2)
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_add, h2, Nat.add_mod_mod]
  exact hstep (heq.symm ▸ hx2)
lemma c2m_s {a b m d q : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hq1 : 1 ≤ q) (hqm : q ≤ m - 2)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    {v w : Fin a ⊕ Fin b} (hsame : (v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))
    (P : B.Walk v w) (hP : P.IsPath) (hPlen : P.length = 2 * q)
    (hdisj : ∀ z ∈ P.support, ¬ inC C z) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ a₀ ∈ attS C v, ∀ b₀ ∈ attS C w,
      (a₀ - b₀).val = m - 1 - q → cG (2 * m) ⊑ B := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro a₀ ha₀ b₀ hb₀ hdiff
  let t := m - 1 - q
  have ht_lt : t < L := by omega
  have ha₀_eq : (⟨(b₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
    apply Fin.ext; dsimp only [zFin]
    have h1 : (b₀ + (a₀ - b₀)).val = a₀.val := by rw [add_sub_cancel]
    rw [ZMod.val_add] at h1
    rw [← h1]; dsimp only [t]; rw [← hdiff]
  have hPslen : P.support.length = 2 * q + 1 := by rw [Walk.length_support, hPlen]
  have hPget : ∀ k (hk : k < 2 * q + 1), P.support[k]'(by omega) ∈ P.support :=
    fun k hk => List.getElem_mem (by omega)
  have hP0 : P.support[0]'(by omega) = v := by
    rw [← Walk.getVert_eq_support_getElem P (by omega)]; exact Walk.getVert_zero P
  have hPend : P.support[2 * q]'(by omega) = w := by
    rw [← Walk.getVert_eq_support_getElem P (by omega)]
    have := Walk.getVert_length P; rwa [hPlen] at this
  have hPadj : ∀ k (hk : k < 2 * q),
      B.Adj (P.support[k]'(by omega)) (P.support[k + 1]'(by omega)) := by
    intro k hk
    have hget1 : P.support[k]'(by omega) = P.getVert k :=
      Walk.getVert_eq_support_getElem P (by omega) |>.symm
    have hget2 : P.support[k + 1]'(by omega) = P.getVert (k + 1) :=
      Walk.getVert_eq_support_getElem P (by omega) |>.symm
    rw [hget1, hget2]
    exact P.adj_getVert_succ (by omega)
  have hPnodup : P.support.Nodup := hP.support_nodup
  have hmod_inj : ∀ r1 r2 : ℕ, r1 ≤ t → r2 ≤ t →
      (b₀.val + r1) % L = (b₀.val + r2) % L → r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    have hb := ZMod.val_lt b₀
    have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    rw [h1, h2] at heq; split_ifs at heq <;> omega
  cases v with
  | inl u1 =>
    cases w with
    | inr w2 => simp at hsame
    | inl u2 =>
      have ha_adj : B.Adj (inl u1) (inr (C.y (zFin a₀))) := (mem_filter.mp ha₀).2
      have hb_adj : B.Adj (inl u2) (inr (C.y (zFin b₀))) := (mem_filter.mp hb₀).2
      let f : Fin (2 * m) → Fin a ⊕ Fin b := fun i =>
        if hi : i.val ≤ 2 * q then P.support[i.val]'(by omega)
        else
          let s := i.val - (2 * q + 1)
          if s % 2 = 0 then inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
          else inl (C.x ⟨(b₀.val + s / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩)
      letI : NeZero (2 * m) := ⟨by omega⟩
      refine cycleGraph_of_seq (by omega) f ?_ ?_
      · intro i j hij
        have hi := i.isLt; have hj := j.isLt
        dsimp only [f] at hij
        by_cases hi1 : i.val ≤ 2 * q <;> by_cases hj1 : j.val ≤ 2 * q
        · rw [dif_pos hi1, dif_pos hj1] at hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
        · rw [dif_pos hi1, dif_neg hj1] at hij
          have hmemP := hPget i.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [hij]
          split_ifs
          · exact mem_image_of_mem _ (mem_univ _)
          · exact mem_image_of_mem _ (mem_univ _)
        · rw [dif_neg hi1, dif_pos hj1] at hij
          have hmemP := hPget j.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [← hij]
          split_ifs
          · exact mem_image_of_mem _ (mem_univ _)
          · exact mem_image_of_mem _ (mem_univ _)
        · rw [dif_neg hi1, dif_neg hj1] at hij
          set si := i.val - (2 * q + 1); set sj := j.val - (2 * q + 1)
          by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hy (inr.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hx (inl.inj hij))
            have h1 : (b₀.val + (si / 2 + 1)) % L = (b₀.val + (sj / 2 + 1)) % L := by
              convert heq using 2 <;> omega
            have := hmod_inj (si / 2 + 1) (sj / 2 + 1) (by omega) (by omega) h1
            exact Fin.ext (by omega)
      · intro i
        have hi := i.isLt
        have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * m) i
        dsimp only [f]
        by_cases hi1 : i.val < 2 * q
        · have hi1' : i.val ≤ 2 * q := by omega
          have hi2 : (i + 1).val ≤ 2 * q := by rw [hsucc, if_pos (by omega)]; omega
          rw [dif_pos hi1', dif_pos hi2]
          have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          convert hPadj i.val hi1 using 2
        · by_cases hi_eq : i.val = 2 * q
          · have hi1' : i.val ≤ 2 * q := by omega
            have hi2 : (i + 1).val = 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
            rw [dif_pos hi1', dif_neg (by omega)]
            have hleft : P.support[i.val]'(by omega) = inl u2 := by
              convert hPend using 2
            rw [hleft]
            simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
              show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj
          · by_cases hi_last : i.val = 2 * m - 1
            · have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hright : P.support[(i + 1).val]'(by omega) = inl u1 := by
                convert hP0 using 2
              rw [hright]
              have hs_ev : (i.val - (2 * q + 1)) % 2 = 0 := by omega
              have hs_div : (i.val - (2 * q + 1)) / 2 = t := by omega
              rw [if_pos hs_ev, hs_div, ha₀_eq]
              exact ha_adj.symm
            · have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
              rw [dif_neg (by omega), dif_neg (by omega)]
              set si := i.val - (2 * q + 1)
              have hsi1 : (i + 1).val - (2 * q + 1) = si + 1 := by omega
              rw [hsi1]
              by_cases hsev : si % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (si + 1) / 2 = si / 2 := by omega
                rw [hdiv, Nat.mod_add_mod]
              · rw [if_neg hsev, if_pos (by omega)]
                have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
                rw [hdiv]
                exact C.hxy ⟨(b₀.val + (si / 2 + 1)) % L, Nat.mod_lt _ (by omega)⟩
  | inr w1 =>
    cases w with
    | inl u2 => simp at hsame
    | inr w2 =>
      have ha_adj : B.Adj (inl (C.x (zFin a₀))) (inr w1) := (mem_filter.mp ha₀).2
      have hb_adj : B.Adj (inl (C.x (zFin b₀))) (inr w2) := (mem_filter.mp hb₀).2
      let f : Fin (2 * m) → Fin a ⊕ Fin b := fun i =>
        if hi : i.val ≤ 2 * q then P.support[i.val]'(by omega)
        else
          let s := i.val - (2 * q + 1)
          if s % 2 = 0 then inl (C.x ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
          else inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
      letI : NeZero (2 * m) := ⟨by omega⟩
      refine cycleGraph_of_seq (by omega) f ?_ ?_
      · intro i j hij
        have hi := i.isLt; have hj := j.isLt
        dsimp only [f] at hij
        by_cases hi1 : i.val ≤ 2 * q <;> by_cases hj1 : j.val ≤ 2 * q
        · rw [dif_pos hi1, dif_pos hj1] at hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
        · rw [dif_pos hi1, dif_neg hj1] at hij
          have hmemP := hPget i.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [hij]
          split_ifs
          · exact mem_image_of_mem _ (mem_univ _)
          · exact mem_image_of_mem _ (mem_univ _)
        · rw [dif_neg hi1, dif_pos hj1] at hij
          have hmemP := hPget j.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [← hij]
          split_ifs
          · exact mem_image_of_mem _ (mem_univ _)
          · exact mem_image_of_mem _ (mem_univ _)
        · rw [dif_neg hi1, dif_neg hj1] at hij
          set si := i.val - (2 * q + 1); set sj := j.val - (2 * q + 1)
          by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hx (inl.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hy (inr.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
      · intro i
        have hi := i.isLt
        have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * m) i
        dsimp only [f]
        by_cases hi1 : i.val < 2 * q
        · have hi1' : i.val ≤ 2 * q := by omega
          have hi2 : (i + 1).val ≤ 2 * q := by rw [hsucc, if_pos (by omega)]; omega
          rw [dif_pos hi1', dif_pos hi2]
          have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          convert hPadj i.val hi1 using 2
        · by_cases hi_eq : i.val = 2 * q
          · have hi1' : i.val ≤ 2 * q := by omega
            have hi2 : (i + 1).val = 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
            rw [dif_pos hi1', dif_neg (by omega)]
            have hleft : P.support[i.val]'(by omega) = inr w2 := by
              convert hPend using 2
            rw [hleft]
            simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
              show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj.symm
          · by_cases hi_last : i.val = 2 * m - 1
            · have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hright : P.support[(i + 1).val]'(by omega) = inr w1 := by
                convert hP0 using 2
              rw [hright]
              have hs_ev : (i.val - (2 * q + 1)) % 2 = 0 := by omega
              have hs_div : (i.val - (2 * q + 1)) / 2 = t := by omega
              rw [if_pos hs_ev, hs_div, ha₀_eq]
              exact ha_adj
            · have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
              rw [dif_neg (by omega), dif_neg (by omega)]
              set si := i.val - (2 * q + 1)
              have hsi1 : (i + 1).val - (2 * q + 1) = si + 1 := by omega
              rw [hsi1]
              by_cases hsev : si % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                have hdiv : (si + 1) / 2 = si / 2 := by omega
                rw [hdiv]
                exact C.hxy ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
              · rw [if_neg hsev, if_pos (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
                rw [hdiv, Nat.mod_add_mod, Nat.add_assoc]
lemma c2m_o {a b m d q : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hqm : q ≤ m - 2)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    {u1 : Fin a} {w2 : Fin b}
    (P : B.Walk (inl u1) (inr w2)) (hP : P.IsPath) (hPlen : P.length = 2 * q + 1)
    (hdisj : ∀ z ∈ P.support, ¬ inC C z) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ a₀ ∈ attS C (inl u1), ∀ b₀ ∈ attS C (inr w2),
      (a₀ - b₀).val = m - 2 - q → cG (2 * m) ⊑ B := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro a₀ ha₀ b₀ hb₀ hdiff
  let t := m - 2 - q
  have ha_adj : B.Adj (inl u1) (inr (C.y (zFin a₀))) := (mem_filter.mp ha₀).2
  have hb_adj : B.Adj (inl (C.x (zFin b₀))) (inr w2) := (mem_filter.mp hb₀).2
  have ha₀_eq : (⟨(b₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
    apply Fin.ext; dsimp only [zFin]
    have h1 : (b₀ + (a₀ - b₀)).val = a₀.val := by rw [add_sub_cancel]
    rw [ZMod.val_add] at h1
    rw [← h1]; dsimp only [t]; rw [← hdiff]
  have hPslen : P.support.length = 2 * q + 2 := by rw [Walk.length_support, hPlen]
  have hPget : ∀ k (hk : k < 2 * q + 2), P.support[k]'(by omega) ∈ P.support :=
    fun k hk => List.getElem_mem (by omega)
  have hP0 : P.support[0]'(by omega) = inl u1 := by
    rw [← Walk.getVert_eq_support_getElem P (by omega)]; exact Walk.getVert_zero P
  have hPend : P.support[2 * q + 1]'(by omega) = inr w2 := by
    rw [← Walk.getVert_eq_support_getElem P (by omega)]
    have := Walk.getVert_length P; rwa [hPlen] at this
  have hPadj : ∀ k (hk : k < 2 * q + 1),
      B.Adj (P.support[k]'(by omega)) (P.support[k + 1]'(by omega)) := by
    intro k hk
    have hget1 : P.support[k]'(by omega) = P.getVert k :=
      (Walk.getVert_eq_support_getElem P (by omega)).symm
    have hget2 : P.support[k + 1]'(by omega) = P.getVert (k + 1) :=
      (Walk.getVert_eq_support_getElem P (by omega)).symm
    rw [hget1, hget2]; exact P.adj_getVert_succ (by omega)
  have hPnodup : P.support.Nodup := hP.support_nodup
  have hmod_inj : ∀ r1 r2 : ℕ, r1 ≤ t → r2 ≤ t →
      (b₀.val + r1) % L = (b₀.val + r2) % L → r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    have hb := ZMod.val_lt b₀
    have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    rw [h1, h2] at heq; split_ifs at heq <;> omega
  let f : Fin (2 * m) → Fin a ⊕ Fin b := fun i =>
    if hi : i.val ≤ 2 * q + 1 then P.support[i.val]'(by omega)
    else
      let s := i.val - (2 * q + 2)
      if s % 2 = 0 then inl (C.x ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
      else inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
  letI : NeZero (2 * m) := ⟨by omega⟩
  refine cycleGraph_of_seq (by omega) f ?_ ?_
  · intro i j hij
    have hi := i.isLt; have hj := j.isLt
    dsimp only [f] at hij
    by_cases hi1 : i.val ≤ 2 * q + 1 <;> by_cases hj1 : j.val ≤ 2 * q + 1
    · rw [dif_pos hi1, dif_pos hj1] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
    · rw [dif_pos hi1, dif_neg hj1] at hij
      have hmemP := hPget i.val (by omega)
      exfalso; apply hdisj _ hmemP; rw [hij]
      split_ifs
      · exact mem_image_of_mem _ (mem_univ _)
      · exact mem_image_of_mem _ (mem_univ _)
    · rw [dif_neg hi1, dif_pos hj1] at hij
      have hmemP := hPget j.val (by omega)
      exfalso; apply hdisj _ hmemP; rw [← hij]
      split_ifs
      · exact mem_image_of_mem _ (mem_univ _)
      · exact mem_image_of_mem _ (mem_univ _)
    · rw [dif_neg hi1, dif_neg hj1] at hij
      set si := i.val - (2 * q + 2); set sj := j.val - (2 * q + 2)
      by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
      · simp only [hsi, hsj, ↓reduceIte] at hij
        have heq := Fin.mk.inj (C.hx (inl.inj hij))
        have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
        exact Fin.ext (by omega)
      · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
      · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
      · simp only [hsi, hsj, ↓reduceIte] at hij
        have heq := Fin.mk.inj (C.hy (inr.inj hij))
        have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
        exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt
    have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * m) i
    dsimp only [f]
    by_cases hi1 : i.val < 2 * q + 1
    · have hi1' : i.val ≤ 2 * q + 1 := by omega
      have hi2 : (i + 1).val ≤ 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
      rw [dif_pos hi1', dif_pos hi2]
      have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
      convert hPadj i.val hi1 using 2
    · by_cases hi_eq : i.val = 2 * q + 1
      · have hi1' : i.val ≤ 2 * q + 1 := by omega
        have hi2 : (i + 1).val = 2 * q + 2 := by rw [hsucc, if_pos (by omega)]; omega
        rw [dif_pos hi1', dif_neg (by omega)]
        have hleft : P.support[i.val]'(by omega) = inr w2 := by convert hPend using 2
        rw [hleft]
        simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
          show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
          Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
        rw [hb_idx]; exact hb_adj.symm
      · by_cases hi_last : i.val = 2 * m - 1
        · have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have hright : P.support[(i + 1).val]'(by omega) = inl u1 := by convert hP0 using 2
          rw [hright]
          have hs_odd : (i.val - (2 * q + 2)) % 2 ≠ 0 := by omega
          have hs_div : (i.val - (2 * q + 2)) / 2 = t := by omega
          rw [if_neg hs_odd, hs_div, ha₀_eq]
          exact ha_adj.symm
        · have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          rw [dif_neg (by omega), dif_neg (by omega)]
          set si := i.val - (2 * q + 2)
          have hsi1 : (i + 1).val - (2 * q + 2) = si + 1 := by omega
          rw [hsi1]
          by_cases hsev : si % 2 = 0
          · rw [if_pos hsev, if_neg (by omega)]
            have hdiv : (si + 1) / 2 = si / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
          · rw [if_neg hsev, if_pos (by omega)]
            let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
            rw [hdiv, Nat.mod_add_mod, Nat.add_assoc]
lemma c2m_2 {a b m d1 d2 : ℕ} (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    {B : SG (Fin a ⊕ Fin b)}
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hdisjC : ∀ z, ¬ (inC C1 z ∧ inC C2 z))
    {v w : Fin a ⊕ Fin b} (hvw : v ≠ w)
    (hsame : (v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))
    (hv1 : ¬ inC C1 v) (hv2 : ¬ inC C2 v)
    (hw1 : ¬ inC C1 w) (hw2 : ¬ inC C2 w) :
    letI : NeZero (m + d1) := ⟨by omega⟩
    letI : NeZero (m + d2) := ⟨by omega⟩
    ∀ a1 ∈ attS C1 v, ∀ b1 ∈ attS C1 w,
    ∀ a2 ∈ attS C2 v, ∀ b2 ∈ attS C2 w,
      (a1 - b1).val + (a2 - b2).val = m - 2 → cG (2 * m) ⊑ B := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  let L1 := m + d1; let L2 := m + d2
  intro a1 ha1 b1 hb1 a2 ha2 b2 hb2 hsum
  let t1 := (a1 - b1).val; let t2 := (a2 - b2).val
  have build_path : ∀ (d : ℕ) (hd : 1 ≤ d) (C : CObj B m d)
      (hvC : ¬ inC C v) (hwC : ¬ inC C w),
      letI : NeZero (m + d) := ⟨by omega⟩
      ∀ a₀ ∈ attS C v, ∀ b₀ ∈ attS C w,
        (a₀ - b₀).val ≤ m - 2 →
        ∃ P : B.Walk v w, P.IsPath ∧ P.length = 2 * ((a₀ - b₀).val + 1) ∧
          ∀ z ∈ P.support, z = v ∨ z = w ∨ inC C z := by
    intro d hd C hvC hwC
    letI : NeZero (m + d) := ⟨by omega⟩
    let L := m + d
    intro a₀ ha₀ b₀ hb₀ htle
    let t := (a₀ - b₀).val
    have ha₀_eq : (⟨(b₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
      apply Fin.ext; dsimp only [zFin]
      have h1 : (b₀ + (a₀ - b₀)).val = a₀.val := by rw [add_sub_cancel]
      rw [ZMod.val_add] at h1
      exact h1
    have hmod_inj : ∀ r1 r2 : ℕ, r1 ≤ t → r2 ≤ t →
        (b₀.val + r1) % L = (b₀.val + r2) % L → r1 = r2 := by
      intro r1 r2 hr1 hr2 heq
      have hb := ZMod.val_lt b₀
      have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      rw [h1, h2] at heq; split_ifs at heq <;> omega
    have walk_of_seq : ∀ (n : ℕ) (g : Fin (n + 1) → Fin a ⊕ Fin b)
        (hg_inj : Function.Injective g)
        (hg_adj : ∀ k : Fin n, B.Adj (g k.castSucc) (g k.succ)),
        ∃ Q : B.Walk (g 0) (g ⟨n, by omega⟩), Q.IsPath ∧ Q.length = n ∧
          ∀ z ∈ Q.support, ∃ i : Fin (n + 1), z = g i := by
      intro n
      induction n with
      | zero =>
        intro g _ _
        refine ⟨Walk.nil, Walk.IsPath.nil, rfl, ?_⟩
        intro z hz; simp at hz; exact ⟨0, hz⟩
      | succ n ih =>
        intro g hg_inj hg_adj
        let g' : Fin (n + 1) → Fin a ⊕ Fin b := fun k => g k.succ
        have hg'_inj : Function.Injective g' := fun i j h => Fin.succ_injective _ (hg_inj h)
        have hg'_adj : ∀ k : Fin n, B.Adj (g' k.castSucc) (g' k.succ) := fun k => hg_adj k.succ
        obtain ⟨Q', hQ'p, hQ'l, hQ's⟩ := ih g' hg'_inj hg'_adj
        have hstep : B.Adj (g 0) (g' 0) := hg_adj 0
        let Q : B.Walk (g 0) (g ⟨n + 1, by omega⟩) := Walk.cons hstep Q'
        have hnotmem : g 0 ∉ Q'.support := by
          intro hm; obtain ⟨i, hi⟩ := hQ's _ hm
          exact Fin.succ_ne_zero i (hg_inj hi).symm
        refine ⟨Q, Walk.IsPath.cons hQ'p hnotmem, by simp [Q, hQ'l], ?_⟩
        intro z hz
        simp only [Q, Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ⟨0, rfl⟩
        · obtain ⟨i, rfl⟩ := hQ's z hz'; exact ⟨i.succ, rfl⟩
    cases v with
    | inl u1 =>
      cases w with
      | inr w2 => simp at hsame
      | inl u2 =>
        have ha_adj : B.Adj (inl u1) (inr (C.y (zFin a₀))) := (mem_filter.mp ha₀).2
        have hb_adj : B.Adj (inl u2) (inr (C.y (zFin b₀))) := (mem_filter.mp hb₀).2
        let g : Fin (2 * (t + 1) + 1) → Fin a ⊕ Fin b := fun k =>
          if k.val = 0 then inl u2
          else if k.val = 2 * (t + 1) then inl u1
          else
            let s := k.val - 1
            if s % 2 = 0 then inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
            else inl (C.x ⟨(b₀.val + s / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩)
        have hginj : Function.Injective g := by
          dsimp only [inC, CObj.lSet, CObj.rSet] at hvC hwC
          intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [g] at hij
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          · exact Fin.ext (by omega)
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hje hso
            · exact absurd hij hvw.symm
            · have hmem : C.x ⟨(b₀.val + (j.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.lSet :=
                mem_image_of_mem C.x (mem_univ _)
              rw [← inl.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hie hso
            · exact absurd hij hvw
            · have hmem : C.x ⟨(b₀.val + (i.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.lSet :=
                mem_image_of_mem C.x (mem_univ _)
              rw [inl.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            by_cases hie : i.val = 2 * (t + 1) <;> by_cases hje : j.val = 2 * (t + 1)
            · exact Fin.ext (by omega)
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.x ⟨(b₀.val + (j.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.lSet :=
                mem_image_of_mem C.x (mem_univ _)
              rw [← inl.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.x ⟨(b₀.val + (i.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.lSet :=
                mem_image_of_mem C.x (mem_univ _)
              rw [inl.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              set si := i.val - 1; set sj := j.val - 1
              by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hy (inr.inj hij)))
                exact Fin.ext (by omega)
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have heq := Fin.mk.inj (C.hx (inl.inj hij))
                have h1 : (b₀.val + (si / 2 + 1)) % L = (b₀.val + (sj / 2 + 1)) % L := by
                  convert heq using 2 <;> omega
                have := hmod_inj (si / 2 + 1) (sj / 2 + 1) (by omega) (by omega) h1
                exact Fin.ext (by omega)
        have hgadj : ∀ k : Fin (2 * (t + 1)), B.Adj (g k.castSucc) (g k.succ) := by
          intro k; have hk := k.isLt; dsimp only [g]; rw [Fin.val_castSucc, Fin.val_succ]
          by_cases hk0 : k.val = 0
          · simp only [hk0, ↓reduceIte, show (0 : ℕ) ≠ 2 * (t + 1) by omega,
              show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * (t + 1) by omega,
              Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj
          · by_cases hkl : k.val = 2 * t + 1
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 = 2 * (t + 1) by omega, ↓reduceIte]
              have hsev : (k.val - 1) % 2 = 0 := by omega
              have hsdiv : (k.val - 1) / 2 = t := by omega
              rw [if_pos hsev, hsdiv, ha₀_eq]; exact ha_adj.symm
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 ≠ 2 * (t + 1) by omega, ↓reduceIte]
              set s := k.val - 1
              have hs1 : k.val + 1 - 1 = s + 1 := by omega
              rw [hs1]
              by_cases hsev : s % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (s + 1) / 2 = s / 2 := by omega
                rw [hdiv, Nat.mod_add_mod]
              · rw [if_neg hsev, if_pos (by omega)]
                have hdiv : (s + 1) / 2 = s / 2 + 1 := by omega
                rw [hdiv]; exact C.hxy ⟨(b₀.val + (s / 2 + 1)) % L, Nat.mod_lt _ (by omega)⟩
        obtain ⟨Q, hQp, hQl, hQs⟩ := walk_of_seq (2 * (t + 1)) g hginj hgadj
        have hg0 : g 0 = inl u2 := by simp [g]
        have hgend : g ⟨2 * (t + 1), by omega⟩ = inl u1 := by simp [g]
        let Q' : B.Walk (inl u2) (inl u1) := Q.copy hg0 hgend
        refine ⟨Q'.reverse, ?_, ?_, ?_⟩
        · exact Walk.IsPath.reverse (by simpa [Q'] using hQp)
        · simp [Q', hQl, Walk.length_reverse, t]
        · intro z hz
          rw [Walk.support_reverse, List.mem_reverse] at hz
          have hz' : z ∈ Q.support := by simpa [Q'] using hz
          obtain ⟨i, rfl⟩ := hQs z hz'
          dsimp only [g]
          split_ifs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
          · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
    | inr w1 =>
      cases w with
      | inl u2 => simp at hsame
      | inr w2 =>
        have ha_adj : B.Adj (inl (C.x (zFin a₀))) (inr w1) := (mem_filter.mp ha₀).2
        have hb_adj : B.Adj (inl (C.x (zFin b₀))) (inr w2) := (mem_filter.mp hb₀).2
        let g : Fin (2 * (t + 1) + 1) → Fin a ⊕ Fin b := fun k =>
          if k.val = 0 then inr w2
          else if k.val = 2 * (t + 1) then inr w1
          else
            let s := k.val - 1
            if s % 2 = 0 then inl (C.x ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
            else inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
        have hginj : Function.Injective g := by
          dsimp only [inC, CObj.lSet, CObj.rSet] at hvC hwC
          intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [g] at hij
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          · exact Fin.ext (by omega)
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hje hso
            · exact absurd hij hvw.symm
            · have hmem : C.y ⟨(b₀.val + (j.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rSet :=
                mem_image_of_mem C.y (mem_univ _)
              rw [← inr.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hie hso
            · exact absurd hij hvw
            · have hmem : C.y ⟨(b₀.val + (i.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rSet :=
                mem_image_of_mem C.y (mem_univ _)
              rw [inr.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            by_cases hie : i.val = 2 * (t + 1) <;> by_cases hje : j.val = 2 * (t + 1)
            · exact Fin.ext (by omega)
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.y ⟨(b₀.val + (j.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rSet :=
                mem_image_of_mem C.y (mem_univ _)
              rw [← inr.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.y ⟨(b₀.val + (i.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rSet :=
                mem_image_of_mem C.y (mem_univ _)
              rw [inr.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              set si := i.val - 1; set sj := j.val - 1
              by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hx (inl.inj hij)))
                exact Fin.ext (by omega)
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hy (inr.inj hij)))
                exact Fin.ext (by omega)
        have hgadj : ∀ k : Fin (2 * (t + 1)), B.Adj (g k.castSucc) (g k.succ) := by
          intro k; have hk := k.isLt; dsimp only [g]; rw [Fin.val_castSucc, Fin.val_succ]
          by_cases hk0 : k.val = 0
          · simp only [hk0, ↓reduceIte, show (0 : ℕ) ≠ 2 * (t + 1) by omega,
              show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * (t + 1) by omega,
              Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj.symm
          · by_cases hkl : k.val = 2 * t + 1
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 = 2 * (t + 1) by omega, ↓reduceIte]
              have hsev : (k.val - 1) % 2 = 0 := by omega
              have hsdiv : (k.val - 1) / 2 = t := by omega
              rw [if_pos hsev, hsdiv, ha₀_eq]; exact ha_adj
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 ≠ 2 * (t + 1) by omega, ↓reduceIte]
              set s := k.val - 1
              have hs1 : k.val + 1 - 1 = s + 1 := by omega
              rw [hs1]
              by_cases hsev : s % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                have hdiv : (s + 1) / 2 = s / 2 := by omega
                rw [hdiv]; exact C.hxy ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩
              · rw [if_neg hsev, if_pos (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (s + 1) / 2 = s / 2 + 1 := by omega
                rw [hdiv, Nat.mod_add_mod, Nat.add_assoc]
        obtain ⟨Q, hQp, hQl, hQs⟩ := walk_of_seq (2 * (t + 1)) g hginj hgadj
        have hg0 : g 0 = inr w2 := by simp [g]
        have hgend : g ⟨2 * (t + 1), by omega⟩ = inr w1 := by simp [g]
        let Q' : B.Walk (inr w2) (inr w1) := Q.copy hg0 hgend
        refine ⟨Q'.reverse, ?_, ?_, ?_⟩
        · exact Walk.IsPath.reverse (by simpa [Q'] using hQp)
        · simp [Q', hQl, Walk.length_reverse, t]
        · intro z hz
          rw [Walk.support_reverse, List.mem_reverse] at hz
          have hz' : z ∈ Q.support := by simpa [Q'] using hz
          obtain ⟨i, rfl⟩ := hQs z hz'
          dsimp only [g]
          split_ifs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
          · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
  by_cases ht1 : t1 ≤ m - 3
  · obtain ⟨P, hPp, hPl, hPs⟩ := build_path d1 hd1 C1 hv1 hw1 a1 ha1 b1 hb1 (by omega)
    have hdisj2 : ∀ z ∈ P.support, ¬ inC C2 z := by
      intro z hz hC2
      rcases hPs z hz with rfl | rfl | hC1
      · exact hv2 hC2
      · exact hw2 hC2
      · exact hdisjC z ⟨hC1, hC2⟩
    exact c2m_s hm hd2 (by omega) (by omega) C2 hsame P hPp hPl hdisj2
      a2 ha2 b2 hb2 (by omega)
  · have ht2 : t2 ≤ m - 3 := by omega
    obtain ⟨P, hPp, hPl, hPs⟩ := build_path d2 hd2 C2 hv2 hw2 a2 ha2 b2 hb2 (by omega)
    have hdisj1 : ∀ z ∈ P.support, ¬ inC C1 z := by
      intro z hz hC1
      rcases hPs z hz with rfl | rfl | hC2
      · exact hv1 hC1
      · exact hw1 hC1
      · exact hdisjC z ⟨hC1, hC2⟩
    exact c2m_s hm hd1 (by omega) (by omega) C1 hsame P hPp hPl hdisj1
      a1 ha1 b1 hb1 (by omega)
lemma two_cycle_pigeonhole {a b m d1 d2 : ℕ} (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    {B : SG (Fin a ⊕ Fin b)}
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hdisjC : ∀ z, ¬ (inC C1 z ∧ inC C2 z))
    {v w : Fin a ⊕ Fin b} (hvw : v ≠ w)
    (hsame : (v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))
    (hv1 : ¬ inC C1 v) (hv2 : ¬ inC C2 v)
    (hw1 : ¬ inC C1 w) (hw2 : ¬ inC C2 w) :
    letI : NeZero (m + d1) := ⟨by omega⟩
    letI : NeZero (m + d2) := ⟨by omega⟩
    let D1 := (attS C1 v ×ˢ attS C1 w).image (fun p => p.1 - p.2)
    let D2 := (attS C2 v ×ˢ attS C2 w).image (fun p => p.1 - p.2)
    m + d1 + d2 + 2 ≤ D1.card + D2.card → cG (2 * m) ⊑ B := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  intro D1 D2 hsum
  let L1 := m + d1; let L2 := m + d2
  let I1 : Finset (Fin (m - 1)) := univ.filter fun t =>
    (t.val : ZMod L1) ∈ D1
  let I2 : Finset (Fin (m - 1)) := univ.filter fun t =>
    ((m - 2 - t.val : ℕ) : ZMod L2) ∈ D2
  have hD1_split : D1.card ≤ I1.card + (d1 + 1) := by
    let D1_lo := D1.filter fun z : ZMod L1 => z.val ≤ m - 2
    let D1_hi := D1.filter fun z : ZMod L1 => ¬ (z.val ≤ m - 2)
    have hpart : D1.card = D1_lo.card + D1_hi.card :=
      (card_filter_add_not D1 (fun z : ZMod L1 => z.val ≤ m - 2)).symm
    have hlo_eq : D1_lo.card ≤ I1.card := by
      refine card_le_card_of_injOn (fun z => ⟨z.val % (m - 1), Nat.mod_lt _ (by omega)⟩) ?_ ?_
      · intro z hz
        have hzm : z ∈ D1 ∧ z.val ≤ m - 2 := mem_filter.mp hz
        refine Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega : z.val < m - 1), ZMod.natCast_zmod_val]
        exact hzm.1
      · intro z1 hz1 z2 hz2 heq
        have h1 := (mem_filter.mp hz1).2; have h2 := (mem_filter.mp hz2).2
        have hval := congrArg Fin.val heq
        dsimp only at hval
        rw [Nat.mod_eq_of_lt (by omega : z1.val < m - 1), Nat.mod_eq_of_lt (by omega : z2.val < m - 1)] at hval
        exact ZMod.val_injective L1 hval
    have hhi_le : D1_hi.card ≤ d1 + 1 := by
      have hsub : D1_hi ⊆ (univ : Finset (ZMod L1)).filter (fun z : ZMod L1 => m - 1 ≤ z.val) :=
        fun z hz => mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hz).2; omega⟩
      calc D1_hi.card ≤ ((univ : Finset (ZMod L1)).filter (fun z : ZMod L1 => m - 1 ≤ z.val)).card :=
            card_le_card hsub
        _ = d1 + 1 := by
            rw [← card_fin (d1 + 1)]
            refine card_bij (fun z _ => (⟨z.val - (m - 1), by have := ZMod.val_lt z; omega⟩ : Fin (d1 + 1))) ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro z1 hz1 z2 hz2 heq
              have h1 := (mem_filter.mp hz1).2; have h2 := (mem_filter.mp hz2).2
              exact ZMod.val_injective L1 (by have := congrArg Fin.val heq; dsimp only at this; omega)
            · intro j _
              refine ⟨((m - 1 + j.val : ℕ) : ZMod L1), ?_, ?_⟩
              · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                rw [ZMod.val_natCast_of_lt (by have := j.isLt; omega)]; omega
              · apply Fin.ext; dsimp only
                rw [ZMod.val_natCast_of_lt (by have := j.isLt; omega)]; omega
    omega
  have hD2_split : D2.card ≤ I2.card + (d2 + 1) := by
    let D2_lo := D2.filter fun z : ZMod L2 => z.val ≤ m - 2
    let D2_hi := D2.filter fun z : ZMod L2 => ¬ (z.val ≤ m - 2)
    have hpart : D2.card = D2_lo.card + D2_hi.card :=
      (card_filter_add_not D2 (fun z : ZMod L2 => z.val ≤ m - 2)).symm
    have hlo_eq : D2_lo.card ≤ I2.card := by
      refine card_le_card_of_injOn (fun z => ⟨(m - 2 - z.val) % (m - 1), Nat.mod_lt _ (by omega)⟩) ?_ ?_
      · intro z hz
        have hzm : z ∈ D2 ∧ z.val ≤ m - 2 := mem_filter.mp hz
        refine Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega : m - 2 - z.val < m - 1)]
        have : m - 2 - (m - 2 - z.val) = z.val := by omega
        rw [this, ZMod.natCast_zmod_val]
        exact hzm.1
      · intro z1 hz1 z2 hz2 heq
        have h1 := (mem_filter.mp hz1).2; have h2 := (mem_filter.mp hz2).2
        have hval := congrArg Fin.val heq
        dsimp only at hval
        rw [Nat.mod_eq_of_lt (by omega : m - 2 - z1.val < m - 1), Nat.mod_eq_of_lt (by omega : m - 2 - z2.val < m - 1)] at hval
        exact ZMod.val_injective L2 (by omega)
    have hhi_le : D2_hi.card ≤ d2 + 1 := by
      have hsub : D2_hi ⊆ (univ : Finset (ZMod L2)).filter (fun z : ZMod L2 => m - 1 ≤ z.val) :=
        fun z hz => mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hz).2; omega⟩
      calc D2_hi.card ≤ ((univ : Finset (ZMod L2)).filter (fun z : ZMod L2 => m - 1 ≤ z.val)).card :=
            card_le_card hsub
        _ = d2 + 1 := by
            rw [← card_fin (d2 + 1)]
            refine card_bij (fun z _ => (⟨z.val - (m - 1), by have := ZMod.val_lt z; omega⟩ : Fin (d2 + 1))) ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro z1 hz1 z2 hz2 heq
              have h1 := (mem_filter.mp hz1).2; have h2 := (mem_filter.mp hz2).2
              exact ZMod.val_injective L2 (by have := congrArg Fin.val heq; dsimp only at this; omega)
            · intro j _
              refine ⟨((m - 1 + j.val : ℕ) : ZMod L2), ?_, ?_⟩
              · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                rw [ZMod.val_natCast_of_lt (by have := j.isLt; omega)]; omega
              · apply Fin.ext; dsimp only
                rw [ZMod.val_natCast_of_lt (by have := j.isLt; omega)]; omega
    omega
  have hinter_pos : 0 < (I1 ∩ I2).card := by
    have hun := card_union_add_card_inter I1 I2
    have hle : (I1 ∪ I2).card ≤ m - 1 := by
      calc (I1 ∪ I2).card ≤ (univ : Finset (Fin (m - 1))).card := card_le_univ _
        _ = m - 1 := card_fin _
    omega
  obtain ⟨t, ht⟩ := card_pos.mp hinter_pos
  have ht1 : (t.val : ZMod L1) ∈ D1 := (mem_filter.mp (mem_inter.mp ht).1).2
  have ht2 : ((m - 2 - t.val : ℕ) : ZMod L2) ∈ D2 := (mem_filter.mp (mem_inter.mp ht).2).2
  obtain ⟨⟨a1, b1⟩, hab1, h1eq⟩ := mem_image.mp ht1
  obtain ⟨⟨a2, b2⟩, hab2, h2eq⟩ := mem_image.mp ht2
  rw [mem_product] at hab1 hab2
  exact c2m_2 hm hd1 hd2 C1 C2 hdisjC hvw hsame hv1 hv2 hw1 hw2
    a1 hab1.1 b1 hab1.2 a2 hab2.1 b2 hab2.2 (by
      have hv1' : (a1 - b1).val = t.val := by
        rw [h1eq, ZMod.val_natCast_of_lt (by have := t.isLt; omega)]
      have hv2' : (a2 - b2).val = m - 2 - t.val := by
        rw [h2eq, ZMod.val_natCast_of_lt (by have := t.isLt; omega)]
      have := t.isLt; omega)
lemma card_le_two_of_no_same_side_pair {a b : ℕ} (S : Finset (Fin a ⊕ Fin b))
    (hno : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬ ((v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))) :
    S.card ≤ 2 := by
  let SL := S.filter (fun v => v.isLeft)
  let SR := S.filter (fun v => ¬ v.isLeft)
  have hpart : S.card = SL.card + SR.card := (card_filter_add_not S (fun v => v.isLeft)).symm
  have hL : SL.card ≤ 1 := by
    rw [card_le_one]; intro v hv w hw
    by_contra hne
    exact hno v (mem_filter.mp hv).1 w (mem_filter.mp hw).1 hne
      (Or.inl ⟨(mem_filter.mp hv).2, (mem_filter.mp hw).2⟩)
  have hR : SR.card ≤ 1 := by
    rw [card_le_one]; intro v hv w hw
    by_contra hne
    have hvr : v.isRight := by cases v <;> simp_all [SR]
    have hwr : w.isRight := by cases w <;> simp_all [SR]
    exact hno v (mem_filter.mp hv).1 w (mem_filter.mp hw).1 hne (Or.inr ⟨hvr, hwr⟩)
  omega
lemma diff_card_ge_left {L : ℕ} [NeZero L] {S T : Finset (ZMod L)} (hT : T.Nonempty) :
    S.card ≤ ((S ×ˢ T).image (fun p => p.1 - p.2)).card := by
  obtain ⟨t0, ht0⟩ := hT
  refine card_le_card_of_injOn (fun s => s - t0) ?_ ?_
  · intro s hs; exact Finset.mem_coe.mpr (mem_image.mpr ⟨(s, t0), mem_product.mpr ⟨hs, ht0⟩, rfl⟩)
  · intro s1 _ s2 _ heq; exact sub_left_inj.mp heq
lemma bip_walk_parity {a b : ℕ} {G : SG (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) :
    ∀ {u v : Fin a ⊕ Fin b} (P : G.Walk u v),
      (P.length % 2 = 0 ↔ u.isLeft = v.isLeft) := by
  intro u v P
  induction P with
  | nil => simp
  | cons hadj P' ih =>
    rename_i u' v' w'
    have hlr := hbip _ _ hadj
    have hneq : u'.isLeft ≠ v'.isLeft := by
      cases u' <;> cases v' <;> simp at hlr ⊢
    simp only [Walk.length_cons]
    cases hu : u'.isLeft <;> cases hv : v'.isLeft <;> cases hw : w'.isLeft <;>
      simp_all <;> omega
lemma reindex_bip_finset {a b : ℕ} (G : SG (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (S : Finset (Fin a ⊕ Fin b)) :
    let SL : Finset (Fin a) := univ.filter (fun x => inl x ∈ S)
    let SR : Finset (Fin b) := univ.filter (fun y => inr y ∈ S)
    ∃ (e : (Fin SL.card ⊕ Fin SR.card) ≃ {v : Fin a ⊕ Fin b // v ∈ S}),
      (∀ x : Fin SL.card, (e (inl x)).val.isLeft) ∧
      (∀ y : Fin SR.card, (e (inr y)).val.isRight) ∧
      (∀ v : Fin a ⊕ Fin b, ∀ hv : v ∈ S,
        ((e.symm ⟨v, hv⟩).isLeft ↔ v.isLeft)) := by
  intro SL SR
  let eL : Fin SL.card ≃ {x : Fin a // x ∈ SL} := (SL.equivFin).symm
  let eR : Fin SR.card ≃ {y : Fin b // y ∈ SR} := (SR.equivFin).symm
  let toFun : Fin SL.card ⊕ Fin SR.card → {v : Fin a ⊕ Fin b // v ∈ S} := fun
    | inl i => ⟨inl (eL i).val, (mem_filter.mp (eL i).property).2⟩
    | inr j => ⟨inr (eR j).val, (mem_filter.mp (eR j).property).2⟩
  let invFun : {v : Fin a ⊕ Fin b // v ∈ S} → Fin SL.card ⊕ Fin SR.card := fun ⟨v, hv⟩ =>
    match v, hv with
    | inl x, hx => inl (eL.symm ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩)
    | inr y, hy => inr (eR.symm ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩)
  let e : (Fin SL.card ⊕ Fin SR.card) ≃ {v : Fin a ⊕ Fin b // v ∈ S} :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun z => by
        cases z with
        | inl i => simp [toFun, invFun]
        | inr j => simp [toFun, invFun]
      right_inv := fun ⟨v, hv⟩ => by
        cases v with
        | inl x => simp [toFun, invFun]
        | inr y => simp [toFun, invFun] }
  refine ⟨e, fun x => by simp [e, toFun], fun y => by simp [e, toFun], fun v hv => ?_⟩
  cases v <;> simp [e, invFun]
lemma cycle_of_path_and_edge {a b : ℕ} {R : SG (Fin a ⊕ Fin b)}
    {x y : Fin a ⊕ Fin b} (hxy : R.Adj x y) (P : R.Walk x y) (hP : P.IsPath)
    {q : ℕ} (hq : 1 ≤ q) (hPlen : P.length = 2 * q + 1) :
    cG (2 * (q + 1)) ⊑ R := by
  have hPslen : P.support.length = 2 * (q + 1) := by rw [Walk.length_support, hPlen]; omega
  let f : Fin (2 * (q + 1)) → Fin a ⊕ Fin b := fun i => P.support[i.val]'(by omega)
  letI : NeZero (2 * (q + 1)) := ⟨by omega⟩
  refine cycleGraph_of_seq (by omega) f ?_ ?_
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hP.support_nodup).mp hij)
  · intro i
    have hi := i.isLt
    have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * (q + 1)) i
    dsimp only [f]
    by_cases hlast : i.val = 2 * q + 1
    · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
      have hl : P.support[i.val]'(by omega) = y := by
        rw [← Walk.getVert_eq_support_getElem P (by omega), hlast, ← hPlen]
        exact Walk.getVert_length P
      have hr : P.support[(i + 1).val]'(by omega) = x := by
        rw [← Walk.getVert_eq_support_getElem P (by omega), hi1]
        exact Walk.getVert_zero P
      rw [hl, hr]; exact hxy.symm
    · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
      have h1 : P.support[i.val]'(by omega) = P.getVert i.val :=
        (Walk.getVert_eq_support_getElem P (by omega)).symm
      have h2 : P.support[(i + 1).val]'(by omega) = P.getVert (i.val + 1) := by
        have := (Walk.getVert_eq_support_getElem P (by omega : i.val + 1 ≤ P.length)).symm
        convert this using 2
      rw [h1, h2]; exact P.adj_getVert_succ (by omega)
lemma cycle_of_path_and_common_nbr {a b : ℕ} {R : SG (Fin a ⊕ Fin b)}
    {x y z : Fin a ⊕ Fin b} (hxz : R.Adj x z) (hzy : R.Adj z y)
    (P : R.Walk x y) (hP : P.IsPath) (hz : z ∉ P.support)
    {q : ℕ} (hq : 1 ≤ q) (hPlen : P.length = 2 * q) :
    cG (2 * (q + 1)) ⊑ R := by
  have hPslen : P.support.length = 2 * q + 1 := by rw [Walk.length_support, hPlen]
  let f : Fin (2 * (q + 1)) → Fin a ⊕ Fin b := fun i =>
    if hi : i.val ≤ 2 * q then P.support[i.val]'(by omega) else z
  letI : NeZero (2 * (q + 1)) := ⟨by omega⟩
  refine cycleGraph_of_seq (by omega) f ?_ ?_
  · intro i j hij
    have hi := i.isLt; have hj := j.isLt; dsimp only [f] at hij
    by_cases hi1 : i.val ≤ 2 * q <;> by_cases hj1 : j.val ≤ 2 * q
    · rw [dif_pos hi1, dif_pos hj1] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hP.support_nodup).mp hij)
    · rw [dif_pos hi1, dif_neg hj1] at hij
      exact absurd (hij ▸ List.getElem_mem (by omega)) hz
    · rw [dif_neg hi1, dif_pos hj1] at hij
      exact absurd (hij.symm ▸ List.getElem_mem (by omega)) hz
    · exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt
    have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * (q + 1)) i
    dsimp only [f]
    by_cases h1 : i.val < 2 * q
    · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
      rw [dif_pos (by omega), dif_pos (by omega)]
      have hg1 : P.support[i.val]'(by omega) = P.getVert i.val :=
        (Walk.getVert_eq_support_getElem P (by omega)).symm
      have hg2 : P.support[(i + 1).val]'(by omega) = P.getVert (i.val + 1) := by
        have := (Walk.getVert_eq_support_getElem P (by omega : i.val + 1 ≤ P.length)).symm
        convert this using 2
      rw [hg1, hg2]; exact P.adj_getVert_succ (by omega)
    · by_cases h2 : i.val = 2 * q
      · have hi1 : (i + 1).val = 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
        rw [dif_pos (by omega), dif_neg (by omega)]
        have hl : P.support[i.val]'(by omega) = y := by
          rw [← Walk.getVert_eq_support_getElem P (by omega), h2, ← hPlen]
          exact Walk.getVert_length P
        rw [hl]; exact hzy.symm
      · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hr : P.support[(i + 1).val]'(by omega) = x := by
          rw [← Walk.getVert_eq_support_getElem P (by omega), hi1]
          exact Walk.getVert_zero P
        rw [hr]; exact hxz.symm
abbrev BG_T : Prop :=
  ∀ (a b : ℕ), 3 ≤ a + b →
    ∀ G : SG (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (x y : Fin a ⊕ Fin b), x ≠ y → ¬ G.Adj x y →
        let Gxy : SG (Fin a ⊕ Fin b) := G ⊔ fromEdgeSet {s(x, y)}
        (Gxy.Connected ∧ ∀ v : Fin a ⊕ Fin b, (Gxy.induce {w | w ≠ v}).Connected) →
        ∀ k : ℕ, 1 ≤ k →
          (∀ v : Fin a ⊕ Fin b, v ≠ x → v ≠ y →
            k + 1 ≤ (univ.filter fun w : Fin a ⊕ Fin b => G.Adj v w).card) →
          ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
            ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j
abbrev KB_T : Prop :=
  ∀ (L : ℕ) [NeZero L], 10 ≤ L →
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, x + 2 ∉ S) → (∀ y ∈ T, y + 2 ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      (L < 3 * S.card → L < 3 * T.card → 3 * L ≤ 5 * D.card) ∧
      (2 * L < 5 * S.card → 2 * L < 5 * T.card → 5 * L ≤ 7 * D.card) ∧
      (3 * L < 7 * S.card → 3 * L < 7 * T.card → 3 * L ≤ 4 * D.card) ∧
      (∀ k : ℕ, 3 ≤ k →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        2 * S.card + T.card ≤ L - k + 2 + L / (k - 1))
def p2L {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)
noncomputable def bipE {a b : ℕ} (G : SG (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (univ.filter fun p : Fin a × Fin b =>
    inl p.1 ∈ S ∧ inr p.2 ∈ S ∧ G.Adj (inl p.1) (inr p.2)).card
abbrev T2_T : Prop :=
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min → 3 ≤ a + b →
    ∀ G : SG (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      p2L (univ : Finset (Fin a ⊕ Fin b)) u < D * bipE G univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 4 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        (∀ x y : (K : Set (Fin a ⊕ Fin b)), x ≠ y →
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
        p2L K u < D * bipE G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min →
    ∀ G : SG (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (u : Fin a ⊕ Fin b → ℕ) (K E : Finset (Fin a ⊕ Fin b)),
        E ⊆ K → 3 ≤ (K \ E).card → (∀ v ∈ K, u_min ≤ u v) →
        (∀ v ∈ K, (E.filter (G.Adj v)).card ≤ 1) →
        p2L K u < D * bipE G K →
        p2L (K \ E) (fun v => u v - D) < D * bipE G (K \ E))
abbrev JV_T : Prop :=
  (∀ (m a b : ℕ), 5 ≤ m →
    ∀ G : SG (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ G)) →
      (univ.filter fun p : Fin a × Fin b =>
        G.Adj (inl p.1) (inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))) ∧
  (∀ (m a b : ℕ), 5 ≤ m → m ≤ a → m ≤ b →
    ∀ G : SG (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
      (∀ x : Fin a, (m + 3) / 2 ≤
        (univ.filter fun y : Fin b => G.Adj (inl x) (inr y)).card) →
      (∀ y : Fin b, (m + 3) / 2 ≤
        (univ.filter fun x : Fin a => G.Adj (inl x) (inr y)).card) →
      ∃ k : ℕ, m ≤ k ∧ cG (2 * k) ⊑ G)
lemma connected_of_equiv {V1 V2 : Type*} {G1 : SG V1} {G2 : SG V2}
    (e : V1 ≃ V2) (hadj : ∀ u v, G2.Adj (e u) (e v) → G1.Adj u v)
    (hconn : G2.Connected) : G1.Connected := by
  haveI : Nonempty V1 := ⟨e.symm hconn.nonempty.some⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨P⟩ := hconn.preconnected (e u) (e v)
  have lift : ∀ {a b : V2} (Q : G2.Walk a b), G1.Reachable (e.symm a) (e.symm b) := by
    intro a b Q
    induction Q with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h Q' ih =>
      rename_i a' b' c'
      have h1 : G1.Adj (e.symm a') (e.symm b') := hadj _ _ (by simpa using h)
      exact h1.reachable.trans ih
  have hreach := lift P
  simpa using hreach
abbrev FE_T : Prop :=
  (∀ (L d : ℕ) [NeZero L], 6 ≤ L → 1 ≤ d →
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      (∀ k : ℕ, 2 * d + 3 ≤ k → k < L →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        (d + 3) * (S.card + T.card) ≤ 2 * (L + 2 * d + 3 - k)) ∧
      (∀ k : ℕ, d + 2 ≤ k → k ≤ 2 * d + 2 → k < L →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        (k - d) * S.card + (d + 3) * T.card ≤ 2 * L) ∧
      (d = 1 → (3 : ZMod L) ∉ D → (-(3 : ZMod L)) ∉ D → 5 * (S.card + T.card) ≤ 4 * L) ∧
      (d = 2 → (3 : ZMod L) ∉ D → (4 : ZMod L) ∉ D → (-(3 : ZMod L)) ∉ D → (-(4 : ZMod L)) ∉ D →
        3 * (S.card + T.card) ≤ 2 * L)) ∧
  (∀ (m : ℕ) (_hm : 6 ≤ m),
    let L := m + 1
    ∀ G : SG (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (inr ⟨i.val, by omega⟩)
        (inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (inl ⟨L + i.val, by omega⟩) (inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (inr ⟨L + i.val, by omega⟩)
        (inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cG (2 * m) ⊑ G) →
      2 * (univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (inl p.1) (inr p.2)).card ≤
        if L % 4 = 0 then L * L else if L % 2 = 1 then (L - 1) * (L - 1) else (L - 2) * (L - 2)) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → D ≤ u_min → 2 ≤ a + b →
    ∀ G : SG (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      ((∑ v : Fin a ⊕ Fin b, u v) - (((univ : Finset (Fin a ⊕ Fin b)).image u).max.getD 0)) <
        D * bipE G univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 3 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        ((∑ v ∈ K, u v) - ((K.image u).max.getD 0)) < D * bipE G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card)
def wBH (L d k : ℕ) : ℕ :=
  let b1 := (L - k + 2 + L / (k - 1)) / 3
  if k < L then
    if 2 * d + 3 ≤ k then min b1 ((L + 2 * d + 3 - k) / (d + 3))
    else if d + 2 ≤ k then min b1 ((2 * L) / (k + 3))
    else b1
  else b1
lemma wBH_le_b1 (L d k : ℕ) :
    wBH L d k ≤ (L - k + 2 + L / (k - 1)) / 3 := by
  unfold wBH; split_ifs <;> simp [min_le_left]
lemma wBH_le_h33 (L d k : ℕ) (hd : 1 ≤ d) (hk1 : 2 * d + 3 ≤ k) (hk2 : k + 3 ≤ L) :
    wBH L d k ≤ (L + 5 - k) / 4 := by
  unfold wBH
  rw [if_pos (by omega), if_pos hk1]
  refine le_trans (min_le_right _ _) ?_
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 4)).mpr
  have h1 : (L + 2 * d + 3 - k) / (d + 3) * (d + 3) ≤ L + 2 * d + 3 - k := Nat.div_mul_le_self _ _
  set q := (L + 2 * d + 3 - k) / (d + 3)
  have h2 : 4 * (L + 2 * d + 3 - k) ≤ (d + 3) * (L + 5 - k) := by
    have hL3 : k + 3 ≤ L := hk2
    have hLk : k ≤ L := by omega
    zify [hLk, show k ≤ L + 2 * d + 3 by omega, show k ≤ L + 5 by omega] at hd hL3 ⊢
    nlinarith
  have h3 : 4 * (q * (d + 3)) ≤ (d + 3) * (L + 5 - k) := le_trans (Nat.mul_le_mul_left 4 h1) h2
  have h4 : (d + 3) * (q * 4) ≤ (d + 3) * (L + 5 - k) := by linarith
  exact Nat.le_of_mul_le_mul_left h4 (by omega)
lemma wBH_le_h33_d2 (L d k : ℕ) (hd : 2 ≤ d) (hk1 : 2 * d + 3 ≤ k) (hk2 : k + 4 ≤ L) :
    wBH L d k ≤ (L + 7 - k) / 5 := by
  unfold wBH
  rw [if_pos (by omega), if_pos hk1]
  refine le_trans (min_le_right _ _) ?_
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 5)).mpr
  have h1 : (L + 2 * d + 3 - k) / (d + 3) * (d + 3) ≤ L + 2 * d + 3 - k := Nat.div_mul_le_self _ _
  set q := (L + 2 * d + 3 - k) / (d + 3)
  have h2 : 5 * (L + 2 * d + 3 - k) ≤ (d + 3) * (L + 7 - k) := by
    have hL4 : k + 4 ≤ L := hk2
    have hLk : k ≤ L := by omega
    zify [hLk, show k ≤ L + 2 * d + 3 by omega, show k ≤ L + 7 by omega] at hd hL4 ⊢
    nlinarith
  have h3 : 5 * (q * (d + 3)) ≤ (d + 3) * (L + 7 - k) := le_trans (Nat.mul_le_mul_left 5 h1) h2
  have h4 : (d + 3) * (q * 5) ≤ (d + 3) * (L + 7 - k) := by linarith
  exact Nat.le_of_mul_le_mul_left h4 (by omega)
lemma min_kneser_h33_le_unif2 (L d k : ℕ) (hd : 2 ≤ d) (hk2 : k + 4 ≤ L) :
    min (2 * (L / (d + 3)) + min 2 (L % (d + 3))) (wBH L d k) ≤
      max ((L + 7 - k) / 5) ((4 * L) / (k + 4) + 2) := by
  by_cases h2d : 2 * d + 3 ≤ k
  · exact le_trans (min_le_right _ _) (le_trans (wBH_le_h33_d2 L d k hd h2d hk2) (le_max_left _ _))
  · refine le_trans (min_le_left _ _) (le_trans ?_ (le_max_right _ _))
    have hmin2 : min 2 (L % (d + 3)) ≤ 2 := min_le_left _ _
    have hdiv : 2 * (L / (d + 3)) ≤ (4 * L) / (k + 4) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < k + 4)).mpr
      have h1 : (L / (d + 3)) * (d + 3) ≤ L := Nat.div_mul_le_self L (d + 3)
      have h2 : k + 4 ≤ 2 * (d + 3) := by omega
      have h3 : 2 * (L / (d + 3)) * (k + 4) ≤ 2 * (L / (d + 3)) * (2 * (d + 3)) :=
        Nat.mul_le_mul_left _ h2
      nlinarith
    omega
lemma forb_pf {a b aR bR m d k ℓ : ℕ} (hm : 10 ≤ m) (hd : 1 ≤ d) (hk : 3 ≤ k)
    {B : SG (Fin a ⊕ Fin b)} (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C : CObj B m d)
    {R : SG (Fin aR ⊕ Fin bR)}
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C (fEmb v))
    {x y : Fin aR ⊕ Fin bR}
    (hpaths : ∀ j : ℕ, j < k →
      ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧
        2 ≤ P.length ∧ P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3)) :
    letI : NeZero (m + d) := ⟨by omega⟩
    let Sx := attS C (fEmb x)
    let Sy := attS C (fEmb y)
    let D := (Sx ×ˢ Sy).image (fun p : ZMod (m + d) × ZMod (m + d) => p.1 - p.2)
    ∃ a0 : ZMod (m + d), ∀ t : ℕ, t < k → a0 + (t : ZMod (m + d)) ∉ D := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro Sx Sy D
  have hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v huv; have h1 := hBp _ _ (hfAdj u v huv)
    have hlu := hfS u; have hlv := hfS v
    cases hfu : fEmb u <;> cases hfv : fEmb v
    · rw [hfu, hfv] at h1; simp at h1
    · rw [hfu] at hlu; rw [hfv] at hlv; cases u <;> cases v <;> simp at hlu hlv ⊢
    · rw [hfu] at hlu; rw [hfv] at hlv; cases u <;> cases v <;> simp at hlu hlv ⊢
    · rw [hfu, hfv] at h1; simp at h1
  let mapWalk : ∀ {u v : Fin aR ⊕ Fin bR} (P : R.Walk u v),
      ∃ Q : B.Walk (fEmb u) (fEmb v), (P.IsPath → Q.IsPath) ∧ Q.length = P.length ∧
        ∀ z ∈ Q.support, ¬ inC C z := by
    intro u v P
    let hom : R →g B := ⟨fEmb, fun h => hfAdj _ _ h⟩
    refine ⟨P.map hom, fun hP => ?_, Walk.length_map hom P, ?_⟩
    · rw [Walk.isPath_def, Walk.support_map]
      exact hP.support_nodup.map fEmb.injective
    · intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz; exact hfDC w
  obtain ⟨P0, _, hP0l, _, _⟩ := hpaths 0 (by omega)
  have hpar0' := bip_walk_parity hRb P0
  by_cases hsame : x.isLeft = y.isLeft
  · have hℓ_even : ℓ % 2 = 0 := by have := hpar0'.mpr hsame; omega
    let q0 := ℓ / 2
    have hq0_ge : 1 ≤ q0 := by
      obtain ⟨P0', _, h0l, h0ge, _⟩ := hpaths 0 (by omega); omega
    have hq_hi : q0 + (k - 1) ≤ m - 2 := by
      obtain ⟨Pk, _, hkl, _, hkle⟩ := hpaths (k - 1) (by omega)
      simp only [hsame, ↓reduceIte] at hkle; omega
    let a0 : ℕ := m - 1 - (q0 + (k - 1))
    refine ⟨(a0 : ZMod L), fun t ht hmem => ?_⟩
    obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
    rw [mem_product] at hsr
    let j := (k - 1) - t
    obtain ⟨Pj, hPjp, hPjl, _, _⟩ := hpaths j (by omega)
    obtain ⟨Qj, hQjp, hQjl, hQjdisj⟩ := mapWalk Pj
    have hsame_f : ((fEmb x).isLeft ∧ (fEmb y).isLeft) ∨ ((fEmb x).isRight ∧ (fEmb y).isRight) := by
      have hlu := hfS x; have hlv := hfS y
      cases hfx : fEmb x <;> cases hfy : fEmb y
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [hfx] at hlu; rw [hfy] at hlv; cases hx : x <;> cases hy : y <;> simp [hx, hy] at hsame hlu hlv
      · rw [hfx] at hlu; rw [hfy] at hlv; cases hx : x <;> cases hy : y <;> simp [hx, hy] at hsame hlu hlv
      · exact Or.inr ⟨rfl, rfl⟩
    have hdiff_val : (s - r).val = m - 1 - (q0 + j) := by
      rw [hsreq]
      have hcast : ((a0 : ZMod L) + (t : ZMod L)) = ((a0 + t : ℕ) : ZMod L) := by push_cast; rfl
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    exact hN2m (c2m_s (by omega) hd (by omega) (by omega) C hsame_f Qj (hQjp hPjp)
      (by omega) hQjdisj s hsr.1 r hsr.2 hdiff_val)
  · have hℓ_odd : ℓ % 2 = 1 := by
      have : ¬ (P0.length % 2 = 0) := fun h => hsame (hpar0'.mp h)
      omega
    let q0 := ℓ / 2
    have hq_hi : q0 + (k - 1) ≤ m - 2 := by
      obtain ⟨Pk, _, hkl, _, hkle⟩ := hpaths (k - 1) (by omega)
      simp only [hsame, ↓reduceIte] at hkle; omega
    cases hx : x with
    | inl ux =>
      cases hy : y with
      | inl uy => simp [hx, hy] at hsame
      | inr wy =>
        have hfx : (fEmb x).isLeft := by rw [hfS, hx]; rfl
        have hfy : (fEmb y).isRight := by
          have h1 := hfS y
          cases h : fEmb y with
          | inl _ => exfalso; have h2 := h1.mp (by rw [h]; rfl); rw [hy] at h2; cases h2
          | inr _ => rfl
        cases hfx_eq : fEmb x with
        | inr _ => simp [hfx_eq] at hfx
        | inl ux' =>
          cases hfy_eq : fEmb y with
          | inl _ => simp [hfy_eq] at hfy
          | inr wy' =>
            let a0 : ℕ := m - 2 - (q0 + (k - 1))
            refine ⟨(a0 : ZMod L), fun t ht hmem => ?_⟩
            obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
            rw [mem_product] at hsr
            let j := (k - 1) - t
            obtain ⟨Pj, hPjp, hPjl, _, _⟩ := hpaths j (by omega)
            obtain ⟨Qj, hQjp, hQjl, hQjdisj⟩ := mapWalk Pj
            let Qj' : B.Walk (inl ux') (inr wy') := Qj.copy hfx_eq hfy_eq
            have hdiff_val : (s - r).val = m - 2 - (q0 + j) := by
              rw [hsreq]
              have hcast : ((a0 : ZMod L) + (t : ZMod L)) = ((a0 + t : ℕ) : ZMod L) := by push_cast; rfl
              rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
            have hs_in : s ∈ attS C (inl ux') := by rw [← hfx_eq]; exact hsr.1
            have hr_in : r ∈ attS C (inr wy') := by rw [← hfy_eq]; exact hsr.2
            exact hN2m (c2m_o (by omega) hd (by omega) C Qj'
              (by simpa [Qj'] using hQjp hPjp) (by simp [Qj', hQjl, hPjl]; omega)
              (fun z hz => hQjdisj z (by simpa [Qj'] using hz)) s hs_in r hr_in hdiff_val)
    | inr wx =>
      cases hy : y with
      | inr wy => simp [hx, hy] at hsame
      | inl uy =>
        have hfy : (fEmb y).isLeft := by rw [hfS, hy]; rfl
        have hfx : (fEmb x).isRight := by
          have h1 := hfS x
          cases h : fEmb x with
          | inl _ => exfalso; have h2 := h1.mp (by rw [h]; rfl); rw [hx] at h2; cases h2
          | inr _ => rfl
        cases hfy_eq : fEmb y with
        | inr _ => simp [hfy_eq] at hfy
        | inl uy' =>
          cases hfx_eq : fEmb x with
          | inl _ => simp [hfx_eq] at hfx
          | inr wx' =>
            let b_hi : ℕ := m - 2 - q0
            refine ⟨-((b_hi : ℕ) : ZMod L), fun t ht hmem => ?_⟩
            obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
            rw [mem_product] at hsr
            obtain ⟨Pt, hPtp, hPtl, _, _⟩ := hpaths t ht
            obtain ⟨Qt, hQtp, hQtl, hQtdisj⟩ := mapWalk Pt
            let Qt' : B.Walk (inl uy') (inr wx') := (Qt.reverse).copy hfy_eq hfx_eq
            have hdiff_val : (r - s).val = m - 2 - (q0 + t) := by
              have hrs : r - s = -((s - r)) := by abel
              rw [hrs, hsreq]
              have hneg : -(-((b_hi : ℕ) : ZMod L) + (t : ZMod L)) = (((b_hi - t : ℕ) : ZMod L)) := by
                have hle : t ≤ b_hi := by omega
                rw [Nat.cast_sub hle]; abel
              rw [hneg, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
            have hr_in : r ∈ attS C (inl uy') := by rw [← hfy_eq]; exact hsr.2
            have hs_in : s ∈ attS C (inr wx') := by rw [← hfx_eq]; exact hsr.1
            exact hN2m (c2m_o (by omega) hd (by omega) C Qt'
              (by simpa [Qt'] using Walk.IsPath.reverse (hQtp hPtp))
              (by simp [Qt', hQtl, hPtl]; omega)
              (fun z hz => hQtdisj z (by
                have : z ∈ Qt.reverse.support := by simpa [Qt'] using hz
                rwa [Walk.support_reverse, List.mem_reverse] at this))
              r hr_in s hs_in hdiff_val)
lemma wBH_contra_of_path_family {a b aR bR m d k ℓ : ℕ} (hm : 10 ≤ m) (hd : 1 ≤ d) (hk : 3 ≤ k)
    (hKn : KB_T) (hFE : FE_T)
    {B : SG (Fin a ⊕ Fin b)} (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C : CObj B m d)
    {R : SG (Fin aR ⊕ Fin bR)}
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C (fEmb v))
    (hNMC : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C z ∨ z = fEmb v}))
    {x y : Fin aR ⊕ Fin bR}
    (hpaths : ∀ j : ℕ, j < k →
      ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧
        2 ≤ P.length ∧ P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3))
    (hwx : letI : NeZero (m + d) := ⟨by omega⟩; wBH (m + d) d k < (attS C (fEmb x)).card)
    (hwy : letI : NeZero (m + d) := ⟨by omega⟩; wBH (m + d) d k < (attS C (fEmb y)).card) :
    False := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  let Sx := attS C (fEmb x)
  let Sy := attS C (fEmb y)
  have hSx : Sx.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hwx; exact Nat.not_lt_zero _ hwx)
  have hSy : Sy.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hwy; exact Nat.not_lt_zero _ hwy)
  have hforb := forb_pf hm hd hk hBp hN2m C fEmb hfS hfAdj hfDC hpaths
  have hSx_step : ∀ s ∈ Sx, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → s + (t : ZMod L) ∉ Sx := by
    intro s hs t ht1 ht2
    have h1 := attS_forb_step (by omega) hd C (fEmb x) (hfDC x) (hNMC x) s hs t ht1 ht2
    have heq : s + (t : ZMod L) = (((s.val + t) % L : ℕ) : ZMod L) := by
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
    rwa [heq]
  have hSy_step : ∀ s ∈ Sy, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → s + (t : ZMod L) ∉ Sy := by
    intro s hs t ht1 ht2
    have h1 := attS_forb_step (by omega) hd C (fEmb y) (hfDC y) (hNMC y) s hs t ht1 ht2
    have heq : s + (t : ZMod L) = (((s.val + t) % L : ℕ) : ZMod L) := by
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
    rwa [heq]
  have hSx2 : ∀ s ∈ Sx, s + (2 : ZMod L) ∉ Sx :=
    attS_forb2 (by omega) hd C (fEmb x) (hfDC x) (hNMC x)
  have hSy2 : ∀ s ∈ Sy, s + (2 : ZMod L) ∉ Sy :=
    attS_forb2 (by omega) hd C (fEmb y) (hfDC y) (hNMC y)
  have hK1 : 2 * Sx.card + Sy.card ≤ L - k + 2 + L / (k - 1) :=
    (hKn L (by omega) Sx Sy hSx hSy hSx2 hSy2).2.2.2 k hk hforb
  have hK2 : 2 * Sy.card + Sx.card ≤ L - k + 2 + L / (k - 1) := by
    have hpaths' : ∀ j : ℕ, j < k →
        ∃ P : R.Walk y x, P.IsPath ∧ P.length = ℓ + 2 * j ∧
          2 ≤ P.length ∧ P.length ≤ (if y.isLeft = x.isLeft then 2 * m - 4 else 2 * m - 3) := by
      intro j hj; obtain ⟨P, hPp, hPl, h2, hle⟩ := hpaths j hj
      refine ⟨P.reverse, hPp.reverse, by simp [hPl], by simp [h2], ?_⟩
      simp only [Walk.length_reverse]
      by_cases h : x.isLeft = y.isLeft
      · rw [if_pos h] at hle; rw [if_pos h.symm]; exact hle
      · rw [if_neg h] at hle; rw [if_neg (Ne.symm h)]; exact hle
    have hforb' := forb_pf hm hd hk hBp hN2m C fEmb hfS hfAdj hfDC hpaths'
    exact (hKn L (by omega) Sy Sx hSy hSx hSy2 hSx2).2.2.2 k hk hforb'
  have hb1 : (L - k + 2 + L / (k - 1)) / 3 < Sx.card ∧ (L - k + 2 + L / (k - 1)) / 3 < Sy.card → False := by
    rintro ⟨h1, h2⟩; omega
  have hfe := hFE.1 L d (by omega) hd Sx Sy hSx hSy hSx_step hSy_step
  unfold wBH at hwx hwy
  split_ifs at hwx hwy with hkL h2d hd2
  · dsimp only at hwx hwy
    rcases min_choice ((L - k + 2 + L / (k - 1)) / 3) ((L + 2 * d + 3 - k) / (d + 3)) with hm' | hm'
    · rw [hm'] at hwx hwy; exact hb1 ⟨hwx, hwy⟩
    · rw [hm'] at hwx hwy
      have hH := hfe.1 k h2d hkL hforb
      have h1 : L + 2 * d + 3 - k < (d + 3) * Sx.card := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d + 3)).mp hwx; nlinarith
      have h2 : L + 2 * d + 3 - k < (d + 3) * Sy.card := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d + 3)).mp hwy; nlinarith
      nlinarith
  · dsimp only at hwx hwy
    rcases min_choice ((L - k + 2 + L / (k - 1)) / 3) ((2 * L) / (k + 3)) with hm' | hm'
    · rw [hm'] at hwx hwy; exact hb1 ⟨hwx, hwy⟩
    · rw [hm'] at hwx hwy
      have hH := hfe.2.1 k hd2 (by omega) hkL hforb
      have h1 : 2 * L < (k + 3) * Sx.card := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 3)).mp hwx; nlinarith
      have h2 : 2 * L < (k + 3) * Sy.card := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 3)).mp hwy; nlinarith
      have hmin_gt : 2 * L < (k + 3) * min Sx.card Sy.card := by
        rcases min_choice Sx.card Sy.card with h | h <;> rw [h] <;> assumption
      have hsum_ge : (k + 3) * min Sx.card Sy.card ≤ (k - d) * Sx.card + (d + 3) * Sy.card := by
        have hmin1 := Nat.mul_le_mul_left (k - d) (min_le_left Sx.card Sy.card)
        have hmin2 := Nat.mul_le_mul_left (d + 3) (min_le_right Sx.card Sy.card)
        have hadd : (k - d) + (d + 3) = k + 3 := by omega
        calc (k + 3) * min Sx.card Sy.card = ((k - d) + (d + 3)) * min Sx.card Sy.card := by rw [hadd]
          _ = (k - d) * min Sx.card Sy.card + (d + 3) * min Sx.card Sy.card := Nat.add_mul _ _ _
          _ ≤ (k - d) * Sx.card + (d + 3) * Sy.card := Nat.add_le_add hmin1 hmin2
      omega
  · dsimp only at hwx hwy; exact hb1 ⟨hwx, hwy⟩
  · dsimp only at hwx hwy; exact hb1 ⟨hwx, hwy⟩
lemma reex {aR bR D u_new : ℕ} (hD : 1 ≤ D) (hu2D : 2 * D ≤ u_new)
    (hT2 : T2_T)
    {R : SG (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (S : Finset (Fin aR ⊕ Fin bR)) (u : Fin aR ⊕ Fin bR → ℕ)
    (hS3 : 3 ≤ S.card) (humin : ∀ v ∈ S, u_new ≤ u v)
    (hphi : p2L S u < D * bipE R S) :
    ∃ K' : Finset (Fin aR ⊕ Fin bR),
      K' ⊆ S ∧ 4 ≤ K'.card ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      p2L K' u < D * bipE R K' ∧
      ∀ v ∈ K', u_new < D * (K'.filter (R.Adj v)).card := by
  obtain ⟨e, heL, heR, _⟩ := reindex_bip_finset R hRb S
  let a1 := (univ.filter fun u : Fin aR => inl u ∈ S).card
  let b1 := (univ.filter fun v : Fin bR => inr v ∈ S).card
  have hab1 : 3 ≤ a1 + b1 := by
    have := Fintype.card_congr e; simp [Fintype.card_sum, Fintype.card_coe] at this; omega
  let G1 : SG (Fin a1 ⊕ Fin b1) :=
    { Adj := fun x y => R.Adj (e x).val (e y).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hG1_bip : ∀ x y, G1.Adj x y → (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft) := by
    intro x y h; have hb := hRb _ _ h
    cases x with
    | inl i =>
      have hi := heL i
      cases y with
      | inl j => have hj := heL j; cases hu : (e (inl i)).val <;> cases hv : (e (inl j)).val <;> simp [hu, hv] at hi hj hb
      | inr j => exact Or.inl ⟨rfl, rfl⟩
    | inr i =>
      have hi := heR i
      cases y with
      | inl j => exact Or.inr ⟨rfl, rfl⟩
      | inr j => have hj := heR j; cases hu : (e (inr i)).val <;> cases hv : (e (inr j)).val <;> simp [hu, hv] at hi hj hb
  let fL : Fin a1 → Fin aR := fun i => match h : (e (inl i)).val with
    | inl x => x
    | inr _ => False.elim (by have := heL i; rw [h] at this; simp at this)
  let fR : Fin b1 → Fin bR := fun j => match h : (e (inr j)).val with
    | inr y => y
    | inl _ => False.elim (by have := heR j; rw [h] at this; simp at this)
  have hfL_eq : ∀ i : Fin a1, (e (inl i)).val = inl (fL i) := by
    intro i; dsimp only [fL]; split
    · rename_i x hx; exact hx
    · rename_i y hy; exact False.elim (by have := heL i; rw [hy] at this; simp at this)
  have hfR_eq : ∀ j : Fin b1, (e (inr j)).val = inr (fR j) := by
    intro j; dsimp only [fR]; split
    · rename_i y hy; exact hy
    · rename_i x hx; exact False.elim (by have := heR j; rw [hx] at this; simp at this)
  have hfL_inj : Function.Injective fL := fun i1 i2 h =>
    inl.inj (e.injective (Subtype.ext (by rw [hfL_eq i1, hfL_eq i2, h])))
  have hfR_inj : Function.Injective fR := fun j1 j2 h =>
    inr.inj (e.injective (Subtype.ext (by rw [hfR_eq j1, hfR_eq j2, h])))
  let u1 : Fin a1 ⊕ Fin b1 → ℕ := fun z => u (e z).val
  have hu1_min : ∀ z, u_new ≤ u1 z := fun z => humin (e z).val (e z).property
  have hphi_eq : p2L (univ : Finset (Fin a1 ⊕ Fin b1)) u1 = p2L S u := by
    unfold p2L
    have hsum : ∑ z : Fin a1 ⊕ Fin b1, u1 z = ∑ v ∈ S, u v :=
      Finset.sum_bij (fun z _ => (e z).val) (fun z _ => (e z).property)
        (fun _ _ _ _ h => e.injective (Subtype.ext h))
        (fun v hv => ⟨e.symm ⟨v, hv⟩, mem_univ _, by simp⟩) (fun _ _ => rfl)
    have himg : ((univ : Finset (Fin a1 ⊕ Fin b1)).offDiag.image (fun p => u1 p.1 + u1 p.2)) =
        (S.offDiag.image (fun p => u p.1 + u p.2)) := by
      ext m0; simp only [mem_image, mem_offDiag, mem_univ, true_and]
      constructor
      · rintro ⟨⟨z1, z2⟩, hne, rfl⟩
        exact ⟨((e z1).val, (e z2).val), ⟨(e z1).property, (e z2).property,
          fun h => hne (e.injective (Subtype.ext h))⟩, rfl⟩
      · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
        exact ⟨(e.symm ⟨v1, hv1⟩, e.symm ⟨v2, hv2⟩),
          fun h => hne (congrArg Subtype.val (e.symm.injective h)), by simp [u1]⟩
    rw [hsum, himg]
  have hedges_eq : bipE G1 univ = bipE R S := by
    unfold bipE
    refine card_bij (fun p _ => (fL p.1, fR p.2)) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨(hfL_eq p.1) ▸ (e (inl p.1)).property, (hfR_eq p.2) ▸ (e (inr p.2)).property,
        by simpa [G1, hfL_eq p.1, hfR_eq p.2] using hp⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (hfL_inj (congrArg Prod.fst heq)) (hfR_inj (congrArg Prod.snd heq))
    · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
      let q1 := e.symm ⟨inl q.1, hq.1⟩; let q2 := e.symm ⟨inr q.2, hq.2.1⟩
      have hq1L : q1.isLeft := by
        cases h : q1 with | inl _ => rfl | inr j => have := heR j; rw [← h] at this; simp [q1] at this
      have hq2R : q2.isRight := by
        cases h : q2 with | inr _ => rfl | inl i => have := heL i; rw [← h] at this; simp [q2] at this
      cases h1 : q1 with
      | inr _ => simp [h1] at hq1L
      | inl i =>
        cases h2 : q2 with
        | inl _ => simp [h2] at hq2R
        | inr j =>
          have hi_val : (e (inl i)).val = inl q.1 := by rw [← h1]; simp [q1]
          have hj_val : (e (inr j)).val = inr q.2 := by rw [← h2]; simp [q2]
          have hfLi : fL i = q.1 := inl.inj ((hfL_eq i).symm.trans hi_val)
          have hfRj : fR j = q.2 := inr.inj ((hfR_eq j).symm.trans hj_val)
          refine ⟨(i, j), ?_, Prod.ext hfLi hfRj⟩
          simp only [mem_filter, mem_univ, true_and, G1, hi_val, hj_val]; exact hq.2.2
  obtain ⟨K2, h2_4, h2_c, h2_2c, h2_3c, h2p, h2d⟩ :=
    hT2.1 D a1 b1 u_new hD hu2D hab1 G1 hG1_bip u1 hu1_min (by rw [hphi_eq, hedges_eq]; exact hphi)
  let K' : Finset (Fin aR ⊕ Fin bR) := K2.image (fun z => (e z).val)
  have hK'sub : K' ⊆ S := by intro v hv; obtain ⟨z, _, rfl⟩ := mem_image.mp hv; exact (e z).property
  have hK'card : K'.card = K2.card := card_image_of_injective _ (fun _ _ h => e.injective (Subtype.ext h))
  let eK' : (K' : Set (Fin aR ⊕ Fin bR)) ≃ (K2 : Set (Fin a1 ⊕ Fin b1)) :=
    { toFun := fun ⟨v, hv⟩ => ⟨e.symm ⟨v, hK'sub hv⟩, by
        obtain ⟨z, hz1, hz2⟩ := mem_image.mp hv
        have : e.symm ⟨v, hK'sub hv⟩ = z := e.injective (Subtype.ext (by simpa using hz2.symm))
        rwa [this]⟩
      invFun := fun ⟨z, hz⟩ => ⟨(e z).val, mem_image_of_mem _ hz⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext (by simp)
      right_inv := fun ⟨_, _⟩ => Subtype.ext (by simp) }
  have heK'_val : ∀ x : (K' : Set (Fin aR ⊕ Fin bR)), (e (eK' x).val).val = x.val := fun ⟨_, _⟩ => by simp [eK']
  refine ⟨K', hK'sub, by omega,
    connected_of_equiv eK' (fun x y h => by
      change R.Adj (e (eK' x).val).val (e (eK' y).val).val at h
      rwa [heK'_val x, heK'_val y] at h) h2_c,
    fun x => by
      let ev2 : {z : (K' : Set (Fin aR ⊕ Fin bR)) // z ≠ x} ≃
          {z : (K2 : Set (Fin a1 ⊕ Fin b1)) // z ≠ eK' x} :=
        { toFun := fun ⟨z, hz⟩ => ⟨eK' z, fun h => hz (eK'.injective h)⟩
          invFun := fun ⟨z, hz⟩ => ⟨eK'.symm z, fun h => hz (by rw [← h, eK'.apply_symm_apply])⟩
          left_inv := fun ⟨z, _⟩ => Subtype.ext (eK'.symm_apply_apply z)
          right_inv := fun ⟨z, _⟩ => Subtype.ext (eK'.apply_symm_apply z) }
      exact connected_of_equiv ev2 (fun p q h => by
        change R.Adj (e (eK' p.val).val).val (e (eK' q.val).val).val at h
        rwa [heK'_val p.val, heK'_val q.val] at h) (h2_2c (eK' x)),
    fun x y hxy => by
      let ev3 : {z : (K' : Set (Fin aR ⊕ Fin bR)) // z ≠ x ∧ z ≠ y} ≃
          {z : (K2 : Set (Fin a1 ⊕ Fin b1)) // z ≠ eK' x ∧ z ≠ eK' y} :=
        { toFun := fun w => ⟨eK' w.val, ⟨fun h => w.property.1 (eK'.injective h), fun h => w.property.2 (eK'.injective h)⟩⟩
          invFun := fun w => ⟨eK'.symm w.val, ⟨fun h => w.property.1 (by have h' := congrArg eK' h; rwa [eK'.apply_symm_apply] at h'),
            fun h => w.property.2 (by have h' := congrArg eK' h; rwa [eK'.apply_symm_apply] at h')⟩⟩
          left_inv := fun w => Subtype.ext (eK'.symm_apply_apply w.val)
          right_inv := fun w => Subtype.ext (eK'.apply_symm_apply w.val) }
      exact connected_of_equiv ev3 (fun p q h => by
        change R.Adj (e (eK' p.val).val).val (e (eK' q.val).val).val at h
        rwa [heK'_val p.val, heK'_val q.val] at h) (h2_3c (eK' x) (eK' y) (fun h => hxy (eK'.injective h))),
    ?_, ?_⟩
  · have hphi_eq' : p2L K' u = p2L K2 u1 := by
      unfold p2L
      have hsum : ∑ v ∈ K', u v = ∑ z ∈ K2, u1 z :=
        Finset.sum_image (fun _ _ _ _ h => e.injective (Subtype.ext h))
      have himg : (K'.offDiag.image (fun p => u p.1 + u p.2)) =
          (K2.offDiag.image (fun p => u1 p.1 + u1 p.2)) := by
        ext m0; simp only [mem_image, mem_offDiag]
        constructor
        · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
          obtain ⟨z1, hz1, rfl⟩ := mem_image.mp hv1
          obtain ⟨z2, hz2, rfl⟩ := mem_image.mp hv2
          exact ⟨(z1, z2), ⟨hz1, hz2, fun h => hne (congrArg (fun q => (e q).val) h)⟩, rfl⟩
        · rintro ⟨⟨z1, z2⟩, ⟨hz1, hz2, hne⟩, rfl⟩
          exact ⟨((e z1).val, (e z2).val), ⟨mem_image_of_mem _ hz1,
            mem_image_of_mem _ hz2, fun h => hne (e.injective (Subtype.ext h))⟩, rfl⟩
      rw [hsum, himg]
    have hedges_eq' : bipE R K' = bipE G1 K2 := by
      unfold bipE; symm
      refine card_bij (fun p _ => (fL p.1, fR p.2)) ?_ ?_ ?_
      · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨(hfL_eq p.1) ▸ mem_image_of_mem _ hp.1, (hfR_eq p.2) ▸ mem_image_of_mem _ hp.2.1,
          by simpa [G1, hfL_eq p.1, hfR_eq p.2] using hp.2.2⟩
      · intro p1 _ p2 _ heq; exact Prod.ext (hfL_inj (congrArg Prod.fst heq)) (hfR_inj (congrArg Prod.snd heq))
      · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
        obtain ⟨z1, hz1, hz1_eq⟩ := mem_image.mp hq.1
        obtain ⟨z2, hz2, hz2_eq⟩ := mem_image.mp hq.2.1
        cases z1 with
        | inr j => have := heR j; rw [hz1_eq] at this; simp at this
        | inl i =>
          cases z2 with
          | inl i' => have := heL i'; rw [hz2_eq] at this; simp at this
          | inr j =>
            have hfLi : fL i = q.1 := inl.inj ((hfL_eq i).symm.trans hz1_eq)
            have hfRj : fR j = q.2 := inr.inj ((hfR_eq j).symm.trans hz2_eq)
            refine ⟨(i, j), ?_, Prod.ext hfLi hfRj⟩
            simp only [mem_filter, mem_univ, true_and, G1, hz1_eq, hz2_eq]
            exact ⟨hz1, hz2, hq.2.2⟩
    rw [hphi_eq', hedges_eq']; exact h2p
  · intro v hv; obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
    have hd2 := h2d z hz
    have hcard_eq : (K'.filter (R.Adj (e z).val)).card = (K2.filter (G1.Adj z)).card := by
      symm; refine card_bij (fun w _ => (e w).val) ?_ (fun _ _ _ _ h => e.injective (Subtype.ext h)) ?_
      · intro w hw; exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hw).1,
          (mem_filter.mp hw).2⟩
      · intro w hw; obtain ⟨w1, hw1, rfl⟩ := mem_image.mp (mem_filter.mp hw).1
        exact ⟨w1, mem_filter.mpr ⟨hw1, (mem_filter.mp hw).2⟩, rfl⟩
    rw [hcard_eq]; exact hd2
lemma sc_step {a b aR bR m d D u_min : ℕ}
    (hm : 10 ≤ m) (hd : 1 ≤ d) (hD : 1 ≤ D) (hu_lo : 4 * D ≤ u_min)
    (hBG : BG_T) (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T)
    {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C : CObj B m d)
    {R : SG (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k' : ℕ, m ≤ k' → ¬ (cG (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C (fEmb v))
    (hNMC : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C z ∨ z = fEmb v}))
    (K : Finset (Fin aR ⊕ Fin bR)) (u : Fin aR ⊕ Fin bR → ℕ)
    (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hK3c : ∀ x y : (K : Set (Fin aR ⊕ Fin bR)), x ≠ y →
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected)
    (hKum : ∀ v ∈ K, u_min ≤ u v)
    (hKph : p2L K u < D * bipE R K)
    (hKdg : ∀ v ∈ K, u_min < D * (K.filter (R.Adj v)).card) :
    letI : NeZero (m + d) := ⟨by omega⟩
    let δ := u_min / D + 1
    let k := δ - 2
    ∃ K' : Finset (Fin aR ⊕ Fin bR),
      K' ⊆ K ∧ 4 ≤ K'.card ∧
      (∀ v ∈ K', (attS C (fEmb v)).card ≤ wBH (m + d) d k) ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      p2L K' (fun v => u v - D) < D * bipE R K' ∧
      ∀ v ∈ K', u_min - D < D * (K'.filter (R.Adj v)).card := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  let δ := u_min / D + 1
  let k := δ - 2
  let wB := wBH L d k
  have hδ5 : 5 ≤ δ := by
    have : 4 ≤ u_min / D := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
    omega
  have hk3 : 3 ≤ k := by omega
  have hdeg_δ : ∀ v ∈ K, δ ≤ (K.filter (R.Adj v)).card := by
    intro v hv
    have h1 := hKdg v hv
    have h2 : u_min / D < (K.filter (R.Adj v)).card :=
      Nat.div_lt_of_lt_mul h1
    omega
  let E : Finset (Fin aR ⊕ Fin bR) := K.filter fun v => wB < (attS C (fEmb v)).card
  have hEK : E ⊆ K := filter_subset _ _
  have hdist1 : ∀ x ∈ E, ∀ y ∈ E, ¬ R.Adj x y := by
    intro x hx y hy hxy
    have hxK : x ∈ K := hEK hx; have hyK : y ∈ K := hEK hy
    have hwx : wB < (attS C (fEmb x)).card := (mem_filter.mp hx).2
    have hwy : wB < (attS C (fEmb y)).card := (mem_filter.mp hy).2
    obtain ⟨e, heL, heR, heSide⟩ := reindex_bip_finset R hRb K
    let aK := (univ.filter fun u : Fin aR => inl u ∈ K).card
    let bK := (univ.filter fun v : Fin bR => inr v ∈ K).card
    have habK : 3 ≤ aK + bK := by
      have hcard : aK + bK = K.card := by
        have := Fintype.card_congr e; simp [Fintype.card_sum, Fintype.card_coe] at this; exact this
      omega
    let x' := e.symm ⟨x, hxK⟩; let y' := e.symm ⟨y, hyK⟩
    have hxy' : x' ≠ y' := fun h => hxy.ne (congrArg Subtype.val (e.symm.injective h))
    let G1 : SG (Fin aK ⊕ Fin bK) :=
      { Adj := fun u v => R.Adj (e u).val (e v).val ∧ s(u, v) ≠ s(x', y')
        symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun u ⟨h1, _⟩ => h1.ne rfl⟩ }
    have hG1_bip : ∀ u v, G1.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
      intro u v ⟨h1, _⟩; have hb := hRb _ _ h1
      cases u with
      | inl i =>
        have hi := heL i
        cases v with
        | inl j => have hj := heL j; cases hu : (e (inl i)).val <;> cases hv : (e (inl j)).val <;> simp [hu, hv] at hi hj hb
        | inr j => exact Or.inl ⟨rfl, rfl⟩
      | inr i =>
        have hi := heR i
        cases v with
        | inl j => exact Or.inr ⟨rfl, rfl⟩
        | inr j => have hj := heR j; cases hu : (e (inr i)).val <;> cases hv : (e (inr j)).val <;> simp [hu, hv] at hi hj hb
    have hG1_notxy : ¬ G1.Adj x' y' := fun ⟨_, h⟩ => h rfl
    have hG1xy_adj : ∀ u v, (G1 ⊔ fromEdgeSet {s(x', y')}).Adj u v ↔
        R.Adj (e u).val (e v).val := by
      intro u v; simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, G1]
      constructor
      · rintro (⟨h1, _⟩ | ⟨heq, _⟩)
        · exact h1
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [x', y'] using hxy
          · simpa [x', y'] using hxy.symm
      · intro h1
        by_cases heq : s(u, v) = s(x', y')
        · exact Or.inr ⟨heq, fun h => h1.ne (congrArg (fun z => (e z).val) h)⟩
        · exact Or.inl ⟨h1, heq⟩
    have hG1xy_conn : (G1 ⊔ fromEdgeSet {s(x', y')}).Connected :=
      connected_of_equiv e (fun u v h => (hG1xy_adj u v).mpr h) hKc
    have hG1xy_2conn : ∀ v : Fin aK ⊕ Fin bK,
        ((G1 ⊔ fromEdgeSet {s(x', y')}).induce {w | w ≠ v}).Connected := by
      intro v
      let ev : {w : Fin aK ⊕ Fin bK // w ≠ v} ≃ {z : (K : Set (Fin aR ⊕ Fin bR)) // z ≠ e v} :=
        { toFun := fun ⟨w, hw⟩ => ⟨e w, fun h => hw (e.injective h)⟩
          invFun := fun ⟨z, hz⟩ => ⟨e.symm z, fun h => hz (by rw [← h, e.apply_symm_apply])⟩
          left_inv := fun ⟨w, _⟩ => Subtype.ext (e.symm_apply_apply w)
          right_inv := fun ⟨z, _⟩ => Subtype.ext (e.apply_symm_apply z) }
      exact connected_of_equiv ev (fun u w h => (hG1xy_adj u.val w.val).mpr h) (hK2c (e v))
    have hG1_deg : ∀ v : Fin aK ⊕ Fin bK, v ≠ x' → v ≠ y' →
        k + 1 ≤ (univ.filter fun w : Fin aK ⊕ Fin bK => G1.Adj v w).card := by
      intro v hvx hvy
      have hdegv := hdeg_δ (e v).val (e v).property
      have heq : (univ.filter fun w : Fin aK ⊕ Fin bK => G1.Adj v w).card =
          (K.filter (R.Adj (e v).val)).card := by
        refine card_bij (fun w _ => (e w).val) ?_ ?_ ?_
        · intro w hw; exact mem_filter.mpr ⟨(e w).property, (mem_filter.mp hw).2.1⟩
        · intro w1 _ w2 _ h; exact e.injective (Subtype.ext h)
        · intro z hz
          have hzK := (mem_filter.mp hz).1; have hadj := (mem_filter.mp hz).2
          refine ⟨e.symm ⟨z, hzK⟩, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by simp⟩
          · simpa using hadj
          · intro hpair
            rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hvx h1
            · exact hvy h1
      omega
    obtain ⟨ℓ, hℓ2, hP_ex⟩ := hBG aK bK habK G1 hG1_bip x' y' hxy' hG1_notxy
      ⟨hG1xy_conn, hG1xy_2conn⟩ k (by omega) (fun v hvx hvy => by convert hG1_deg v hvx hvy)
    have hpaths : ∀ j : ℕ, j < k →
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧
          2 ≤ P.length ∧ P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3) := by
      intro j hj
      obtain ⟨P, hPp, hPl⟩ := hP_ex j hj
      let hom : G1 →g R := ⟨fun z => (e z).val, fun h => h.1⟩
      let Q : R.Walk x y := (P.map hom).copy (by simp [hom, x']) (by simp [hom, y'])
      have hQp : Q.IsPath := by
        have h1 : (P.map hom).IsPath := by
          rw [Walk.isPath_def, Walk.support_map]
          exact hPp.support_nodup.map (fun u v h => e.injective (Subtype.ext h))
        simpa [Q] using h1
      have hQl : Q.length = ℓ + 2 * j := by simp [Q, hPl]
      have hnot_same : ¬ (x.isLeft = y.isLeft) := by
        have hb := hRb _ _ hxy; cases x <;> cases y <;> simp at hb ⊢
      have hodd : Q.length % 2 = 1 := by
        have hpar := bip_walk_parity hRb Q
        have : ¬ (Q.length % 2 = 0) := fun h => hnot_same (hpar.mp h)
        omega
      have hle : Q.length ≤ 2 * m - 3 := by
        by_contra hgt
        have hq_ge : m ≤ Q.length / 2 + 1 := by omega
        exact hRf (Q.length / 2 + 1) hq_ge (cycle_of_path_and_edge hxy Q hQp (by omega) (by omega))
      refine ⟨Q, hQp, hQl, by omega, ?_⟩
      simp only [hnot_same, ↓reduceIte]; exact hle
    exact wBH_contra_of_path_family hm hd hk3 hKn hFE hBp hN2m C fEmb hfS hfAdj hfDC
      hNMC hpaths hwx hwy
  have hdist2 : ∀ z ∈ K, ∀ x ∈ E, ∀ y ∈ E, x ≠ y → R.Adj z x → R.Adj z y → False := by
    intro z hz x hx y hy hxy hzx hzy
    have hxK : x ∈ K := hEK hx; have hyK : y ∈ K := hEK hy
    have hxz : x ≠ z := hzx.ne.symm; have hyz : y ≠ z := hzy.ne.symm
    have hnot_adj : ¬ R.Adj x y := hdist1 x hx y hy
    have hwx : wB < (attS C (fEmb x)).card := (mem_filter.mp hx).2
    have hwy : wB < (attS C (fEmb y)).card := (mem_filter.mp hy).2
    let Kz := K.erase z
    have hxKz : x ∈ Kz := mem_erase.mpr ⟨hxz, hxK⟩
    have hyKz : y ∈ Kz := mem_erase.mpr ⟨hyz, hyK⟩
    obtain ⟨e, heL, heR, heSide⟩ := reindex_bip_finset R hRb Kz
    let aKz := (univ.filter fun u : Fin aR => inl u ∈ Kz).card
    let bKz := (univ.filter fun v : Fin bR => inr v ∈ Kz).card
    have habKz : 3 ≤ aKz + bKz := by
      have hcard : aKz + bKz = Kz.card := by
        have := Fintype.card_congr e; simp [Fintype.card_sum, Fintype.card_coe] at this; exact this
      have hKz_card : Kz.card = K.card - 1 := Finset.card_erase_of_mem hz
      omega
    let x' := e.symm ⟨x, hxKz⟩; let y' := e.symm ⟨y, hyKz⟩
    have hxy' : x' ≠ y' := fun h => hxy (congrArg Subtype.val (e.symm.injective h))
    let G2 : SG (Fin aKz ⊕ Fin bKz) :=
      { Adj := fun u v => R.Adj (e u).val (e v).val
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => h.ne rfl⟩ }
    have hG2_bip : ∀ u v, G2.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
      intro u v h1; have hb := hRb _ _ h1
      cases u with
      | inl i =>
        have hi := heL i
        cases v with
        | inl j => have hj := heL j; cases hu : (e (inl i)).val <;> cases hv : (e (inl j)).val <;> simp [hu, hv] at hi hj hb
        | inr j => exact Or.inl ⟨rfl, rfl⟩
      | inr i =>
        have hi := heR i
        cases v with
        | inl j => exact Or.inr ⟨rfl, rfl⟩
        | inr j => have hj := heR j; cases hu : (e (inr i)).val <;> cases hv : (e (inr j)).val <;> simp [hu, hv] at hi hj hb
    have hG2_notxy : ¬ G2.Adj x' y' := by simpa [G2, x', y'] using hnot_adj
    have hG2_conn : G2.Connected := by
      let ez : (Fin aKz ⊕ Fin bKz) ≃ {w : (K : Set (Fin aR ⊕ Fin bR)) // w ≠ ⟨z, hz⟩} :=
        { toFun := fun u => ⟨⟨(e u).val, mem_of_mem_erase (e u).property⟩,
            fun h => (mem_erase.mp (e u).property).1 (congrArg Subtype.val h)⟩
          invFun := fun ⟨⟨w, hwK⟩, hwz⟩ => e.symm ⟨w, mem_erase.mpr ⟨fun h => hwz (Subtype.ext h), hwK⟩⟩
          left_inv := fun u => by simp
          right_inv := fun ⟨⟨w, hwK⟩, hwz⟩ => by simp }
      exact connected_of_equiv ez (fun u v h => h) (hK2c ⟨z, hz⟩)
    have hG2xy_conn : (G2 ⊔ fromEdgeSet {s(x', y')}).Connected :=
      hG2_conn.mono le_sup_left
    have hG2xy_2conn : ∀ v : Fin aKz ⊕ Fin bKz,
        ((G2 ⊔ fromEdgeSet {s(x', y')}).induce {w | w ≠ v}).Connected := by
      intro v
      have hG2v : (G2.induce {w | w ≠ v}).Connected := by
        let vz : (K : Set (Fin aR ⊕ Fin bR)) := ⟨(e v).val, mem_of_mem_erase (e v).property⟩
        have hvz_ne : ⟨z, hz⟩ ≠ vz := fun h =>
          (mem_erase.mp (e v).property).1 (congrArg Subtype.val h).symm
        let evz : {w : Fin aKz ⊕ Fin bKz // w ≠ v} ≃
            {w : (K : Set (Fin aR ⊕ Fin bR)) // w ≠ ⟨z, hz⟩ ∧ w ≠ vz} :=
          { toFun := fun ⟨w, hwv⟩ => ⟨⟨(e w).val, mem_of_mem_erase (e w).property⟩,
              ⟨fun h => (mem_erase.mp (e w).property).1 (show (e w).val = z from congrArg Subtype.val h),
               fun h => hwv (e.injective (Subtype.ext (show (e w).val = (e v).val from congrArg (fun q : (K : Set (Fin aR ⊕ Fin bR)) => q.val) h)))⟩⟩
            invFun := fun ⟨⟨w, hwK⟩, ⟨hwz, hwv⟩⟩ =>
              ⟨e.symm ⟨w, mem_erase.mpr ⟨fun h => hwz (Subtype.ext h), hwK⟩⟩,
               fun h => hwv (Subtype.ext (by
                 have h1 := congrArg (fun q => (e q).val) h
                 simpa [vz] using h1))⟩
            left_inv := fun ⟨w, _⟩ => Subtype.ext (by simp)
            right_inv := fun ⟨⟨w, hwK⟩, ⟨hwz, _⟩⟩ => Subtype.ext (Subtype.ext (by
              dsimp only
              exact congrArg Subtype.val (e.apply_symm_apply ⟨w, mem_erase.mpr ⟨fun h => hwz (Subtype.ext h), hwK⟩⟩))) }
        exact connected_of_equiv evz (fun u w h => h) (hK3c ⟨z, hz⟩ vz hvz_ne)
      exact hG2v.mono (fun u w h => Or.inl h)
    have hG2_deg : ∀ v : Fin aKz ⊕ Fin bKz, v ≠ x' → v ≠ y' →
        k + 1 ≤ (univ.filter fun w : Fin aKz ⊕ Fin bKz => G2.Adj v w).card := by
      intro v _ _
      have hdegv := hdeg_δ (e v).val (mem_of_mem_erase (e v).property)
      have hsub : (K.filter (R.Adj (e v).val)).erase z ⊆ Kz.filter (R.Adj (e v).val) := by
        intro w hw; rw [mem_erase, mem_filter] at hw
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hw.1, hw.2.1⟩, hw.2.2⟩
      have heq : (univ.filter fun w : Fin aKz ⊕ Fin bKz => G2.Adj v w).card =
          (Kz.filter (R.Adj (e v).val)).card := by
        refine card_bij (fun w _ => (e w).val) ?_ ?_ ?_
        · intro w hw; exact mem_filter.mpr ⟨(e w).property, (mem_filter.mp hw).2⟩
        · intro w1 _ w2 _ h; exact e.injective (Subtype.ext h)
        · intro w hw
          refine ⟨e.symm ⟨w, (mem_filter.mp hw).1⟩,
            mem_filter.mpr ⟨mem_univ _, by simpa [G2] using (mem_filter.mp hw).2⟩, by simp⟩
      have her : (K.filter (R.Adj (e v).val)).card - 1 ≤ ((K.filter (R.Adj (e v).val)).erase z).card :=
        Finset.pred_card_le_card_erase
      have hle := card_le_card hsub
      omega
    obtain ⟨ℓ, hℓ2, hP_ex⟩ := hBG aKz bKz habKz G2 hG2_bip x' y' hxy' hG2_notxy
      ⟨hG2xy_conn, hG2xy_2conn⟩ k (by omega) hG2_deg
    have hsame : x.isLeft = y.isLeft := by
      have h1 := hRb _ _ hzx; have h2 := hRb _ _ hzy
      cases z <;> cases x <;> cases y <;> simp at h1 h2 ⊢
    have hpaths : ∀ j : ℕ, j < k →
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧
          2 ≤ P.length ∧ P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3) := by
      intro j hj
      obtain ⟨P, hPp, hPl⟩ := hP_ex j hj
      let hom : G2 →g R := ⟨fun w => (e w).val, fun h => h⟩
      let Q : R.Walk x y := (P.map hom).copy (by simp [hom, x']) (by simp [hom, y'])
      have hQp : Q.IsPath := by
        have h1 : (P.map hom).IsPath := by
          rw [Walk.isPath_def, Walk.support_map]
          exact hPp.support_nodup.map (fun u v h => e.injective (Subtype.ext h))
        simpa [Q] using h1
      have hQl : Q.length = ℓ + 2 * j := by simp [Q, hPl]
      have hz_notQ : z ∉ Q.support := by
        intro hzm
        have : z ∈ (P.map hom).support := by simpa [Q] using hzm
        rw [Walk.support_map, List.mem_map] at this
        obtain ⟨w, _, hwz⟩ := this
        change (e w).val = z at hwz
        exact (mem_erase.mp (e w).property).1 hwz
      have heven : Q.length % 2 = 0 := (bip_walk_parity hRb Q).mpr hsame
      have hle : Q.length ≤ 2 * m - 4 := by
        by_contra hgt
        have hq_ge : m ≤ Q.length / 2 + 1 := by omega
        exact hRf (Q.length / 2 + 1) hq_ge
          (cycle_of_path_and_common_nbr hzx.symm hzy Q hQp hz_notQ (by omega) (by omega))
      refine ⟨Q, hQp, hQl, by omega, ?_⟩
      simp only [hsame, ↓reduceIte]; exact hle
    exact wBH_contra_of_path_family hm hd hk3 hKn hFE hBp hN2m C fEmb hfS hfAdj hfDC
      hNMC hpaths hwx hwy
  have hE_pack : ∀ v ∈ K, (E.filter (R.Adj v)).card ≤ 1 := by
    intro v hv; rw [card_le_one]
    intro x hx y hy
    by_contra hne
    exact hdist2 v hv x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hKE3 : 3 ≤ (K \ E).card := by
    by_cases hEne : E.Nonempty
    · obtain ⟨e0, he0⟩ := hEne
      have hsub : K.filter (R.Adj e0) ⊆ K \ E := by
        intro w hw
        exact mem_sdiff.mpr ⟨(mem_filter.mp hw).1,
          fun hwE => hdist1 e0 he0 w hwE (mem_filter.mp hw).2⟩
      have hle := card_le_card hsub
      have hdeg := hdeg_δ e0 (hEK he0)
      omega
    · rw [not_nonempty_iff_eq_empty] at hEne
      rw [hEne, Finset.sdiff_empty]; omega
  have hphi_KE : p2L (K \ E) (fun v => u v - D) < D * bipE R (K \ E) :=
    hT2.2 D aR bR u_min hD (by omega) R hRb u K E hEK hKE3 hKum hE_pack hKph
  obtain ⟨K', hK'sub_KE, hK'4, hK'c, hK'2c, hK'3c, hK'phi, hK'deg⟩ :=
    reex hD (by omega : 2 * D ≤ u_min - D) hT2 hRb (K \ E) (fun v => u v - D) hKE3
      (fun v hv => Nat.sub_le_sub_right (hKum v (mem_sdiff.mp hv).1) D) hphi_KE
  refine ⟨K', hK'sub_KE.trans sdiff_subset, hK'4, ?_, hK'c, hK'2c, hK'3c, hK'phi, hK'deg⟩
  intro v hv
  have hvNotE : v ∉ E := (mem_sdiff.mp (hK'sub_KE hv)).2
  have hvK : v ∈ K := (hK'sub_KE.trans sdiff_subset) hv
  by_contra hgt; push Not at hgt
  exact hvNotE (mem_filter.mpr ⟨hvK, hgt⟩)
lemma phi2Loc_ge_of_min {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ)
    (u_min : ℕ) (hS2 : 2 ≤ S.card) (hmin : ∀ v ∈ S, u_min ≤ u v) :
    (S.card - 2) * u_min ≤ p2L S u := by
  unfold p2L
  have hne : (S.offDiag.image (fun p => u p.1 + u p.2)).Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < S.card)
    exact ⟨u x + u y, mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩⟩
  obtain ⟨m_val, hm_eq⟩ := max_of_nonempty hne
  rw [hm_eq]; dsimp only [Option.getD]
  have hm_mem : m_val ∈ S.offDiag.image (fun p => u p.1 + u p.2) := Finset.mem_of_max hm_eq
  obtain ⟨⟨p, q⟩, hpq, hpq_eq⟩ := mem_image.mp hm_mem
  rw [mem_offDiag] at hpq
  have hpair_sub : ({p, q} : Finset (Fin a ⊕ Fin b)) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl; exact hpq.1; exact hpq.2.1
  have hsplit : ∑ v ∈ S, u v = (∑ v ∈ S \ {p, q}, u v) + (u p + u q) := by
    rw [← Finset.sum_sdiff hpair_sub, Finset.sum_pair hpq.2.2]
  have hcard_sd : (S \ {p, q}).card = S.card - 2 := by
    rw [card_sdiff_of_subset hpair_sub, Finset.card_pair hpq.2.2]
  have hsum_ge : (S.card - 2) * u_min ≤ ∑ v ∈ S \ {p, q}, u v := by
    rw [← hcard_sd, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => hmin v (mem_sdiff.mp hv).1
  dsimp only at hpq_eq; omega
lemma bipE_le_sides {a b : ℕ} (G : SG (Fin a ⊕ Fin b))
    (K : Finset (Fin a ⊕ Fin b)) :
    let KL := univ.filter fun x : Fin a => inl x ∈ K
    let KR := univ.filter fun y : Fin b => inr y ∈ K
    bipE G K ≤ KL.card * KR.card := by
  intro KL KR
  unfold bipE
  have hsub : (univ.filter fun p : Fin a × Fin b =>
      inl p.1 ∈ K ∧ inr p.2 ∈ K ∧ G.Adj (inl p.1) (inr p.2)) ⊆ KL ×ˢ KR := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp.1⟩,
      mem_filter.mpr ⟨mem_univ _, hp.2.1⟩⟩
  calc _ ≤ (KL ×ˢ KR).card := card_le_card hsub
    _ = KL.card * KR.card := Finset.card_product KL KR
lemma card_eq_sides_sum {a b : ℕ} (K : Finset (Fin a ⊕ Fin b)) :
    let KL := univ.filter fun x : Fin a => inl x ∈ K
    let KR := univ.filter fun y : Fin b => inr y ∈ K
    K.card = KL.card + KR.card := by
  intro KL KR
  let SL := K.filter fun v => v.isLeft
  let SR := K.filter fun v => ¬ v.isLeft
  have h1 : K.card = SL.card + SR.card := (card_filter_add_not K (fun v => v.isLeft)).symm
  have hL : SL.card = KL.card := by
    refine card_bij (fun v hv => match v with | inl x => x | inr _ => ⟨0, by
      have := (mem_filter.mp hv).2; simp at this⟩) ?_ ?_ ?_
    · intro v hv; cases v with
      | inl x => exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).1⟩
      | inr _ => have := (mem_filter.mp hv).2; simp at this
    · intro v1 hv1 v2 hv2 heq
      cases v1 with
      | inr _ => have := (mem_filter.mp hv1).2; simp at this
      | inl x1 =>
        cases v2 with
        | inr _ => have := (mem_filter.mp hv2).2; simp at this
        | inl x2 => exact congrArg inl heq
    · intro x hx
      exact ⟨inl x, mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩, rfl⟩
  have hR : SR.card = KR.card := by
    refine card_bij (fun v hv => match v with | inr y => y | inl _ => ⟨0, by
      have := (mem_filter.mp hv).2; simp at this⟩) ?_ ?_ ?_
    · intro v hv; cases v with
      | inr y => exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).1⟩
      | inl _ => have := (mem_filter.mp hv).2; simp at this
    · intro v1 hv1 v2 hv2 heq
      cases v1 with
      | inl _ => have := (mem_filter.mp hv1).2; simp at this
      | inr y1 =>
        cases v2 with
        | inl _ => have := (mem_filter.mp hv2).2; simp at this
        | inr y2 => exact congrArg inr heq
    · intro y hy
      exact ⟨inr y, mem_filter.mpr ⟨(mem_filter.mp hy).2, by simp⟩, rfl⟩
  omega
lemma bilinear_corner_le (D u aK bK A B : ℕ)
    (ha : aK ≤ A) (hb : bK ≤ B) (hua : u ≤ D * aK) (hub : u ≤ D * bK) :
    D * aK * bK + u * (A + B) ≤ D * A * B + u * (aK + bK) := by
  have h1 : (A - aK) * (D * bK - u) ≥ 0 := Nat.zero_le _
  have h2 : (B - bK) * (D * A - u) ≥ 0 := Nat.zero_le _
  have huA : u ≤ D * A := le_trans hua (Nat.mul_le_mul_left D ha)
  zify [ha, hb, hub, huA] at h1 h2 ⊢
  nlinarith
lemma vz_min_side_le {aR bR m : ℕ} (hm : 5 ≤ m) (hJVZ : JV_T)
    {R : SG (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (K : Finset (Fin aR ⊕ Fin bR))
    (hKc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdeg : ∀ v ∈ K, (m + 3) / 2 ≤ (K.filter (R.Adj v)).card) :
    (univ.filter fun x : Fin aR => inl x ∈ K).card ≤ m - 1 ∨
    (univ.filter fun y : Fin bR => inr y ∈ K).card ≤ m - 1 := by
  by_contra hboth
  push Not at hboth
  let KL := univ.filter fun x : Fin aR => inl x ∈ K
  let KR := univ.filter fun y : Fin bR => inr y ∈ K
  have hma : m ≤ KL.card := by dsimp only [KL]; omega
  have hmb : m ≤ KR.card := by dsimp only [KR]; omega
  obtain ⟨e, heL, heR, _⟩ := reindex_bip_finset R hRb K
  let GK : SG (Fin KL.card ⊕ Fin KR.card) :=
    { Adj := fun u v => R.Adj (e u).val (e v).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hGK_bip : ∀ u v, GK.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v h1; have hb := hRb _ _ h1
    cases u with
    | inl i =>
      have hi := heL i
      cases v with
      | inl j => have hj := heL j; cases hu : (e (inl i)).val <;> cases hv : (e (inl j)).val <;> simp [hu, hv] at hi hj hb
      | inr j => exact Or.inl ⟨rfl, rfl⟩
    | inr i =>
      have hi := heR i
      cases v with
      | inl j => exact Or.inr ⟨rfl, rfl⟩
      | inr j => have hj := heR j; cases hu : (e (inr i)).val <;> cases hv : (e (inr j)).val <;> simp [hu, hv] at hi hj hb
  have hGK_conn : GK.Connected := connected_of_equiv e (fun _ _ h => h) hKc
  have hGK_2conn : ∀ v : Fin KL.card ⊕ Fin KR.card, (GK.induce {w | w ≠ v}).Connected := by
    intro v
    let ev : {w : Fin KL.card ⊕ Fin KR.card // w ≠ v} ≃
        {z : (K : Set (Fin aR ⊕ Fin bR)) // z ≠ e v} :=
      { toFun := fun ⟨w, hw⟩ => ⟨e w, fun h => hw (e.injective h)⟩
        invFun := fun ⟨z, hz⟩ => ⟨e.symm z, fun h => hz (by rw [← h, e.apply_symm_apply])⟩
        left_inv := fun ⟨w, _⟩ => Subtype.ext (e.symm_apply_apply w)
        right_inv := fun ⟨z, _⟩ => Subtype.ext (e.apply_symm_apply z) }
    exact connected_of_equiv ev (fun _ _ h => h) (hK2c (e v))
  have hGK_degL : ∀ x : Fin KL.card, (m + 3) / 2 ≤
      (univ.filter fun y : Fin KR.card => GK.Adj (inl x) (inr y)).card := by
    intro x
    have hd := hdeg (e (inl x)).val (e (inl x)).property
    have heq : (univ.filter fun y : Fin KR.card => GK.Adj (inl x) (inr y)).card =
        (K.filter (R.Adj (e (inl x)).val)).card := by
      refine card_bij (fun y _ => (e (inr y)).val) ?_ ?_ ?_
      · intro y hy; exact mem_filter.mpr ⟨(e (inr y)).property, (mem_filter.mp hy).2⟩
      · intro y1 _ y2 _ h; exact inr.inj (e.injective (Subtype.ext h))
      · intro w hw
        have hwK := (mem_filter.mp hw).1; have hadj := (mem_filter.mp hw).2
        have hwR : w.isRight := by
          have hb := hRb _ _ hadj; have hL := heL x
          cases hw_c : (e (inl x)).val <;> cases w <;> simp_all
        let hsym := e.symm ⟨w, hwK⟩
        cases h : hsym with
        | inl i => have := heL i; rw [← h] at this; simp [hsym] at this; cases w <;> simp_all
        | inr j =>
          refine ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · change R.Adj (e (inl x)).val (e (inr j)).val
            rw [← h]; simpa [hsym] using hadj
          · rw [← h]; simp [hsym]
    omega
  have hGK_degR : ∀ y : Fin KR.card, (m + 3) / 2 ≤
      (univ.filter fun x : Fin KL.card => GK.Adj (inl x) (inr y)).card := by
    intro y
    have hd := hdeg (e (inr y)).val (e (inr y)).property
    have heq : (univ.filter fun x : Fin KL.card => GK.Adj (inl x) (inr y)).card =
        (K.filter (R.Adj (e (inr y)).val)).card := by
      refine card_bij (fun x _ => (e (inl x)).val) ?_ ?_ ?_
      · intro x hx; exact mem_filter.mpr ⟨(e (inl x)).property, (mem_filter.mp hx).2.symm⟩
      · intro x1 _ x2 _ h; exact inl.inj (e.injective (Subtype.ext h))
      · intro w hw
        have hwK := (mem_filter.mp hw).1; have hadj := (mem_filter.mp hw).2
        have hwL : w.isLeft := by
          have hb := hRb _ _ hadj; have hR := heR y
          cases hw_c : (e (inr y)).val <;> cases w <;> simp_all
        let hsym := e.symm ⟨w, hwK⟩
        cases h : hsym with
        | inr j => have := heR j; rw [← h] at this; simp [hsym] at this; cases w <;> simp_all
        | inl i =>
          refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · change R.Adj (e (inl i)).val (e (inr y)).val
            rw [← h]; simpa [hsym] using hadj.symm
          · rw [← h]; simp [hsym]
    omega
  obtain ⟨k, hkm, hcyc⟩ := hJVZ.2 m KL.card KR.card hm hma hmb GK hGK_bip ⟨hGK_conn, hGK_2conn⟩
    hGK_degL hGK_degR
  have hcopy : GK ⊑ R := ⟨⟨⟨fun z => (e z).val, fun h => h⟩, fun u v h => e.injective (Subtype.ext h)⟩⟩
  exact hRf k hkm (hcyc.trans hcopy)
lemma cc_vz {aR bR m D u_cur : ℕ} (hm : 5 ≤ m) (hD : 1 ≤ D)
    (hJVZ : JV_T)
    {R : SG (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (K : Finset (Fin aR ⊕ Fin bR)) (u : Fin aR ⊕ Fin bR → ℕ)
    (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hKum : ∀ v ∈ K, u_cur ≤ u v)
    (hKph : p2L K u < D * bipE R K)
    (hKdg : ∀ v ∈ K, u_cur < D * (K.filter (R.Adj v)).card)
    (h_vz : D * ((m + 3) / 2 - 1) ≤ u_cur)
    (h_thresh : D * min (m - 1) (max aR bR) * max aR bR ≤
      u_cur * (min (m - 1) (max aR bR) + max aR bR - 2)) : False := by
  have hdeg_vz : ∀ v ∈ K, (m + 3) / 2 ≤ (K.filter (R.Adj v)).card := by
    intro v hv
    have h1 := hKdg v hv
    have h2 : (m + 3) / 2 - 1 < (K.filter (R.Adj v)).card := by nlinarith
    omega
  have hside := vz_min_side_le hm hJVZ hRb hRf K hKc hK2c hdeg_vz
  let KL := univ.filter fun x : Fin aR => inl x ∈ K
  let KR := univ.filter fun y : Fin bR => inr y ∈ K
  have hKcard : K.card = KL.card + KR.card := card_eq_sides_sum K
  have hedges : bipE R K ≤ KL.card * KR.card := bipE_le_sides R K
  have hphi_ge : (K.card - 2) * u_cur ≤ p2L K u := phi2Loc_ge_of_min K u u_cur (by omega) hKum
  have hlt : u_cur * (KL.card + KR.card - 2) < D * KL.card * KR.card := by
    have : (KL.card + KR.card - 2) * u_cur < D * (KL.card * KR.card) := by
      calc (KL.card + KR.card - 2) * u_cur = (K.card - 2) * u_cur := by rw [hKcard]
        _ ≤ p2L K u := hphi_ge
        _ < D * bipE R K := hKph
        _ ≤ D * (KL.card * KR.card) := Nat.mul_le_mul_left D hedges
    nlinarith
  have hKL_le : KL.card ≤ aR := by
    calc KL.card ≤ (univ : Finset (Fin aR)).card := card_filter_le _ _
      _ = aR := card_fin aR
  have hKR_le : KR.card ≤ bR := by
    calc KR.card ≤ (univ : Finset (Fin bR)).card := card_filter_le _ _
      _ = bR := card_fin bR
  have hu_lt_KL : u_cur < D * KL.card := by
    have hKR_ne : KR.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have : KR.card = 0 := by rw [hemp]; rfl
      rw [this, mul_zero] at hlt; omega
    obtain ⟨y, hy⟩ := hKR_ne
    have hyK : inr y ∈ K := (mem_filter.mp hy).2
    have hdeg := hKdg (inr y) hyK
    have hsub : (K.filter (R.Adj (inr y))).card ≤ KL.card := by
      have h1 : K.filter (R.Adj (inr y)) ⊆ KL.image inl := by
        intro v hv; have hv1 := (mem_filter.mp hv).1; have hb := hRb _ _ (mem_filter.mp hv).2
        cases v with
        | inl x => exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hv1⟩, rfl⟩
        | inr _ => simp at hb
      calc (K.filter (R.Adj (inr y))).card ≤ (KL.image inl).card := card_le_card h1
        _ = KL.card := card_image_of_injective _ (fun _ _ h => inl.inj h)
    calc u_cur < D * (K.filter (R.Adj (inr y))).card := hdeg
      _ ≤ D * KL.card := Nat.mul_le_mul_left D hsub
  have hu_lt_KR : u_cur < D * KR.card := by
    have hKL_ne : KL.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have : KL.card = 0 := by rw [hemp]; rfl
      rw [this, mul_zero, zero_mul] at hlt; omega
    obtain ⟨x, hx⟩ := hKL_ne
    have hxK : inl x ∈ K := (mem_filter.mp hx).2
    have hdeg := hKdg (inl x) hxK
    have hsub : (K.filter (R.Adj (inl x))).card ≤ KR.card := by
      have h1 : K.filter (R.Adj (inl x)) ⊆ KR.image inr := by
        intro v hv; have hv1 := (mem_filter.mp hv).1; have hb := hRb _ _ (mem_filter.mp hv).2
        cases v with
        | inr y => exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hv1⟩, rfl⟩
        | inl _ => simp at hb
      calc (K.filter (R.Adj (inl x))).card ≤ (KR.image inr).card := card_le_card h1
        _ = KR.card := card_image_of_injective _ (fun _ _ h => inr.inj h)
    calc u_cur < D * (K.filter (R.Adj (inl x))).card := hdeg
      _ ≤ D * KR.card := Nat.mul_le_mul_left D hsub
  let A := min (m - 1) (max aR bR)
  let Bmax := max aR bR
  have h_thresh' : D * A * Bmax ≤ u_cur * (A + Bmax - 2) := h_thresh
  rcases hside with hL | hR
  · have hbil := bilinear_corner_le D u_cur KL.card KR.card A Bmax
      (le_min hL (le_trans hKL_le (le_max_left aR bR))) (le_trans hKR_le (le_max_right aR bR))
      (le_of_lt hu_lt_KL) (le_of_lt hu_lt_KR)
    have hge2 : 2 ≤ KL.card + KR.card := by omega
    have hge2' : 2 ≤ A + Bmax := by omega
    zify [hge2, hge2'] at hlt h_thresh' hbil
    linarith
  · have hbil := bilinear_corner_le D u_cur KR.card KL.card A Bmax
      (le_min hR (le_trans hKR_le (le_max_right aR bR))) (le_trans hKL_le (le_max_left aR bR))
      (le_of_lt hu_lt_KR) (le_of_lt hu_lt_KL)
    have hge2 : 2 ≤ KL.card + KR.card := by omega
    have hge2' : 2 ≤ A + Bmax := by omega
    zify [hge2, hge2'] at hlt h_thresh' hbil
    linarith
lemma bip_common_nbr_2conn {a b : ℕ} (G : SG (Fin a ⊕ Fin b))
    (hb2 : 2 ≤ b)
    (hcn : ∀ j1 j2 : Fin b, 2 ≤ ((univ.filter fun i : Fin a => G.Adj (inl i) (inr j1)) ∩
      (univ.filter fun i : Fin a => G.Adj (inl i) (inr j2))).card)
    (hdL : ∀ i : Fin a, 2 ≤ (univ.filter fun j : Fin b => G.Adj (inl i) (inr j)).card)
    (S_del : Finset (Fin a ⊕ Fin b)) (hSc : S_del.card ≤ 1) :
    (G.induce {w | w ∉ S_del}).Connected := by
  have hB_ex : ∃ j0 : Fin b, inr j0 ∉ S_del := by
    by_contra hall; push Not at hall
    have hle : b ≤ S_del.card := by
      calc b = (univ.image (inr : Fin b → Fin a ⊕ Fin b)).card := by
            rw [card_image_of_injective _ Sum.inr_injective, card_fin]
        _ ≤ S_del.card := card_le_card fun z hz => by
            obtain ⟨j, _, rfl⟩ := mem_image.mp hz; exact hall j
    omega
  obtain ⟨j0, hj0⟩ := hB_ex
  haveI : Nonempty {w : Fin a ⊕ Fin b // w ∉ S_del} := ⟨⟨inr j0, hj0⟩⟩
  let H := G.induce {w | w ∉ S_del}
  have hreach_B : ∀ j1 j2 : Fin b, (hj1 : inr j1 ∉ S_del) → (hj2 : inr j2 ∉ S_del) →
      H.Reachable ⟨inr j1, hj1⟩ ⟨inr j2, hj2⟩ := by
    intro j1 j2 hj1 hj2
    let M12 := (univ.filter fun i : Fin a => G.Adj (inl i) (inr j1)) ∩
      (univ.filter fun i : Fin a => G.Adj (inl i) (inr j2))
    have hM12 : 2 ≤ M12.card := hcn j1 j2
    have hex : ∃ i ∈ M12, inl i ∉ S_del := by
      by_contra hall; push Not at hall
      have hle : M12.card ≤ S_del.card := by
        calc M12.card = (M12.image (inl : Fin a → Fin a ⊕ Fin b)).card :=
              (card_image_of_injective _ Sum.inl_injective).symm
          _ ≤ S_del.card := card_le_card fun z hz => by
              obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hall i hi
      omega
    obtain ⟨i, hi, hi_not⟩ := hex
    have h1 : H.Adj ⟨inr j1, hj1⟩ ⟨inl i, hi_not⟩ :=
      (mem_filter.mp (mem_inter.mp hi).1).2.symm
    have h2 : H.Adj ⟨inl i, hi_not⟩ ⟨inr j2, hj2⟩ :=
      (mem_filter.mp (mem_inter.mp hi).2).2
    exact h1.reachable.trans h2.reachable
  have hreach_j0 : ∀ u : {w : Fin a ⊕ Fin b // w ∉ S_del}, H.Reachable u ⟨inr j0, hj0⟩ := by
    rintro ⟨w, hw⟩
    cases w with
    | inr j => exact hreach_B j j0 hw hj0
    | inl i =>
      let Mi := univ.filter fun j : Fin b => G.Adj (inl i) (inr j)
      have hMi : 2 ≤ Mi.card := hdL i
      have hex : ∃ j ∈ Mi, inr j ∉ S_del := by
        by_contra hall; push Not at hall
        have hle : Mi.card ≤ S_del.card := by
          calc Mi.card = (Mi.image (inr : Fin b → Fin a ⊕ Fin b)).card :=
                (card_image_of_injective _ Sum.inr_injective).symm
            _ ≤ S_del.card := card_le_card fun z hz => by
                obtain ⟨j, hj, rfl⟩ := mem_image.mp hz; exact hall j hj
        omega
      obtain ⟨j, hj, hj_not⟩ := hex
      have hstep : H.Adj ⟨inl i, hw⟩ ⟨inr j, hj_not⟩ := (mem_filter.mp hj).2
      exact hstep.reachable.trans (hreach_B j j0 hj_not hj0)
  haveI : Nonempty ↑({w : Fin a ⊕ Fin b | w ∉ S_del}) := ⟨⟨inr j0, hj0⟩⟩
  exact SimpleGraph.Connected.mk fun u v => (hreach_j0 u).trans (hreach_j0 v).symm
lemma core_Bgood_atmost1 {a b aR bR m dA dB k_good : ℕ}
    (hm : 10 ≤ m) (hBG : BG_T) (hKn : KB_T) (hFE : FE_T)
    {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m 1)
    {R : SG (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k' : ℕ, m ≤ k' → ¬ (cG (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C1 (fEmb v))
    (hNMC : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + 1 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = fEmb v}))
    (A_good : Finset (Fin aR)) (B_good : Finset (Fin bR))
    (hA_le : A_good.card ≤ m - 1)
    (hdeg_Bg : ∀ y ∈ B_good, dA ≤ (A_good.filter fun x => R.Adj (inl x) (inr y)).card)
    (hdeg_Ag : ∀ x ∈ A_good, dB ≤ (B_good.filter fun y => R.Adj (inl x) (inr y)).card)
    (hdA_cn : m + 2 ≤ 2 * dA) (hdB_ge2 : 2 ≤ dB) (hA_ge4 : 4 ≤ A_good.card) (hB_ge2 : 2 ≤ B_good.card)
    (hk3 : 3 ≤ k_good) (hk_leA : k_good + 1 ≤ dA - 1) (hk_leB : k_good + 1 ≤ dB) :
    letI : NeZero (m + 1) := ⟨by omega⟩
    (B_good.filter fun y => wBH (m + 1) 1 k_good < (attS C1 (fEmb (inr y))).card).card ≤ 1 := by
  letI : NeZero (m + 1) := ⟨by omega⟩
  let wBg := wBH (m + 1) 1 k_good
  rw [card_le_one]
  intro y1 hy1 y2 hy2
  by_contra hne
  have hy1B : y1 ∈ B_good := (mem_filter.mp hy1).1
  have hy2B : y2 ∈ B_good := (mem_filter.mp hy2).1
  have hw1 : wBg < (attS C1 (fEmb (inr y1))).card := (mem_filter.mp hy1).2
  have hw2 : wBg < (attS C1 (fEmb (inr y2))).card := (mem_filter.mp hy2).2
  let N1 := A_good.filter fun x => R.Adj (inl x) (inr y1)
  let N2 := A_good.filter fun x => R.Adj (inl x) (inr y2)
  have hcn_pos : 0 < (N1 ∩ N2).card := by
    have hun := card_union_add_card_inter N1 N2
    have hle : (N1 ∪ N2).card ≤ A_good.card := card_le_card
      (Finset.union_subset (filter_subset _ _) (filter_subset _ _))
    have h1 : dA ≤ N1.card := hdeg_Bg y1 hy1B
    have h2 : dA ≤ N2.card := hdeg_Bg y2 hy2B
    omega
  obtain ⟨z, hz⟩ := card_pos.mp hcn_pos
  have hzA : z ∈ A_good := (mem_filter.mp (mem_inter.mp hz).1).1
  have hzy1 : R.Adj (inl z) (inr y1) := (mem_filter.mp (mem_inter.mp hz).1).2
  have hzy2 : R.Adj (inl z) (inr y2) := (mem_filter.mp (mem_inter.mp hz).2).2
  let Az := A_good.erase z
  let eA : Fin Az.card ≃ {x : Fin aR // x ∈ Az} := Az.equivFin.symm
  let eB : Fin B_good.card ≃ {y : Fin bR // y ∈ B_good} := B_good.equivFin.symm
  let toV : Fin Az.card ⊕ Fin B_good.card → Fin aR ⊕ Fin bR := fun
    | inl i => inl (eA i).val
    | inr j => inr (eB j).val
  have htoV_inj : Function.Injective toV := by
    intro u v huv; cases u <;> cases v <;> simp only [toV] at huv
    · exact congrArg inl (eA.injective (Subtype.ext (inl.inj huv)))
    · cases huv
    · cases huv
    · exact congrArg inr (eB.injective (Subtype.ext (inr.inj huv)))
  let Gg : SG (Fin Az.card ⊕ Fin B_good.card) :=
    { Adj := fun u v => R.Adj (toV u) (toV v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hGg_bip : ∀ u v, Gg.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v h; cases u <;> cases v <;> exact hRb _ _ h
  have hAz_card : Az.card = A_good.card - 1 := Finset.card_erase_of_mem hzA
  have hab_g : 3 ≤ Az.card + B_good.card := by omega
  let y1' : Fin Az.card ⊕ Fin B_good.card := inr (eB.symm ⟨y1, hy1B⟩)
  let y2' : Fin Az.card ⊕ Fin B_good.card := inr (eB.symm ⟨y2, hy2B⟩)
  have hy12' : y1' ≠ y2' := fun h => hne (congrArg Subtype.val (eB.symm.injective (inr.inj h)))
  have hnot_adj' : ¬ Gg.Adj y1' y2' := fun h => by have := hGg_bip _ _ h; simp [y1', y2'] at this
  have hdeg_GgR : ∀ j : Fin B_good.card, dA - 1 ≤
      (univ.filter fun i : Fin Az.card => Gg.Adj (inl i) (inr j)).card := by
    intro j
    have h1 := hdeg_Bg (eB j).val (eB j).property
    have heq : (univ.filter fun i : Fin Az.card => Gg.Adj (inl i) (inr j)).card =
        (Az.filter fun x => R.Adj (inl x) (inr (eB j).val)).card := by
      refine card_bij (fun i _ => (eA i).val) ?_ ?_ ?_
      · intro i hi; exact mem_filter.mpr ⟨(eA i).property, (mem_filter.mp hi).2⟩
      · intro i1 _ i2 _ h; exact eA.injective (Subtype.ext h)
      · intro x hx
        exact ⟨eA.symm ⟨x, (mem_filter.mp hx).1⟩,
          mem_filter.mpr ⟨mem_univ _, by simpa [Gg, toV] using (mem_filter.mp hx).2⟩, by simp⟩
    have hsub : (A_good.filter fun x => R.Adj (inl x) (inr (eB j).val)).erase z ⊆
        Az.filter fun x => R.Adj (inl x) (inr (eB j).val) := by
      intro x hx; rw [mem_erase, mem_filter] at hx
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hx.1, hx.2.1⟩, hx.2.2⟩
    have her := Finset.pred_card_le_card_erase (s := A_good.filter fun x => R.Adj (inl x) (inr (eB j).val)) (a := z)
    have hle := card_le_card hsub
    omega
  have hdeg_GgL : ∀ i : Fin Az.card, dB ≤
      (univ.filter fun j : Fin B_good.card => Gg.Adj (inl i) (inr j)).card := by
    intro i
    have h1 := hdeg_Ag (eA i).val (mem_of_mem_erase (eA i).property)
    have heq : (univ.filter fun j : Fin B_good.card => Gg.Adj (inl i) (inr j)).card =
        (B_good.filter fun y => R.Adj (inl (eA i).val) (inr y)).card := by
      refine card_bij (fun j _ => (eB j).val) ?_ ?_ ?_
      · intro j hj; exact mem_filter.mpr ⟨(eB j).property, (mem_filter.mp hj).2⟩
      · intro j1 _ j2 _ h; exact eB.injective (Subtype.ext h)
      · intro y hy
        exact ⟨eB.symm ⟨y, (mem_filter.mp hy).1⟩,
          mem_filter.mpr ⟨mem_univ _, by simpa [Gg, toV] using (mem_filter.mp hy).2⟩, by simp⟩
    omega
  have hGg_2conn_all : ∀ S_del : Finset (Fin Az.card ⊕ Fin B_good.card), S_del.card ≤ 1 →
      (Gg.induce {w | w ∉ S_del}).Connected := by
    intro S_del hSc
    refine bip_common_nbr_2conn Gg (by omega) (fun j1 j2 => ?_) (fun i => ?_) S_del hSc
    · let M1 := univ.filter fun i : Fin Az.card => Gg.Adj (inl i) (inr j1)
      let M2 := univ.filter fun i : Fin Az.card => Gg.Adj (inl i) (inr j2)
      have hun := card_union_add_card_inter M1 M2
      have hle : (M1 ∪ M2).card ≤ Az.card := by
        calc (M1 ∪ M2).card ≤ (univ : Finset (Fin Az.card)).card := card_le_univ _
          _ = Az.card := card_fin _
      have hd1 : dA - 1 ≤ M1.card := hdeg_GgR j1
      have hd2 : dA - 1 ≤ M2.card := hdeg_GgR j2
      change 2 ≤ (M1 ∩ M2).card; omega
    · have h1 := hdeg_GgL i; omega
  have hGg_conn : Gg.Connected := by
    have h0 := hGg_2conn_all ∅ (by simp)
    let e0 : (Fin Az.card ⊕ Fin B_good.card) ≃ {w : Fin Az.card ⊕ Fin B_good.card // w ∉ (∅ : Finset _)} :=
      { toFun := fun w => ⟨w, by simp⟩
        invFun := fun ⟨w, _⟩ => w
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact connected_of_equiv e0 (fun _ _ h => h) h0
  have hGg_2conn : ∀ v : Fin Az.card ⊕ Fin B_good.card, (Gg.induce {w | w ≠ v}).Connected := by
    intro v
    have h1 := hGg_2conn_all {v} (by simp)
    let e1 : {w : Fin Az.card ⊕ Fin B_good.card // w ≠ v} ≃
        {w : Fin Az.card ⊕ Fin B_good.card // w ∉ ({v} : Finset _)} :=
      { toFun := fun ⟨w, hw⟩ => ⟨w, by simpa using hw⟩
        invFun := fun ⟨w, hw⟩ => ⟨w, by simpa using hw⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact connected_of_equiv e1 (fun _ _ h => h) h1
  have hGg_deg : ∀ v : Fin Az.card ⊕ Fin B_good.card, v ≠ y1' → v ≠ y2' →
      k_good + 1 ≤ (univ.filter fun w : Fin Az.card ⊕ Fin B_good.card => Gg.Adj v w).card := by
    intro v _ _
    cases v with
    | inl i =>
      have h1 := hdeg_GgL i
      have hle : (univ.filter fun j : Fin B_good.card => Gg.Adj (inl i) (inr j)).card ≤
          (univ.filter fun w => Gg.Adj (inl i) w).card := by
        rw [← card_image_of_injective _ (Sum.inr_injective (α := Fin Az.card))]
        refine card_le_card fun w hw => ?_
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      exact le_trans hk_leB (le_trans h1 hle)
    | inr j =>
      have h1 := hdeg_GgR j
      have hle : (univ.filter fun i : Fin Az.card => Gg.Adj (inl i) (inr j)).card ≤
          (univ.filter fun w => Gg.Adj (inr j) w).card := by
        rw [← card_image_of_injective _ (Sum.inl_injective (β := Fin B_good.card))]
        refine card_le_card fun w hw => ?_
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.symm⟩
      exact le_trans hk_leA (le_trans h1 hle)
  obtain ⟨ℓ, hℓ2, hP_ex⟩ := hBG Az.card B_good.card hab_g Gg hGg_bip y1' y2' hy12' hnot_adj'
    ⟨hGg_conn.mono le_sup_left, fun v => (hGg_2conn v).mono (fun _ _ h => Or.inl h)⟩
    k_good (by omega) hGg_deg
  have hpaths : ∀ j : ℕ, j < k_good →
      ∃ P : R.Walk (inr y1) (inr y2), P.IsPath ∧ P.length = ℓ + 2 * j ∧
        2 ≤ P.length ∧ P.length ≤ (if (inr y1 : Fin aR ⊕ Fin bR).isLeft = (inr y2 : Fin aR ⊕ Fin bR).isLeft then 2 * m - 4 else 2 * m - 3) := by
    intro j hj
    obtain ⟨P, hPp, hPl⟩ := hP_ex j hj
    let hom : Gg →g R := ⟨toV, fun h => h⟩
    let Q : R.Walk (inr y1) (inr y2) := (P.map hom).copy (by simp [hom, y1', toV]) (by simp [hom, y2', toV])
    have hQp : Q.IsPath := by
      have h1 : (P.map hom).IsPath := by
        rw [Walk.isPath_def, Walk.support_map]
        exact hPp.support_nodup.map htoV_inj
      simpa [Q] using h1
    have hQl : Q.length = ℓ + 2 * j := by simp [Q, hPl]
    have hz_notQ : inl z ∉ Q.support := by
      intro hm'
      have : inl z ∈ (P.map hom).support := by simpa [Q] using hm'
      rw [Walk.support_map, List.mem_map] at this
      obtain ⟨w, _, hwz⟩ := this
      cases w with
      | inr _ => simp [hom, toV] at hwz
      | inl i => exact (mem_erase.mp (eA i).property).1 (inl.inj hwz)
    have heven : Q.length % 2 = 0 := (bip_walk_parity hRb Q).mpr rfl
    have hle : Q.length ≤ 2 * m - 4 := by
      by_contra hgt
      exact hRf (Q.length / 2 + 1) (by omega)
        (cycle_of_path_and_common_nbr hzy1.symm hzy2 Q hQp hz_notQ (by omega) (by omega))
    refine ⟨Q, hQp, hQl, by omega, ?_⟩
    simp [hle]
  exact wBH_contra_of_path_family (by omega) (by omega) hk3 hKn hFE hBp hN2m C1 fEmb hfS hfAdj
    hfDC hNMC hpaths hw1 hw2
lemma cc_Bg_left {a b aR bR m D C lam steps w_cap tA tB M_max aK_min bK_min : ℕ}
    (hm : 10 ≤ m) (hD : 1 ≤ D)
    (hBG : BG_T) (hKn : KB_T) (hFE : FE_T)
    {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m 1)
    {R : SG (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k' : ℕ, m ≤ k' → ¬ (cG (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C1 (fEmb v))
    (hNMC : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + 1 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = fEmb v}))
    (K : Finset (Fin aR ⊕ Fin bR))
    (hK4 : 4 ≤ K.card)
    (hKL_le : (univ.filter fun x : Fin aR => inl x ∈ K).card ≤ m - 1)
    (hKR_le : (univ.filter fun y : Fin bR => inr y ∈ K).card ≤ 3 * m - 2)
    (hC_ge : lam * w_cap + steps * D ≤ C)
    (hw_cap : letI : NeZero (m + 1) := ⟨by omega⟩
      ∀ v ∈ K, (attS C1 (fEmb v)).card ≤ w_cap)
    (hKph : letI : NeZero (m + 1) := ⟨by omega⟩
      p2L K (fun v => C - lam * (attS C1 (fEmb v)).card - steps * D) < D * bipE R K)
    (hKdg : let u_cur := C - lam * w_cap - steps * D
      ∀ v ∈ K, u_cur < D * (K.filter (R.Adj v)).card)
    (hM_spec : let u_cur := C - lam * w_cap - steps * D
      D * (m - 1) * (3 * m - 2) ≤ u_cur * (m - 1 + (3 * m - 2) - 2) + D * M_max)
    (haK_spec : let u_cur := C - lam * w_cap - steps * D
      ∀ aK bK : ℕ, aK ≤ m - 1 → bK ≤ 3 * m - 2 → u_cur < D * aK → u_cur < D * bK →
        u_cur * (aK + bK - 2) < D * aK * bK → aK_min ≤ aK ∧ bK_min ≤ bK)
    (hgood_arith :
      let A_bad_max := M_max / (tA + 1)
      let B_bad_max := M_max / (tB + 1)
      let B_good_min := bK_min - B_bad_max
      let d_kgood := min (aK_min - tB - A_bad_max) (bK_min - tA - B_bad_max)
      let k_good := d_kgood - 2
      let w_good := wBH (m + 1) 1 k_good
      A_bad_max + tB + 4 ≤ aK_min ∧
      B_bad_max + tA + 4 ≤ bK_min ∧
      m + 2 ≤ 2 * (aK_min - tB - A_bad_max) ∧
      3 ≤ k_good ∧
      2 ≤ B_good_min ∧
      w_good ≤ w_cap ∧
      2 * lam * w_cap + D * M_max < (B_good_min - 1) * lam * (w_cap - w_good)) :
    False := by
  letI : NeZero (m + 1) := ⟨by omega⟩
  let u_cur := C - lam * w_cap - steps * D
  let u_step : Fin aR ⊕ Fin bR → ℕ := fun v => C - lam * (attS C1 (fEmb v)).card - steps * D
  let KL := univ.filter fun x : Fin aR => inl x ∈ K
  let KR := univ.filter fun y : Fin bR => inr y ∈ K
  have hKcard : K.card = KL.card + KR.card := card_eq_sides_sum K
  have hu_min : ∀ v ∈ K, u_cur ≤ u_step v := by
    intro v hv; have h1 := hw_cap v hv
    have h2 : lam * (attS C1 (fEmb v)).card ≤ lam * w_cap := Nat.mul_le_mul_left lam h1
    dsimp only [u_cur, u_step]; omega
  have hphi_ge : (K.card - 2) * u_cur ≤ p2L K u_step := phi2Loc_ge_of_min K u_step u_cur (by omega) hu_min
  have hedges_le : bipE R K ≤ KL.card * KR.card := bipE_le_sides R K
  have hlt_ab : u_cur * (KL.card + KR.card - 2) < D * KL.card * KR.card := by
    have : (KL.card + KR.card - 2) * u_cur < D * (KL.card * KR.card) := by
      calc (KL.card + KR.card - 2) * u_cur = (K.card - 2) * u_cur := by rw [hKcard]
        _ ≤ p2L K u_step := hphi_ge
        _ < D * bipE R K := hKph
        _ ≤ D * (KL.card * KR.card) := Nat.mul_le_mul_left D hedges_le
    rwa [mul_comm, ← mul_assoc] at this
  have hu_lt_KL : u_cur < D * KL.card := by
    have hne : KR.Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h
      have : KR.card = 0 := by rw [h]; rfl
      rw [this, mul_zero] at hlt_ab; omega
    obtain ⟨y, hy⟩ := hne
    have hdeg := hKdg (inr y) (mem_filter.mp hy).2
    have hsub : (K.filter (R.Adj (inr y))).card ≤ KL.card := by
      have h1 : K.filter (R.Adj (inr y)) ⊆ KL.image inl := by
        intro v hv; have hv1 := (mem_filter.mp hv).1; have hb := hRb _ _ (mem_filter.mp hv).2
        cases v with
        | inl x => exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hv1⟩, rfl⟩
        | inr _ => simp at hb
      calc (K.filter (R.Adj (inr y))).card ≤ (KL.image inl).card := card_le_card h1
        _ = KL.card := card_image_of_injective _ (fun _ _ h => inl.inj h)
    calc u_cur < D * (K.filter (R.Adj (inr y))).card := hdeg
      _ ≤ D * KL.card := Nat.mul_le_mul_left D hsub
  have hu_lt_KR : u_cur < D * KR.card := by
    have hne : KL.Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h
      have : KL.card = 0 := by rw [h]; rfl
      rw [this, mul_zero, zero_mul] at hlt_ab; omega
    obtain ⟨x, hx⟩ := hne
    have hdeg := hKdg (inl x) (mem_filter.mp hx).2
    have hsub : (K.filter (R.Adj (inl x))).card ≤ KR.card := by
      have h1 : K.filter (R.Adj (inl x)) ⊆ KR.image inr := by
        intro v hv; have hv1 := (mem_filter.mp hv).1; have hb := hRb _ _ (mem_filter.mp hv).2
        cases v with
        | inr y => exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hv1⟩, rfl⟩
        | inl _ => simp at hb
      calc (K.filter (R.Adj (inl x))).card ≤ (KR.image inr).card := card_le_card h1
        _ = KR.card := card_image_of_injective _ (fun _ _ h => inr.inj h)
    calc u_cur < D * (K.filter (R.Adj (inl x))).card := hdeg
      _ ≤ D * KR.card := Nat.mul_le_mul_left D hsub
  let M := KL.card * KR.card - bipE R K
  have hM_le : M ≤ M_max := by
    have hbil := bilinear_corner_le D u_cur KL.card KR.card (m - 1) (3 * m - 2)
      hKL_le hKR_le (le_of_lt hu_lt_KL) (le_of_lt hu_lt_KR)
    have hlt_e : (KL.card + KR.card - 2) * u_cur < D * bipE R K := by
      calc (KL.card + KR.card - 2) * u_cur = (K.card - 2) * u_cur := by rw [hKcard]
        _ ≤ p2L K u_step := hphi_ge
        _ < D * bipE R K := hKph
    have hM_add : bipE R K + M = KL.card * KR.card := Nat.add_sub_of_le hedges_le
    have hDM : D * bipE R K + D * M = D * (KL.card * KR.card) := by
      rw [← Nat.mul_add, hM_add]
    have hge2 : 2 ≤ KL.card + KR.card := by omega
    have hge2' : 2 ≤ (m - 1) + (3 * m - 2) := by omega
    have h3 : D * M < D * M_max := by
      zify [hge2, hge2'] at hlt_e hDM hbil hM_spec ⊢
      linarith only [hlt_e, hDM, hbil, hM_spec]
    exact le_of_lt (lt_of_mul_lt_mul_left h3 (Nat.zero_le D))
  have hAB_mins : aK_min ≤ KL.card ∧ bK_min ≤ KR.card :=
    haK_spec KL.card KR.card hKL_le hKR_le hu_lt_KL hu_lt_KR hlt_ab
  let nonEdges := (KL ×ˢ KR).filter fun p => ¬ R.Adj (inl p.1) (inr p.2)
  have hnonEdges_card : nonEdges.card = M := by
    let E_in := (KL ×ˢ KR).filter fun p => R.Adj (inl p.1) (inr p.2)
    have hE_eq : E_in.card = bipE R K := by
      unfold bipE
      congr 1; ext p
      simp only [E_in, KL, KR, mem_filter, mem_product, mem_univ, true_and]; tauto
    have hpart := card_filter_add_not (KL ×ˢ KR)
      (fun p => R.Adj (inl p.1) (inr p.2))
    rw [Finset.card_product] at hpart
    change E_in.card + nonEdges.card = KL.card * KR.card at hpart
    rw [hE_eq] at hpart; omega
  let nonDegA : Fin aR → ℕ := fun x => (KR.filter fun y => ¬ R.Adj (inl x) (inr y)).card
  let nonDegB : Fin bR → ℕ := fun y => (KL.filter fun x => ¬ R.Adj (inl x) (inr y)).card
  have hsum_nonA : ∑ x ∈ KL, nonDegA x = M := by
    rw [← hnonEdges_card]
    have : nonEdges = KL.biUnion (fun x => (KR.filter fun y => ¬ R.Adj (inl x) (inr y)).image (fun y => (x, y))) := by
      ext ⟨x, y⟩
      simp only [nonEdges, mem_filter, mem_product, mem_biUnion, mem_image]
      constructor
      · rintro ⟨⟨hx, hy⟩, hna⟩; exact ⟨x, hx, y, ⟨hy, hna⟩, rfl⟩
      · rintro ⟨x', hx', y', ⟨hy', hna⟩, hpair⟩
        cases hpair; exact ⟨⟨hx', hy'⟩, hna⟩
    rw [this, card_biUnion]
    · refine sum_congr rfl fun x _ => ?_
      rw [card_image_of_injective _ (fun y1 y2 h => congrArg Prod.snd h)]
    · intro x1 _ x2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨y1, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨y2, _, h2⟩ := mem_image.mp hp2
      exact hne (congrArg Prod.fst h2).symm
  have hsum_nonB : ∑ y ∈ KR, nonDegB y = M := by
    rw [← hnonEdges_card]
    have : nonEdges = KR.biUnion (fun y => (KL.filter fun x => ¬ R.Adj (inl x) (inr y)).image (fun x => (x, y))) := by
      ext ⟨x, y⟩
      simp only [nonEdges, mem_filter, mem_product, mem_biUnion, mem_image]
      constructor
      · rintro ⟨⟨hx, hy⟩, hna⟩; exact ⟨y, hy, x, ⟨hx, hna⟩, rfl⟩
      · rintro ⟨y', hy', x', ⟨hx', hna⟩, hpair⟩
        cases hpair; exact ⟨⟨hx', hy'⟩, hna⟩
    rw [this, card_biUnion]
    · refine sum_congr rfl fun y _ => ?_
      rw [card_image_of_injective _ (fun x1 x2 h => congrArg Prod.fst h)]
    · intro y1 _ y2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨x1, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨x2, _, h2⟩ := mem_image.mp hp2
      exact hne (congrArg Prod.snd h2).symm
  let A_bad := KL.filter fun x => tA < nonDegA x
  let A_good := KL.filter fun x => nonDegA x ≤ tA
  let B_bad := KR.filter fun y => tB < nonDegB y
  let B_good := KR.filter fun y => nonDegB y ≤ tB
  have hA_bad_le : A_bad.card ≤ M_max / (tA + 1) := by
    have h1 : A_bad.card * (tA + 1) ≤ M := by
      rw [← hsum_nonA]
      calc A_bad.card * (tA + 1) = ∑ _ ∈ A_bad, (tA + 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ A_bad, nonDegA x := sum_le_sum fun x hx => (mem_filter.mp hx).2
        _ ≤ ∑ x ∈ KL, nonDegA x := sum_le_sum_of_subset (filter_subset _ _)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans h1 hM_le)
  have hB_bad_le : B_bad.card ≤ M_max / (tB + 1) := by
    have h1 : B_bad.card * (tB + 1) ≤ M := by
      rw [← hsum_nonB]
      calc B_bad.card * (tB + 1) = ∑ _ ∈ B_bad, (tB + 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ B_bad, nonDegB y := sum_le_sum fun y hy => (mem_filter.mp hy).2
        _ ≤ ∑ y ∈ KR, nonDegB y := sum_le_sum_of_subset (filter_subset _ _)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans h1 hM_le)
  have hA_split : KL.card = A_good.card + A_bad.card := by
    have h := card_filter_add_not KL (fun x => nonDegA x ≤ tA)
    have heq : KL.filter (fun x => ¬ nonDegA x ≤ tA) = A_bad := by
      ext x; simp only [A_bad, mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [heq] at h; exact h.symm
  have hB_split : KR.card = B_good.card + B_bad.card := by
    have h := card_filter_add_not KR (fun y => nonDegB y ≤ tB)
    have heq : KR.filter (fun y => ¬ nonDegB y ≤ tB) = B_bad := by
      ext y; simp only [B_bad, mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [heq] at h; exact h.symm
  obtain ⟨hAb_ok, hBb_ok, hcn_ok, hkg3, hBg2, hwg_le, hgain_gt⟩ := hgood_arith
  have hAg_le : A_good.card ≤ KL.card := card_le_card (filter_subset _ _)
  have haK_ge : aK_min ≤ KL.card := hAB_mins.1
  have hbK_ge : bK_min ≤ KR.card := hAB_mins.2
  let d_kgood := min (aK_min - tB - M_max / (tA + 1)) (bK_min - tA - M_max / (tB + 1))
  let k_good := d_kgood - 2
  let w_good := wBH (m + 1) 1 k_good
  have hdeg_Bg : ∀ y ∈ B_good, aK_min - tB - M_max / (tA + 1) ≤
      (A_good.filter fun x => R.Adj (inl x) (inr y)).card := by
    intro y hy
    have hnon : nonDegB y ≤ tB := (mem_filter.mp hy).2
    have h1 : A_good.card ≤ (A_good.filter fun x => R.Adj (inl x) (inr y)).card + nonDegB y := by
      have hpart := card_filter_add_not A_good
        (fun x => R.Adj (inl x) (inr y))
      have hsub : A_good.filter (fun x => ¬ R.Adj (inl x) (inr y)) ⊆
          KL.filter (fun x => ¬ R.Adj (inl x) (inr y)) :=
        filter_subset_filter _ (filter_subset _ _)
      have hle := card_le_card hsub
      change (A_good.filter (fun x => ¬ R.Adj (inl x) (inr y))).card ≤ nonDegB y at hle
      omega
    omega
  have hdeg_Ag : ∀ x ∈ A_good, bK_min - tA - M_max / (tB + 1) ≤
      (B_good.filter fun y => R.Adj (inl x) (inr y)).card := by
    intro x hx
    have hnon : nonDegA x ≤ tA := (mem_filter.mp hx).2
    have h1 : B_good.card ≤ (B_good.filter fun y => R.Adj (inl x) (inr y)).card + nonDegA x := by
      have hpart := card_filter_add_not B_good
        (fun y => R.Adj (inl x) (inr y))
      have hsub : B_good.filter (fun y => ¬ R.Adj (inl x) (inr y)) ⊆
          KR.filter (fun y => ¬ R.Adj (inl x) (inr y)) :=
        filter_subset_filter _ (filter_subset _ _)
      have hle := card_le_card hsub
      change (B_good.filter (fun y => ¬ R.Adj (inl x) (inr y))).card ≤ nonDegA x at hle
      omega
    omega
  have hatmost1 : (B_good.filter fun y => w_good < (attS C1 (fEmb (inr y))).card).card ≤ 1 :=
    core_Bgood_atmost1 hm hBG hKn hFE hBp hN2m C1 hRb hRf fEmb hfS hfAdj
      hfDC hNMC A_good B_good (le_trans hAg_le hKL_le) hdeg_Bg hdeg_Ag hcn_ok
      (by omega) (by omega) (by omega) hkg3
      (by dsimp only [k_good, d_kgood] at hkg3 ⊢; omega)
      (by dsimp only [k_good, d_kgood] at hkg3 ⊢; omega)
  let Bg_ok := B_good.filter fun y => (attS C1 (fEmb (inr y))).card ≤ w_good
  have hBg_ok_card : bK_min - M_max / (tB + 1) - 1 ≤ Bg_ok.card := by
    have hpart := card_filter_add_not B_good
      (fun y => (attS C1 (fEmb (inr y))).card ≤ w_good)
    have hneg : B_good.filter (fun y => ¬ (attS C1 (fEmb (inr y))).card ≤ w_good) =
        B_good.filter (fun y => w_good < (attS C1 (fEmb (inr y))).card) := by
      ext y; simp only [mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hneg] at hpart
    change Bg_ok.card + (B_good.filter fun y => w_good < (attS C1 (fEmb (inr y))).card).card = B_good.card at hpart
    omega
  let S_ok : Finset (Fin aR ⊕ Fin bR) := Bg_ok.image inr
  have hS_ok_sub : S_ok ⊆ K := by
    intro v hv; obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
  have hS_ok_card : S_ok.card = Bg_ok.card := card_image_of_injective _ Sum.inr_injective
  have hu_ok : ∀ v ∈ S_ok, u_cur + lam * (w_cap - w_good) ≤ u_step v := by
    intro v hv; obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    have hwy : (attS C1 (fEmb (inr y))).card ≤ w_good := (mem_filter.mp hy).2
    dsimp only [u_cur, u_step]
    have h1 : lam * (attS C1 (fEmb (inr y))).card ≤ lam * w_good := Nat.mul_le_mul_left lam hwy
    have h2 : lam * w_good + lam * (w_cap - w_good) = lam * w_cap := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hwg_le]
    omega
  have hsum_K_ge : K.card * u_cur + S_ok.card * (lam * (w_cap - w_good)) ≤ ∑ v ∈ K, u_step v := by
    rw [← Finset.sum_sdiff hS_ok_sub]
    have h1 : (K \ S_ok).card * u_cur ≤ ∑ v ∈ K \ S_ok, u_step v := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun v hv => hu_min v (mem_sdiff.mp hv).1
    have h2 : S_ok.card * (u_cur + lam * (w_cap - w_good)) ≤ ∑ v ∈ S_ok, u_step v := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum hu_ok
    have hsd : (K \ S_ok).card + S_ok.card = K.card := card_sdiff_add_card_eq_card hS_ok_sub
    have hEq : K.card * u_cur + S_ok.card * (lam * (w_cap - w_good)) =
        (K \ S_ok).card * u_cur + S_ok.card * (u_cur + lam * (w_cap - w_good)) := by
      rw [← hsd]; ring
    rw [hEq]
    exact Nat.add_le_add h1 h2
  have htop2_le : ((K.offDiag.image (fun p => u_step p.1 + u_step p.2)).max.getD 0) ≤
      2 * (u_cur + lam * w_cap) := by
    have hne : (K.offDiag.image (fun p => u_step p.1 + u_step p.2)).Nonempty := by
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < K.card)
      exact ⟨u_step x + u_step y, mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩⟩
    obtain ⟨mv, hmv⟩ := max_of_nonempty hne
    rw [hmv]; dsimp only [Option.getD]
    obtain ⟨⟨p, q⟩, _, hpq⟩ := mem_image.mp (Finset.mem_of_max hmv)
    dsimp only at hpq
    have hup : u_step p ≤ u_cur + lam * w_cap := by dsimp only [u_step, u_cur]; omega
    have huq : u_step q ≤ u_cur + lam * w_cap := by dsimp only [u_step, u_cur]; omega
    omega
  have hphi_lower : (K.card - 2) * u_cur + S_ok.card * (lam * (w_cap - w_good)) ≤
      p2L K u_step + 2 * lam * w_cap := by
    unfold p2L
    have hmul_sub : (K.card - 2) * u_cur + 2 * u_cur = K.card * u_cur := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hassoc : 2 * (u_cur + lam * w_cap) = 2 * u_cur + 2 * lam * w_cap := by ring
    omega
  have hbil := bilinear_corner_le D u_cur KL.card KR.card (m - 1) (3 * m - 2)
    hKL_le hKR_le (le_of_lt hu_lt_KL) (le_of_lt hu_lt_KR)
  have hge_gain : (bK_min - M_max / (tB + 1) - 1) * (lam * (w_cap - w_good)) ≤
      S_ok.card * (lam * (w_cap - w_good)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hK2 : 2 ≤ KL.card + KR.card := by omega
  have hAB2 : 2 ≤ (m - 1) + (3 * m - 2) := by omega
  rw [hKcard] at hphi_lower
  have hfinal_lt : (KL.card + KR.card - 2) * u_cur +
      (bK_min - M_max / (tB + 1) - 1) * (lam * (w_cap - w_good)) <
      D * (KL.card * KR.card) + 2 * lam * w_cap := by
    calc _ ≤ (KL.card + KR.card - 2) * u_cur + S_ok.card * (lam * (w_cap - w_good)) :=
          Nat.add_le_add_left hge_gain _
      _ ≤ p2L K u_step + 2 * lam * w_cap := hphi_lower
      _ < D * bipE R K + 2 * lam * w_cap := Nat.add_lt_add_right hKph _
      _ ≤ D * (KL.card * KR.card) + 2 * lam * w_cap :=
          Nat.add_le_add_right (Nat.mul_le_mul_left D hedges_le) _
  have hgain_assoc : 2 * lam * w_cap + D * M_max <
      (bK_min - M_max / (tB + 1) - 1) * (lam * (w_cap - w_good)) := by
    rw [← mul_assoc]; exact hgain_gt
  zify [hK2, hAB2] at hfinal_lt hbil hM_spec hgain_assoc
  linarith only [hfinal_lt, hbil, hM_spec, hgain_assoc]
def swapGraph {a b : ℕ} (G : SG (Fin a ⊕ Fin b)) : SG (Fin b ⊕ Fin a) :=
  { Adj := fun u v => G.Adj u.swap v.swap
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h.ne rfl⟩ }
def CObj.swap {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) :
    CObj (swapGraph B) m d where
  x := C.y
  y := fun i => C.x ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by have := i.isLt; omega)⟩
  hx := C.hy
  hy := fun i j hij => by
    have h1 := Fin.mk.inj (C.hx hij)
    have hi := i.isLt; have hj := j.isLt
    have hL : 0 < m + d := by omega
    have hi' : (i.val + 1) % (m + d) = if i.val + 1 < m + d then i.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have h1' : i.val + 1 = m + d := by omega
        rw [h1', Nat.mod_self]
    have hj' : (j.val + 1) % (m + d) = if j.val + 1 < m + d then j.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have h2' : j.val + 1 = m + d := by omega
        rw [h2', Nat.mod_self]
    rw [hi', hj'] at h1; split_ifs at h1 <;> exact Fin.ext (by omega)
  hxy := fun i => C.hyx i
  hyx := fun i => C.hxy ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by have := i.isLt; omega)⟩
lemma attS_swap_card {a b m d : ℕ} [NeZero (m + d)]
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) (v : Fin a ⊕ Fin b) :
    (attS C.swap v.swap).card = (attS C v).card := by
  have hL : 0 < m + d := NeZero.pos (m + d)
  cases v with
  | inl u =>
    change (attS C.swap (inr u)).card = (attS C (inl u)).card
    unfold attS
    congr 1; ext j; simp only [mem_filter, mem_univ, true_and]
    change B.Adj (inr (C.y (zFin j))) (inl u) ↔ B.Adj (inl u) (inr (C.y (zFin j)))
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | inr w =>
    change (attS C.swap (inl w)).card = (attS C (inr w)).card
    unfold attS
    refine card_bij (fun j _ => j + (1 : ZMod (m + d))) ?_ ?_ ?_
    · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have hval : zFin (j + (1 : ZMod (m + d))) = ⟨(j.val + 1) % (m + d), Nat.mod_lt _ hL⟩ := by
        apply Fin.ext; dsimp only [zFin]
        have h1 : (1 : ZMod (m + d)).val = 1 % (m + d) := by
          simpa using (ZMod.val_natCast (n := m + d) 1)
        rw [ZMod.val_add, h1, Nat.add_mod_mod]
      rw [hval]
      change B.Adj (inr w) (inl (C.x ⟨(j.val + 1) % (m + d), Nat.mod_lt _ hL⟩)) at hj
      exact hj.symm
    · intro j1 _ j2 _ heq; exact add_right_cancel heq
    · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
      refine ⟨i - (1 : ZMod (m + d)), mem_filter.mpr ⟨mem_univ _, ?_⟩, sub_add_cancel i 1⟩
      have hval : (⟨((i - (1 : ZMod (m + d))).val + 1) % (m + d), Nat.mod_lt _ hL⟩ : Fin (m + d)) = zFin i := by
        apply Fin.ext; dsimp only [zFin]
        have h1 : (1 : ZMod (m + d)).val = 1 % (m + d) := by
          simpa using (ZMod.val_natCast (n := m + d) 1)
        have h2 : ((i - (1 : ZMod (m + d))) + (1 : ZMod (m + d))).val = i.val := by rw [sub_add_cancel]
        rw [ZMod.val_add, h1, Nat.add_mod_mod] at h2; exact h2
      change B.Adj (inr w) (inl (C.x ⟨((i - (1 : ZMod (m + d))).val + 1) % (m + d), Nat.mod_lt _ hL⟩))
      rw [hval]; exact hi.symm
lemma cc_Bg {a b aR bR m D C lam steps w_cap tA tB M_max aK_min bK_min : ℕ}
    (hm : 10 ≤ m) (hD : 1 ≤ D)
    (hBG : BG_T) (hKn : KB_T) (hFE : FE_T) (hJVZ : JV_T)
    (haR_le : aR ≤ 3 * m - 2) (hbR_le : bR ≤ 3 * m - 2)
    {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m 1)
    {R : SG (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k' : ℕ, m ≤ k' → ¬ (cG (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C1 (fEmb v))
    (hNMC : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + 1 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = fEmb v}))
    (K : Finset (Fin aR ⊕ Fin bR))
    (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hC_ge : lam * w_cap + steps * D ≤ C)
    (hw_cap : letI : NeZero (m + 1) := ⟨by omega⟩
      ∀ v ∈ K, (attS C1 (fEmb v)).card ≤ w_cap)
    (hKph : letI : NeZero (m + 1) := ⟨by omega⟩
      p2L K (fun v => C - lam * (attS C1 (fEmb v)).card - steps * D) < D * bipE R K)
    (hKdg : let u_cur := C - lam * w_cap - steps * D
      ∀ v ∈ K, u_cur < D * (K.filter (R.Adj v)).card)
    (h_vz : let u_cur := C - lam * w_cap - steps * D
      D * ((m + 3) / 2 - 1) ≤ u_cur)
    (hM_spec : let u_cur := C - lam * w_cap - steps * D
      D * (m - 1) * (3 * m - 2) ≤ u_cur * (m - 1 + (3 * m - 2) - 2) + D * M_max)
    (haK_spec : let u_cur := C - lam * w_cap - steps * D
      ∀ aK bK : ℕ, aK ≤ m - 1 → bK ≤ 3 * m - 2 → u_cur < D * aK → u_cur < D * bK →
        u_cur * (aK + bK - 2) < D * aK * bK → aK_min ≤ aK ∧ bK_min ≤ bK)
    (hgood_arith :
      let A_bad_max := M_max / (tA + 1)
      let B_bad_max := M_max / (tB + 1)
      let B_good_min := bK_min - B_bad_max
      let d_kgood := min (aK_min - tB - A_bad_max) (bK_min - tA - B_bad_max)
      let k_good := d_kgood - 2
      let w_good := wBH (m + 1) 1 k_good
      A_bad_max + tB + 4 ≤ aK_min ∧
      B_bad_max + tA + 4 ≤ bK_min ∧
      m + 2 ≤ 2 * (aK_min - tB - A_bad_max) ∧
      3 ≤ k_good ∧
      2 ≤ B_good_min ∧
      w_good ≤ w_cap ∧
      2 * lam * w_cap + D * M_max < (B_good_min - 1) * lam * (w_cap - w_good)) :
    False := by
  letI : NeZero (m + 1) := ⟨by omega⟩
  have hdeg_vz : ∀ v ∈ K, (m + 3) / 2 ≤ (K.filter (R.Adj v)).card := by
    intro v hv; have h1 := hKdg v hv
    have h2 : (m + 3) / 2 - 1 < (K.filter (R.Adj v)).card := by nlinarith
    omega
  rcases vz_min_side_le (by omega) hJVZ hRb hRf K hKc hK2c hdeg_vz with hL | hR
  · have hKR_le : (univ.filter fun y : Fin bR => inr y ∈ K).card ≤ 3 * m - 2 := by
      calc _ ≤ (univ : Finset (Fin bR)).card := card_filter_le _ _
        _ = bR := card_fin bR
        _ ≤ 3 * m - 2 := hbR_le
    exact cc_Bg_left hm hD hBG hKn hFE hBp hN2m C1 hRb hRf
      fEmb hfS hfAdj hfDC hNMC K hK4 hL hKR_le hC_ge hw_cap hKph hKdg
      hM_spec haK_spec hgood_arith
  ·
    let B' := swapGraph B
    let R' := swapGraph R
    let K' : Finset (Fin bR ⊕ Fin aR) := K.image Sum.swap
    let fEmb' : (Fin bR ⊕ Fin aR) ↪ (Fin b ⊕ Fin a) :=
      ⟨fun v => (fEmb v.swap).swap, fun u v h =>
        (Equiv.sumComm (Fin bR) (Fin aR)).injective (fEmb.injective ((Equiv.sumComm (Fin a) (Fin b)).injective h))⟩
    have hB'_bip : ∀ u v, B'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
      intro u v h; dsimp only [B', swapGraph] at h; have h1 := hBp u.swap v.swap h; cases u <;> cases v <;> simp at h1 ⊢
    have hR'_bip : ∀ u v, R'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
      intro u v h; dsimp only [R', swapGraph] at h; have h1 := hRb u.swap v.swap h; cases u <;> cases v <;> simp at h1 ⊢
    have hB'_no2m : ¬ (cG (2 * m) ⊑ B') := fun h =>
      hN2m (h.trans ⟨⟨⟨Sum.swap, fun h1 => h1⟩, (Equiv.sumComm (Fin b) (Fin a)).injective⟩⟩)
    have hR'_free : ∀ k' : ℕ, m ≤ k' → ¬ (cG (2 * k') ⊑ R') := fun k' hk' h =>
      hRf k' hk' (h.trans ⟨⟨⟨Sum.swap, fun h1 => h1⟩, (Equiv.sumComm (Fin bR) (Fin aR)).injective⟩⟩)
    have hfS' : ∀ v, (fEmb' v).isLeft ↔ v.isLeft := by
      intro v; dsimp only [fEmb']
      cases v with
      | inl y =>
        have h1 := hfS (inr y)
        change (fEmb (inr y)).swap.isLeft = true ↔ true = true
        cases h : fEmb (inr y) with
        | inl x0 => exfalso; have := h1.mp (by rw [h]; rfl); cases this
        | inr y0 => exact Iff.rfl
      | inr x =>
        have h1 := hfS (inl x)
        change (fEmb (inl x)).swap.isLeft = true ↔ false = true
        cases h : fEmb (inl x) with
        | inl x0 => exact Iff.rfl
        | inr y0 => exfalso; have := h1.mpr rfl; rw [h] at this; cases this
    have hfDisj' : ∀ v, ¬ inC C1.swap (fEmb' v) := by
      intro v hm'
      apply hfDC v.swap
      change inC C1.swap (fEmb v.swap).swap at hm'
      cases h : fEmb v.swap with
      | inl u =>
        rw [h] at hm'; dsimp only [Sum.swap, inC, CObj.rSet, CObj.swap] at hm'
        obtain ⟨i, _, hi⟩ := mem_image.mp hm'
        exact mem_image.mpr ⟨⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩, mem_univ _, hi⟩
      | inr w =>
        rw [h] at hm'; dsimp only [Sum.swap, inC, CObj.lSet, CObj.swap] at hm'
        exact hm'
    have hswap_inj1 : Function.Injective (Sum.swap : Fin aR ⊕ Fin bR → Fin bR ⊕ Fin aR) :=
      fun u v h => by simpa using congrArg Sum.swap h
    have hswap_inj2 : Function.Injective (Sum.swap : Fin bR ⊕ Fin aR → Fin aR ⊕ Fin bR) :=
      fun u v h => by simpa using congrArg Sum.swap h
    have hswap_injB : Function.Injective (Sum.swap : Fin b ⊕ Fin a → Fin a ⊕ Fin b) :=
      fun u v h => by simpa using congrArg Sum.swap h
    have hnoMid' : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + 1 →
        ¬ (cG (2 * k') ⊑ B'.induce {z | inC C1.swap z ∨ z = fEmb' v}) := by
      intro v k' hk1 hk2 hcyc
      have hcopy : B'.induce {z | inC C1.swap z ∨ z = fEmb' v} ⊑
          B.induce {z | inC C1 z ∨ z = fEmb v.swap} := by
        refine ⟨⟨⟨fun z => ⟨z.val.swap, ?_⟩, fun h => h⟩, fun u w h => Subtype.ext (hswap_injB (congrArg Subtype.val h))⟩⟩
        rcases z.property with hzC | hzv
        · left; cases h : z.val with
          | inl y => rw [h] at hzC; exact hzC
          | inr x =>
            rw [h] at hzC; dsimp only [inC, CObj.rSet, CObj.swap] at hzC
            obtain ⟨i, _, hi⟩ := mem_image.mp hzC
            exact mem_image.mpr ⟨⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩, mem_univ _, hi⟩
        · right; rw [hzv]; exact Sum.swap_swap (fEmb v.swap)
      exact hNMC v.swap k' hk1 hk2 (hcyc.trans hcopy)
    have hK'4 : 4 ≤ K'.card := by rw [card_image_of_injective _ hswap_inj1]; exact hK4
    have hK'L : (univ.filter fun y : Fin bR => inl y ∈ K').card ≤ m - 1 := by
      have heq : (univ.filter fun y : Fin bR => inl y ∈ K') =
          (univ.filter fun y : Fin bR => inr y ∈ K) := by
        ext y; simp only [K', mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun ⟨v, hv, he⟩ => by cases v <;> simp at he; subst he; exact hv,
               fun hy => ⟨inr y, hy, rfl⟩⟩
      rw [heq]; exact hR
    have hK'R : (univ.filter fun x : Fin aR => inr x ∈ K').card ≤ 3 * m - 2 := by
      calc _ ≤ (univ : Finset (Fin aR)).card := card_filter_le _ _
        _ = aR := card_fin aR
        _ ≤ 3 * m - 2 := haR_le
    have hw_eq : ∀ v : Fin bR ⊕ Fin aR,
        (attS C1.swap (fEmb' v)).card = (attS C1 (fEmb v.swap)).card := fun v =>
      attS_swap_card C1 (fEmb v.swap)
    have hw_cap' : ∀ v ∈ K', (attS C1.swap (fEmb' v)).card ≤ w_cap := by
      intro v hv; obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      rw [hw_eq]; simpa using hw_cap w hw
    have hphi' : p2L K' (fun v => C - lam * (attS C1.swap (fEmb' v)).card - steps * D) <
        D * bipE R' K' := by
      have hphi_eq : p2L K' (fun v => C - lam * (attS C1.swap (fEmb' v)).card - steps * D) =
          p2L K (fun v => C - lam * (attS C1 (fEmb v)).card - steps * D) := by
        unfold p2L
        have hsum : ∑ v ∈ K', (C - lam * (attS C1.swap (fEmb' v)).card - steps * D) =
            ∑ w ∈ K, (C - lam * (attS C1 (fEmb w)).card - steps * D) := by
          rw [Finset.sum_image (fun _ _ _ _ h => hswap_inj1 h)]
          refine sum_congr rfl fun w _ => by rw [hw_eq]; simp
        have himg : (K'.offDiag.image (fun p =>
            (C - lam * (attS C1.swap (fEmb' p.1)).card - steps * D) +
            (C - lam * (attS C1.swap (fEmb' p.2)).card - steps * D))) =
            (K.offDiag.image (fun p =>
            (C - lam * (attS C1 (fEmb p.1)).card - steps * D) +
            (C - lam * (attS C1 (fEmb p.2)).card - steps * D))) := by
          ext n; simp only [mem_image, mem_offDiag]
          constructor
          · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
            obtain ⟨w1, hw1, rfl⟩ := mem_image.mp hv1
            obtain ⟨w2, hw2, rfl⟩ := mem_image.mp hv2
            refine ⟨(w1, w2), ⟨hw1, hw2, fun h => hne (congrArg Sum.swap h)⟩, ?_⟩
            rw [hw_eq, hw_eq]; simp
          · rintro ⟨⟨w1, w2⟩, ⟨hw1, hw2, hne⟩, rfl⟩
            refine ⟨(w1.swap, w2.swap), ⟨mem_image_of_mem _ hw1, mem_image_of_mem _ hw2,
              fun h => hne (hswap_inj1 h)⟩, ?_⟩
            rw [hw_eq, hw_eq]; simp
        rw [hsum, himg]
      have hedges_eq : bipE R' K' = bipE R K := by
        unfold bipE
        refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [mem_filter, mem_univ, true_and, K', mem_image] at hp ⊢
          obtain ⟨w1, hw1, h1⟩ := hp.1; obtain ⟨w2, hw2, h2⟩ := hp.2.1
          have h1' : w1 = inr p.1 := by cases w1 <;> simp at h1; subst h1; rfl
          have h2' : w2 = inl p.2 := by cases w2 <;> simp at h2; subst h2; rfl
          exact ⟨h2' ▸ hw2, h1' ▸ hw1, hp.2.2.symm⟩
        · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
          refine ⟨(q.2, q.1), mem_filter.mpr ⟨mem_univ _,
            mem_image.mpr ⟨inr q.2, hq.2.1, rfl⟩,
            mem_image.mpr ⟨inl q.1, hq.1, rfl⟩, hq.2.2.symm⟩, rfl⟩
      rw [hphi_eq, hedges_eq]; exact hKph
    have hdeg' : ∀ v ∈ K', C - lam * w_cap - steps * D < D * (K'.filter (R'.Adj v)).card := by
      intro v hv; obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      have hcard : (K'.filter (R'.Adj w.swap)).card = (K.filter (R.Adj w)).card := by
        refine card_bij (fun z _ => z.swap) ?_ (fun _ _ _ _ h => hswap_inj2 h) ?_
        · intro z hz; obtain ⟨u, hu, rfl⟩ := mem_image.mp (mem_filter.mp hz).1
          exact mem_filter.mpr ⟨by simpa using hu, by simpa [R', swapGraph] using (mem_filter.mp hz).2⟩
        · intro u hu
          exact ⟨u.swap, mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hu).1,
            by simpa [R', swapGraph] using (mem_filter.mp hu).2⟩, by simp⟩
      rw [hcard]; exact hKdg w hw
    exact cc_Bg_left hm hD hBG hKn hFE hB'_bip hB'_no2m C1.swap hR'_bip hR'_free
      fEmb' hfS' (fun u v h => by
        change B.Adj (fEmb u.swap).swap.swap (fEmb v.swap).swap.swap
        rw [Sum.swap_swap, Sum.swap_swap]
        exact hfAdj u.swap v.swap h) hfDisj' hnoMid' K' hK'4 hK'L hK'R hC_ge
      hw_cap' hphi' hdeg' hM_spec haK_spec hgood_arith
def r1S (L d D C lam : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, w => (C - lam * w, w)
  | n + 1, w =>
    let (u_prev, w_prev) := r1S L d D C lam n w
    let k := u_prev / D - 1
    let w_new := min w_prev (wBH L d k)
    (C - lam * w_new - (n + 1) * D, w_new)
lemma r1S_fst (L d D C lam steps w : ℕ) :
    (r1S L d D C lam steps w).1 = C - lam * (r1S L d D C lam steps w).2 - steps * D := by
  cases steps with
  | zero => simp [r1S]
  | succ n => simp only [r1S]
lemma iter_r1_core {a b aR bR m d D C lam w_max : ℕ}
    (hm : 10 ≤ m) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hBG : BG_T) (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T)
    {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m d)
    {R : SG (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k' : ℕ, m ≤ k' → ¬ (cG (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C1 (fEmb v))
    (hNMC : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = fEmb v}))
    (hw_init : letI : NeZero (m + d) := ⟨by omega⟩
      ∀ v : Fin aR ⊕ Fin bR, (attS C1 (fEmb v)).card ≤ w_max)
    (habR : 3 ≤ aR + bR)
    (hphi_init : letI : NeZero (m + d) := ⟨by omega⟩
      p2L (univ : Finset (Fin aR ⊕ Fin bR))
        (fun v => C - lam * (attS C1 (fEmb v)).card) < D * bipE R univ)
    (steps : ℕ)
    (hge4D : ∀ t : ℕ, t < steps → 4 * D ≤ (r1S (m + d) d D C lam t w_max).1)
    (hge2D : 2 * D ≤ C - lam * w_max) :
    letI : NeZero (m + d) := ⟨by omega⟩
    let st := r1S (m + d) d D C lam steps w_max
    ∃ K : Finset (Fin aR ⊕ Fin bR),
      4 ≤ K.card ∧
      (∀ v ∈ K, (attS C1 (fEmb v)).card ≤ st.2) ∧
      (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      p2L K (fun v => C - lam * (attS C1 (fEmb v)).card - steps * D) < D * bipE R K ∧
      ∀ v ∈ K, st.1 < D * (K.filter (R.Adj v)).card := by
  letI : NeZero (m + d) := ⟨by omega⟩
  induction steps with
  | zero =>
    have hu_min0 : ∀ v : Fin aR ⊕ Fin bR, C - lam * w_max ≤ C - lam * (attS C1 (fEmb v)).card := by
      intro v; have := Nat.mul_le_mul_left lam (hw_init v); omega
    obtain ⟨K0, hK4, hc, h2c, h3c, hphi, hdeg⟩ :=
      hT2.1 D aR bR (C - lam * w_max) hD hge2D habR R hRb
        (fun v => C - lam * (attS C1 (fEmb v)).card) hu_min0 hphi_init
    refine ⟨K0, hK4, fun v _ => hw_init v, hc, h2c, h3c, ?_, hdeg⟩
    simpa [Nat.zero_mul, Nat.sub_zero] using hphi
  | succ n ih =>
    obtain ⟨Kn, hK4, hwn, hc, h2c, h3c, hphi, hdeg⟩ := ih (fun t ht => hge4D t (by omega))
    let stn := r1S (m + d) d D C lam n w_max
    have h4Dn : 4 * D ≤ stn.1 := hge4D n (by omega)
    have humin_n : ∀ v ∈ Kn, stn.1 ≤ C - lam * (attS C1 (fEmb v)).card - n * D := by
      intro v hv
      have h1 := Nat.mul_le_mul_left lam (hwn v hv)
      have hst_eq : stn.1 = C - lam * stn.2 - n * D := r1S_fst (m + d) d D C lam n w_max
      dsimp only [stn] at h1 hst_eq ⊢; omega
    obtain ⟨Kn1, hKn1_sub, hK4', hw', hc', h2c', h3c', hphi', hdeg'⟩ :=
      sc_step hm hd hD h4Dn hBG hKn hFE hT2 hBp hN2m C1
        hRb hRf fEmb hfS hfAdj hfDC hNMC Kn
        (fun v => C - lam * (attS C1 (fEmb v)).card - n * D)
        hK4 hc h2c h3c humin_n hphi hdeg
    have hk_eq : stn.1 / D + 1 - 2 = stn.1 / D - 1 := by omega
    have hw_new : ∀ v ∈ Kn1, (attS C1 (fEmb v)).card ≤ (r1S (m + d) d D C lam (n + 1) w_max).2 := by
      intro v hv
      have hprev := hwn v (hKn1_sub hv)
      have hcur := hw' v hv
      dsimp only [r1S]
      rw [← hk_eq]
      exact le_min hprev hcur
    have hfn_eq : (fun v => C - lam * (attS C1 (fEmb v)).card - n * D - D) =
        (fun v => C - lam * (attS C1 (fEmb v)).card - (n + 1) * D) := by
      funext v; rw [Nat.sub_sub, Nat.add_mul, one_mul]
    rw [hfn_eq] at hphi'
    let st1 := r1S (m + d) d D C lam (n + 1) w_max
    by_cases hst_ge : 2 * D ≤ st1.1
    · have humin_1 : ∀ v ∈ Kn1, st1.1 ≤ C - lam * (attS C1 (fEmb v)).card - (n + 1) * D := by
        intro v hv
        have h1 := Nat.mul_le_mul_left lam (hw_new v hv)
        dsimp only [st1, r1S] at h1 ⊢; omega
      obtain ⟨K', hK'sub, hK'4, hK'c, hK'2c, hK'3c, hK'phi, hK'deg⟩ :=
        reex hD hst_ge hT2 hRb Kn1 _ (by omega) humin_1 hphi'
      exact ⟨K', hK'4, fun v hv => hw_new v (hK'sub hv), hK'c, hK'2c, hK'3c, hK'phi, hK'deg⟩
    · exact ⟨Kn1, hK4', hw_new, hc', h2c', h3c', hphi', fun v hv =>
        lt_of_le_of_lt (by dsimp only [st1, stn] at hst_ge h4Dn ⊢; omega) (hdeg' v hv)⟩
lemma r2_one_round {a b aR bR m d1 d2 c0 w_cap w1M w2M off u_cur u_next : ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hu_lo : 6 ≤ u_cur) (hunext_lo : 2 ≤ u_next)
    (hBG : BG_T) (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T)
    {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    {R : SG (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k' : ℕ, m ≤ k' → ¬ (cG (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfD1 : ∀ v, ¬ inC C1 (fEmb v)) (hfD2 : ∀ v, ¬ inC C2 (fEmb v))
    (hnoMid1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = fEmb v}))
    (hNM2 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d2 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C2 z ∨ z = fEmb v}))
    (hw1_all : letI : NeZero (m + d1) := ⟨by omega⟩; ∀ v, (attS C1 (fEmb v)).card ≤ w1M)
    (hw2_all : letI : NeZero (m + d2) := ⟨by omega⟩; ∀ v, (attS C2 (fEmb v)).card ≤ w2M)
    (K : Finset (Fin aR ⊕ Fin bR))
    (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hK3c : ∀ x y : (K : Set (Fin aR ⊕ Fin bR)), x ≠ y →
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected)
    (hKum : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
      ∀ v ∈ K, u_cur ≤ c0 - min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card) w_cap - off)
    (hKph : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
      p2L K (fun v => c0 - min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card) w_cap - off) <
        1 * bipE R K)
    (hKdg : ∀ v ∈ K, u_cur < 1 * (K.filter (R.Adj v)).card)
    (hstA :
      u_next ≤ c0 - (min w1M (wBH (m + d1) d1 (u_cur - 1)) +
        min w2M (wBH (m + d2) d2 (u_cur - 2))) - (off + 2)) :
    letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
    ∃ K' : Finset (Fin aR ⊕ Fin bR),
      4 ≤ K'.card ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      (∀ v ∈ K', u_next ≤ c0 - min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card) w_cap - (off + 2)) ∧
      p2L K' (fun v => c0 - min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card) w_cap - (off + 2)) <
        1 * bipE R K' ∧
      ∀ v ∈ K', u_next < 1 * (K'.filter (R.Adj v)).card := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  let u0 : Fin aR ⊕ Fin bR → ℕ := fun v =>
    c0 - min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card) w_cap - off
  obtain ⟨K1, hK1s, h1_4, hK1_w1, h1_c, h1_2c, h1_3c, h1p, h1d⟩ :=
    sc_step hm hd1 (le_refl 1) (by omega : 4 * 1 ≤ u_cur)
      hBG hKn hFE hT2 hBp hN2m C1 hRb hRf fEmb hfS hfAdj hfD1 hnoMid1
      K u0 hK4 hKc hK2c hK3c hKum hKph hKdg
  have hK1_umin : ∀ v ∈ K1, u_cur - 1 ≤ u0 v - 1 := fun v hv => Nat.sub_le_sub_right (hKum v (hK1s hv)) 1
  obtain ⟨K2, hK2s, h2_4, hK2_w2, _, _, _, h2p, _⟩ :=
    sc_step hm hd2 (le_refl 1) (by omega : 4 * 1 ≤ u_cur - 1)
      hBG hKn hFE hT2 hBp hN2m C2 hRb hRf fEmb hfS hfAdj hfD2 hNM2
      K1 (fun v => u0 v - 1) h1_4 h1_c h1_2c h1_3c hK1_umin h1p h1d
  have hfn2 : (fun v => u0 v - 1 - 1) = (fun v => c0 - min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card) w_cap - (off + 2)) := by
    funext v; dsimp only [u0]; omega
  rw [hfn2] at h2p
  have hK2_umin : ∀ v ∈ K2, u_next ≤ c0 - min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card) w_cap - (off + 2) := by
    intro v hv
    have hw1 := hK1_w1 v (hK2s hv); have hw2 := hK2_w2 v hv
    have ht1 : u_cur / 1 + 1 - 2 = u_cur - 1 := by omega
    have ht2 : (u_cur - 1) / 1 + 1 - 2 = u_cur - 2 := by omega
    rw [ht1] at hw1; rw [ht2] at hw2
    have h1 : (attS C1 (fEmb v)).card ≤ min w1M (wBH (m + d1) d1 (u_cur - 1)) :=
      le_min (hw1_all v) hw1
    have h2 : (attS C2 (fEmb v)).card ≤ min w2M (wBH (m + d2) d2 (u_cur - 2)) :=
      le_min (hw2_all v) hw2
    have hmin_le : min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card) w_cap ≤
        min w1M (wBH (m + d1) d1 (u_cur - 1)) + min w2M (wBH (m + d2) d2 (u_cur - 2)) :=
      le_trans (min_le_left _ w_cap) (Nat.add_le_add h1 h2)
    exact le_trans hstA (Nat.sub_le_sub_right (Nat.sub_le_sub_left hmin_le c0) (off + 2))
  obtain ⟨K', hK'sub, hK'4, hK'c, hK'2c, hK'3c, hK'phi, hK'deg⟩ :=
    reex (le_refl 1) (by omega) hT2 hRb K2 _ (by omega) hK2_umin h2p
  exact ⟨K', hK'4, hK'c, hK'2c, hK'3c, fun v hv => hK2_umin v (hK'sub hv), hK'phi, hK'deg⟩
lemma r3_1rD {a b aR bR m d1 d2 d3 D C w_cap w1_c w2_c w3_c off u_cur u_next : ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hd3 : 1 ≤ d3) (hD : 1 ≤ D)
    (hu_lo : 6 * D ≤ u_cur) (hunext_lo : 2 * D ≤ u_next)
    (hBG : BG_T) (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T)
    {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m d1) (C2 : CObj B m d2) (C3 : CObj B m d3)
    {R : SG (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k' : ℕ, m ≤ k' → ¬ (cG (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfD1 : ∀ v, ¬ inC C1 (fEmb v)) (hfD2 : ∀ v, ¬ inC C2 (fEmb v)) (hfD3 : ∀ v, ¬ inC C3 (fEmb v))
    (hnoMid1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = fEmb v}))
    (hNM2 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d2 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C2 z ∨ z = fEmb v}))
    (hNM3 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d3 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C3 z ∨ z = fEmb v}))
    (K : Finset (Fin aR ⊕ Fin bR))
    (hK4 : 4 ≤ K.card)
    (hK_w1 : letI : NeZero (m + d1) := ⟨by omega⟩; ∀ v ∈ K, (attS C1 (fEmb v)).card ≤ w1_c)
    (hK_w2 : letI : NeZero (m + d2) := ⟨by omega⟩; ∀ v ∈ K, (attS C2 (fEmb v)).card ≤ w2_c)
    (hK_w3 : letI : NeZero (m + d3) := ⟨by omega⟩; ∀ v ∈ K, (attS C3 (fEmb v)).card ≤ w3_c)
    (hKc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hK3c : ∀ x y : (K : Set (Fin aR ⊕ Fin bR)), x ≠ y →
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected)
    (hKum : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
      ∀ v ∈ K, u_cur ≤ C - D * min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
        (attS C3 (fEmb v)).card) w_cap - off)
    (hKph : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
      p2L K (fun v => C - D * min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
        (attS C3 (fEmb v)).card) w_cap - off) < D * bipE R K)
    (hKdg : ∀ v ∈ K, u_cur < D * (K.filter (R.Adj v)).card)
    (hstA :
      let w1_n := min w1_c (wBH (m + d1) d1 (u_cur / D - 1))
      let w2_n := min w2_c (wBH (m + d2) d2 ((u_cur - D) / D - 1))
      let w3_n := min w3_c (wBH (m + d3) d3 ((u_cur - 2 * D) / D - 1))
      u_next ≤ C - D * (w1_n + w2_n + w3_n) - (off + 3 * D)) :
    letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
    let w1_n := min w1_c (wBH (m + d1) d1 (u_cur / D - 1))
    let w2_n := min w2_c (wBH (m + d2) d2 ((u_cur - D) / D - 1))
    let w3_n := min w3_c (wBH (m + d3) d3 ((u_cur - 2 * D) / D - 1))
    ∃ K' : Finset (Fin aR ⊕ Fin bR),
      4 ≤ K'.card ∧
      (∀ v ∈ K', (attS C1 (fEmb v)).card ≤ w1_n) ∧
      (∀ v ∈ K', (attS C2 (fEmb v)).card ≤ w2_n) ∧
      (∀ v ∈ K', (attS C3 (fEmb v)).card ≤ w3_n) ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      (∀ v ∈ K', u_next ≤ C - D * min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
        (attS C3 (fEmb v)).card) w_cap - (off + 3 * D)) ∧
      p2L K' (fun v => C - D * min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
        (attS C3 (fEmb v)).card) w_cap - (off + 3 * D)) < D * bipE R K' ∧
      ∀ v ∈ K', u_next < D * (K'.filter (R.Adj v)).card := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
  let u0 : Fin aR ⊕ Fin bR → ℕ := fun v =>
    C - D * min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
      (attS C3 (fEmb v)).card) w_cap - off
  obtain ⟨K1, hK1s, h1_4, hK1_w1, h1_c, h1_2c, h1_3c, h1p, h1d⟩ :=
    sc_step hm hd1 hD (by omega : 4 * D ≤ u_cur)
      hBG hKn hFE hT2 hBp hN2m C1 hRb hRf fEmb hfS hfAdj hfD1 hnoMid1
      K u0 hK4 hKc hK2c hK3c hKum hKph hKdg
  have hK1_umin : ∀ v ∈ K1, u_cur - D ≤ u0 v - D := fun v hv => Nat.sub_le_sub_right (hKum v (hK1s hv)) D
  obtain ⟨K2, hK2s, h2_4, hK2_w2, h2_c, h2_2c, h2_3c, h2p, h2d⟩ :=
    sc_step hm hd2 hD (by omega : 4 * D ≤ u_cur - D)
      hBG hKn hFE hT2 hBp hN2m C2 hRb hRf fEmb hfS hfAdj hfD2 hNM2
      K1 (fun v => u0 v - D) h1_4 h1_c h1_2c h1_3c hK1_umin h1p h1d
  have hK2_umin : ∀ v ∈ K2, u_cur - 2 * D ≤ u0 v - D - D := fun v hv => by
    have := hK1_umin v (hK2s hv); omega
  have h2d' : ∀ v ∈ K2, u_cur - 2 * D < D * (K2.filter (R.Adj v)).card := fun v hv => by
    have := h2d v hv; omega
  obtain ⟨K3, hK3s, h3_4, hK3_w3, _, _, _, h3p, _⟩ :=
    sc_step hm hd3 hD (by omega : 4 * D ≤ u_cur - 2 * D)
      hBG hKn hFE hT2 hBp hN2m C3 hRb hRf fEmb hfS hfAdj hfD3 hNM3
      K2 (fun v => u0 v - D - D) h2_4 h2_c h2_2c h2_3c hK2_umin h2p h2d'
  have hfn3 : (fun v => u0 v - D - D - D) = (fun v =>
      C - D * min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
        (attS C3 (fEmb v)).card) w_cap - (off + 3 * D)) := by
    funext v; dsimp only [u0]; omega
  rw [hfn3] at h3p
  have ht1 : u_cur / D + 1 - 2 = u_cur / D - 1 := by omega
  have ht2 : (u_cur - D) / D + 1 - 2 = (u_cur - D) / D - 1 := by omega
  have ht3 : (u_cur - 2 * D) / D + 1 - 2 = (u_cur - 2 * D) / D - 1 := by omega
  have hw1_K3 : ∀ v ∈ K3, (attS C1 (fEmb v)).card ≤ min w1_c (wBH (m + d1) d1 (u_cur / D - 1)) := by
    intro v hv; have h := hK1_w1 v (hK2s (hK3s hv)); rw [ht1] at h
    exact le_min (hK_w1 v (hK1s (hK2s (hK3s hv)))) h
  have hw2_K3 : ∀ v ∈ K3, (attS C2 (fEmb v)).card ≤ min w2_c (wBH (m + d2) d2 ((u_cur - D) / D - 1)) := by
    intro v hv; have h := hK2_w2 v (hK3s hv); rw [ht2] at h
    exact le_min (hK_w2 v (hK1s (hK2s (hK3s hv)))) h
  have hw3_K3 : ∀ v ∈ K3, (attS C3 (fEmb v)).card ≤ min w3_c (wBH (m + d3) d3 ((u_cur - 2 * D) / D - 1)) := by
    intro v hv; have h := hK3_w3 v hv; rw [ht3] at h
    exact le_min (hK_w3 v (hK1s (hK2s (hK3s hv)))) h
  have hK3_umin : ∀ v ∈ K3, u_next ≤ C - D * min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
      (attS C3 (fEmb v)).card) w_cap - (off + 3 * D) := by
    intro v hv
    have hsum := Nat.add_le_add (Nat.add_le_add (hw1_K3 v hv) (hw2_K3 v hv)) (hw3_K3 v hv)
    have hmin_le : min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
        (attS C3 (fEmb v)).card) w_cap ≤
        min w1_c (wBH (m + d1) d1 (u_cur / D - 1)) +
        min w2_c (wBH (m + d2) d2 ((u_cur - D) / D - 1)) +
        min w3_c (wBH (m + d3) d3 ((u_cur - 2 * D) / D - 1)) :=
      le_trans (min_le_left _ w_cap) hsum
    have hmul := Nat.mul_le_mul_left D hmin_le
    exact le_trans hstA (Nat.sub_le_sub_right (Nat.sub_le_sub_left hmul C) (off + 3 * D))
  obtain ⟨K', hK'sub, hK'4, hK'c, hK'2c, hK'3c, hK'phi, hK'deg⟩ :=
    reex hD hunext_lo hT2 hRb K3 _ (by omega) hK3_umin h3p
  exact ⟨K', hK'4, fun v hv => hw1_K3 v (hK'sub hv), fun v hv => hw2_K3 v (hK'sub hv),
    fun v hv => hw3_K3 v (hK'sub hv), hK'c, hK'2c, hK'3c, fun v hv => hK3_umin v (hK'sub hv), hK'phi, hK'deg⟩
lemma r3_prD {a b aR bR m d1 d2 d3 D C w_cap w1_c w2_c w3_c u_cur u_next : ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hd3 : 1 ≤ d3) (hD : 1 ≤ D)
    (hu_lo : 5 * D ≤ u_cur) (hunext_lo : 2 * D ≤ u_next)
    (hBG : BG_T) (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T)
    {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m d1) (C2 : CObj B m d2) (C3 : CObj B m d3)
    {R : SG (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k' : ℕ, m ≤ k' → ¬ (cG (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfD1 : ∀ v, ¬ inC C1 (fEmb v)) (hfD2 : ∀ v, ¬ inC C2 (fEmb v))
    (hnoMid1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = fEmb v}))
    (hNM2 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d2 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C2 z ∨ z = fEmb v}))
    (K : Finset (Fin aR ⊕ Fin bR))
    (hK4 : 4 ≤ K.card)
    (hK_w1 : letI : NeZero (m + d1) := ⟨by omega⟩; ∀ v ∈ K, (attS C1 (fEmb v)).card ≤ w1_c)
    (hK_w2 : letI : NeZero (m + d2) := ⟨by omega⟩; ∀ v ∈ K, (attS C2 (fEmb v)).card ≤ w2_c)
    (hK_w3 : letI : NeZero (m + d3) := ⟨by omega⟩; ∀ v ∈ K, (attS C3 (fEmb v)).card ≤ w3_c)
    (hKc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hK3c : ∀ x y : (K : Set (Fin aR ⊕ Fin bR)), x ≠ y →
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected)
    (hKum : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
      ∀ v ∈ K, u_cur ≤ C - D * min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
        (attS C3 (fEmb v)).card) w_cap)
    (hKph : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
      p2L K (fun v => C - D * min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
        (attS C3 (fEmb v)).card) w_cap) < D * bipE R K)
    (hKdg : ∀ v ∈ K, u_cur < D * (K.filter (R.Adj v)).card)
    (hstA :
      let w1_n := min w1_c (wBH (m + d1) d1 (u_cur / D - 1))
      let w2_n := min w2_c (wBH (m + d2) d2 ((u_cur - D) / D - 1))
      u_next ≤ C - D * (w1_n + w2_n + w3_c) - 2 * D) :
    letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
    let w1_n := min w1_c (wBH (m + d1) d1 (u_cur / D - 1))
    let w2_n := min w2_c (wBH (m + d2) d2 ((u_cur - D) / D - 1))
    ∃ K' : Finset (Fin aR ⊕ Fin bR),
      4 ≤ K'.card ∧
      (∀ v ∈ K', (attS C1 (fEmb v)).card ≤ w1_n) ∧
      (∀ v ∈ K', (attS C2 (fEmb v)).card ≤ w2_n) ∧
      (∀ v ∈ K', (attS C3 (fEmb v)).card ≤ w3_c) ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      (∀ v ∈ K', u_next ≤ C - D * min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
        (attS C3 (fEmb v)).card) w_cap - 2 * D) ∧
      p2L K' (fun v => C - D * min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
        (attS C3 (fEmb v)).card) w_cap - 2 * D) < D * bipE R K' ∧
      ∀ v ∈ K', u_next < D * (K'.filter (R.Adj v)).card := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
  let u0 : Fin aR ⊕ Fin bR → ℕ := fun v =>
    C - D * min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
      (attS C3 (fEmb v)).card) w_cap
  obtain ⟨K1, hK1s, h1_4, hK1_w1, h1_c, h1_2c, h1_3c, h1p, h1d⟩ :=
    sc_step hm hd1 hD (by omega : 4 * D ≤ u_cur)
      hBG hKn hFE hT2 hBp hN2m C1 hRb hRf fEmb hfS hfAdj hfD1 hnoMid1
      K u0 hK4 hKc hK2c hK3c hKum hKph hKdg
  have hK1_umin : ∀ v ∈ K1, u_cur - D ≤ u0 v - D := fun v hv => Nat.sub_le_sub_right (hKum v (hK1s hv)) D
  obtain ⟨K2, hK2s, h2_4, hK2_w2, _, _, _, h2p, _⟩ :=
    sc_step hm hd2 hD (by omega : 4 * D ≤ u_cur - D)
      hBG hKn hFE hT2 hBp hN2m C2 hRb hRf fEmb hfS hfAdj hfD2 hNM2
      K1 (fun v => u0 v - D) h1_4 h1_c h1_2c h1_3c hK1_umin h1p h1d
  have hfn2 : (fun v => u0 v - D - D) = (fun v =>
      C - D * min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
        (attS C3 (fEmb v)).card) w_cap - 2 * D) := by
    funext v; dsimp only [u0]; omega
  rw [hfn2] at h2p
  have ht1 : u_cur / D + 1 - 2 = u_cur / D - 1 := by omega
  have ht2 : (u_cur - D) / D + 1 - 2 = (u_cur - D) / D - 1 := by omega
  have hw1_K2 : ∀ v ∈ K2, (attS C1 (fEmb v)).card ≤ min w1_c (wBH (m + d1) d1 (u_cur / D - 1)) := by
    intro v hv; have h := hK1_w1 v (hK2s hv); rw [ht1] at h
    exact le_min (hK_w1 v (hK1s (hK2s hv))) h
  have hw2_K2 : ∀ v ∈ K2, (attS C2 (fEmb v)).card ≤ min w2_c (wBH (m + d2) d2 ((u_cur - D) / D - 1)) := by
    intro v hv; have h := hK2_w2 v hv; rw [ht2] at h
    exact le_min (hK_w2 v (hK1s (hK2s hv))) h
  have hw3_K2 : ∀ v ∈ K2, (attS C3 (fEmb v)).card ≤ w3_c := fun v hv => hK_w3 v (hK1s (hK2s hv))
  have hK2_umin : ∀ v ∈ K2, u_next ≤ C - D * min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
      (attS C3 (fEmb v)).card) w_cap - 2 * D := by
    intro v hv
    have hsum := Nat.add_le_add (Nat.add_le_add (hw1_K2 v hv) (hw2_K2 v hv)) (hw3_K2 v hv)
    have hmin_le : min ((attS C1 (fEmb v)).card + (attS C2 (fEmb v)).card +
        (attS C3 (fEmb v)).card) w_cap ≤
        min w1_c (wBH (m + d1) d1 (u_cur / D - 1)) +
        min w2_c (wBH (m + d2) d2 ((u_cur - D) / D - 1)) + w3_c :=
      le_trans (min_le_left _ w_cap) hsum
    have hmul := Nat.mul_le_mul_left D hmin_le
    exact le_trans hstA (Nat.sub_le_sub_right (Nat.sub_le_sub_left hmul C) (2 * D))
  obtain ⟨K', hK'sub, hK'4, hK'c, hK'2c, hK'3c, hK'phi, hK'deg⟩ :=
    reex hD hunext_lo hT2 hRb K2 _ (by omega) hK2_umin h2p
  exact ⟨K', hK'4, fun v hv => hw1_K2 v (hK'sub hv), fun v hv => hw2_K2 v (hK'sub hv),
    fun v hv => hw3_K2 v (hK'sub hv), hK'c, hK'2c, hK'3c, fun v hv => hK2_umin v (hK'sub hv), hK'phi, hK'deg⟩
abbrev CB_T : Prop :=
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ G : SG (Fin L ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (inl i) (inr i)) →
      (∀ i : Fin L, G.Adj (inr i) (inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cG (2 * k) ⊑ G)) →
      2 * (univ.filter fun p : Fin L × Fin L =>
        G.Adj (inl p.1) (inr p.2)).card ≤
        if d ≤ m - 2 then 4 * L + (m - 2 - d) * L else 4 * L) ∧
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ S : Finset (Fin L),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 →
        (⟨(x.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S) →
      S.card ≤ 2 * (L / (d + 3)) + min 2 (L % (d + 3))) ∧
  (∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 ≤ d2),
    let L1 := m + d1
    let L2 := m + d2
    ∀ G : SG (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (inr ⟨i.val, by omega⟩)
        (inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (inl ⟨L1 + i.val, by omega⟩) (inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (inr ⟨L1 + i.val, by omega⟩)
        (inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cG (2 * k) ⊑ G)) →
      (univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (inl p.1) (inr p.2)).card ≤
        L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2))
lemma cyci_le {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hCB : CB_T) {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (C : CObj B m d)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cG (2 * k) ⊑ B.induce {z | inC C z})) :
    2 * (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
      if d ≤ m - 2 then 4 * (m + d) + (m - 2 - d) * (m + d) else 4 * (m + d) := by
  let L := m + d
  let G := pbB B C.x C.y C.hx C.hy
  have hG_bip := pbB_b B hBp C.x C.y C.hx C.hy
  have hG_copy : G ⊑ B.induce {z | inC C z} := by
    refine ⟨⟨⟨fun z => match z with
      | inl i => ⟨inl (C.x i), mem_image_of_mem _ (mem_univ i)⟩
      | inr j => ⟨inr (C.y j), mem_image_of_mem _ (mem_univ j)⟩,
      fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
    intro u v huv; cases u <;> cases v
    · exact congrArg inl (C.hx (inl.inj (congrArg Subtype.val huv)))
    · cases congrArg Subtype.val huv
    · cases congrArg Subtype.val huv
    · exact congrArg inr (C.hy (inr.inj (congrArg Subtype.val huv)))
  have hG_noMid : ∀ k : ℕ, m ≤ k → k < L → ¬ (cG (2 * k) ⊑ G) :=
    fun k hk1 hk2 h => hnoMid k hk1 hk2 (h.trans hG_copy)
  have h1 := hCB.1 m d hm hd G hG_bip C.hxy C.hyx hG_noMid
  have hcard_eq : (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin L × Fin L => G.Adj (inl p.1) (inr p.2)).card := by
    symm
    refine card_bij (fun p _ => (C.x p.1, C.y p.2)) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _), hp⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (C.hx (congrArg Prod.fst heq)) (C.hy (congrArg Prod.snd heq))
    · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
      obtain ⟨i, _, hi⟩ := mem_image.mp hq.1
      obtain ⟨j, _, hj⟩ := mem_image.mp hq.2.1
      refine ⟨(i, j), mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext hi hj⟩
      show B.Adj (inl (C.x i)) (inr (C.y j)); rw [hi, hj]; exact hq.2.2
  rw [hcard_eq]; exact h1
lemma cyca_le {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hCB : CB_T) {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    (attS C v).card ≤ 2 * ((m + d) / (d + 3)) + min 2 ((m + d) % (d + 3)) := by
  letI : NeZero (m + d) := ⟨by omega⟩
  have hcard : (attS C v).card = ((attS C v).image zFin).card :=
    (card_image_of_injective _ zFin_injective).symm
  rw [hcard]
  refine hCB.2.1 m d hm hd ((attS C v).image zFin) ?_
  intro x hx t ht2 htd hx2
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
  obtain ⟨z2, hz2, hz2eq⟩ := mem_image.mp hx2
  have hstep := attS_forb_step hm hd C v hv hnoMid z hz t ht2 htd
  have hzeq : z2 = (((z.val + t) % (m + d) : ℕ) : ZMod (m + d)) := by
    apply ZMod.val_injective (m + d)
    have h1 := congrArg Fin.val hz2eq
    dsimp only [zFin] at h1
    rw [h1, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
  exact hstep (hzeq ▸ hz2)
lemma twoc_le {a b m d1 d2 : ℕ} (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd12 : d1 ≤ d2)
    (hCB : CB_T) {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hdisjL : Disjoint C1.lSet C2.lSet) (hdisjR : Disjoint C1.rSet C2.rSet)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d1 →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C1 z ∨ inC C2 z})) :
    (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤
      (m + d2) * (2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3))) + 3 * ((m + d1) + (m + d2)) := by
  let L1 := m + d1; let L2 := m + d2
  let fL : Fin (L1 + L2) → Fin a := fun i =>
    if h : i.val < L1 then C1.x ⟨i.val, h⟩ else C2.x ⟨i.val - L1, by have := i.isLt; omega⟩
  let fR : Fin (L1 + L2) → Fin b := fun j =>
    if h : j.val < L1 then C1.y ⟨j.val, h⟩ else C2.y ⟨j.val - L1, by have := j.isLt; omega⟩
  have hfL : Function.Injective fL := by
    intro i j hij; dsimp only [fL] at hij
    by_cases hi : i.val < L1 <;> by_cases hj : j.val < L1
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C1.hx hij))
    · rw [dif_pos hi, dif_neg hj] at hij
      have h1 : C1.x ⟨i.val, hi⟩ ∈ C1.lSet := mem_image_of_mem C1.x (mem_univ _)
      rw [hij] at h1
      exact absurd (mem_image_of_mem C2.x (mem_univ _)) (Finset.disjoint_left.mp hdisjL h1)
    · rw [dif_neg hi, dif_pos hj] at hij
      have h1 : C1.x ⟨j.val, hj⟩ ∈ C1.lSet := mem_image_of_mem C1.x (mem_univ _)
      rw [← hij] at h1
      exact absurd (mem_image_of_mem C2.x (mem_univ _)) (Finset.disjoint_left.mp hdisjL h1)
    · rw [dif_neg hi, dif_neg hj] at hij
      have := Fin.mk.inj (C2.hx hij); exact Fin.ext (by omega)
  have hfR : Function.Injective fR := by
    intro i j hij; dsimp only [fR] at hij
    by_cases hi : i.val < L1 <;> by_cases hj : j.val < L1
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C1.hy hij))
    · rw [dif_pos hi, dif_neg hj] at hij
      have h1 : C1.y ⟨i.val, hi⟩ ∈ C1.rSet := mem_image_of_mem C1.y (mem_univ _)
      rw [hij] at h1
      exact absurd (mem_image_of_mem C2.y (mem_univ _)) (Finset.disjoint_left.mp hdisjR h1)
    · rw [dif_neg hi, dif_pos hj] at hij
      have h1 : C1.y ⟨j.val, hj⟩ ∈ C1.rSet := mem_image_of_mem C1.y (mem_univ _)
      rw [← hij] at h1
      exact absurd (mem_image_of_mem C2.y (mem_univ _)) (Finset.disjoint_left.mp hdisjR h1)
    · rw [dif_neg hi, dif_neg hj] at hij
      have := Fin.mk.inj (C2.hy hij); exact Fin.ext (by omega)
  let G := pbB B fL fR hfL hfR
  have hG_bip := pbB_b B hBp fL fR hfL hfR
  have hG_copy : G ⊑ B.induce {z | inC C1 z ∨ inC C2 z} := by
    refine ⟨⟨⟨fun z => match z with
      | inl i => ⟨inl (fL i), by
          dsimp only [fL]; split_ifs
          · exact Or.inl (mem_image_of_mem _ (mem_univ _))
          · exact Or.inr (mem_image_of_mem _ (mem_univ _))⟩
      | inr j => ⟨inr (fR j), by
          dsimp only [fR]; split_ifs
          · exact Or.inl (mem_image_of_mem _ (mem_univ _))
          · exact Or.inr (mem_image_of_mem _ (mem_univ _))⟩,
      fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
    intro u v huv; cases u <;> cases v
    · exact congrArg inl (hfL (inl.inj (congrArg Subtype.val huv)))
    · cases congrArg Subtype.val huv
    · cases congrArg Subtype.val huv
    · exact congrArg inr (hfR (inr.inj (congrArg Subtype.val huv)))
  have h1 := hCB.2.2 m d1 d2 hm hd1 hd12 G hG_bip
    (fun i => by show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos i.isLt]; exact C1.hxy i)
    (fun i => by
      show B.Adj (inr (fR _)) (inl (fL _)); dsimp only [fL, fR]
      rw [dif_pos i.isLt, dif_pos (Nat.mod_lt _ (by omega))]; exact C1.hyx i)
    (fun i => by
      show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]
      rw [dif_neg (by omega), dif_neg (by omega)]
      have heq : (⟨L1 + i.val - L1, by have := i.isLt; omega⟩ : Fin L2) = i := Fin.ext (by dsimp only; omega)
      rw [heq]; exact C2.hxy i)
    (fun i => by
      show B.Adj (inr (fR _)) (inl (fL _)); dsimp only [fL, fR]
      rw [dif_neg (by omega), dif_neg (by omega)]
      have heq1 : (⟨L1 + i.val - L1, by have := i.isLt; omega⟩ : Fin L2) = i := Fin.ext (by dsimp only; omega)
      have heq2 : (⟨L1 + (i.val + 1) % L2 - L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩ : Fin L2) =
          ⟨(i.val + 1) % L2, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; omega)
      rw [heq1, heq2]; exact C2.hyx i)
    (fun k hk1 hk2 h => hnoMid k hk1 hk2 (h.trans hG_copy))
  have hcard_eq : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (inl p.1) (inr p.2)).card := by
    symm
    refine card_bij (fun p _ => (fL p.1, fR p.2)) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨?_, hp.2⟩
      rcases hp.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; dsimp only [fL, fR]; rw [dif_pos h1, dif_neg (by omega)]
        exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
      · right; dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos h2]
        exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (hfL (congrArg Prod.fst heq)) (hfR (congrArg Prod.snd heq))
    · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
      rcases hq.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨i, _, hi⟩ := mem_image.mp h1
        obtain ⟨j, _, hj⟩ := mem_image.mp h2
        refine ⟨(⟨i.val, by have := i.isLt; omega⟩, ⟨L1 + j.val, by have := j.isLt; omega⟩), ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          refine ⟨Or.inl ⟨i.isLt, by omega⟩, ?_⟩
          show B.Adj (inl (fL _)) (inr (fR _))
          dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_neg (by omega)]
          have hj' : (⟨L1 + j.val - L1, by have := j.isLt; omega⟩ : Fin L2) = j := Fin.ext (by dsimp only; omega)
          rw [hj', hi, hj]; exact hq.2
        · dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_neg (by omega)]
          have hj' : (⟨L1 + j.val - L1, by have := j.isLt; omega⟩ : Fin L2) = j := Fin.ext (by dsimp only; omega)
          rw [hj']; exact Prod.ext hi hj
      · obtain ⟨i, _, hi⟩ := mem_image.mp h1
        obtain ⟨j, _, hj⟩ := mem_image.mp h2
        refine ⟨(⟨L1 + i.val, by have := i.isLt; omega⟩, ⟨j.val, by have := j.isLt; omega⟩), ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          refine ⟨Or.inr ⟨by omega, j.isLt⟩, ?_⟩
          show B.Adj (inl (fL _)) (inr (fR _))
          dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos j.isLt]
          have hi' : (⟨L1 + i.val - L1, by have := i.isLt; omega⟩ : Fin L2) = i := Fin.ext (by dsimp only; omega)
          rw [hi', hi, hj]; exact hq.2
        · dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos j.isLt]
          have hi' : (⟨L1 + i.val - L1, by have := i.isLt; omega⟩ : Fin L2) = i := Fin.ext (by dsimp only; omega)
          rw [hi']; exact Prod.ext hi hj
  rw [hcard_eq]; exact h1
lemma cfp {a b : ℕ} (G : SG (Fin a ⊕ Fin b))
    (AC : Finset (Fin a)) (YC : Finset (Fin b)) :
    (univ.filter fun p : Fin a × Fin b => G.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b =>
        p.1 ∈ AC ∧ p.2 ∈ YC ∧ G.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b =>
        ((p.1 ∈ AC ∧ p.2 ∉ YC) ∨ (p.1 ∉ AC ∧ p.2 ∈ YC)) ∧
          G.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b =>
        p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (inl p.1) (inr p.2)).card := by
  let E := univ.filter fun p : Fin a × Fin b => G.Adj (inl p.1) (inr p.2)
  let E1 := univ.filter fun p : Fin a × Fin b =>
    p.1 ∈ AC ∧ p.2 ∈ YC ∧ G.Adj (inl p.1) (inr p.2)
  let E2 := univ.filter fun p : Fin a × Fin b =>
    ((p.1 ∈ AC ∧ p.2 ∉ YC) ∨ (p.1 ∉ AC ∧ p.2 ∈ YC)) ∧ G.Adj (inl p.1) (inr p.2)
  let E3 := univ.filter fun p : Fin a × Fin b =>
    p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (inl p.1) (inr p.2)
  have h12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [E1, E2, mem_filter, mem_univ, true_and] at hp1 hp2
    rcases hp2.1 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h hp1.2.1
    · exact h hp1.1
  have h12_3 : Disjoint (E1 ∪ E2) E3 := by
    rw [Finset.disjoint_left]; intro p hp12 hp3
    simp only [E1, E2, E3, mem_union, mem_filter, mem_univ, true_and] at hp12 hp3
    rcases hp12 with h1 | h2
    · exact hp3.1 h1.1
    · rcases h2.1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hp3.1 h
      · exact hp3.2.1 h
  have hunion : E = (E1 ∪ E2) ∪ E3 := by
    ext p; simp only [E, E1, E2, E3, mem_union, mem_filter, mem_univ, true_and]
    by_cases h1 : p.1 ∈ AC <;> by_cases h2 : p.2 ∈ YC <;> tauto
  change E.card = E1.card + E2.card + E3.card
  rw [hunion, card_union_of_disjoint h12_3, card_union_of_disjoint h12]
lemma extC {a b k : ℕ} (G : SG (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (AC : Finset (Fin a)) (YC : Finset (Fin b))
    (hAC : AC.card = k) (hYC : YC.card = k) :
    k ≤ a ∧ k ≤ b ∧
    ∃ (G' : SG (Fin (a - k) ⊕ Fin (b - k)))
      (f : (Fin (a - k) ⊕ Fin (b - k)) ↪ (Fin a ⊕ Fin b)),
      (∀ u v, G'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      (∀ v, (f v).isLeft ↔ v.isLeft) ∧
      (∀ u v, G'.Adj u v ↔ G.Adj (f u) (f v)) ∧
      (∀ x : Fin (a - k), ∃ x0 : Fin a, f (inl x) = inl x0 ∧ x0 ∉ AC) ∧
      (∀ y : Fin (b - k), ∃ y0 : Fin b, f (inr y) = inr y0 ∧ y0 ∉ YC) ∧
      (∀ x0 : Fin a, x0 ∉ AC → ∃ x : Fin (a - k), f (inl x) = inl x0) ∧
      (∀ y0 : Fin b, y0 ∉ YC → ∃ y : Fin (b - k), f (inr y) = inr y0) ∧
      (univ.filter fun p : Fin (a - k) × Fin (b - k) =>
        G'.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b =>
        p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (inl p.1) (inr p.2)).card := by
  have hka : k ≤ a := by
    calc k = AC.card := hAC.symm
      _ ≤ Fintype.card (Fin a) := card_le_univ _
      _ = a := Fintype.card_fin a
  have hkb : k ≤ b := by
    calc k = YC.card := hYC.symm
      _ ≤ Fintype.card (Fin b) := card_le_univ _
      _ = b := Fintype.card_fin b
  refine ⟨hka, hkb, ?_⟩
  have hAc : ACᶜ.card = a - k := by rw [Finset.card_compl, Fintype.card_fin, hAC]
  have hYc : YCᶜ.card = b - k := by rw [Finset.card_compl, Fintype.card_fin, hYC]
  let eA : Fin (a - k) ≃ {x : Fin a // x ∈ ACᶜ} := (ACᶜ.equivFinOfCardEq hAc).symm
  let eY : Fin (b - k) ≃ {y : Fin b // y ∈ YCᶜ} := (YCᶜ.equivFinOfCardEq hYc).symm
  let f : (Fin (a - k) ⊕ Fin (b - k)) ↪ (Fin a ⊕ Fin b) :=
    { toFun := fun | inl x => inl (eA x).1 | inr y => inr (eY y).1
      inj' := fun u v huv => by
        cases u <;> cases v
        · exact congrArg inl (eA.injective (Subtype.ext (inl.inj huv)))
        · cases huv
        · cases huv
        · exact congrArg inr (eY.injective (Subtype.ext (inr.inj huv))) }
  let G' : SG (Fin (a - k) ⊕ Fin (b - k)) :=
    { Adj := fun u v => G.Adj (f u) (f v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  refine ⟨G', f, fun u v h => by cases u <;> cases v <;> exact hbip _ _ h,
    fun v => by cases v <;> rfl, fun _ _ => Iff.rfl,
    fun x => ⟨(eA x).1, rfl, mem_compl.mp (eA x).2⟩,
    fun y => ⟨(eY y).1, rfl, mem_compl.mp (eY y).2⟩,
    fun x0 hx0 => ⟨eA.symm ⟨x0, mem_compl.mpr hx0⟩, congrArg inl (congrArg Subtype.val (eA.apply_symm_apply _))⟩,
    fun y0 hy0 => ⟨eY.symm ⟨y0, mem_compl.mpr hy0⟩, congrArg inr (congrArg Subtype.val (eY.apply_symm_apply _))⟩, ?_⟩
  refine card_bij (fun p _ => ((eA p.1).1, (eY p.2).1)) ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨mem_compl.mp (eA p.1).2, mem_compl.mp (eY p.2).2, hp⟩
  · intro p1 _ p2 _ heq
    exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst heq)))
      (eY.injective (Subtype.ext (congrArg Prod.snd heq)))
  · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
    refine ⟨(eA.symm ⟨q.1, mem_compl.mpr hq.1⟩, eY.symm ⟨q.2, mem_compl.mpr hq.2.1⟩), ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change G.Adj (inl (eA (eA.symm ⟨q.1, mem_compl.mpr hq.1⟩)).1)
        (inr (eY (eY.symm ⟨q.2, mem_compl.mpr hq.2.1⟩)).1)
      rw [eA.apply_symm_apply, eY.apply_symm_apply]; exact hq.2.2
    · exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _)) (congrArg Subtype.val (eY.apply_symm_apply _))
lemma sa_cr {a b aR bR m d : ℕ} [NeZero (m + d)]
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (AL : Finset (Fin a)) (YR : Finset (Fin b))
    (hdisjL : Disjoint AL C.lSet) (hdisjR : Disjoint YR C.rSet)
    (hAL_sub : ∀ x : Fin aR, ∃ x0 : Fin a, f (inl x) = inl x0 ∧ x0 ∈ AL)
    (hYR_sub : ∀ y : Fin bR, ∃ y0 : Fin b, f (inr y) = inr y0 ∧ y0 ∈ YR)
    (hAL_surj : ∀ x0 ∈ AL, ∃ x : Fin aR, f (inl x) = inl x0)
    (hYR_surj : ∀ y0 ∈ YR, ∃ y : Fin bR, f (inr y) = inr y0) :
    (∑ v : Fin aR ⊕ Fin bR, (attS C (f v)).card) =
      (univ.filter fun p : Fin a × Fin b =>
        ((p.1 ∈ C.lSet ∧ p.2 ∈ YR) ∨ (p.1 ∈ AL ∧ p.2 ∈ C.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
  let E1 := univ.filter fun p : Fin a × Fin b => p.1 ∈ C.lSet ∧ p.2 ∈ YR ∧ B.Adj (inl p.1) (inr p.2)
  let E2 := univ.filter fun p : Fin a × Fin b => p.1 ∈ AL ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [E1, E2, mem_filter, mem_univ, true_and] at hp1 hp2
    exact Finset.disjoint_left.mp hdisjL hp2.1 hp1.1
  have hun : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C.lSet ∧ p.2 ∈ YR) ∨ (p.1 ∈ AL ∧ p.2 ∈ C.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)) = E1 ∪ E2 := by
    ext p; simp only [E1, E2, mem_union, mem_filter, mem_univ, true_and]; tauto
  rw [hun, card_union_of_disjoint hdisj, Fintype.sum_sum_type]
  have hL_sum : (∑ x : Fin aR, (attS C (f (inl x))).card) = E2.card := by
    let gL : Fin aR → Fin a := fun x => choose (hAL_sub x)
    have hgL_eq : ∀ x, f (inl x) = inl (gL x) := fun x => (choose_spec (hAL_sub x)).1
    have hgL_mem : ∀ x, gL x ∈ AL := fun x => (choose_spec (hAL_sub x)).2
    have hE2_eq : E2 = univ.biUnion (fun x : Fin aR =>
        (attS C (f (inl x))).image (fun j : ZMod (m + d) => (gL x, C.y (zFin j)))) := by
      ext ⟨u, v⟩; simp only [E2, mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
      constructor
      · rintro ⟨huAL, hvC, hadj⟩
        obtain ⟨x, hfx⟩ := hAL_surj u huAL
        obtain ⟨j, _, rfl⟩ := mem_image.mp hvC
        have hgx : gL x = u := inl.inj ((hgL_eq x).symm.trans hfx)
        refine ⟨x, (j.val : ZMod (m + d)), ?_, ?_⟩
        · rw [hfx]; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hz : zFin (j.val : ZMod (m + d)) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
          rw [hz]; exact hadj
        · have hz : zFin (j.val : ZMod (m + d)) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
          rw [hgx, hz]
      · rintro ⟨x, j, hj, hpair⟩
        rw [hgL_eq x] at hj
        have hu : gL x = u := congrArg Prod.fst hpair
        have hv : C.y (zFin j) = v := congrArg Prod.snd hpair
        subst hu; subst hv
        exact ⟨hgL_mem x, mem_image_of_mem _ (mem_univ _), (mem_filter.mp hj).2⟩
    rw [hE2_eq, card_biUnion]
    · refine sum_congr rfl fun x _ => (card_image_of_injective _ fun j1 j2 h => zFin_injective (C.hy (congrArg Prod.snd h))).symm
    · intro x1 _ x2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨j1, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨j2, _, h2⟩ := mem_image.mp hp2
      have hfst : gL x1 = gL x2 := (congrArg Prod.fst h2).symm
      exact hne (inl.inj (f.injective (by rw [hgL_eq x1, hgL_eq x2, hfst])))
  have hR_sum : (∑ y : Fin bR, (attS C (f (inr y))).card) = E1.card := by
    let gR : Fin bR → Fin b := fun y => choose (hYR_sub y)
    have hgR_eq : ∀ y, f (inr y) = inr (gR y) := fun y => (choose_spec (hYR_sub y)).1
    have hgR_mem : ∀ y, gR y ∈ YR := fun y => (choose_spec (hYR_sub y)).2
    have hE1_eq : E1 = univ.biUnion (fun y : Fin bR =>
        (attS C (f (inr y))).image (fun i : ZMod (m + d) => (C.x (zFin i), gR y))) := by
      ext ⟨u, v⟩; simp only [E1, mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
      constructor
      · rintro ⟨huC, hvYR, hadj⟩
        obtain ⟨y, hfy⟩ := hYR_surj v hvYR
        obtain ⟨i, _, rfl⟩ := mem_image.mp huC
        have hgy : gR y = v := inr.inj ((hgR_eq y).symm.trans hfy)
        refine ⟨y, (i.val : ZMod (m + d)), ?_, ?_⟩
        · rw [hfy]; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hz : zFin (i.val : ZMod (m + d)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
          rw [hz]; exact hadj
        · have hz : zFin (i.val : ZMod (m + d)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
          rw [hgy, hz]
      · rintro ⟨y, i, hi, hpair⟩
        rw [hgR_eq y] at hi
        have hu : C.x (zFin i) = u := congrArg Prod.fst hpair
        have hv : gR y = v := congrArg Prod.snd hpair
        subst hu; subst hv
        exact ⟨mem_image_of_mem _ (mem_univ _), hgR_mem y, (mem_filter.mp hi).2⟩
    rw [hE1_eq, card_biUnion]
    · refine sum_congr rfl fun y _ => (card_image_of_injective _ fun i1 i2 h => zFin_injective (C.hx (congrArg Prod.fst h))).symm
    · intro y1 _ y2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨i1, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨i2, _, h2⟩ := mem_image.mp hp2
      have hsnd : gR y1 = gR y2 := (congrArg Prod.snd h2).symm
      exact hne (inr.inj (f.injective (by rw [hgR_eq y1, hgR_eq y2, hsnd])))
  omega
lemma p2_lin {aR bR D C lam w_max J : ℕ}
    (hD : D ≤ lam) (hab : 2 ≤ aR + bR) (hC_ge : lam * w_max ≤ C)
    (R : SG (Fin aR ⊕ Fin bR)) (w : Fin aR ⊕ Fin bR → ℕ)
    (hw_le : ∀ v, w v ≤ w_max)
    (hJ : bipE R univ ≤ J)
    (hineq : (aR + bR - 2) * C + 2 * lam * w_max + (lam - D) * J <
      lam * (bipE R univ + ∑ v : Fin aR ⊕ Fin bR, w v)) :
    p2L (univ : Finset (Fin aR ⊕ Fin bR)) (fun v => C - lam * w v) <
      D * bipE R univ := by
  let u : Fin aR ⊕ Fin bR → ℕ := fun v => C - lam * w v
  have hcard : (univ : Finset (Fin aR ⊕ Fin bR)).card = aR + bR := by simp
  have hsum : ∑ v : Fin aR ⊕ Fin bR, u v + lam * ∑ v : Fin aR ⊕ Fin bR, w v = (aR + bR) * C := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    have hpt : ∀ v : Fin aR ⊕ Fin bR, u v + lam * w v = C := fun v => by
      have : lam * w v ≤ lam * w_max := Nat.mul_le_mul_left lam (hw_le v)
      dsimp only [u]; omega
    simp_rw [hpt]; rw [sum_const, hcard, smul_eq_mul]
  have htop2_ge : 2 * (C - lam * w_max) ≤
      (((univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2)).max.getD 0) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by rw [hcard]; omega : 1 < (univ : Finset (Fin aR ⊕ Fin bR)).card)
    have hmem : u x + u y ∈ (univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2) :=
      mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
    obtain ⟨mv, hmv⟩ := max_of_nonempty ⟨_, hmem⟩
    rw [hmv]; dsimp only [Option.getD]
    have hle : u x + u y ≤ mv := WithBot.coe_le_coe.mp (hmv ▸ Finset.le_max hmem)
    have hux : C - lam * w_max ≤ u x := by have := Nat.mul_le_mul_left lam (hw_le x); dsimp only [u]; omega
    have huy : C - lam * w_max ≤ u y := by have := Nat.mul_le_mul_left lam (hw_le y); dsimp only [u]; omega
    omega
  unfold p2L
  set top2 := (((univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)
  change 2 * (C - lam * w_max) ≤ top2 at htop2_ge
  change (∑ v : Fin aR ⊕ Fin bR, u v) - top2 < D * bipE R univ
  have h1 : (lam - D) * bipE R univ ≤ (lam - D) * J := Nat.mul_le_mul_left _ hJ
  have h2 : (lam - D) * bipE R univ + D * bipE R univ =
      lam * bipE R univ := by rw [← Nat.add_mul, Nat.sub_add_cancel hD]
  by_cases hle : top2 ≤ ∑ v : Fin aR ⊕ Fin bR, u v
  · zify [hab, hC_ge, hD, hle] at hsum htop2_ge hineq h1 h2 ⊢
    nlinarith
  · have hzero : (∑ v : Fin aR ⊕ Fin bR, u v) - top2 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
    rw [hzero]
    have hsw : ∑ v : Fin aR ⊕ Fin bR, w v ≤ (aR + bR) * w_max := by
      calc _ ≤ ∑ _ : Fin aR ⊕ Fin bR, w_max := sum_le_sum fun v _ => hw_le v
        _ = (aR + bR) * w_max := by rw [sum_const, hcard, smul_eq_mul]
    by_contra hDe0
    have hDe_eq : D * bipE R univ = 0 := by omega
    rw [hDe_eq, add_zero] at h2
    zify [hab, hC_ge, hD] at hsum hsw hineq h1 h2
    nlinarith
lemma eqc_le {a b m : ℕ} (hm : 6 ≤ m)
    (hFE : FE_T) {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m 1) (C2 : CObj B m 1)
    (hdisjL : Disjoint C1.lSet C2.lSet) (hdisjR : Disjoint C1.rSet C2.rSet) :
    let L := m + 1
    2 * (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤
      if L % 4 = 0 then L * L else if L % 2 = 1 then (L - 1) * (L - 1) else (L - 2) * (L - 2) := by
  let L := m + 1
  let fL : Fin (L + L) → Fin a := fun i =>
    if h : i.val < L then C1.x ⟨i.val, h⟩ else C2.x ⟨i.val - L, by have := i.isLt; omega⟩
  let fR : Fin (L + L) → Fin b := fun j =>
    if h : j.val < L then C1.y ⟨j.val, h⟩ else C2.y ⟨j.val - L, by have := j.isLt; omega⟩
  have hfL : Function.Injective fL := by
    intro i j hij; dsimp only [fL] at hij
    by_cases hi : i.val < L <;> by_cases hj : j.val < L
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C1.hx hij))
    · rw [dif_pos hi, dif_neg hj] at hij
      have h1 : C1.x ⟨i.val, hi⟩ ∈ C1.lSet := mem_image_of_mem C1.x (mem_univ _)
      rw [hij] at h1
      exact absurd (mem_image_of_mem C2.x (mem_univ _)) (Finset.disjoint_left.mp hdisjL h1)
    · rw [dif_neg hi, dif_pos hj] at hij
      have h1 : C1.x ⟨j.val, hj⟩ ∈ C1.lSet := mem_image_of_mem C1.x (mem_univ _)
      rw [← hij] at h1
      exact absurd (mem_image_of_mem C2.x (mem_univ _)) (Finset.disjoint_left.mp hdisjL h1)
    · rw [dif_neg hi, dif_neg hj] at hij
      have := Fin.mk.inj (C2.hx hij); exact Fin.ext (by omega)
  have hfR : Function.Injective fR := by
    intro i j hij; dsimp only [fR] at hij
    by_cases hi : i.val < L <;> by_cases hj : j.val < L
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C1.hy hij))
    · rw [dif_pos hi, dif_neg hj] at hij
      have h1 : C1.y ⟨i.val, hi⟩ ∈ C1.rSet := mem_image_of_mem C1.y (mem_univ _)
      rw [hij] at h1
      exact absurd (mem_image_of_mem C2.y (mem_univ _)) (Finset.disjoint_left.mp hdisjR h1)
    · rw [dif_neg hi, dif_pos hj] at hij
      have h1 : C1.y ⟨j.val, hj⟩ ∈ C1.rSet := mem_image_of_mem C1.y (mem_univ _)
      rw [← hij] at h1
      exact absurd (mem_image_of_mem C2.y (mem_univ _)) (Finset.disjoint_left.mp hdisjR h1)
    · rw [dif_neg hi, dif_neg hj] at hij
      have := Fin.mk.inj (C2.hy hij); exact Fin.ext (by omega)
  let G := pbB B fL fR hfL hfR
  have hG_bip := pbB_b B hBp fL fR hfL hfR
  have hG_copy : G ⊑ B := pbB_c B fL fR hfL hfR
  have h1 := hFE.2.1 m hm G hG_bip
    (fun i => by show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos i.isLt]; exact C1.hxy i)
    (fun i => by
      show B.Adj (inr (fR _)) (inl (fL _)); dsimp only [fL, fR]
      rw [dif_pos i.isLt, dif_pos (Nat.mod_lt _ (by omega))]; exact C1.hyx i)
    (fun i => by
      show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]
      rw [dif_neg (by omega), dif_neg (by omega)]
      have heq : (⟨L + i.val - L, by have := i.isLt; omega⟩ : Fin L) = i := Fin.ext (by dsimp only; omega)
      rw [heq]; exact C2.hxy i)
    (fun i => by
      show B.Adj (inr (fR _)) (inl (fL _)); dsimp only [fL, fR]
      rw [dif_neg (by omega), dif_neg (by omega)]
      have heq1 : (⟨L + i.val - L, by have := i.isLt; omega⟩ : Fin L) = i := Fin.ext (by dsimp only; omega)
      have heq2 : (⟨L + (i.val + 1) % L - L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩ : Fin L) =
          ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; omega)
      rw [heq1, heq2]; exact C2.hyx i)
    (fun h => hN2m (h.trans hG_copy))
  have hcard_eq : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (inl p.1) (inr p.2)).card := by
    symm
    refine card_bij (fun p _ => (fL p.1, fR p.2)) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨?_, hp.2⟩
      rcases hp.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; dsimp only [fL, fR]; rw [dif_pos h1, dif_neg (by omega)]
        exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
      · right; dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos h2]
        exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (hfL (congrArg Prod.fst heq)) (hfR (congrArg Prod.snd heq))
    · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
      rcases hq.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨i, _, hi⟩ := mem_image.mp h1
        obtain ⟨j, _, hj⟩ := mem_image.mp h2
        refine ⟨(⟨i.val, by have := i.isLt; omega⟩, ⟨L + j.val, by have := j.isLt; omega⟩), ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          refine ⟨Or.inl ⟨i.isLt, by omega⟩, ?_⟩
          show B.Adj (inl (fL _)) (inr (fR _))
          dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_neg (by omega)]
          have hj' : (⟨L + j.val - L, by have := j.isLt; omega⟩ : Fin L) = j := Fin.ext (by dsimp only; omega)
          rw [hj', hi, hj]; exact hq.2
        · dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_neg (by omega)]
          have hj' : (⟨L + j.val - L, by have := j.isLt; omega⟩ : Fin L) = j := Fin.ext (by dsimp only; omega)
          rw [hj']; exact Prod.ext hi hj
      · obtain ⟨i, _, hi⟩ := mem_image.mp h1
        obtain ⟨j, _, hj⟩ := mem_image.mp h2
        refine ⟨(⟨L + i.val, by have := i.isLt; omega⟩, ⟨j.val, by have := j.isLt; omega⟩), ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          refine ⟨Or.inr ⟨by omega, j.isLt⟩, ?_⟩
          show B.Adj (inl (fL _)) (inr (fR _))
          dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos j.isLt]
          have hi' : (⟨L + i.val - L, by have := i.isLt; omega⟩ : Fin L) = i := Fin.ext (by dsimp only; omega)
          rw [hi', hi, hj]; exact hq.2
        · dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos j.isLt]
          have hi' : (⟨L + i.val - L, by have := i.isLt; omega⟩ : Fin L) = i := Fin.ext (by dsimp only; omega)
          rw [hi']; exact Prod.ext hi hj
  rw [hcard_eq]; exact h1
lemma eqc_sq {a b m : ℕ} (hm : 6 ≤ m)
    (hFE : FE_T) {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m 1) (C2 : CObj B m 1)
    (hdisjL : Disjoint C1.lSet C2.lSet) (hdisjR : Disjoint C1.rSet C2.rSet) :
    2 * (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤ (m + 1) * (m + 1) := by
  have h := eqc_le hm hFE hBp hN2m C1 C2 hdisjL hdisjR
  dsimp only at h
  split_ifs at h
  · exact h
  · exact le_trans h (Nat.mul_le_mul (by omega) (by omega))
  · exact le_trans h (Nat.mul_le_mul (by omega) (by omega))
lemma r1_bgs (m D u9 : ℕ) (hm : 10 ≤ m) (hD : 1 ≤ D)
    (hvz9 : D * ((m + 3) / 2 - 1) ≤ u9) (hu9_lt : u9 < D * (m - 1))
    (ha2_min : 2 ≤ (u9 * ((3 * m - 2) - 2)) / (D * (3 * m - 2) - u9) + 1) :
    let aR1 := 3 * m - 2
    let M_max := (D * (m - 1) * aR1 - u9 * (m - 1 + aR1 - 2) + D - 1) / D
    let aK_min := (u9 * (aR1 - 2)) / (D * aR1 - u9) + 1
    let bK_min := (u9 * (aK_min - 2)) / (D * (m - 1) - u9) + 1
    (D * (m - 1) * (3 * m - 2) ≤ u9 * (m - 1 + (3 * m - 2) - 2) + D * M_max) ∧
    (∀ aK bK : ℕ, aK ≤ m - 1 → bK ≤ 3 * m - 2 → u9 < D * aK → u9 < D * bK →
      u9 * (aK + bK - 2) < D * aK * bK → aK_min ≤ aK ∧ bK_min ≤ bK) := by
  intro aR1 M_max aK_min bK_min
  have hM_spec : D * (m - 1) * (3 * m - 2) ≤ u9 * (m - 1 + (3 * m - 2) - 2) + D * M_max := by
    change D * (m - 1) * aR1 ≤ u9 * (m - 1 + aR1 - 2) + D * M_max
    dsimp only [M_max]
    have hdiv := Nat.div_add_mod (D * (m - 1) * aR1 - u9 * (m - 1 + aR1 - 2) + D - 1) D
    have hmod := Nat.mod_lt (D * (m - 1) * aR1 - u9 * (m - 1 + aR1 - 2) + D - 1) (by omega : 0 < D)
    omega
  refine ⟨hM_spec, fun aK bK haK hbK hua hub hlt_ab => ?_⟩
  have h4D_u9 : 4 * D ≤ u9 := by
    have h1 : 4 ≤ (m + 3) / 2 - 1 := by omega
    have h2 : 4 * D ≤ D * ((m + 3) / 2 - 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left D h1
    omega
  have ha2 : 2 ≤ aK := by
    by_contra hlt2; have h1 : aK ≤ 1 := by omega
    have h2 : D * aK ≤ D * 1 := Nat.mul_le_mul_left D h1
    omega
  have hb2 : 2 ≤ bK := by
    by_contra hlt2; have h1 : bK ≤ 1 := by omega
    have h2 : D * bK ≤ D * 1 := Nat.mul_le_mul_left D h1
    omega
  have hge2 : 2 ≤ aK + bK := by omega
  have haR2 : 2 ≤ aR1 := by dsimp only [aR1]; omega
  have h1 : u9 * (aR1 - 2) < aK * (D * aR1 - u9) := by
    have hbK' : bK ≤ aR1 := hbK
    have hd_pos : u9 ≤ D * aR1 := le_of_lt (lt_of_lt_of_le hub (Nat.mul_le_mul_left D hbK'))
    have hstep1 : (D * aK - u9) * bK ≤ (D * aK - u9) * aR1 := Nat.mul_le_mul_left _ hbK'
    have hstep2 : u9 * (aK + bK - 2) + (D * aK - u9) * bK = D * aK * bK + u9 * (aK - 2) := by
      zify [hge2, ha2, le_of_lt hua]; ring
    zify [hge2, ha2, haR2, hd_pos, le_of_lt hua] at hlt_ab hstep1 hstep2 ⊢
    linarith only [hlt_ab, hstep1, hstep2]
  have ha_ge : aK_min ≤ aK := by
    dsimp only [aK_min]
    have hdiv : (u9 * (aR1 - 2)) / (D * aR1 - u9) < aK :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm (D * aR1 - u9) aK]; exact h1)
    omega
  have hlt_a : u9 * (aK - 2) < (D * aK - u9) * bK := by
    have hstep3 : u9 * (aK + bK - 2) + (D * aK - u9) * bK = D * aK * bK + u9 * (aK - 2) := by
      zify [hge2, ha2, le_of_lt hua]; ring
    omega
  have h2 : u9 * (aK_min - 2) < (D * (m - 1) - u9) * bK :=
    lt_of_le_of_lt (Nat.mul_le_mul_left u9 (by omega))
      (lt_of_lt_of_le hlt_a (Nat.mul_le_mul_right bK (Nat.sub_le_sub_right (Nat.mul_le_mul_left D haK) u9)))
  have hb_ge : bK_min ≤ bK := by
    dsimp only [bK_min]
    have hdiv : (u9 * (aK_min - 2)) / (D * (m - 1) - u9) < bK := Nat.div_lt_of_lt_mul h2
    omega
  exact ⟨ha_ge, hb_ge⟩
def ck1_1 (m : ℕ) : Bool :=
  let D := 1000
  let lam := 1700
  let L := m + 1
  let aR := 3 * m - 2
  let bR := 3 * m - 3
  let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let e_C1 := (4 * L + (m - 3) * L) / 2
  let J := (m - 1) * (aR + bR - (2 * m - 3))
  let w_max := 2 * (L / 4) + min 2 (L % 4)
  let rhs := lam * (E_tot - e_C1) - (lam - D) * J
  let C := (rhs - 2 * lam * w_max - 1) / (aR + bR - 2)
  let st5 := r1S L 1 D C lam 5 w_max
  let u5 := st5.1
  let w_cap := st5.2
  let okSteps :=
    decide (2 * lam * w_max + 2 ≤ rhs) &&
    decide (lam * w_max + 2 * D ≤ C) &&
    decide (4 * D ≤ (r1S L 1 D C lam 0 w_max).1) &&
    decide (4 * D ≤ (r1S L 1 D C lam 1 w_max).1) &&
    decide (4 * D ≤ (r1S L 1 D C lam 2 w_max).1) &&
    decide (4 * D ≤ (r1S L 1 D C lam 3 w_max).1) &&
    decide (4 * D ≤ (r1S L 1 D C lam 4 w_max).1) &&
    decide (lam * w_cap + 5 * D ≤ C) &&
    decide (D * ((m + 3) / 2 - 1) ≤ u5)
  let okDirect := decide (D * (m - 1) * aR ≤ u5 * (m - 1 + aR - 2))
  let M_max := (D * (m - 1) * aR - u5 * (m - 1 + aR - 2) + D - 1) / D
  let aK_min := (u5 * (aR - 2)) / (D * aR - u5) + 1
  let bK_min := (u5 * (aK_min - 2)) / (D * (m - 1) - u5) + 1
  let tA := m / 2
  let tB := m / 20
  let A_bad := M_max / (tA + 1)
  let B_bad := M_max / (tB + 1)
  let B_good_min := bK_min - B_bad
  let d_kgood := min (aK_min - tB - A_bad) (bK_min - tA - B_bad)
  let k_good := d_kgood - 2
  let w_good := wBH L 1 k_good
  let okBgood :=
    decide (u5 < D * (m - 1)) &&
    decide (A_bad + tB + 4 ≤ aK_min) &&
    decide (B_bad + tA + 4 ≤ bK_min) &&
    decide (m + 2 ≤ 2 * (aK_min - tB - A_bad)) &&
    decide (3 ≤ k_good) &&
    decide (2 ≤ B_good_min) &&
    decide (w_good ≤ w_cap) &&
    decide (2 * lam * w_cap + D * M_max < (B_good_min - 1) * lam * (w_cap - w_good))
  okSteps && (okDirect || okBgood)
lemma checkR1D1_all : ∀ a : Fin 15, ∀ b : Fin 28, ck1_1 (140 + 28 * a.val + b.val) = true := by decide
def ck1_27 (m d : ℕ) : Bool :=
  let D := 1
  let lam := 2
  let L := m + d
  let aR := 3 * m - 1 - d
  let bR := 3 * m - 2 - d
  let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let e_C1 := (4 * L + (m - 2 - d) * L) / 2
  let J := (m - 1) * (aR + bR - (2 * m - 3))
  let w_max := 2 * (L / (d + 3)) + min 2 (L % (d + 3))
  let rhs := 2 * (E_tot - e_C1) - J
  let C := (rhs - 4 * w_max - 1) / (aR + bR - 2)
  let u6 := (r1S L d D C lam 6 w_max).1
  decide (4 * w_max + 2 ≤ rhs) &&
  decide (2 * w_max + 2 ≤ C) &&
  decide (4 ≤ (r1S L d D C lam 0 w_max).1) &&
  decide (4 ≤ (r1S L d D C lam 1 w_max).1) &&
  decide (4 ≤ (r1S L d D C lam 2 w_max).1) &&
  decide (4 ≤ (r1S L d D C lam 3 w_max).1) &&
  decide (4 ≤ (r1S L d D C lam 4 w_max).1) &&
  decide (4 ≤ (r1S L d D C lam 5 w_max).1) &&
  decide ((m + 3) / 2 - 1 ≤ u6) &&
  decide ((m - 1) * aR ≤ u6 * (m - 1 + aR - 2))
lemma checkR1D27_d2 : ∀ a : Fin 15, ∀ b : Fin 28, ck1_27 (140 + 28 * a.val + b.val) 2 = true := by decide
lemma checkR1D27_d3 : ∀ a : Fin 15, ∀ b : Fin 28, ck1_27 (140 + 28 * a.val + b.val) 3 = true := by decide
lemma checkR1D27_d4 : ∀ a : Fin 15, ∀ b : Fin 28, ck1_27 (140 + 28 * a.val + b.val) 4 = true := by decide
lemma checkR1D27_d5 : ∀ a : Fin 15, ∀ b : Fin 28, ck1_27 (140 + 28 * a.val + b.val) 5 = true := by decide
lemma checkR1D27_d6 : ∀ a : Fin 15, ∀ b : Fin 28, ck1_27 (140 + 28 * a.val + b.val) 6 = true := by decide
lemma checkR1D27_d7 : ∀ a : Fin 15, ∀ b : Fin 28, ck1_27 (140 + 28 * a.val + b.val) 7 = true := by decide
lemma close_r1 {m d1 : ℕ} (hm_lo : 140 ≤ m) (hm_hi : m ≤ 554) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7)
    (hCB : CB_T) (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T)
    (hBG : BG_T) (hJVZ : JV_T)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (hB_noMid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B))
    (hBe : (4 * m - 1) * (4 * m - 2) ≤
      3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (inl p.1) (inr p.2)).card)
    (C1 : CObj B m d1)
    {R : SG (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1))}
    (f : (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfLs : ∀ x : Fin (3 * m - 1 - d1), ∃ x0 : Fin (4 * m - 1), f (inl x) = inl x0 ∧ x0 ∉ C1.lSet)
    (hfRs : ∀ y : Fin (3 * m - 2 - d1), ∃ y0 : Fin (4 * m - 2), f (inr y) = inr y0 ∧ y0 ∉ C1.rSet)
    (hfLj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet → ∃ x : Fin (3 * m - 1 - d1), f (inl x) = inl x0)
    (hfRj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet → ∃ y : Fin (3 * m - 2 - d1), f (inr y) = inr y0)
    (hR_card : (univ.filter fun p : Fin (3 * m - 1 - d1) × Fin (3 * m - 2 - d1) =>
        R.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∉ C1.lSet ∧ p.2 ∉ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card) :
    False := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  let L := m + d1
  let aR := 3 * m - 1 - d1
  let bR := 3 * m - 2 - d1
  have hE_tot_ge : ((4 * m - 1) * (4 * m - 2) + 2) / 3 ≤
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (inl p.1) (inr p.2)).card := by omega
  have heC1_le : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
      (4 * L + (m - 2 - d1) * L) / 2 := by
    have h1 := cyci_le (by omega) hd1_lo hCB hBp C1
      (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
    simp only [show d1 ≤ m - 2 by omega, ↓reduceIte] at h1
    dsimp only [L]; omega
  have hpart := cfp B C1.lSet C1.rSet
  have hfDC : ∀ v, ¬ inC C1 (f v) := by
    intro v; cases v with
    | inl x => obtain ⟨x0, hfx, hx0⟩ := hfLs x; rw [hfx]; exact hx0
    | inr y => obtain ⟨y0, hfy, hy0⟩ := hfRs y; rw [hfy]; exact hy0
  have hNMC : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = f v}) :=
    fun v k' hk1 hk2 h => hB_noMid k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  let w_max := 2 * (L / (d1 + 3)) + min 2 (L % (d1 + 3))
  have hw_le : ∀ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card ≤ w_max :=
    fun v => cyca_le (by omega) hd1_lo hCB C1 (f v) (hfDC v) (hNMC v)
  have hcross_eq : ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∉ C1.rSet) ∨ (p.1 ∉ C1.lSet ∧ p.2 ∈ C1.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C1 f C1.lSetᶜ C1.rSetᶜ
      disjoint_compl_left disjoint_compl_left
      (fun x => by obtain ⟨x0, hfx, hx0⟩ := hfLs x; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun y => by obtain ⟨y0, hfy, hy0⟩ := hfRs y; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0))
      (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have heR_eq : bipE R univ =
      (univ.filter fun p : Fin (3 * m - 1 - d1) × Fin (3 * m - 2 - d1) =>
        R.Adj (inl p.1) (inr p.2)).card := by
    unfold bipE; simp
  have hJ_le : bipE R univ ≤ (m - 1) * (aR + bR - (2 * m - 3)) := by
    rw [heR_eq]
    have h1 := hJVZ.1 m aR bR (by omega) R hRb hRf
    have hmin1 : ¬ (min aR bR ≤ m - 1) := by omega
    have hmin2 : ¬ (min aR bR ≤ 2 * m - 2) := by omega
    simp only [hmin1, hmin2, ↓reduceIte] at h1
    exact h1
  have hsum_R_cross : ((4 * m - 1) * (4 * m - 2) + 2) / 3 - (4 * L + (m - 2 - d1) * L) / 2 ≤
      bipE R univ + ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card := by
    omega
  by_cases hd1_eq : d1 = 1
  · subst hd1_eq
    have haR_d1 : aR = 3 * m - 2 := by dsimp only [aR]; omega
    have hbR_d1 : bR = 3 * m - 3 := by dsimp only [bR]; omega
    have hm3_d1 : m - 2 - 1 = m - 3 := by omega
    let D := 1000; let lam := 1700
    let aR1 := 3 * m - 2; let bR1 := 3 * m - 3
    let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
    let e_C1 := (4 * L + (m - 3) * L) / 2
    let J := (m - 1) * (aR1 + bR1 - (2 * m - 3))
    let rhs := lam * (E_tot - e_C1) - (lam - D) * J
    let C := (rhs - 2 * lam * w_max - 1) / (aR1 + bR1 - 2)
    have hJ_le1 : bipE R univ ≤ J :=
      le_trans hJ_le (le_of_eq (by dsimp only [J, aR1, bR1]; rw [haR_d1, hbR_d1]))
    have hsum_R_cross1 : E_tot - e_C1 ≤
        bipE R univ + ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card := by
      dsimp only [E_tot, e_C1]; rw [← hm3_d1]; exact hsum_R_cross
    have hchk : ck1_1 m = true := by
      have h1 := checkR1D1_all ⟨(m - 140) / 28, by omega⟩ ⟨(m - 140) % 28, Nat.mod_lt _ (by omega)⟩
      dsimp only at h1
      have heq : 140 + 28 * ((m - 140) / 28) + (m - 140) % 28 = m := by omega
      rw [heq] at h1; exact h1
    unfold ck1_1 at hchk
    have hsplitB := (Bool.and_eq_true _ _).mp hchk
    have hokS := hsplitB.1
    have hokF := (Bool.or_eq_true _ _).mp hsplitB.2
    have h8 := (Bool.and_eq_true _ _).mp hokS; have hvz5 := of_decide_eq_true h8.2
    have h7 := (Bool.and_eq_true _ _).mp h8.1; have hC_w5 := of_decide_eq_true h7.2
    have h6 := (Bool.and_eq_true _ _).mp h7.1; have hs4 := of_decide_eq_true h6.2
    have h5 := (Bool.and_eq_true _ _).mp h6.1; have hs3 := of_decide_eq_true h5.2
    have h4 := (Bool.and_eq_true _ _).mp h5.1; have hs2 := of_decide_eq_true h4.2
    have h3 := (Bool.and_eq_true _ _).mp h4.1; have hs1 := of_decide_eq_true h3.2
    have h2 := (Bool.and_eq_true _ _).mp h3.1; have hs0 := of_decide_eq_true h2.2
    have h1 := (Bool.and_eq_true _ _).mp h2.1; have hC_2D := of_decide_eq_true h1.2
    have hrhs_ok := of_decide_eq_true h1.1
    clear hchk hsplitB hokS h1 h2 h3 h4 h5 h6 h7 h8
    have hC_lt : (aR + bR - 2) * C + 2 * lam * w_max + (lam - D) * J <
        lam * (bipE R univ + ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card) := by
      have hab_eq : aR + bR - 2 = aR1 + bR1 - 2 := by rw [haR_d1, hbR_d1]
      rw [hab_eq]
      have hmul : (aR1 + bR1 - 2) * C ≤ rhs - 2 * lam * w_max - 1 := Nat.mul_div_le _ _
      have hrhs_le : rhs + (lam - D) * J ≤ lam * (E_tot - e_C1) := by
        have hpos_r : 0 < rhs := by change 2 * lam * w_max + 2 ≤ rhs at hrhs_ok; omega
        dsimp only [rhs] at hpos_r ⊢; omega
      have hle_sum : lam * (E_tot - e_C1) ≤
          lam * (bipE R univ + ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card) :=
        Nat.mul_le_mul_left lam hsum_R_cross1
      change 2 * lam * w_max + 2 ≤ rhs at hrhs_ok
      change (aR1 + bR1 - 2) * C + 2 * lam * w_max + (lam - D) * J < _
      omega
    have hC_2D' : lam * w_max + 2 * D ≤ C := hC_2D
    have hC_w5' : lam * (r1S L 1 D C lam 5 w_max).2 + 5 * D ≤ C := hC_w5
    have hphi0 := p2_lin (by omega : D ≤ lam) (by omega) (by omega) R
      (fun v => (attS C1 (f v)).card) hw_le hJ_le1 hC_lt
    have hge4D : ∀ t : ℕ, t < 5 → 4 * D ≤ (r1S L 1 D C lam t w_max).1 := by
      intro t ht
      have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
      rcases htc with rfl | rfl | rfl | rfl | rfl
      · exact hs0
      · exact hs1
      · exact hs2
      · exact hs3
      · exact hs4
    obtain ⟨K5, hK4, hw5, hc, h2c, _, hphi5, hdeg5⟩ :=
      iter_r1_core (by omega) (le_refl 1) (by omega) hBG hKn hFE hT2 hBp hN2m C1
        hRb hRf f hfS (fun u v h => (hfAdj u v).mp h) hfDC hNMC hw_le
        (by omega) hphi0 5 hge4D (by omega)
    clear hs0 hs1 hs2 hs3 hs4 hge4D hC_2D hC_2D' hC_w5 hrhs_ok
    let st5 := r1S L 1 D C lam 5 w_max
    have hu5_eq : st5.1 = C - lam * st5.2 - 5 * D := r1S_fst L 1 D C lam 5 w_max
    have hvz5' : D * ((m + 3) / 2 - 1) ≤ st5.1 := hvz5
    clear hvz5
    rcases hokF with hdirB | hbgB
    · have hdir : D * (m - 1) * aR1 ≤ st5.1 * (m - 1 + aR1 - 2) := of_decide_eq_true hdirB
      have humin5 : ∀ v ∈ K5, st5.1 ≤ C - lam * (attS C1 (f v)).card - 5 * D := by
        intro v hv
        have h1 : lam * (attS C1 (f v)).card ≤ lam * st5.2 := Nat.mul_le_mul_left lam (hw5 v hv)
        rw [hu5_eq]; omega
      have hmin_eq : min (m - 1) (max aR bR) = m - 1 := by omega
      have hmax_eq : max aR bR = aR1 := by dsimp only [aR1]; omega
      exact cc_vz (by omega) (by decide) hJVZ hRb hRf K5 _ hK4 hc h2c
        humin5 hphi5 hdeg5 hvz5' (by rw [hmin_eq, hmax_eq]; exact hdir)
    · have bg7 := (Bool.and_eq_true _ _).mp hbgB; have hgain := of_decide_eq_true bg7.2
      have bg6 := (Bool.and_eq_true _ _).mp bg7.1; have hwg := of_decide_eq_true bg6.2
      have bg5 := (Bool.and_eq_true _ _).mp bg6.1; have hBg := of_decide_eq_true bg5.2
      have bg4 := (Bool.and_eq_true _ _).mp bg5.1; have hkg := of_decide_eq_true bg4.2
      have bg3 := (Bool.and_eq_true _ _).mp bg4.1; have hcn := of_decide_eq_true bg3.2
      have bg2 := (Bool.and_eq_true _ _).mp bg3.1; have hBb := of_decide_eq_true bg2.2
      have bg1 := (Bool.and_eq_true _ _).mp bg2.1; have hAb := of_decide_eq_true bg1.2
      have hu5_lt := of_decide_eq_true bg1.1
      clear bg1 bg2 bg3 bg4 bg5 bg6 bg7 hbgB
      have ha2_min : 2 ≤ (st5.1 * (3 * m - 2 - 2)) / (D * (3 * m - 2) - st5.1) + 1 :=
        le_trans (by decide : 2 ≤ 4) (le_trans (Nat.le_add_left 4 _) hAb)
      have hspec := r1_bgs m D st5.1 (by omega) (by omega) hvz5' hu5_lt ha2_min
      exact cc_Bg (by omega) (by omega) hBG hKn hFE hJVZ
        (by omega) (by omega)
        hBp hN2m C1 hRb hRf f hfS (fun u v h => (hfAdj u v).mp h) hfDC hNMC
        K5 hK4 hc h2c hC_w5' hw5 hphi5
        (by rw [← hu5_eq]; exact hdeg5) (by rw [← hu5_eq]; exact hvz5')
        (by rw [← hu5_eq]; exact hspec.1) (by rw [← hu5_eq]; exact hspec.2)
        ⟨hAb, hBb, hcn, hkg, hBg, hwg, hgain⟩
  ·
    have hd1_ge2 : 2 ≤ d1 := by omega
    let D := 1; let lam := 2
    let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
    let e_C1 := (4 * L + (m - 2 - d1) * L) / 2
    let J := (m - 1) * (aR + bR - (2 * m - 3))
    let rhs := 2 * (E_tot - e_C1) - J
    let C := (rhs - 4 * w_max - 1) / (aR + bR - 2)
    have hchk : ck1_27 m d1 = true := by
      have ha : (m - 140) / 28 < 15 := by omega
      have hb : (m - 140) % 28 < 28 := Nat.mod_lt _ (by omega)
      have heq : 140 + 28 * ((m - 140) / 28) + (m - 140) % 28 = m := by omega
      have hd_cases : d1 = 2 ∨ d1 = 3 ∨ d1 = 4 ∨ d1 = 5 ∨ d1 = 6 ∨ d1 = 7 := by omega
      rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · have h := checkR1D27_d2 ⟨_, ha⟩ ⟨_, hb⟩; dsimp only at h; rwa [heq] at h
      · have h := checkR1D27_d3 ⟨_, ha⟩ ⟨_, hb⟩; dsimp only at h; rwa [heq] at h
      · have h := checkR1D27_d4 ⟨_, ha⟩ ⟨_, hb⟩; dsimp only at h; rwa [heq] at h
      · have h := checkR1D27_d5 ⟨_, ha⟩ ⟨_, hb⟩; dsimp only at h; rwa [heq] at h
      · have h := checkR1D27_d6 ⟨_, ha⟩ ⟨_, hb⟩; dsimp only at h; rwa [heq] at h
      · have h := checkR1D27_d7 ⟨_, ha⟩ ⟨_, hb⟩; dsimp only at h; rwa [heq] at h
    unfold ck1_27 at hchk
    have c9 := (Bool.and_eq_true _ _).mp hchk; have hdir := of_decide_eq_true c9.2
    have c8 := (Bool.and_eq_true _ _).mp c9.1; have hvz6 := of_decide_eq_true c8.2
    have c7 := (Bool.and_eq_true _ _).mp c8.1; have hs5 := of_decide_eq_true c7.2
    have c6 := (Bool.and_eq_true _ _).mp c7.1; have hs4 := of_decide_eq_true c6.2
    have c5 := (Bool.and_eq_true _ _).mp c6.1; have hs3 := of_decide_eq_true c5.2
    have c4 := (Bool.and_eq_true _ _).mp c5.1; have hs2 := of_decide_eq_true c4.2
    have c3 := (Bool.and_eq_true _ _).mp c4.1; have hs1 := of_decide_eq_true c3.2
    have c2 := (Bool.and_eq_true _ _).mp c3.1; have hs0 := of_decide_eq_true c2.2
    have c1 := (Bool.and_eq_true _ _).mp c2.1; have hC_2 := of_decide_eq_true c1.2
    have hrhs_ok := of_decide_eq_true c1.1
    clear hchk c1 c2 c3 c4 c5 c6 c7 c8 c9
    have hC_lt : (aR + bR - 2) * C + 2 * lam * w_max + (lam - D) * J <
        lam * (bipE R univ + ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card) := by
      have hmul : (aR + bR - 2) * C ≤ rhs - 4 * w_max - 1 := Nat.mul_div_le _ _
      have hrhs_le : rhs + J ≤ 2 * (E_tot - e_C1) := by
        have hpos_r : 0 < rhs := by change 4 * w_max + 2 ≤ rhs at hrhs_ok; omega
        dsimp only [rhs] at hpos_r ⊢; omega
      have hle_sum : 2 * (E_tot - e_C1) ≤
          2 * (bipE R univ + ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card) :=
        Nat.mul_le_mul_left 2 hsum_R_cross
      change 4 * w_max + 2 ≤ rhs at hrhs_ok
      dsimp only [D, lam]; omega
    have hphi0 := p2_lin (by decide : D ≤ lam) (by omega) (by change 2 * w_max + 2 ≤ C at hC_2; dsimp only [D, lam]; omega) R
      (fun v => (attS C1 (f v)).card) hw_le hJ_le hC_lt
    have hge4 : ∀ t : ℕ, t < 6 → 4 * D ≤ (r1S L d1 D C lam t w_max).1 := by
      intro t ht
      have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
      rcases htc with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hs0
      · exact hs1
      · exact hs2
      · exact hs3
      · exact hs4
      · exact hs5
    obtain ⟨K6, hK4, hw6, hc, h2c, _, hphi6, hdeg6⟩ :=
      iter_r1_core (by omega) hd1_lo (le_refl 1) hBG hKn hFE hT2 hBp hN2m C1
        hRb hRf f hfS (fun u v h => (hfAdj u v).mp h) hfDC hNMC hw_le
        (by omega) hphi0 6 hge4 (by change 2 * w_max + 2 ≤ C at hC_2; dsimp only [D, lam]; omega)
    let st6 := r1S L d1 D C lam 6 w_max
    have hu6_eq : st6.1 = C - lam * st6.2 - 6 * D := r1S_fst L d1 D C lam 6 w_max
    have humin6 : ∀ v ∈ K6, st6.1 ≤ C - lam * (attS C1 (f v)).card - 6 * D := by
      intro v hv
      have h1 : lam * (attS C1 (f v)).card ≤ lam * st6.2 := Nat.mul_le_mul_left lam (hw6 v hv)
      rw [hu6_eq]; omega
    have hmin_eq : min (m - 1) (max aR bR) = m - 1 := by omega
    have hmax_eq : max aR bR = aR := by dsimp only [aR, bR]; omega
    exact cc_vz (by omega) (le_refl 1) hJVZ hRb hRf K6 _ hK4 hc h2c
      humin6 hphi6 hdeg6 (by simpa [D] using hvz6) (by rw [hmin_eq, hmax_eq]; simpa [D] using hdir)
lemma p2_cap {aR bR c0 w_cap w_tot_max N_exc : ℕ}
    (hab : 2 ≤ aR + bR) (hc0 : w_cap ≤ c0)
    (R : SG (Fin aR ⊕ Fin bR)) (w : Fin aR ⊕ Fin bR → ℕ)
    (hw_max : ∀ v, w v ≤ w_tot_max)
    (hN_exc : (univ.filter fun v : Fin aR ⊕ Fin bR => w_cap < w v).card ≤ N_exc)
    (hineq : (aR + bR - 2) * c0 + 2 * w_cap + N_exc * (w_tot_max - w_cap) <
      bipE R univ + ∑ v : Fin aR ⊕ Fin bR, w v) :
    p2L (univ : Finset (Fin aR ⊕ Fin bR)) (fun v => c0 - min (w v) w_cap) <
      1 * bipE R univ := by
  let u : Fin aR ⊕ Fin bR → ℕ := fun v => c0 - min (w v) w_cap
  have hcard : (univ : Finset (Fin aR ⊕ Fin bR)).card = aR + bR := by simp
  have hsum_min : ∑ v : Fin aR ⊕ Fin bR, u v + ∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap = (aR + bR) * c0 := by
    rw [← sum_add_distrib]
    have hpt : ∀ v : Fin aR ⊕ Fin bR, u v + min (w v) w_cap = c0 := fun v => by
      have : min (w v) w_cap ≤ w_cap := min_le_right _ _
      dsimp only [u]; omega
    simp_rw [hpt]; rw [sum_const, hcard, smul_eq_mul]
  let E_exc := univ.filter fun v : Fin aR ⊕ Fin bR => w_cap < w v
  have hsum_gap : ∑ v : Fin aR ⊕ Fin bR, w v ≤
      ∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap + N_exc * (w_tot_max - w_cap) := by
    have hpt : ∀ v : Fin aR ⊕ Fin bR, w v ≤ min (w v) w_cap + (if w_cap < w v then w_tot_max - w_cap else 0) := by
      intro v; have := hw_max v; split_ifs with hlt <;> omega
    calc ∑ v, w v ≤ ∑ v, (min (w v) w_cap + if w_cap < w v then w_tot_max - w_cap else 0) :=
          sum_le_sum fun v _ => hpt v
      _ = (∑ v, min (w v) w_cap) + ∑ v, (if w_cap < w v then w_tot_max - w_cap else 0) := sum_add_distrib
      _ = (∑ v, min (w v) w_cap) + E_exc.card * (w_tot_max - w_cap) := by
          congr 1; rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
      _ ≤ (∑ v, min (w v) w_cap) + N_exc * (w_tot_max - w_cap) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hN_exc) _
  have htop2_ge : 2 * (c0 - w_cap) ≤
      (((univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2)).max.getD 0) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by rw [hcard]; omega : 1 < (univ : Finset (Fin aR ⊕ Fin bR)).card)
    have hmem : u x + u y ∈ (univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2) :=
      mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
    obtain ⟨mv, hmv⟩ := max_of_nonempty ⟨_, hmem⟩
    rw [hmv]; dsimp only [Option.getD]
    have hle : u x + u y ≤ mv := WithBot.coe_le_coe.mp (hmv ▸ Finset.le_max hmem)
    have hux : c0 - w_cap ≤ u x := by have := min_le_right (w x) w_cap; dsimp only [u]; omega
    have huy : c0 - w_cap ≤ u y := by have := min_le_right (w y) w_cap; dsimp only [u]; omega
    omega
  unfold p2L; rw [one_mul]
  set top2 := (((univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)
  change 2 * (c0 - w_cap) ≤ top2 at htop2_ge
  change (∑ v : Fin aR ⊕ Fin bR, u v) - top2 < bipE R univ
  by_cases hle : top2 ≤ ∑ v : Fin aR ⊕ Fin bR, u v
  · zify [hab, hc0, hle] at hsum_min hsum_gap htop2_ge hineq ⊢
    nlinarith
  · have hzero : (∑ v : Fin aR ⊕ Fin bR, u v) - top2 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
    rw [hzero]
    by_contra he0
    have he_eq : bipE R univ = 0 := by omega
    rw [he_eq, zero_add] at hineq
    have hsm : ∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap ≤ (aR + bR) * w_cap := by
      calc _ ≤ ∑ _ : Fin aR ⊕ Fin bR, w_cap := sum_le_sum fun v _ => min_le_right _ _
        _ = (aR + bR) * w_cap := by rw [sum_const, hcard, smul_eq_mul]
    zify [hab, hc0] at hineq hsum_gap hsm; nlinarith
lemma j1_le2 {a b aR bR m d1 d2 : ℕ} (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hgap : 2 * (d1 + d2) + 5 < m) (hKn : KB_T)
    {B : SG (Fin a ⊕ Fin b)} (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hdisjC : ∀ z, ¬ (inC C1 z ∧ inC C2 z))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v))
    (hnoMid1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = f v}))
    (hNM2 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d2 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C2 z ∨ z = f v})) :
    letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
    (univ.filter fun v : Fin aR ⊕ Fin bR =>
      m + d1 < 3 * (attS C1 (f v)).card ∧ m + d2 < 3 * (attS C2 (f v)).card).card ≤ 2 := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  apply card_le_two_of_no_same_side_pair
  intro v hv w hw hvw hsame
  obtain ⟨hv1, hv2⟩ := (mem_filter.mp hv).2
  obtain ⟨hw1, hw2⟩ := (mem_filter.mp hw).2
  have hD1 := (hKn (m + d1) (by omega) (attS C1 (f v)) (attS C1 (f w))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hv1; omega))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw1; omega))
    (attS_forb2 (by omega) hd1 C1 (f v) (hfD1 v) (hnoMid1 v))
    (attS_forb2 (by omega) hd1 C1 (f w) (hfD1 w) (hnoMid1 w))).1 hv1 hw1
  have hD2 := (hKn (m + d2) (by omega) (attS C2 (f v)) (attS C2 (f w))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hv2; omega))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw2; omega))
    (attS_forb2 (by omega) hd2 C2 (f v) (hfD2 v) (hNM2 v))
    (attS_forb2 (by omega) hd2 C2 (f w) (hfD2 w) (hNM2 w))).1 hv2 hw2
  have hsame_f : ((f v).isLeft ∧ (f w).isLeft) ∨ ((f v).isRight ∧ (f w).isRight) := by
    have hfv := hfS v; have hfw := hfS w
    rcases hsame with ⟨hl1, hl2⟩ | ⟨hr1, hr2⟩
    · exact Or.inl ⟨hfv.mpr hl1, hfw.mpr hl2⟩
    · refine Or.inr ⟨?_, ?_⟩
      · cases h : f v with
        | inl _ => exfalso; have : v.isLeft := hfv.mp (by rw [h]; rfl); cases v <;> simp at this hr1
        | inr _ => rfl
      · cases h : f w with
        | inl _ => exfalso; have : w.isLeft := hfw.mp (by rw [h]; rfl); cases w <;> simp at this hr2
        | inr _ => rfl
  exact hN2m (two_cycle_pigeonhole (by omega) hd1 hd2 C1 C2 hdisjC (fun h => hvw (f.injective h))
    hsame_f (hfD1 v) (hfD2 v) (hfD1 w) (hfD2 w) (by omega))
lemma j2_le2 {a b aR bR m d1 d2 : ℕ} (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hKn : KB_T)
    {B : SG (Fin a ⊕ Fin b)} (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hdisjC : ∀ z, ¬ (inC C1 z ∧ inC C2 z))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v))
    (hnoMid1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = f v})) :
    letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
    (univ.filter fun v : Fin aR ⊕ Fin bR =>
      2 * (m + d1) < 5 * (attS C1 (f v)).card ∧
      7 * (m + d1 + d2 + 2) ≤ 5 * (m + d1) + 7 * (attS C2 (f v)).card).card ≤ 2 := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  apply card_le_two_of_no_same_side_pair
  intro v hv w hw hvw hsame
  obtain ⟨hv1, hv2⟩ := (mem_filter.mp hv).2
  obtain ⟨hw1, hw2⟩ := (mem_filter.mp hw).2
  have hD1 := (hKn (m + d1) (by omega) (attS C1 (f v)) (attS C1 (f w))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hv1; omega))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw1; omega))
    (attS_forb2 (by omega) hd1 C1 (f v) (hfD1 v) (hnoMid1 v))
    (attS_forb2 (by omega) hd1 C1 (f w) (hfD1 w) (hnoMid1 w))).2.1 hv1 hw1
  have hD2 : (attS C2 (f v)).card ≤
      ((attS C2 (f v) ×ˢ attS C2 (f w)).image (fun p => p.1 - p.2)).card :=
    diff_card_ge_left (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw2; omega))
  have hsame_f : ((f v).isLeft ∧ (f w).isLeft) ∨ ((f v).isRight ∧ (f w).isRight) := by
    have hfv := hfS v; have hfw := hfS w
    rcases hsame with ⟨hl1, hl2⟩ | ⟨hr1, hr2⟩
    · exact Or.inl ⟨hfv.mpr hl1, hfw.mpr hl2⟩
    · refine Or.inr ⟨?_, ?_⟩
      · cases h : f v with
        | inl _ => exfalso; have : v.isLeft := hfv.mp (by rw [h]; rfl); cases v <;> simp at this hr1
        | inr _ => rfl
      · cases h : f w with
        | inl _ => exfalso; have : w.isLeft := hfw.mp (by rw [h]; rfl); cases w <;> simp at this hr2
        | inr _ => rfl
  exact hN2m (two_cycle_pigeonhole (by omega) hd1 hd2 C1 C2 hdisjC (fun h => hvw (f.injective h))
    hsame_f (hfD1 v) (hfD2 v) (hfD1 w) (hfD2 w) (by omega))
lemma j3_le2 {a b aR bR m d1 d2 : ℕ} (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hKn : KB_T)
    {B : SG (Fin a ⊕ Fin b)} (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hdisjC : ∀ z, ¬ (inC C1 z ∧ inC C2 z))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v))
    (hnoMid1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = f v})) :
    letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
    (univ.filter fun v : Fin aR ⊕ Fin bR =>
      3 * (m + d1) < 7 * (attS C1 (f v)).card ∧
      4 * (m + d1 + d2 + 2) ≤ 3 * (m + d1) + 4 * (attS C2 (f v)).card).card ≤ 2 := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  apply card_le_two_of_no_same_side_pair
  intro v hv w hw hvw hsame
  obtain ⟨hv1, hv2⟩ := (mem_filter.mp hv).2
  obtain ⟨hw1, hw2⟩ := (mem_filter.mp hw).2
  have hD1 := (hKn (m + d1) (by omega) (attS C1 (f v)) (attS C1 (f w))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hv1; omega))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw1; omega))
    (attS_forb2 (by omega) hd1 C1 (f v) (hfD1 v) (hnoMid1 v))
    (attS_forb2 (by omega) hd1 C1 (f w) (hfD1 w) (hnoMid1 w))).2.2.1 hv1 hw1
  have hD2 : (attS C2 (f v)).card ≤
      ((attS C2 (f v) ×ˢ attS C2 (f w)).image (fun p => p.1 - p.2)).card :=
    diff_card_ge_left (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw2; omega))
  have hsame_f : ((f v).isLeft ∧ (f w).isLeft) ∨ ((f v).isRight ∧ (f w).isRight) := by
    have hfv := hfS v; have hfw := hfS w
    rcases hsame with ⟨hl1, hl2⟩ | ⟨hr1, hr2⟩
    · exact Or.inl ⟨hfv.mpr hl1, hfw.mpr hl2⟩
    · refine Or.inr ⟨?_, ?_⟩
      · cases h : f v with
        | inl _ => exfalso; have : v.isLeft := hfv.mp (by rw [h]; rfl); cases v <;> simp at this hr1
        | inr _ => rfl
      · cases h : f w with
        | inl _ => exfalso; have : w.isLeft := hfw.mp (by rw [h]; rfl); cases w <;> simp at this hr2
        | inr _ => rfl
  exact hN2m (two_cycle_pigeonhole (by omega) hd1 hd2 C1 C2 hdisjC (fun h => hvw (f.injective h))
    hsame_f (hfD1 v) (hfD2 v) (hfD1 w) (hfD2 w) (by omega))
lemma indSub {V : Type*} {G : SG V} {S T : Set V}
    (hST : ∀ z, S z → T z) : G.induce S ⊑ G.induce T :=
  ⟨⟨⟨fun z => ⟨z.val, hST z.val z.property⟩, fun h => h⟩,
    fun u v h => Subtype.ext (by
      change (⟨u.val, hST u.val u.property⟩ : T) = ⟨v.val, hST v.val v.property⟩ at h
      exact congrArg (Subtype.val : T → V) h)⟩⟩
lemma p2_2b {aR bR D C w_cap w_mid w_tot_max N_hi N_mid : ℕ}
    (hab3 : 3 ≤ aR + bR) (hD : 1 ≤ D) (hC_ge : D * w_cap ≤ C)
    (hwcm : w_cap ≤ w_mid) (hwmt : w_mid ≤ w_tot_max)
    (R : SG (Fin aR ⊕ Fin bR))
    (a : Fin aR ⊕ Fin bR → ℕ) (ha_le : ∀ v, a v ≤ w_tot_max)
    (E_hi E_mid : Finset (Fin aR ⊕ Fin bR))
    (hEhi_card : E_hi.card ≤ N_hi) (hEmid_card : E_mid.card ≤ N_mid)
    (hcov_hi : ∀ v, v ∉ E_hi → a v ≤ w_mid)
    (hcov_all : ∀ v, v ∉ E_hi → v ∉ E_mid → a v ≤ w_cap)
    (hineq : (aR + bR - 2) * C + D * (2 * w_cap + N_hi * (w_tot_max - w_cap) + N_mid * (w_mid - w_cap)) <
      D * (bipE R univ + ∑ v : Fin aR ⊕ Fin bR, a v)) :
    p2L (univ : Finset (Fin aR ⊕ Fin bR)) (fun v => C - D * min (a v) w_cap) <
      D * bipE R univ := by
  let S : Finset (Fin aR ⊕ Fin bR) := univ
  have hScard : S.card = aR + bR := by simp [S, Fintype.card_sum]
  let u : Fin aR ⊕ Fin bR → ℕ := fun v => C - D * min (a v) w_cap
  have hsum_add : ∑ v ∈ S, u v + D * ∑ v ∈ S, min (a v) w_cap = (aR + bR) * C := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    have hpt : ∀ v ∈ S, u v + D * min (a v) w_cap = C := by
      intro v _
      have h1 : D * min (a v) w_cap ≤ D * w_cap := Nat.mul_le_mul_left D (min_le_right _ _)
      dsimp only [u]; omega
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hScard]
  have htop2_ge : 2 * C - 2 * D * w_cap ≤ (S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < S.card)
    have hmem : u x + u y ∈ S.offDiag.image (fun p => u p.1 + u p.2) :=
      mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
    obtain ⟨mv, hmv⟩ := max_of_nonempty ⟨u x + u y, hmem⟩
    rw [hmv]; dsimp only [Option.getD]
    have hle := Finset.le_max_of_eq hmem hmv
    have hux : C - D * w_cap ≤ u x := by
      have := Nat.mul_le_mul_left D (min_le_right (a x) w_cap); dsimp only [u]; omega
    have huy : C - D * w_cap ≤ u y := by
      have := Nat.mul_le_mul_left D (min_le_right (a y) w_cap); dsimp only [u]; omega
    have h2Dw : 2 * D * w_cap = 2 * (D * w_cap) := by ring
    omega
  have hdiff_sum : ∑ v ∈ S, a v ≤ ∑ v ∈ S, min (a v) w_cap + N_hi * (w_tot_max - w_cap) + N_mid * (w_mid - w_cap) := by
    have hpt_le : ∀ v ∈ S, a v - min (a v) w_cap ≤
        (if v ∈ E_hi then w_tot_max - w_cap else 0) + (if v ∈ E_mid then w_mid - w_cap else 0) := by
      intro v _
      by_cases h1 : v ∈ E_hi
      · simp only [h1, ↓reduceIte]; have := ha_le v; have := min_le_left (a v) w_cap; have := min_le_right (a v) w_cap
        by_cases hle : a v ≤ w_cap
        · rw [min_eq_left hle]; omega
        · rw [min_eq_right (by omega)]; omega
      · simp only [h1, ↓reduceIte, zero_add]
        by_cases h2 : v ∈ E_mid
        · simp only [h2, ↓reduceIte]; have := hcov_hi v h1
          by_cases hle : a v ≤ w_cap
          · rw [min_eq_left hle]; omega
          · rw [min_eq_right (by omega)]; omega
        · simp only [h2, ↓reduceIte]
          have := hcov_all v h1 h2; rw [min_eq_left this]; omega
    have hsum_diff : ∑ v ∈ S, (a v - min (a v) w_cap) ≤ N_hi * (w_tot_max - w_cap) + N_mid * (w_mid - w_cap) := by
      calc ∑ v ∈ S, (a v - min (a v) w_cap)
          ≤ ∑ v ∈ S, ((if v ∈ E_hi then w_tot_max - w_cap else 0) + (if v ∈ E_mid then w_mid - w_cap else 0)) :=
            sum_le_sum hpt_le
        _ = (∑ v ∈ S, if v ∈ E_hi then w_tot_max - w_cap else 0) +
            (∑ v ∈ S, if v ∈ E_mid then w_mid - w_cap else 0) := sum_add_distrib
        _ = E_hi.card * (w_tot_max - w_cap) + E_mid.card * (w_mid - w_cap) := by
            simp [S, Finset.sum_ite, Finset.filter_mem_eq_inter]
        _ ≤ N_hi * (w_tot_max - w_cap) + N_mid * (w_mid - w_cap) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hEhi_card) (Nat.mul_le_mul_right _ hEmid_card)
    have hadd_min : ∑ v ∈ S, a v = ∑ v ∈ S, min (a v) w_cap + ∑ v ∈ S, (a v - min (a v) w_cap) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have := min_le_left (a v) w_cap; omega
    omega
  have hmul_sub : (aR + bR - 2) * C + 2 * C = (aR + bR) * C := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hD_diff : D * ∑ v ∈ S, a v ≤ D * ∑ v ∈ S, min (a v) w_cap + D * (N_hi * (w_tot_max - w_cap) + N_mid * (w_mid - w_cap)) := by
    have := Nat.mul_le_mul_left D hdiff_sum; nlinarith
  unfold p2L
  change (∑ v ∈ S, u v) - ((S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0) < D * bipE R univ
  have h1 : D * (2 * w_cap + N_hi * (w_tot_max - w_cap) + N_mid * (w_mid - w_cap)) =
      2 * D * w_cap + D * (N_hi * (w_tot_max - w_cap) + N_mid * (w_mid - w_cap)) := by ring
  have h2 : D * (bipE R univ + ∑ v : Fin aR ⊕ Fin bR, a v) =
      D * bipE R univ + D * ∑ v ∈ S, a v := by rw [Nat.mul_add]
  have htop2_le : (S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0 ≤ ∑ v ∈ S, u v := by
    cases hm : (S.offDiag.image (fun p => u p.1 + u p.2)).max with
    | bot => exact Nat.zero_le _
    | coe mv =>
      obtain ⟨⟨x, y⟩, hxy, hval⟩ := mem_image.mp (Finset.mem_of_max hm)
      have hmem := mem_offDiag.mp hxy
      have hsub : ({x, y} : Finset _) ⊆ S := by
        intro z hz; simp at hz; rcases hz with rfl | rfl <;> [exact hmem.1; exact hmem.2.1]
      have hle := sum_le_sum_of_subset (f := u) hsub
      rw [Finset.sum_pair hmem.2.2] at hle; simpa [Option.getD, hval] using hle
  have h3 : 2 * D * w_cap ≤ 2 * C := by
    have : 2 * D * w_cap = 2 * (D * w_cap) := by ring
    omega
  rw [h1, h2] at hineq
  omega
lemma r2_hi_arith_case1 (m d1 d2 w1 w2 eC1 eC2 e12 cr1 cr2 eR : ℕ)
    (hm : 140 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7)
    (hbR_le : 2 * m - 2 - d1 - d2 ≤ m - 1) (hd2m : d2 ≤ m - 2)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + e12 + cr1 + cr2 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (hcr1 : cr1 ≤ (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2)) * w1)
    (hcr2 : cr2 ≤ (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2)) * w2)
    (heR : eR ≤ (2 * m - 1 - d1 - d2) * (2 * m - 2 - d1 - d2))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (hw2 : w2 ≤ 8) : False := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have hc1 : 2 * cr1 ≤ (4 * m - 3 - 2 * d1 - 2 * d2) * (m + d1 + 4) := by
    have hsum : 2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) = 4 * m - 3 - 2 * d1 - 2 * d2 := by omega
    rw [hsum] at hcr1
    have := Nat.mul_le_mul_left (4 * m - 3 - 2 * d1 - 2 * d2) h2w1
    have : 2 * ((4 * m - 3 - 2 * d1 - 2 * d2) * w1) = (4 * m - 3 - 2 * d1 - 2 * d2) * (2 * w1) := by ring
    omega
  have hc2 : cr2 ≤ (4 * m - 3 - 2 * d1 - 2 * d2) * 8 := by
    have hsum : 2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) = 4 * m - 3 - 2 * d1 - 2 * d2 := by omega
    rw [hsum] at hcr2; exact le_trans hcr2 (Nat.mul_le_mul_left _ hw2)
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := (by omega)
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := (by omega); have hz_4m3 : 3 ≤ 4 * m := (by omega)
  have hz_4m31 : 2 * d1 ≤ 4 * m - 3 := (by omega); have hz_4m32 : 2 * d2 ≤ 4 * m - 3 - 2 * d1 := (by omega)
  have hz_2m1 : 1 ≤ 2 * m := (by omega); have hz_2m11 : d1 ≤ 2 * m - 1 := (by omega); have hz_2m12 : d2 ≤ 2 * m - 1 - d1 := (by omega)
  have hz_2m2 : 2 ≤ 2 * m := (by omega); have hz_2m21 : d1 ≤ 2 * m - 2 := (by omega); have hz_2m22 : d2 ≤ 2 * m - 2 - d1 := (by omega)
  have hz_1m : 1 ≤ m := by omega
  zify [hz_2m, hz_d1, hz_d2, hz_4m1, hz_4m2, hz_4m3, hz_4m31, hz_4m32,
    hz_2m1, hz_2m11, hz_2m12, hz_2m2, hz_2m21, hz_2m22, hz_1m] at hB heC1 heC2 h12 hc1 hc2 heR hm hd1_lo hd1_hi hbR_le hd2m
  have hpoly : 2 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
      3 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
        ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
        (4 * m - 3 - 2 * d1 - 2 * d2) * (m + d1 + 4) + 16 * (4 * m - 3 - 2 * d1 - 2 * d2) +
        2 * ((2 * m - 1 - d1 - d2) * (2 * m - 2 - d1 - d2))) := by
    linarith only [hB, heC1, heC2, h12, hc1, hc2, heR]
  have hprod : 0 ≤ ((d2 : ℤ) + d1 + 1 - m) * (m - 2 - d2) := mul_nonneg (by omega) (by omega)
  have hm_d2 : 0 ≤ (m : ℤ) * (d2 + d1 + 1 - m) := mul_nonneg (by omega) (by omega)
  have hd1_m : 0 ≤ (7 - (d1 : ℤ)) * m := mul_nonneg (by omega) (by omega)
  have hd1_d2 : 0 ≤ (7 - (d1 : ℤ)) * d2 := mul_nonneg (by omega) (by omega)
  have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
  have hm_sq : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
  linarith only [hpoly, hm, hd1_lo, hd1_hi, hbR_le, hd2m, hprod, hm_d2, hd1_m, hd1_d2, hd1_sq, hm_sq]
lemma r2_hi_arith_case2 (m d1 d2 w1 w2 eC1 eC2 e12 cr1 cr2 eR : ℕ)
    (hm : 140 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd2m : ¬ d2 ≤ m - 2)
    (hsum_le : d1 + d2 ≤ 2 * m - 2)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + e12 + cr1 + cr2 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (hcr1 : cr1 ≤ (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2)) * w1)
    (hcr2 : cr2 ≤ (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2)) * w2)
    (heR : eR ≤ (2 * m - 1 - d1 - d2) * (2 * m - 2 - d1 - d2))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (hw2 : w2 ≤ 8) : False := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have hc1 : 2 * cr1 ≤ (4 * m - 3 - 2 * d1 - 2 * d2) * (m + d1 + 4) := by
    have hsum : 2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) = 4 * m - 3 - 2 * d1 - 2 * d2 := by omega
    rw [hsum] at hcr1
    have := Nat.mul_le_mul_left (4 * m - 3 - 2 * d1 - 2 * d2) h2w1
    have : 2 * ((4 * m - 3 - 2 * d1 - 2 * d2) * w1) = (4 * m - 3 - 2 * d1 - 2 * d2) * (2 * w1) := by ring
    omega
  have hc2 : cr2 ≤ (4 * m - 3 - 2 * d1 - 2 * d2) * 8 := by
    have hsum : 2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) = 4 * m - 3 - 2 * d1 - 2 * d2 := by omega
    rw [hsum] at hcr2; exact le_trans hcr2 (Nat.mul_le_mul_left _ hw2)
  have hd2_ge : m - 1 ≤ d2 := by omega
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_1m : 1 ≤ m := by omega
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := (by omega); have hz_4m3 : 3 ≤ 4 * m := (by omega)
  have hz_4m31 : 2 * d1 ≤ 4 * m - 3 := (by omega); have hz_4m32 : 2 * d2 ≤ 4 * m - 3 - 2 * d1 := (by omega)
  have hz_2m1 : 1 ≤ 2 * m := (by omega); have hz_2m11 : d1 ≤ 2 * m - 1 := (by omega); have hz_2m12 : d2 ≤ 2 * m - 1 - d1 := (by omega)
  have hz_2m2 : 2 ≤ 2 * m := (by omega); have hz_2m21 : d1 ≤ 2 * m - 2 := (by omega); have hz_2m22 : d2 ≤ 2 * m - 2 - d1 := (by omega)
  zify [hz_2m, hz_d1, hz_1m, hz_4m1, hz_4m2, hz_4m3, hz_4m31, hz_4m32,
    hz_2m1, hz_2m11, hz_2m12, hz_2m2, hz_2m21, hz_2m22] at hB heC1 heC2 h12 hc1 hc2 heR hm hd1_lo hd1_hi hd2_ge hsum_le
  have hpoly : 2 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
      3 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + 4 * (m + d2) +
        ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
        (4 * m - 3 - 2 * d1 - 2 * d2) * (m + d1 + 4) + 16 * (4 * m - 3 - 2 * d1 - 2 * d2) +
        2 * ((2 * m - 1 - d1 - d2) * (2 * m - 2 - d1 - d2))) := by
    linarith only [hB, heC1, heC2, h12, hc1, hc2, heR]
  have hprod : 0 ≤ ((d2 : ℤ) - (m - 1)) * (2 * m - 2 - d1 - d2) := mul_nonneg (by omega) (by omega)
  have hm_d2 : 0 ≤ ((m : ℤ) - d1) * d2 := mul_nonneg (by omega) (by omega)
  have hm_d2' : 0 ≤ (m : ℤ) * d2 := mul_nonneg (by omega) (by omega)
  have hm_d1 : 0 ≤ (m : ℤ) * d1 := mul_nonneg (by omega) (by omega)
  have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
  have hm_sq : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
  linarith only [hpoly, hm, hd1_lo, hd1_hi, hd2_ge, hsum_le, hprod, hm_d2, hm_d2', hm_d1, hd1_sq, hm_sq]
lemma r2_hi_arith_case3 (m d1 d2 w1 w2 eC1 eC2 e12 cr1 cr2 eR : ℕ)
    (hm : 140 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd2_3 : m < 3 * d2 + 3)
    (hbR_gt : ¬ 2 * m - 2 - d1 - d2 ≤ m - 1)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + e12 + cr1 + cr2 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (hcr1 : cr1 ≤ (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2)) * w1)
    (hcr2 : cr2 ≤ (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2)) * w2)
    (heR : eR ≤ (m - 1) * (2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2) - (m - 1))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (hw2 : w2 ≤ 8) : False := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have hc1 : 2 * cr1 ≤ (4 * m - 3 - 2 * d1 - 2 * d2) * (m + d1 + 4) := by
    have hsum : 2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) = 4 * m - 3 - 2 * d1 - 2 * d2 := by omega
    rw [hsum] at hcr1
    have := Nat.mul_le_mul_left (4 * m - 3 - 2 * d1 - 2 * d2) h2w1
    have : 2 * ((4 * m - 3 - 2 * d1 - 2 * d2) * w1) = (4 * m - 3 - 2 * d1 - 2 * d2) * (2 * w1) := by ring
    omega
  have hc2 : cr2 ≤ (4 * m - 3 - 2 * d1 - 2 * d2) * 8 := by
    have hsum : 2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) = 4 * m - 3 - 2 * d1 - 2 * d2 := by omega
    rw [hsum] at hcr2; exact le_trans hcr2 (Nat.mul_le_mul_left _ hw2)
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := (by omega)
  have hz_1m : 1 ≤ m := (by omega); have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := (by omega); have hz_4m3 : 3 ≤ 4 * m := (by omega)
  have hz_4m31 : 2 * d1 ≤ 4 * m - 3 := (by omega); have hz_4m32 : 2 * d2 ≤ 4 * m - 3 - 2 * d1 := (by omega)
  have hz_2m1 : 1 ≤ 2 * m := (by omega); have hz_2m11 : d1 ≤ 2 * m - 1 := (by omega); have hz_2m12 : d2 ≤ 2 * m - 1 - d1 := (by omega)
  have hz_2m2 : 2 ≤ 2 * m := (by omega); have hz_2m21 : d1 ≤ 2 * m - 2 := (by omega); have hz_2m22 : d2 ≤ 2 * m - 2 - d1 := (by omega)
  have h6 : m - 1 ≤ (m - 1) * (2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2) := by omega
  zify [hz_2m, hz_d1, hz_d2, hz_1m, hz_4m1, hz_4m2, hz_4m3, hz_4m31, hz_4m32,
    hz_2m1, hz_2m11, hz_2m12, hz_2m2, hz_2m21, hz_2m22, h6] at hB heC1 heC2 h12 hc1 hc2 heR hm hd1_lo hd1_hi hd2_3 hbR_gt
  have hpoly : 2 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
      3 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
        ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
        (4 * m - 3 - 2 * d1 - 2 * d2) * (m + d1 + 4) + 16 * (4 * m - 3 - 2 * d1 - 2 * d2) +
        2 * ((m - 1) * (2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2) - (m - 1))) := by
    linarith only [hB, heC1, heC2, h12, hc1, hc2, heR]
  have hd2_sq : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _
  have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
  have hd12_prod : 0 ≤ (d1 : ℤ) * d2 := mul_nonneg (by omega) (by omega)
  have hm_d2 : 0 ≤ (m : ℤ) * (3 * d2 + 2 - m) := mul_nonneg (by omega) (by omega)
  have hm_d1 : 0 ≤ (7 - (d1 : ℤ)) * m := mul_nonneg (by omega) (by omega)
  have hm_sq : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
  nlinarith only [hpoly, hm, hd1_lo, hd1_hi, hd2_3, hd2_sq, hd1_sq, hd12_prod, hm_d2, hm_d1, hm_sq]
lemma r2_lo_phi_11_arith (m w1 w_cap c0 eC1 eC2 e12 cr1 cr2 eR : ℕ)
    (hm : 140 ≤ m)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + e12 + cr1 + cr2 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + 1) + (m - 3) * (m + 1))
    (heC2 : 2 * eC2 ≤ 4 * (m + 1) + (m - 3) * (m + 1))
    (he12 : 2 * e12 ≤ (m + 1) * (m + 1))
    (h2w1 : 2 * w1 ≤ m + 5) (hwc_le : w_cap ≤ w1 + w1)
    (hc0 : 12 * c0 ≤ 11 * m + 34 ∨ 300 * c0 ≤ 284 * m + 200) :
    (2 * m - 1 - 1 - 1 + (2 * m - 2 - 1 - 1) - 2) * c0 + 2 * w_cap + 2 * (w1 + w1 - w_cap) <
      eR + (cr1 + cr2) := by
  have hsum : 2 * m - 1 - 1 - 1 + (2 * m - 2 - 1 - 1) - 2 = 4 * m - 9 := by omega
  have hsub_eq : 2 * w_cap + 2 * (w1 + w1 - w_cap) = 4 * w1 := by omega
  rw [hsum, Nat.add_assoc, hsub_eq]
  have hz_m3 : 3 ≤ m := by omega
  have hz_4m9 : 9 ≤ 4 * m := by omega
  have hz_4m1 : 1 ≤ 4 * m := by omega
  have hz_4m2 : 2 ≤ 4 * m := by omega
  rcases hc0 with hcA | hcB
  · have hmulc0 : 12 * ((4 * m - 9) * c0) ≤ (4 * m - 9) * (11 * m + 34) := by
      have := Nat.mul_le_mul_left (4 * m - 9) hcA
      have : 12 * ((4 * m - 9) * c0) = (4 * m - 9) * (12 * c0) := by ring
      omega
    zify [hz_m3, hz_4m9, hz_4m1, hz_4m2] at hB heC1 heC2 he12 h2w1 hmulc0 hm ⊢
    by_contra hge
    have hpoly : 8 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
        12 * (4 * (m + 1) + (m - 3) * (m + 1) + (4 * (m + 1) + (m - 3) * (m + 1)) + (m + 1) * (m + 1)) +
        2 * (4 * m - 9) * (11 * m + 34) + 48 * (m + 5) := by
      linarith only [hB, heC1, heC2, he12, h2w1, hmulc0, hge]
    have hm_sq : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
    nlinarith only [hpoly, hm, hm_sq]
  · have hmulc0 : 300 * ((4 * m - 9) * c0) ≤ (4 * m - 9) * (284 * m + 200) := by
      have := Nat.mul_le_mul_left (4 * m - 9) hcB
      have : 300 * ((4 * m - 9) * c0) = (4 * m - 9) * (300 * c0) := by ring
      omega
    zify [hz_m3, hz_4m9, hz_4m1, hz_4m2] at hB heC1 heC2 he12 h2w1 hmulc0 hm ⊢
    by_contra hge
    have hpoly : 200 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
        300 * (4 * (m + 1) + (m - 3) * (m + 1) + (4 * (m + 1) + (m - 3) * (m + 1)) + (m + 1) * (m + 1)) +
        2 * (4 * m - 9) * (284 * m + 200) + 1200 * (m + 5) := by
      linarith only [hB, heC1, heC2, he12, h2w1, hmulc0, hge]
    have hm_sq : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
    nlinarith only [hpoly, hm, hm_sq]
lemma r2_lo_phi_ge2_arith (m d1 d2 w1 w2 w_cap c0 eC1 eC2 e12 cr1 cr2 eR : ℕ)
    (hm : 140 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd2_lo : 2 ≤ d2) (hd12 : d1 ≤ d2) (hd2_le3 : 3 * d2 ≤ m)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + e12 + cr1 + cr2 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (h2w2 : 2 * w2 ≤ m + d2 + 4) (hwc_le_sum : w_cap ≤ w1 + w2)
    (hc0 : 12 * c0 ≤ 11 * m + 6 * d1 + 4 * d2 + 24 ∨ 300 * c0 ≤ 281 * m + 100 * d1 + 100 * d2) :
    (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) - 2) * c0 + 2 * w_cap + 2 * (w1 + w2 - w_cap) <
      eR + (cr1 + cr2) := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have hsum : 2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) - 2 = 4 * m - 5 - 2 * d1 - 2 * d2 := by omega
  have hsub_eq : 2 * w_cap + 2 * (w1 + w2 - w_cap) = 2 * (w1 + w2) := by omega
  rw [hsum, Nat.add_assoc, hsub_eq]
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := (by omega)
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := (by omega); have hz_4m5 : 5 ≤ 4 * m := (by omega)
  have hz_4m51 : 2 * d1 ≤ 4 * m - 5 := (by omega); have hz_4m52 : 2 * d2 ≤ 4 * m - 5 - 2 * d1 := (by omega)
  rcases hc0 with hcA | hcB
  · have hmulc0 : 12 * ((4 * m - 5 - 2 * d1 - 2 * d2) * c0) ≤
        (4 * m - 5 - 2 * d1 - 2 * d2) * (11 * m + 6 * d1 + 4 * d2 + 24) := by
      have := Nat.mul_le_mul_left (4 * m - 5 - 2 * d1 - 2 * d2) hcA
      have : 12 * ((4 * m - 5 - 2 * d1 - 2 * d2) * c0) = (4 * m - 5 - 2 * d1 - 2 * d2) * (12 * c0) := by ring
      omega
    zify [hz_2m, hz_d1, hz_d2, hz_4m1, hz_4m2, hz_4m5, hz_4m51, hz_4m52] at hB heC1 heC2 h12 h2w1 h2w2 hmulc0 hm hd1_lo hd1_hi hd2_lo hd12 hd2_le3 ⊢
    by_contra hge
    have hpoly : 8 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
        12 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
          ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)))) +
        2 * (4 * m - 5 - 2 * d1 - 2 * d2) * (11 * m + 6 * d1 + 4 * d2 + 24) +
        24 * (m + d1 + 4 + (m + d2 + 4)) := by
      linarith only [hB, heC1, heC2, h12, h2w1, h2w2, hmulc0, hge]
    have hd2_sq : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _
    have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
    have hd12_prod : 0 ≤ (d1 : ℤ) * d2 := mul_nonneg (by omega) (by omega)
    have hm_d2 : 0 ≤ ((m : ℤ) - 140) * (d2 - 2) := mul_nonneg (by omega) (by omega)
    have hm_d1 : 0 ≤ (7 - (d1 : ℤ)) * m := mul_nonneg (by omega) (by omega)
    have hm_sq : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
    have hd2_m3 : 0 ≤ (m - 3 * (d2 : ℤ)) * d2 := mul_nonneg (by omega) (by omega)
    nlinarith only [hpoly, hm, hd1_lo, hd1_hi, hd2_lo, hd12, hd2_le3, hd2_sq, hd1_sq, hd12_prod, hm_d2, hm_d1, hm_sq, hd2_m3]
  · have hmulc0 : 300 * ((4 * m - 5 - 2 * d1 - 2 * d2) * c0) ≤
        (4 * m - 5 - 2 * d1 - 2 * d2) * (281 * m + 100 * d1 + 100 * d2) := by
      have := Nat.mul_le_mul_left (4 * m - 5 - 2 * d1 - 2 * d2) hcB
      have : 300 * ((4 * m - 5 - 2 * d1 - 2 * d2) * c0) = (4 * m - 5 - 2 * d1 - 2 * d2) * (300 * c0) := by ring
      omega
    zify [hz_2m, hz_d1, hz_d2, hz_4m1, hz_4m2, hz_4m5, hz_4m51, hz_4m52] at hB heC1 heC2 h12 h2w1 h2w2 hmulc0 hm hd1_lo hd1_hi hd2_lo hd12 hd2_le3 ⊢
    by_contra hge
    have hpoly : 200 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
        300 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
          ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)))) +
        2 * (4 * m - 5 - 2 * d1 - 2 * d2) * (281 * m + 100 * d1 + 100 * d2) +
        600 * (m + d1 + 4 + (m + d2 + 4)) := by
      linarith only [hB, heC1, heC2, h12, h2w1, h2w2, hmulc0, hge]
    have hd2_sq : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _
    have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
    have hd12_prod : 0 ≤ (d1 : ℤ) * d2 := mul_nonneg (by omega) (by omega)
    have hm_d2 : 0 ≤ ((m : ℤ) - 140) * (d2 - 2) := mul_nonneg (by omega) (by omega)
    have hm_d1 : 0 ≤ ((m : ℤ) - 140) * (d1 - 1) := mul_nonneg (by omega) (by omega)
    have hm_sq : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
    have hd2_m3 : 0 ≤ (m - 3 * (d2 : ℤ)) * d2 := mul_nonneg (by omega) (by omega)
    nlinarith only [hpoly, hm, hd1_lo, hd1_hi, hd2_lo, hd12, hd2_le3, hd2_sq, hd1_sq, hd12_prod, hm_d2, hm_d1, hm_sq, hd2_m3]
def r2_11_steps_ok (m : ℕ) : Bool :=
  let L1 := m + 1
  let c0 := (2 * L1) / 3 + 28 * m / 100
  let u0 := m / 12
  let u1 := 33 * m / 100 - 16
  let u2 := 61 * m / 100 - 16
  let u3 := 74 * m / 100 - 16
  let u4 := 81 * m / 100 - 19
  let u5 := 84 * m / 100 - 22
  decide ((L1 - (u0 - 1) + 2 + 16) / 3 + (L1 - (u0 - 2) + 2 + 18) / 3 + u1 + 2 ≤ c0) &&
  decide ((m + 7 - u1) / 4 + (m + 8 - u1) / 4 + u2 + 4 ≤ c0) &&
  decide ((m + 7 - u2) / 4 + (m + 8 - u2) / 4 + u3 + 6 ≤ c0) &&
  decide ((m + 7 - u3) / 4 + (m + 8 - u3) / 4 + u4 + 8 ≤ c0) &&
  decide ((m + 7 - u4) / 4 + (m + 8 - u4) / 4 + u5 + 10 ≤ c0)
lemma r2_11_steps_ok_all : ∀ a : Fin 15, ∀ b : Fin 28, r2_11_steps_ok (140 + 28 * a.val + b.val) = true := by decide
set_option maxHeartbeats 800000 in
lemma r2_five_rounds_11 {m w_cap w1M c0 : ℕ} (hm_lo : 140 ≤ m) (hm_hi : m ≤ 554)
    (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T)
    (hBG : BG_T) (hJVZ : JV_T)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m 1) (C2 : CObj B m 1)
    {R : SG (Fin (2 * m - 1 - 1 - 1) ⊕ Fin (2 * m - 2 - 1 - 1))}
    (f : (Fin (2 * m - 1 - 1 - 1) ⊕ Fin (2 * m - 2 - 1 - 1)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft) (hfAdj : ∀ u v, R.Adj u v → B.Adj (f u) (f v))
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v))
    (hM1v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + 1 → ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = f v}))
    (hM2v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + 1 → ¬ (cG (2 * k') ⊑ B.induce {z | inC C2 z ∨ z = f v}))
    (hw1_all : letI : NeZero (m + 1) := ⟨by omega⟩; ∀ v, (attS C1 (f v)).card ≤ w1M)
    (hw2_all : letI : NeZero (m + 1) := ⟨by omega⟩; ∀ v, (attS C2 (f v)).card ≤ w1M)
    (hu0_ge : m / 12 ≤ c0 - w_cap) (hA0_ge : (2 * (m + 1)) / 3 + 28 * m / 100 ≤ c0)
    (hphi0 : letI : NeZero (m + 1) := ⟨by omega⟩
      p2L (univ : Finset (Fin (2 * m - 1 - 1 - 1) ⊕ Fin (2 * m - 2 - 1 - 1)))
        (fun v => c0 - min ((attS C1 (f v)).card + (attS C2 (f v)).card) w_cap) <
        1 * bipE R univ) : False := by
  letI : NeZero (m + 1) := ⟨by omega⟩
  let L1 := m + 1
  let aR := 2 * m - 1 - 1 - 1; let bR := 2 * m - 2 - 1 - 1
  have hst : r2_11_steps_ok m = true := by
    have h := r2_11_steps_ok_all ⟨(m - 140) / 28, by omega⟩ ⟨(m - 140) % 28, Nat.mod_lt _ (by omega)⟩
    dsimp only at h; rwa [show 140 + 28 * ((m - 140) / 28) + (m - 140) % 28 = m by omega] at h
  unfold r2_11_steps_ok at hst
  have s4 := (Bool.and_eq_true _ _).mp hst; have hr5 := of_decide_eq_true s4.2
  have s3 := (Bool.and_eq_true _ _).mp s4.1; have hr4 := of_decide_eq_true s3.2
  have s2 := (Bool.and_eq_true _ _).mp s3.1; have hr3 := of_decide_eq_true s2.2
  have s1 := (Bool.and_eq_true _ _).mp s2.1; have hr2 := of_decide_eq_true s1.2
  have hr1 := of_decide_eq_true s1.1
  clear hst s1 s2 s3 s4
  obtain ⟨K0, _, h0_4, h0_c, h0_2c, h0_3c, h0p, h0d⟩ :=
    reex (le_refl 1) (by omega : 2 * 1 ≤ m / 12) hT2 hRb univ
      (fun v => c0 - min ((attS C1 (f v)).card + (attS C2 (f v)).card) w_cap)
      (by simp; omega) (fun v _ => by have := min_le_right ((attS C1 (f v)).card + (attS C2 (f v)).card) w_cap; omega) hphi0
  have h0u : ∀ v ∈ K0, m / 12 ≤ c0 - min ((attS C1 (f v)).card + (attS C2 (f v)).card) w_cap - 0 :=
    fun v _ => by have := min_le_right ((attS C1 (f v)).card + (attS C2 (f v)).card) w_cap; omega
  have hstep_h33 : ∀ (off u_cur u_next : ℕ), 20 ≤ u_cur → u_cur + 4 ≤ m →
      (m + 7 - u_cur) / 4 + (m + 8 - u_cur) / 4 + u_next + (off + 2) ≤ c0 →
      u_next ≤ c0 - (min w1M (wBH L1 1 (u_cur - 1)) + min w1M (wBH L1 1 (u_cur - 2))) - (off + 2) := by
    intro off u_cur u_next hu1 hu2 ha
    set w1n := min w1M (wBH L1 1 (u_cur - 1))
    set w2n := min w1M (wBH L1 1 (u_cur - 2))
    have h1 : w1n ≤ (m + 7 - u_cur) / 4 := by
      have := le_trans (min_le_right w1M _) (wBH_le_h33 L1 1 (u_cur - 1) (le_refl 1) (by omega) (by dsimp only [L1]; omega))
      have heq : L1 + 5 - (u_cur - 1) = m + 7 - u_cur := by dsimp only [L1]; omega
      rwa [heq] at this
    have h2 : w2n ≤ (m + 8 - u_cur) / 4 := by
      have := le_trans (min_le_right w1M _) (wBH_le_h33 L1 1 (u_cur - 2) (le_refl 1) (by omega) (by dsimp only [L1]; omega))
      have heq : L1 + 5 - (u_cur - 2) = m + 8 - u_cur := by dsimp only [L1]; omega
      rwa [heq] at this
    clear_value w1n w2n; omega
  obtain ⟨K1, h1_4, h1_c, h1_2c, h1_3c, h1u, h1p, h1d⟩ :=
    r2_one_round (u_next := 33 * m / 100 - 16) (by omega) (le_refl 1) (le_refl 1) (by omega) (by omega) hBG hKn hFE hT2
      hBp hN2m C1 C2 hRb hRf f hfS hfAdj hfD1 hfD2 hM1v hM2v hw1_all hw2_all
      K0 h0_4 h0_c h0_2c h0_3c h0u (by simpa using h0p) h0d (by
        have hq1 : L1 / (m / 12 - 1 - 1) ≤ 16 :=
          Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < m / 12 - 1 - 1)).mpr (by dsimp only [L1]; omega))
        have hq2 : L1 / (m / 12 - 2 - 1) ≤ 18 :=
          Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < m / 12 - 2 - 1)).mpr (by dsimp only [L1]; omega))
        set w1n := min w1M (wBH L1 1 (m / 12 - 1))
        set w2n := min w1M (wBH L1 1 (m / 12 - 2))
        have h1 : w1n ≤ (L1 - (m / 12 - 1) + 2 + L1 / (m / 12 - 1 - 1)) / 3 :=
          le_trans (min_le_right w1M _) (wBH_le_b1 L1 1 (m / 12 - 1))
        have h2 : w2n ≤ (L1 - (m / 12 - 2) + 2 + L1 / (m / 12 - 2 - 1)) / 3 :=
          le_trans (min_le_right w1M _) (wBH_le_b1 L1 1 (m / 12 - 2))
        have h1' : w1n ≤ (L1 - (m / 12 - 1) + 2 + 16) / 3 := le_trans h1 (Nat.div_le_div_right (by omega))
        have h2' : w2n ≤ (L1 - (m / 12 - 2) + 2 + 18) / 3 := le_trans h2 (Nat.div_le_div_right (by omega))
        clear_value w1n w2n; dsimp only [L1] at h1' h2' hr1 ⊢; omega)
  obtain ⟨K2, h2_4, h2_c, h2_2c, h2_3c, h2u, h2p, h2d⟩ :=
    r2_one_round (by omega) (le_refl 1) (le_refl 1) (by omega) (by omega) hBG hKn hFE hT2
      hBp hN2m C1 C2 hRb hRf f hfS hfAdj hfD1 hfD2 hM1v hM2v hw1_all hw2_all
      K1 h1_4 h1_c h1_2c h1_3c h1u h1p h1d
      (hstep_h33 2 (33 * m / 100 - 16) (61 * m / 100 - 16) (by omega) (by omega) (le_trans hr2 hA0_ge))
  obtain ⟨K3, h3_4, h3_c, h3_2c, h3_3c, h3u, h3p, h3d⟩ :=
    r2_one_round (by omega) (le_refl 1) (le_refl 1) (by omega) (by omega) hBG hKn hFE hT2
      hBp hN2m C1 C2 hRb hRf f hfS hfAdj hfD1 hfD2 hM1v hM2v hw1_all hw2_all
      K2 h2_4 h2_c h2_2c h2_3c h2u h2p h2d
      (hstep_h33 4 (61 * m / 100 - 16) (74 * m / 100 - 16) (by omega) (by omega) (le_trans hr3 hA0_ge))
  obtain ⟨K4, hK4_4, hK4_c, hK4_2c, hK4_3c, hK4_um, hK4_phi, hK4_deg⟩ :=
    r2_one_round (by omega) (le_refl 1) (le_refl 1) (by omega) (by omega) hBG hKn hFE hT2
      hBp hN2m C1 C2 hRb hRf f hfS hfAdj hfD1 hfD2 hM1v hM2v hw1_all hw2_all
      K3 h3_4 h3_c h3_2c h3_3c h3u h3p h3d
      (hstep_h33 6 (74 * m / 100 - 16) (81 * m / 100 - 19) (by omega) (by omega) (le_trans hr4 hA0_ge))
  obtain ⟨K5, hK5_4, hK5_c, hK5_2c, _, hK5_um, hK5_phi, hK5_deg⟩ :=
    r2_one_round (by omega) (le_refl 1) (le_refl 1) (by omega) (by omega) hBG hKn hFE hT2
      hBp hN2m C1 C2 hRb hRf f hfS hfAdj hfD1 hfD2 hM1v hM2v hw1_all hw2_all
      K4 hK4_4 hK4_c hK4_2c hK4_3c hK4_um hK4_phi hK4_deg
      (hstep_h33 8 (81 * m / 100 - 19) (84 * m / 100 - 22) (by omega) (by omega) (le_trans hr5 hA0_ge))
  have hmin_eq : min (m - 1) (max aR bR) = m - 1 := by dsimp only [aR, bR]; omega
  have hmax_eq : max aR bR = 2 * m - 3 := by dsimp only [aR, bR]; omega
  exact cc_vz (by omega) (le_refl 1) hJVZ hRb hRf K5 _ hK5_4 hK5_c hK5_2c
    hK5_um hK5_phi hK5_deg (by omega) (by
      rw [hmin_eq, hmax_eq, one_mul]
      set u5 := 84 * m / 100 - 22
      have hu5 : 84 * m ≤ 100 * u5 + 2300 := by omega
      have h1 : 1 ≤ m := by omega
      have h2 : 3 ≤ 2 * m := by omega
      have h3 : 2 ≤ m - 1 + (2 * m - 3) := by omega
      zify [h1, h2, h3] at hm_lo hu5 ⊢
      have hp : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
      nlinarith)
set_option maxHeartbeats 800000 in
lemma r2_four_rounds_ge2 {m d1 d2 w_cap w1M w2M c0 : ℕ}
    (hm_lo : 140 ≤ m) (hm_hi : m ≤ 554) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7)
    (hd2_lo : 2 ≤ d2) (hd12 : d1 ≤ d2) (hd2_le : d2 ≤ m / 3)
    (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T)
    (hBG : BG_T) (hJVZ : JV_T)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    {R : SG (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))}
    (f : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft) (hfAdj : ∀ u v, R.Adj u v → B.Adj (f u) (f v))
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v))
    (hM1v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 → ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = f v}))
    (hM2v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d2 → ¬ (cG (2 * k') ⊑ B.induce {z | inC C2 z ∨ z = f v}))
    (hw1_all : letI : NeZero (m + d1) := ⟨by omega⟩; ∀ v, (attS C1 (f v)).card ≤ w1M)
    (hw2_all : letI : NeZero (m + d2) := ⟨by omega⟩; ∀ v, (attS C2 (f v)).card ≤ w2M)
    (hw2_eq : w2M = 2 * ((m + d2) / (d2 + 3)) + min 2 ((m + d2) % (d2 + 3)))
    (hu0_ge : m / 12 ≤ c0 - w_cap) (hA0_ge : ((m + d1) + (m + d2)) / 3 + 27 * m / 100 ≤ c0)
    (hphi0 : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
      p2L (univ : Finset (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))
        (fun v => c0 - min ((attS C1 (f v)).card + (attS C2 (f v)).card) w_cap) <
        1 * bipE R univ) : False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  let L1 := m + d1; let L2 := m + d2
  let aR := 2 * m - 1 - d1 - d2; let bR := 2 * m - 2 - d1 - d2
  obtain ⟨K0, _, h0_4, h0_c, h0_2c, h0_3c, h0p, h0d⟩ :=
    reex (le_refl 1) (by omega : 2 * 1 ≤ m / 12) hT2 hRb univ
      (fun v => c0 - min ((attS C1 (f v)).card + (attS C2 (f v)).card) w_cap)
      (by simp; omega) (fun v _ => by have := min_le_right ((attS C1 (f v)).card + (attS C2 (f v)).card) w_cap; omega) hphi0
  have h0u : ∀ v ∈ K0, m / 12 ≤ c0 - min ((attS C1 (f v)).card + (attS C2 (f v)).card) w_cap - 0 :=
    fun v _ => by have := min_le_right ((attS C1 (f v)).card + (attS C2 (f v)).card) w_cap; omega
  have hstep_unif : ∀ (off u_cur u_next q_div : ℕ), 20 ≤ u_cur → u_cur + 6 ≤ m → 1 ≤ q_div →
      4 * q_div ≤ u_cur + 2 →
      (L1 + 6 - u_cur) / 4 + (L2 + 9 - u_cur) / 5 + u_next + (off + 2) ≤ c0 →
      (L1 + 6 - u_cur) / 4 + L2 / q_div + 2 + u_next + (off + 2) ≤ c0 →
      u_next ≤ c0 - (min w1M (wBH L1 d1 (u_cur - 1)) + min w2M (wBH L2 d2 (u_cur - 2))) - (off + 2) := by
    intro off u_cur u_next q_div hu1 hu2 hqd hq_le ha1 ha2
    set w1n := min w1M (wBH L1 d1 (u_cur - 1))
    set w2n := min w2M (wBH L2 d2 (u_cur - 2))
    have h1 : w1n ≤ (L1 + 6 - u_cur) / 4 := by
      have := le_trans (min_le_right w1M _) (wBH_le_h33 L1 d1 (u_cur - 1) hd1_lo (by omega) (by dsimp only [L1]; omega))
      have heq : L1 + 5 - (u_cur - 1) = L1 + 6 - u_cur := by omega
      rwa [heq] at this
    have h2u : w2n ≤ max ((L2 + 7 - (u_cur - 2)) / 5) ((4 * L2) / (u_cur - 2 + 4) + 2) := by
      dsimp only [w2n]; rw [hw2_eq]; exact min_kneser_h33_le_unif2 L2 d2 (u_cur - 2) hd2_lo (by dsimp only [L2]; omega)
    have hq_div_le : (4 * L2) / (u_cur - 2 + 4) ≤ L2 / q_div := by
      have heq : u_cur - 2 + 4 = u_cur + 2 := by omega
      rw [heq]
      have h1' : (4 * L2) / (u_cur + 2) ≤ (4 * L2) / (4 * q_div) := Nat.div_le_div_left hq_le (by omega)
      rwa [Nat.mul_div_mul_left L2 q_div (by omega : 0 < 4)] at h1'
    have h2_cases : w2n ≤ (L2 + 9 - u_cur) / 5 ∨ w2n ≤ L2 / q_div + 2 := by
      rcases max_choice ((L2 + 7 - (u_cur - 2)) / 5) ((4 * L2) / (u_cur - 2 + 4) + 2) with h | h
      · left; rw [h] at h2u
        have heq : L2 + 7 - (u_cur - 2) = L2 + 9 - u_cur := by omega
        rwa [← heq]
      · right; rw [h] at h2u; omega
    clear_value w1n w2n
    rcases h2_cases with h2a | h2b <;> omega
  obtain ⟨K1, h1_4, h1_c, h1_2c, h1_3c, h1u, h1p, h1d⟩ :=
    r2_one_round (u_next := 8 * m / 25 - 20) (by omega) hd1_lo (by omega) (by omega) (by omega) hBG hKn hFE hT2
      hBp hN2m C1 C2 hRb hRf f hfS hfAdj hfD1 hfD2 hM1v hM2v hw1_all hw2_all
      K0 h0_4 h0_c h0_2c h0_3c h0u (by simpa using h0p) h0d (by
        have hq1 : L1 / (m / 12 - 1 - 1) ≤ 17 :=
          Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < m / 12 - 1 - 1)).mpr (by dsimp only [L1]; omega))
        have hq2 : L2 / (m / 12 - 2 - 1) ≤ 24 :=
          Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < m / 12 - 2 - 1)).mpr (by dsimp only [L2]; omega))
        set w1n := min w1M (wBH L1 d1 (m / 12 - 1))
        set w2n := min w2M (wBH L2 d2 (m / 12 - 2))
        have h1 : w1n ≤ (L1 - (m / 12 - 1) + 2 + L1 / (m / 12 - 1 - 1)) / 3 :=
          le_trans (min_le_right w1M _) (wBH_le_b1 L1 d1 (m / 12 - 1))
        have h2 : w2n ≤ (L2 - (m / 12 - 2) + 2 + L2 / (m / 12 - 2 - 1)) / 3 :=
          le_trans (min_le_right w2M _) (wBH_le_b1 L2 d2 (m / 12 - 2))
        clear_value w1n w2n; dsimp only [L1, L2] at h1 h2 hq1 hq2 ⊢; omega)
  obtain ⟨K2, h2_4, h2_c, h2_2c, h2_3c, h2u, h2p, h2d⟩ :=
    r2_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) hBG hKn hFE hT2
      hBp hN2m C1 C2 hRb hRf f hfS hfAdj hfD1 hfD2 hM1v hM2v hw1_all hw2_all
      K1 h1_4 h1_c h1_2c h1_3c h1u h1p h1d
      (hstep_unif 2 (8 * m / 25 - 20) (3 * m / 5 - 16) 6 (by omega) (by omega) (by omega) (by omega)
        (by dsimp only [L1, L2]; omega) (by dsimp only [L1, L2]; omega))
  obtain ⟨K3, h3_4, h3_c, h3_2c, h3_3c, h3u, h3p, h3d⟩ :=
    r2_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) hBG hKn hFE hT2
      hBp hN2m C1 C2 hRb hRf f hfS hfAdj hfD1 hfD2 hM1v hM2v hw1_all hw2_all
      K2 h2_4 h2_c h2_2c h2_3c h2u h2p h2d
      (hstep_unif 4 (3 * m / 5 - 16) (3 * m / 4 - 18) 14 (by omega) (by omega) (by omega) (by omega)
        (by dsimp only [L1, L2]; omega) (by dsimp only [L1, L2]; omega))
  obtain ⟨K4, hK4_4, hK4_c, hK4_2c, hK4_3c, hK4_um, hK4_phi, hK4_deg⟩ :=
    r2_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) hBG hKn hFE hT2
      hBp hN2m C1 C2 hRb hRf f hfS hfAdj hfD1 hfD2 hM1v hM2v hw1_all hw2_all
      K3 h3_4 h3_c h3_2c h3_3c h3u h3p h3d
      (hstep_unif 6 (3 * m / 4 - 18) (41 * m / 50 - 21) 18 (by omega) (by omega) (by omega) (by omega)
        (by dsimp only [L1, L2]; omega) (by dsimp only [L1, L2]; omega))
  obtain ⟨K5, hK5_4, hK5_c, hK5_2c, _, hK5_um, hK5_phi, hK5_deg⟩ :=
    r2_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) hBG hKn hFE hT2
      hBp hN2m C1 C2 hRb hRf f hfS hfAdj hfD1 hfD2 hM1v hM2v hw1_all hw2_all
      K4 hK4_4 hK4_c hK4_2c hK4_3c hK4_um hK4_phi hK4_deg
      (hstep_unif 8 (41 * m / 50 - 21) (17 * m / 20 - 24) 22 (by omega) (by omega) (by omega) (by omega)
        (by dsimp only [L1, L2]; omega) (by dsimp only [L1, L2]; omega))
  have hmin_eq : min (m - 1) (max aR bR) = m - 1 := by dsimp only [aR, bR]; omega
  have hmax_eq : max aR bR = aR := by dsimp only [aR, bR]; omega
  exact cc_vz (by omega) (le_refl 1) hJVZ hRb hRf K5 _ hK5_4 hK5_c hK5_2c
    hK5_um hK5_phi hK5_deg (by omega) (by
      rw [hmin_eq, hmax_eq, one_mul]
      set u5 := 17 * m / 20 - 24
      have hu5 : 17 * m ≤ 20 * u5 + 499 := by omega
      have h1 : 1 ≤ m := by omega
      have h2 : aR ≤ 2 * m - 4 := by dsimp only [aR]; omega
      have h3 : 4 ≤ 2 * m := by omega
      have h4 : 2 ≤ m - 1 + aR := by dsimp only [aR]; omega
      have hu5_lt : u5 < m - 1 := by omega
      have haR0 : 0 ≤ aR := Nat.zero_le _
      zify [h1, h3, h4] at h2 hm_lo hu5 hu5_lt haR0 ⊢
      have hp1 : 0 ≤ ((m : ℤ) - 1 - u5) * (2 * m - 4 - aR) := mul_nonneg (by omega) (by omega)
      have hp2 : 0 ≤ (3 * (m : ℤ) - 7) * (20 * u5 + 499 - 17 * m) := mul_nonneg (by omega) (by omega)
      have hp3 : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
      linarith only [h2, hm_lo, hu5, hu5_lt, haR0, hp1, hp2, hp3])
lemma close_r2 {m d1 d2 : ℕ} (hm_lo : 140 ≤ m) (hm_hi : m ≤ 554) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7)
    (hd12 : d1 ≤ d2) (hle2 : (m + d1) + (m + d2) ≤ 4 * m - 2)
    (hCB : CB_T) (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T)
    (hBG : BG_T) (hJVZ : JV_T)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (hNM1 : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B))
    (hBe : (4 * m - 1) * (4 * m - 2) ≤
      3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (inl p.1) (inr p.2)).card)
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hdisjL : Disjoint C1.lSet C2.lSet) (hdisjR : Disjoint C1.rSet C2.rSet)
    (hNM2 : ∀ k : ℕ, m ≤ k → k < m + d2 →
      ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z}))
    {R : SG (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))}
    (f : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfLs : ∀ x, ∃ x0 : Fin (4 * m - 1), f (inl x) = inl x0 ∧ x0 ∉ C1.lSet ∪ C2.lSet)
    (hfRs : ∀ y, ∃ y0 : Fin (4 * m - 2), f (inr y) = inr y0 ∧ y0 ∉ C1.rSet ∪ C2.rSet)
    (hfLj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet ∪ C2.lSet → ∃ x, f (inl x) = inl x0)
    (hfRj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet ∪ C2.rSet → ∃ y, f (inr y) = inr y0)
    (heDc : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet) ∨
         (p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet) ∨
         (p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∈ C2.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card +
      bipE R univ) :
    False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  let L1 := m + d1; let L2 := m + d2
  let aR := 2 * m - 1 - d1 - d2; let bR := 2 * m - 2 - d1 - d2
  have hdisjC : ∀ z, ¬ (inC C1 z ∧ inC C2 z) := by
    intro z ⟨h1, h2⟩; cases z with
    | inl u => exact Finset.disjoint_left.mp hdisjL h1 h2
    | inr w => exact Finset.disjoint_left.mp hdisjR h1 h2
  have hfD1 : ∀ v, ¬ inC C1 (f v) := by
    intro v; cases v with
    | inl x => obtain ⟨x0, hfx, hx0⟩ := hfLs x; rw [hfx]; exact fun h => hx0 (mem_union_left _ h)
    | inr y => obtain ⟨y0, hfy, hy0⟩ := hfRs y; rw [hfy]; exact fun h => hy0 (mem_union_left _ h)
  have hfD2 : ∀ v, ¬ inC C2 (f v) := by
    intro v; cases v with
    | inl x => obtain ⟨x0, hfx, hx0⟩ := hfLs x; rw [hfx]; exact fun h => hx0 (mem_union_right _ h)
    | inr y => obtain ⟨y0, hfy, hy0⟩ := hfRs y; rw [hfy]; exact fun h => hy0 (mem_union_right _ h)
  have hM1v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L1 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = f v}) :=
    fun v k' hk1 hk2 h => hNM1 k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  have hM2v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L2 →
      ¬ (cG (2 * k') ⊑ B.induce {z | inC C2 z ∨ z = f v}) := by
    intro v k' hk1 hk2 h
    have hcopy : B.induce {z | inC C2 z ∨ z = f v} ⊑ B.induce {z | ¬ inC C1 z} :=
      indSub fun z hz => by
        rcases hz with h2 | h2
        · exact fun h1 => hdisjC z ⟨h1, h2⟩
        · rw [h2]; exact hfD1 v
    exact hNM2 k' hk1 hk2 (h.trans hcopy)
  have heC1 : 2 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
      4 * L1 + (m - 2 - d1) * L1 := by
    have h := cyci_le (by omega) hd1_lo hCB hBp C1
      (fun k hk1 hk2 hc => hNM1 k hk1 hk2 (hc.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
    simp only [show d1 ≤ m - 2 by omega, ↓reduceIte] at h; exact h
  have heC2 : 2 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
      if d2 ≤ m - 2 then 4 * L2 + (m - 2 - d2) * L2 else 4 * L2 := by
    apply cyci_le (by omega) (by omega) hCB hBp C2
    intro k hk1 hk2 hc
    exact hNM2 k hk1 hk2 (hc.trans (indSub fun z hz h1 => hdisjC z ⟨h1, hz⟩))
  have he12 : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤
      L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2) :=
    twoc_le (by omega) hd1_lo hd12 hCB hBp C1 C2 hdisjL hdisjR
      (fun k hk1 hk2 hc => hNM1 k hk1 hk2 (hc.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
  let w1M := 2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))
  let w2M := 2 * (L2 / (d2 + 3)) + min 2 (L2 % (d2 + 3))
  have hw1_le : ∀ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card ≤ w1M :=
    fun v => cyca_le (by omega) hd1_lo hCB C1 (f v) (hfD1 v) (hM1v v)
  have hw2_le : ∀ v : Fin aR ⊕ Fin bR, (attS C2 (f v)).card ≤ w2M :=
    fun v => cyca_le (by omega) (by omega) hCB C2 (f v) (hfD2 v) (hM2v v)
  have hcross1 : ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet) ∨
         (p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C1 f (C1.lSet ∪ C2.lSet)ᶜ (C1.rSet ∪ C2.rSet)ᶜ
      (disjoint_of_subset_right subset_union_left disjoint_compl_left)
      (disjoint_of_subset_right subset_union_left disjoint_compl_left)
      (fun x => by obtain ⟨x0, hfx, hx0⟩ := hfLs x; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun y => by obtain ⟨y0, hfy, hy0⟩ := hfRs y; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0))
      (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have hcross2 : ∑ v : Fin aR ⊕ Fin bR, (attS C2 (f v)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet) ∨
         (p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∈ C2.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C2 f (C1.lSet ∪ C2.lSet)ᶜ (C1.rSet ∪ C2.rSet)ᶜ
      (disjoint_of_subset_right subset_union_right disjoint_compl_left)
      (disjoint_of_subset_right subset_union_right disjoint_compl_left)
      (fun x => by obtain ⟨x0, hfx, hx0⟩ := hfLs x; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun y => by obtain ⟨y0, hfy, hy0⟩ := hfRs y; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0))
      (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have h2w1 : 2 * w1M ≤ L1 + 4 := by
    dsimp only [w1M]; have : 4 * (L1 / (d1 + 3)) ≤ (d1 + 3) * (L1 / (d1 + 3)) := Nat.mul_le_mul_right _ (by omega)
    have := Nat.mul_div_le L1 (d1 + 3); omega
  by_cases hd2_hi : m / 3 < d2
  · have hw2_8 : w2M ≤ 8 := by
      dsimp only [w2M, L2]
      have hlt : m + d2 < 4 * (d2 + 3) := by omega
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d2 + 3)).mpr hlt; omega
    have hcr1_le : ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card ≤ (aR + bR) * w1M := by
      calc _ ≤ ∑ _ : Fin aR ⊕ Fin bR, w1M := sum_le_sum fun v _ => hw1_le v
        _ = (aR + bR) * w1M := by simp [sum_const]
    have hcr2_le : ∑ v : Fin aR ⊕ Fin bR, (attS C2 (f v)).card ≤ (aR + bR) * w2M := by
      calc _ ≤ ∑ _ : Fin aR ⊕ Fin bR, w2M := sum_le_sum fun v _ => hw2_le v
        _ = (aR + bR) * w2M := by simp [sum_const]
    have heR_J := hJVZ.1 m aR bR (by omega) R hRb hRf
    have heR_eq : bipE R univ =
        (univ.filter fun p : Fin aR × Fin bR => R.Adj (inl p.1) (inr p.2)).card := by
      unfold bipE; congr 1; ext p; simp
    rw [← heR_eq] at heR_J
    have hmin_le : min aR bR ≤ 2 * m - 2 := by omega
    rw [heDc, ← hcross1, ← hcross2] at hBe
    set eC1_v := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card
    set eC2_v := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card
    set e12_v := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card
    set cr1_v := ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card
    set cr2_v := ∑ v : Fin aR ⊕ Fin bR, (attS C2 (f v)).card
    set eR_v := bipE R univ
    change e12_v ≤ L2 * w1M + 3 * (L1 + L2) at he12
    have hd2_3 : m < 3 * d2 + 3 := by omega
    by_cases hbR_le : bR ≤ m - 1
    · have hmin1 : min aR bR ≤ m - 1 := by omega
      simp only [hmin1, ↓reduceIte] at heR_J
      by_cases hd2m : d2 ≤ m - 2
      · simp only [hd2m, ↓reduceIte] at heC2
        exact r2_hi_arith_case1 m d1 d2 w1M w2M eC1_v eC2_v e12_v cr1_v cr2_v eR_v
          hm_lo hd1_lo hd1_hi hbR_le hd2m hBe heC1 heC2 he12 hcr1_le hcr2_le heR_J h2w1 hw2_8
      · simp only [hd2m, ↓reduceIte] at heC2
        exact r2_hi_arith_case2 m d1 d2 w1M w2M eC1_v eC2_v e12_v cr1_v cr2_v eR_v
          hm_lo hd1_lo hd1_hi hd2m (by omega) hBe heC1 heC2 he12 hcr1_le hcr2_le heR_J h2w1 hw2_8
    · have hmin1 : ¬ (min aR bR ≤ m - 1) := by omega
      simp only [hmin1, hmin_le, ↓reduceIte] at heR_J
      have hd2m : d2 ≤ m - 2 := by omega
      simp only [hd2m, ↓reduceIte] at heC2
      have hmax_eq : max aR bR = aR := by omega
      have hmin_eq : min aR bR = bR := by omega
      rw [hmax_eq, hmin_eq] at heR_J
      exact r2_hi_arith_case3 m d1 d2 w1M w2M eC1_v eC2_v e12_v cr1_v cr2_v eR_v
        hm_lo hd1_lo hd1_hi hd2_3 hbR_le hBe heC1 heC2 he12 hcr1_le hcr2_le heR_J h2w1 hw2_8
  ·
    have hd2_le : d2 ≤ m / 3 := by omega
    have h2w2 : 2 * w2M ≤ L2 + 4 := by
      dsimp only [w2M]; have : 4 * (L2 / (d2 + 3)) ≤ (d2 + 3) * (L2 / (d2 + 3)) := Nat.mul_le_mul_right _ (by omega)
      have := Nat.mul_div_le L2 (d2 + 3); omega
    have hgap : 2 * (d1 + d2) + 5 < m := by omega
    have hexc2 := j1_le2 (by omega) hd1_lo (by omega) hgap hKn hN2m C1 C2 hdisjC
      f hfS hfD1 hfD2 hM1v hM2v
    let w_cap := min (w1M + w2M) (max (L1 / 3 + w2M) (w1M + L2 / 3))
    have hwc_le_sum : w_cap ≤ w1M + w2M := min_le_left _ _
    have hE_sub : (univ.filter fun v : Fin aR ⊕ Fin bR =>
        w_cap < (attS C1 (f v)).card + (attS C2 (f v)).card) ⊆
        (univ.filter fun v : Fin aR ⊕ Fin bR =>
          L1 < 3 * (attS C1 (f v)).card ∧ L2 < 3 * (attS C2 (f v)).card) := by
      intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢
      have h1 := hw1_le v; have h2 := hw2_le v
      dsimp only [w_cap] at hv
      have hgt_max : max (L1 / 3 + w2M) (w1M + L2 / 3) <
          (attS C1 (f v)).card + (attS C2 (f v)).card := by
        rcases min_choice (w1M + w2M) (max (L1 / 3 + w2M) (w1M + L2 / 3)) with h | h
        · rw [h] at hv; omega
        · rwa [h] at hv
      have hm1 : L1 / 3 + w2M ≤ max (L1 / 3 + w2M) (w1M + L2 / 3) := le_max_left _ _
      have hm2 : w1M + L2 / 3 ≤ max (L1 / 3 + w2M) (w1M + L2 / 3) := le_max_right _ _
      omega
    have hN_exc : (univ.filter fun v : Fin aR ⊕ Fin bR =>
        w_cap < (attS C1 (f v)).card + (attS C2 (f v)).card).card ≤ 2 :=
      le_trans (card_le_card hE_sub) hexc2
    have hd2m : d2 ≤ m - 2 := by omega
    simp only [hd2m, ↓reduceIte] at heC2
    rw [heDc, ← hcross1, ← hcross2] at hBe
    set eC1_v := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card
    set eC2_v := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card
    set e12_v := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card
    set cr1_v := ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card
    set cr2_v := ∑ v : Fin aR ⊕ Fin bR, (attS C2 (f v)).card
    set eR_v := bipE R univ
    change e12_v ≤ L2 * w1M + 3 * (L1 + L2) at he12
    by_cases hd2_1 : d2 = 1
    · subst hd2_1
      have hd1_1 : d1 = 1 := by omega
      subst hd1_1
      have he12_sq : 2 * e12_v ≤ (m + 1) * (m + 1) :=
        eqc_sq (by omega) hFE hBp hN2m C1 C2 hdisjL hdisjR
      let c0 := max (w_cap + m / 12) ((2 * (m + 1)) / 3 + 28 * m / 100)
      have hwc_6 : 6 * w_cap ≤ 5 * m + 17 := by
        have h1 : w_cap ≤ max (L1 / 3 + w2M) (w1M + L2 / 3) := min_le_right _ _
        dsimp only [L1, L2, w1M, w2M] at h1 h2w1 ⊢
        rcases max_choice ((m + 1) / 3 + (2 * ((m + 1) / (1 + 3)) + min 2 ((m + 1) % (1 + 3))))
            ((2 * ((m + 1) / (1 + 3)) + min 2 ((m + 1) % (1 + 3))) + (m + 1) / 3) with h | h <;>
          rw [h] at h1 <;> omega
      have hc0_cases : 12 * c0 ≤ 11 * m + 34 ∨ 300 * c0 ≤ 284 * m + 200 := by
        dsimp only [c0]
        rcases max_choice (w_cap + m / 12) ((2 * (m + 1)) / 3 + 28 * m / 100) with h | h
        · left; rw [h]; omega
        · right; rw [h]; omega
      have hphi_ineq : (aR + bR - 2) * c0 + 2 * w_cap + 2 * (w1M + w2M - w_cap) <
          bipE R univ + ∑ v : Fin aR ⊕ Fin bR, ((attS C1 (f v)).card + (attS C2 (f v)).card) := by
        rw [sum_add_distrib]
        exact r2_lo_phi_11_arith m w1M w_cap c0 eC1_v eC2_v e12_v cr1_v cr2_v eR_v
          hm_lo hBe (by have hsub : m - 2 - 1 = m - 3 := (by omega); simpa [L1, hsub] using heC1)
          (by have hsub : m - 2 - 1 = m - 3 := (by omega); simpa [L2, hsub] using heC2) he12_sq
          (by simpa [L1] using h2w1) hwc_le_sum hc0_cases
      have hphi0 := p2_cap (by omega) (by dsimp only [c0]; omega) R
        (fun v => (attS C1 (f v)).card + (attS C2 (f v)).card)
        (fun v => Nat.add_le_add (hw1_le v) (hw2_le v)) hN_exc hphi_ineq
      exact r2_five_rounds_11 hm_lo hm_hi hKn hFE hT2 hBG hJVZ hBp hN2m
        C1 C2 f hRb hRf hfS (fun u v h => (hfAdj u v).mp h) hfD1 hfD2 hM1v hM2v
        hw1_le hw2_le (by dsimp only [c0]; omega) (by dsimp only [c0]; omega) hphi0
    · have hd2_ge2 : 2 ≤ d2 := by omega
      let c0 := max (w_cap + m / 12) ((L1 + L2) / 3 + 27 * m / 100)
      have hwc_6 : 6 * w_cap ≤ 5 * m + 3 * d1 + 2 * d2 + 12 := by
        have h1 : w_cap ≤ max (L1 / 3 + w2M) (w1M + L2 / 3) := min_le_right _ _
        have h5w2 : 5 * w2M ≤ 2 * L2 + 10 := by
          dsimp only [w2M]
          have : 5 * (L2 / (d2 + 3)) ≤ (d2 + 3) * (L2 / (d2 + 3)) := Nat.mul_le_mul_right _ (by omega)
          have := Nat.mul_div_le L2 (d2 + 3)
          have hmin : min 2 (L2 % (d2 + 3)) ≤ 2 := min_le_left _ _
          omega
        rcases max_choice (L1 / 3 + w2M) (w1M + L2 / 3) with h | h <;> rw [h] at h1 <;>
          dsimp only [L1, L2] at h1 h2w1 h5w2 ⊢ <;> omega
      have hc0_cases : 12 * c0 ≤ 11 * m + 6 * d1 + 4 * d2 + 24 ∨ 300 * c0 ≤ 281 * m + 100 * d1 + 100 * d2 := by
        dsimp only [c0]
        rcases max_choice (w_cap + m / 12) ((L1 + L2) / 3 + 27 * m / 100) with h | h
        · left; rw [h]; omega
        · right; rw [h]; dsimp only [L1, L2]; omega
      have hphi_ineq : (aR + bR - 2) * c0 + 2 * w_cap + 2 * (w1M + w2M - w_cap) <
          bipE R univ + ∑ v : Fin aR ⊕ Fin bR, ((attS C1 (f v)).card + (attS C2 (f v)).card) := by
        rw [sum_add_distrib]
        exact r2_lo_phi_ge2_arith m d1 d2 w1M w2M w_cap c0 eC1_v eC2_v e12_v cr1_v cr2_v eR_v
          hm_lo hd1_lo hd1_hi hd2_ge2 hd12 (by omega) hBe heC1 heC2 he12 h2w1 h2w2 hwc_le_sum hc0_cases
      have hphi0 := p2_cap (by omega) (by dsimp only [c0]; omega) R
        (fun v => (attS C1 (f v)).card + (attS C2 (f v)).card)
        (fun v => Nat.add_le_add (hw1_le v) (hw2_le v)) hN_exc hphi_ineq
      exact r2_four_rounds_ge2 hm_lo hm_hi hd1_lo hd1_hi hd2_ge2 hd12 hd2_le hKn hFE hT2 hBG hJVZ
        hBp hN2m C1 C2 f hRb hRf hfS (fun u v h => (hfAdj u v).mp h) hfD1 hfD2
        hM1v hM2v hw1_le hw2_le rfl (by dsimp only [c0]; omega) (by dsimp only [c0]; omega) hphi0
lemma r3b1_a (m d1 d2 d3 w1 w2 w3 eC1 eC2 eC3 e12 e13 e23 cr1 cr2 cr3 eR : ℕ)
    (hm : 140 ≤ m) (hd1_4 : 4 ≤ d1) (hd1_hi : d1 ≤ 7) (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3)
    (hsum_le : d1 + d2 + d3 ≤ m - 2)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + cr1 + cr2 + cr3 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (heC3 : 2 * eC3 ≤ 4 * (m + d3) + (m - 2 - d3) * (m + d3))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (he13 : e13 ≤ (m + d3) * w1 + 3 * (m + d1 + (m + d3)))
    (he23 : e23 ≤ (m + d3) * w2 + 3 * (m + d2 + (m + d3)))
    (hcr1 : cr1 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w1)
    (hcr2 : cr2 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w2)
    (hcr3 : cr3 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w3)
    (heR : eR ≤ (m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3))
    (h7w1 : 7 * w1 ≤ 2 * (m + d1) + 14) (h7w2 : 7 * w2 ≤ 2 * (m + d2) + 14) (h7w3 : 7 * w3 ≤ 2 * (m + d3) + 14) : False := by
  have h12 : 7 * e12 ≤ (m + d2) * (2 * (m + d1) + 14) + 21 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h7w1
    have : 7 * ((m + d2) * w1) = (m + d2) * (7 * w1) := by ring
    omega
  have h13 : 7 * e13 ≤ (m + d3) * (2 * (m + d1) + 14) + 21 * (m + d1 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h7w1
    have : 7 * ((m + d3) * w1) = (m + d3) * (7 * w1) := by ring
    omega
  have h23 : 7 * e23 ≤ (m + d3) * (2 * (m + d2) + 14) + 21 * (m + d2 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h7w2
    have : 7 * ((m + d3) * w2) = (m + d3) * (7 * w2) := by ring
    omega
  have hsum : m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3) = 2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3 := by omega
  rw [hsum] at hcr1 hcr2 hcr3
  have hc1 : 7 * cr1 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * (m + d1) + 14) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h7w1
    have : 7 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w1) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (7 * w1) := by ring
    omega
  have hc2 : 7 * cr2 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * (m + d2) + 14) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h7w2
    have : 7 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w2) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (7 * w2) := by ring
    omega
  have hc3 : 7 * cr3 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * (m + d3) + 14) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h7w3
    have : 7 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w3) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (7 * w3) := by ring
    omega
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := (by omega); have hz_d3 : d3 ≤ m - 2 := (by omega)
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := (by omega)
  have hz_m1 : 1 ≤ m := (by omega); have hz_m11 : d1 ≤ m - 1 := (by omega); have hz_m12 : d2 ≤ m - 1 - d1 := (by omega); have hz_m13 : d3 ≤ m - 1 - d1 - d2 := (by omega)
  have hz_m22 : d2 ≤ m - 2 - d1 := (by omega); have hz_m23 : d3 ≤ m - 2 - d1 - d2 := (by omega)
  have hz_2m3 : 3 ≤ 2 * m := (by omega); have hz_2m31 : 2 * d1 ≤ 2 * m - 3 := (by omega); have hz_2m32 : 2 * d2 ≤ 2 * m - 3 - 2 * d1 := (by omega); have hz_2m33 : 2 * d3 ≤ 2 * m - 3 - 2 * d1 - 2 * d2 := (by omega)
  zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_m1, hz_m11, hz_m12, hz_m13,
    hz_m22, hz_m23, hz_2m3, hz_2m31, hz_2m32, hz_2m33] at hB heC1 heC2 heC3 h12 h13 h23 hc1 hc2 hc3 heR hm hd1_4 hd1_hi hd12 hd23 hsum_le
  have hpoly : 14 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
      21 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
        (4 * (m + d3) + (m - 2 - d3) * (m + d3))) +
      6 * (((m + d2) * (2 * (m + d1) + 14) + 21 * (m + d1 + (m + d2))) +
        ((m + d3) * (2 * (m + d1) + 14) + 21 * (m + d1 + (m + d3))) +
        ((m + d3) * (2 * (m + d2) + 14) + 21 * (m + d2 + (m + d3))) +
        (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * (m + d1) + 14) +
        (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * (m + d2) + 14) +
        (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * (m + d3) + 14)) +
      42 * ((m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3)) := by
    linarith only [hB, heC1, heC2, heC3, h12, h13, h23, hc1, hc2, hc3, heR]
  have hx1 : 0 ≤ ((d2 : ℤ) + d3) * (m - 2 - d1 - d2 - d3) := mul_nonneg (by omega) (by omega)
  have hx2 : 0 ≤ (d3 - (d2 : ℤ)) * (d3 - d2) := mul_self_nonneg _
  have hx3 : 0 ≤ (d2 : ℤ) * (m - d3) := mul_nonneg (by omega) (by omega)
  have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
  have hd2_sq : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _
  have hd3_sq : 0 ≤ (d3 : ℤ) * d3 := mul_self_nonneg _
  have hm_d1 : 0 ≤ (m : ℤ) * d1 := mul_nonneg (by omega) (by omega)
  have hm_d2 : 0 ≤ (m : ℤ) * d2 := mul_nonneg (by omega) (by omega)
  have hm_d3 : 0 ≤ (m : ℤ) * d3 := mul_nonneg (by omega) (by omega)
  have hm_sq : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
  have hd1_m : 0 ≤ (7 - (d1 : ℤ)) * m := mul_nonneg (by omega) (by omega)
  have hd1_23 : 0 ≤ (7 - (d1 : ℤ)) * (d2 + d3) := mul_nonneg (by omega) (by omega)
  nlinarith only [hpoly, hm, hd1_4, hd1_hi, hd12, hd23, hsum_le, hx1, hx2, hx3, hd1_sq, hd2_sq, hd3_sq, hm_d1, hm_d2, hm_d3, hm_sq, hd1_m, hd1_23]
lemma r3b2_a (m d1 d2 d3 w1 w2 w3 eC1 eC2 eC3 e12 e13 e23 cr1 cr2 cr3 eR : ℕ)
    (hm : 140 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_9 : 9 ≤ d2) (hd23 : d2 ≤ d3)
    (hsum_le : d1 + d2 + d3 ≤ m - 2)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + cr1 + cr2 + cr3 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (heC3 : 2 * eC3 ≤ 4 * (m + d3) + (m - 2 - d3) * (m + d3))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (he13 : e13 ≤ (m + d3) * w1 + 3 * (m + d1 + (m + d3)))
    (he23 : e23 ≤ (m + d3) * w2 + 3 * (m + d2 + (m + d3)))
    (hcr1 : cr1 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w1)
    (hcr2 : cr2 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w2)
    (hcr3 : cr3 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w3)
    (heR : eR ≤ (m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (h6w2 : 6 * w2 ≤ m + d2 + 12) (h6w3 : 6 * w3 ≤ m + d3 + 12) : False := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have h13 : 2 * e13 ≤ (m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h2w1
    have : 2 * ((m + d3) * w1) = (m + d3) * (2 * w1) := by ring
    omega
  have h23 : 6 * e23 ≤ (m + d3) * (m + d2 + 12) + 18 * (m + d2 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h6w2
    have : 6 * ((m + d3) * w2) = (m + d3) * (6 * w2) := by ring
    omega
  have hsum : m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3) = 2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3 := by omega
  rw [hsum] at hcr1 hcr2 hcr3
  have hc1 : 2 * cr1 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d1 + 4) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h2w1
    have : 2 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w1) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * w1) := by ring
    omega
  have hc2 : 6 * cr2 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d2 + 12) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h6w2
    have : 6 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w2) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (6 * w2) := by ring
    omega
  have hc3 : 6 * cr3 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d3 + 12) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h6w3
    have : 6 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w3) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (6 * w3) := by ring
    omega
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := (by omega); have hz_d3 : d3 ≤ m - 2 := (by omega)
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := (by omega)
  have hz_m1 : 1 ≤ m := (by omega); have hz_m11 : d1 ≤ m - 1 := (by omega); have hz_m12 : d2 ≤ m - 1 - d1 := (by omega); have hz_m13 : d3 ≤ m - 1 - d1 - d2 := (by omega)
  have hz_m22 : d2 ≤ m - 2 - d1 := (by omega); have hz_m23 : d3 ≤ m - 2 - d1 - d2 := (by omega)
  have hz_2m3 : 3 ≤ 2 * m := (by omega); have hz_2m31 : 2 * d1 ≤ 2 * m - 3 := (by omega); have hz_2m32 : 2 * d2 ≤ 2 * m - 3 - 2 * d1 := (by omega); have hz_2m33 : 2 * d3 ≤ 2 * m - 3 - 2 * d1 - 2 * d2 := (by omega)
  zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_m1, hz_m11, hz_m12, hz_m13,
    hz_m22, hz_m23, hz_2m3, hz_2m31, hz_2m32, hz_2m33] at hB heC1 heC2 heC3 h12 h13 h23 hc1 hc2 hc3 heR hm hd1_lo hd1_3 hd2_9 hd23 hsum_le
  have hpoly : 4 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
      6 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
        (4 * (m + d3) + (m - 2 - d3) * (m + d3))) +
      6 * (((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
        ((m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3)))) +
      2 * ((m + d3) * (m + d2 + 12) + 18 * (m + d2 + (m + d3))) +
      6 * (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d1 + 4) +
      2 * (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * ((m + d2 + 12) + (m + d3 + 12)) +
      12 * ((m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3)) := by
    linarith only [hB, heC1, heC2, heC3, h12, h13, h23, hc1, hc2, hc3, heR]
  have hx1 : 0 ≤ ((d2 : ℤ) + d3 - 18) * (m - 2 - d1 - d2 - d3) := mul_nonneg (by omega) (by omega)
  have hx2 : 0 ≤ (d3 - (d2 : ℤ)) * (d3 - d2) := mul_self_nonneg _
  have hx3 : 0 ≤ (d3 - (d2 : ℤ)) * (m - 2 - d1 - d2 - d3) := mul_nonneg (by omega) (by omega)
  have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
  have hd1_m : 0 ≤ (3 - (d1 : ℤ)) * m := mul_nonneg (by omega) (by omega)
  have hd1_23 : 0 ≤ (3 - (d1 : ℤ)) * (d2 + d3) := mul_nonneg (by omega) (by omega)
  have hm_23 : 0 ≤ (m : ℤ) * (d2 + d3 - 18) := mul_nonneg (by omega) (by omega)
  have hm_sq : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
  nlinarith only [hpoly, hm, hd1_lo, hd1_3, hd2_9, hd23, hsum_le, hx1, hx2, hx3, hd1_sq, hd1_m, hd1_23, hm_23, hm_sq]
lemma r3a1_a (m d3 w1 w3 eC1 eC2 eC3 e12 e13 e23 cr1 cr2 cr3 eR : ℕ)
    (hm : 140 ≤ m) (hsum_le : 2 + d3 ≤ m - 2) (hsum_3 : m < 3 * (2 + d3))
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + cr1 + cr2 + cr3 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + 1) + (m - 3) * (m + 1))
    (heC2 : 2 * eC2 ≤ 4 * (m + 1) + (m - 3) * (m + 1))
    (heC3 : 2 * eC3 ≤ 4 * (m + d3) + (m - 2 - d3) * (m + d3))
    (he12 : 2 * e12 ≤ (m + 1) * (m + 1))
    (he13 : e13 ≤ (m + d3) * w1 + 3 * (m + 1 + (m + d3)))
    (he23 : e23 ≤ (m + d3) * w1 + 3 * (m + 1 + (m + d3)))
    (hcr1 : cr1 ≤ (m - 1 - 1 - 1 - d3 + (m - 2 - 1 - 1 - d3)) * w1)
    (hcr2 : cr2 ≤ (m - 1 - 1 - 1 - d3 + (m - 2 - 1 - 1 - d3)) * w1)
    (hcr3 : cr3 ≤ (m - 1 - 1 - 1 - d3 + (m - 2 - 1 - 1 - d3)) * w3)
    (heR : eR ≤ (m - 1 - 1 - 1 - d3) * (m - 2 - 1 - 1 - d3))
    (h2w1 : 2 * w1 ≤ m + 5) (hw3 : w3 ≤ 8) : False := by
  have h13 : 2 * e13 ≤ (m + d3) * (m + 5) + 6 * (m + 1 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h2w1
    have : 2 * ((m + d3) * w1) = (m + d3) * (2 * w1) := by ring
    omega
  have h23 : 2 * e23 ≤ (m + d3) * (m + 5) + 6 * (m + 1 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h2w1
    have : 2 * ((m + d3) * w1) = (m + d3) * (2 * w1) := by ring
    omega
  have hsum : m - 1 - 1 - 1 - d3 + (m - 2 - 1 - 1 - d3) = 2 * m - 7 - 2 * d3 := by omega
  rw [hsum] at hcr1 hcr2 hcr3
  have hc1 : 2 * cr1 ≤ (2 * m - 7 - 2 * d3) * (m + 5) := by
    have := Nat.mul_le_mul_left (2 * m - 7 - 2 * d3) h2w1
    have : 2 * ((2 * m - 7 - 2 * d3) * w1) = (2 * m - 7 - 2 * d3) * (2 * w1) := by ring
    omega
  have hc2 : 2 * cr2 ≤ (2 * m - 7 - 2 * d3) * (m + 5) := by
    have := Nat.mul_le_mul_left (2 * m - 7 - 2 * d3) h2w1
    have : 2 * ((2 * m - 7 - 2 * d3) * w1) = (2 * m - 7 - 2 * d3) * (2 * w1) := by ring
    omega
  have hc3 : cr3 ≤ (2 * m - 7 - 2 * d3) * 8 := le_trans hcr3 (Nat.mul_le_mul_left _ hw3)
  have heR' : eR ≤ (m - 3 - d3) * (m - 4 - d3) := by
    have ha : m - 1 - 1 - 1 - d3 = m - 3 - d3 := by omega
    have hb : m - 2 - 1 - 1 - d3 = m - 4 - d3 := by omega
    rwa [ha, hb] at heR
  have hz1 : 3 ≤ m := (by omega); have hz2 : 4 ≤ m := (by omega); have hz3 : d3 ≤ m - 4 := (by omega)
  have hz4 : 2 * d3 ≤ 2 * m - 7 := (by omega); have hz5 : 7 ≤ 2 * m := (by omega)
  zify [hz1, hz2, hz3, hz4, hz5, show d3 ≤ m - 2 by omega, show d3 ≤ m - 3 by omega,
    show 2 ≤ m by omega, show 1 ≤ 4 * m by omega, show 2 ≤ 4 * m by omega] at hB heC1 heC2 heC3 he12 h13 h23 hc1 hc2 hc3 heR' hm hsum_le hsum_3
  have hpoly : 2 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
      3 * (4 * (m + 1) + (m - 3) * (m + 1) + (4 * (m + 1) + (m - 3) * (m + 1)) +
        (4 * (m + d3) + (m - 2 - d3) * (m + d3)) + (m + 1) * (m + 1) +
        ((m + d3) * (m + 5) + 6 * (m + 1 + (m + d3))) +
        ((m + d3) * (m + 5) + 6 * (m + 1 + (m + d3))) +
        (2 * m - 7 - 2 * d3) * (m + 5) + (2 * m - 7 - 2 * d3) * (m + 5) +
        16 * (2 * m - 7 - 2 * d3) + 2 * ((m - 3 - d3) * (m - 4 - d3))) := by
    linarith only [hB, heC1, heC2, heC3, he12, h13, h23, hc1, hc2, hc3, heR']
  have h1 : 0 ≤ (3 * (d3 : ℤ) + 5 - m) * (m - 4 - d3) := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (m : ℤ) * (3 * d3 + 5 - m) := mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
  linarith only [hpoly, hm, hsum_le, hsum_3, h1, h2, h3]
lemma r3ag_a (m d1 d2 d3 w1 w2 w3 eC1 eC2 eC3 e12 e13 e23 cr1 cr2 cr3 eR : ℕ)
    (hm : 140 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_lo : 2 ≤ d2) (hd2_8 : d2 ≤ 8) (hd23 : d2 ≤ d3)
    (hsum_le : d1 + d2 + d3 ≤ m - 2) (hsum_3 : m < 3 * (d1 + d2 + d3) + 3)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + cr1 + cr2 + cr3 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (heC3 : 2 * eC3 ≤ 4 * (m + d3) + (m - 2 - d3) * (m + d3))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (he13 : e13 ≤ (m + d3) * w1 + 3 * (m + d1 + (m + d3)))
    (he23 : e23 ≤ (m + d3) * w2 + 3 * (m + d2 + (m + d3)))
    (hcr1 : cr1 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w1)
    (hcr2 : cr2 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w2)
    (hcr3 : cr3 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w3)
    (heR : eR ≤ (m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (h5w2 : 5 * w2 ≤ 2 * (m + d2) + 10) (hw3 : w3 ≤ 10) : False := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have h13 : 2 * e13 ≤ (m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h2w1
    have : 2 * ((m + d3) * w1) = (m + d3) * (2 * w1) := by ring
    omega
  have h23 : 5 * e23 ≤ (m + d3) * (2 * (m + d2) + 10) + 15 * (m + d2 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h5w2
    have : 5 * ((m + d3) * w2) = (m + d3) * (5 * w2) := by ring
    omega
  have hsum : m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3) = 2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3 := by omega
  rw [hsum] at hcr1 hcr2 hcr3
  have hc1 : 2 * cr1 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d1 + 4) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h2w1
    have : 2 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w1) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * w1) := by ring
    omega
  have hc2 : 5 * cr2 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * (m + d2) + 10) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h5w2
    have : 5 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w2) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (5 * w2) := by ring
    omega
  have hc3 : cr3 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * 10 := le_trans hcr3 (Nat.mul_le_mul_left _ hw3)
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := (by omega); have hz_d3 : d3 ≤ m - 2 := (by omega)
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := (by omega)
  have hz_m1 : 1 ≤ m := (by omega); have hz_m11 : d1 ≤ m - 1 := (by omega); have hz_m12 : d2 ≤ m - 1 - d1 := (by omega); have hz_m13 : d3 ≤ m - 1 - d1 - d2 := (by omega)
  have hz_m22 : d2 ≤ m - 2 - d1 := (by omega); have hz_m23 : d3 ≤ m - 2 - d1 - d2 := (by omega)
  have hz_2m3 : 3 ≤ 2 * m := (by omega); have hz_2m31 : 2 * d1 ≤ 2 * m - 3 := (by omega); have hz_2m32 : 2 * d2 ≤ 2 * m - 3 - 2 * d1 := (by omega); have hz_2m33 : 2 * d3 ≤ 2 * m - 3 - 2 * d1 - 2 * d2 := (by omega)
  zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_m1, hz_m11, hz_m12, hz_m13,
    hz_m22, hz_m23, hz_2m3, hz_2m31, hz_2m32, hz_2m33] at hB heC1 heC2 heC3 h12 h13 h23 hc1 hc2 hc3 heR hm hd1_lo hd1_3 hd2_lo hd2_8 hd23 hsum_le hsum_3
  have hpoly : 10 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
      15 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
        (4 * (m + d3) + (m - 2 - d3) * (m + d3)) +
        ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
        ((m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3)))) +
      6 * ((m + d3) * (2 * (m + d2) + 10) + 15 * (m + d2 + (m + d3))) +
      15 * (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * ((m + d1 + 4) + 20) +
      6 * (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * (m + d2) + 10) +
      30 * ((m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3)) := by
    linarith only [hB, heC1, heC2, heC3, h12, h13, h23, hc1, hc2, hc3, heR]
  have h1 : 0 ≤ (3 * ((d1 : ℤ) + d2 + d3) + 2 - m) * (m - 2 - d1 - d2 - d3) := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (m : ℤ) * (3 * (d1 + d2 + d3) + 2 - m) := mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (3 - (d1 : ℤ)) * m := mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (8 - (d2 : ℤ)) * m := mul_nonneg (by omega) (by omega)
  have h5 : 0 ≤ (3 - (d1 : ℤ)) * d3 := mul_nonneg (by omega) (by omega)
  have h6 : 0 ≤ (8 - (d2 : ℤ)) * d3 := mul_nonneg (by omega) (by omega)
  have h7 : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
  have h8 : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _
  have h9 : 0 ≤ (d1 : ℤ) * d2 := mul_nonneg (by omega) (by omega)
  have h10 : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
  linarith only [hpoly, hm, hd1_lo, hd1_3, hd2_lo, hd2_8, hd23, hsum_le, hsum_3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
lemma r3h_a (m d1 d2 d3 w1 w2 w3 w_cap c0 eC1 eC2 eC3 e12 e13 e23 cr1 cr2 cr3 eR : ℕ)
    (hm : 140 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_8 : d2 ≤ 8) (hd12 : d1 ≤ d2)
    (hd3_9 : 9 ≤ d3) (hsum_le3 : 3 * (d1 + d2 + d3) ≤ m)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + cr1 + cr2 + cr3 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (heC3 : 2 * eC3 ≤ 4 * (m + d3) + (m - 2 - d3) * (m + d3))
    (he12 : 2 * e12 ≤ if d2 = 1 then (m + 1) * (m + 1) else (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)))
    (he13 : e13 ≤ (m + d3) * w1 + 3 * (m + d1 + (m + d3)))
    (he23 : e23 ≤ (m + d3) * w2 + 3 * (m + d2 + (m + d3)))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (h2w2 : 2 * w2 ≤ m + d2 + 4) (h6w3 : 6 * w3 ≤ m + d3 + 12)
    (hwc_le_sum : w_cap ≤ w1 + w2 + w3)
    (hc0 : 102 * c0 ≤ 108 * m + 51 * d1 + 34 * d2 + 17 * d3 + 408 ∨ 12 * c0 ≤ 13 * m + 4 * (d1 + d2 + d3)) :
    (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3) - 2) * c0 + 2 * w_cap + 2 * (w1 + w2 + w3 - w_cap) <
      eR + (cr1 + cr2 + cr3) := by
  have h13 : 2 * e13 ≤ (m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h2w1
    have : 2 * ((m + d3) * w1) = (m + d3) * (2 * w1) := by ring
    omega
  have h23 : 2 * e23 ≤ (m + d3) * (m + d2 + 4) + 6 * (m + d2 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h2w2
    have : 2 * ((m + d3) * w2) = (m + d3) * (2 * w2) := by ring
    omega
  have hsum : m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3) - 2 = 2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3 := by omega
  have hsub_eq : 2 * w_cap + 2 * (w1 + w2 + w3 - w_cap) = 2 * (w1 + w2 + w3) := by omega
  rw [hsum, Nat.add_assoc, hsub_eq]
  have h6w : 6 * (w1 + w2 + w3) ≤ 3 * (m + d1 + 4) + 3 * (m + d2 + 4) + (m + d3 + 12) := by omega
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := (by omega); have hz_d3 : d3 ≤ m - 2 := (by omega)
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := (by omega)
  have hz_2m5 : 5 ≤ 2 * m := (by omega); have hz_2m51 : 2 * d1 ≤ 2 * m - 5 := (by omega)
  have hz_2m52 : 2 * d2 ≤ 2 * m - 5 - 2 * d1 := (by omega); have hz_2m53 : 2 * d3 ≤ 2 * m - 5 - 2 * d1 - 2 * d2 := (by omega)
  have he12_ub : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    split_ifs at he12 with h21
    · subst h21; have hd1_1 : d1 = 1 := (by omega); subst hd1_1
      have : (m + 1) * (m + 1) ≤ (m + 1) * (m + 1 + 4) + 6 * (m + 1 + (m + 1)) := by nlinarith
      omega
    · exact he12
  rcases hc0 with hcA | hcB
  · have hmul : 102 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) ≤
        (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (108 * m + 51 * d1 + 34 * d2 + 17 * d3 + 408) := by
      have := Nat.mul_le_mul_left (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) hcA
      have : 102 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) = (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (102 * c0) := by ring
      omega
    zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_2m5, hz_2m51, hz_2m52, hz_2m53] at hB heC1 heC2 heC3 he12_ub h13 h23 h6w hmul hm hd1_lo hd1_3 hd2_8 hd12 hd3_9 hsum_le3 ⊢
    by_contra hge
    have hpoly : 68 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
        102 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
          (4 * (m + d3) + (m - 2 - d3) * (m + d3)) +
          ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
          ((m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3))) +
          ((m + d3) * (m + d2 + 4) + 6 * (m + d2 + (m + d3)))) +
        2 * (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (108 * m + 51 * d1 + 34 * d2 + 17 * d3 + 408) +
        68 * (3 * (m + d1 + 4) + 3 * (m + d2 + 4) + (m + d3 + 12)) := by
      linarith only [hB, heC1, heC2, heC3, he12_ub, h13, h23, h6w, hmul, hge]
    have hq1 : 0 ≤ ((d1 : ℤ) - 1) * ((d1 : ℤ) - 1) := mul_self_nonneg _
    have hq2 : 0 ≤ ((d2 : ℤ) - 1) * ((d2 : ℤ) - 1) := mul_self_nonneg _
    have hq3 : 0 ≤ ((d3 : ℤ) - 9) * ((d3 : ℤ) - 9) := mul_self_nonneg _
    have hqm : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
    have hq12 : 0 ≤ ((d1 : ℤ) - 1) * ((d2 : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    have hq13 : 0 ≤ ((d1 : ℤ) - 1) * ((d3 : ℤ) - 9) := mul_nonneg (by omega) (by omega)
    have hq23 : 0 ≤ ((d2 : ℤ) - 1) * ((d3 : ℤ) - 9) := mul_nonneg (by omega) (by omega)
    have hm1 : 0 ≤ ((m : ℤ) - 140) * ((d1 : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    have hm2 : 0 ≤ ((m : ℤ) - 140) * ((d2 : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    have hm3 : 0 ≤ ((m : ℤ) - 140) * ((d3 : ℤ) - 9) := mul_nonneg (by omega) (by omega)
    linarith only [hpoly, hm, hd1_lo, hd12, hd3_9, hq1, hq2, hq3, hqm, hq12, hq13, hq23, hm1, hm2, hm3]
  · have hmul : 12 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) ≤
        (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (13 * m + 4 * (d1 + d2 + d3)) := by
      have := Nat.mul_le_mul_left (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) hcB
      have : 12 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) = (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (12 * c0) := by ring
      omega
    zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_2m5, hz_2m51, hz_2m52, hz_2m53] at hB heC1 heC2 heC3 he12_ub h13 h23 h6w hmul hm hd1_lo hd1_3 hd2_8 hd12 hd3_9 hsum_le3 ⊢
    by_contra hge
    have hpoly : 8 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
        12 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
          (4 * (m + d3) + (m - 2 - d3) * (m + d3)) +
          ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
          ((m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3))) +
          ((m + d3) * (m + d2 + 4) + 6 * (m + d2 + (m + d3)))) +
        2 * (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (13 * m + 4 * (d1 + d2 + d3)) +
        8 * (3 * (m + d1 + 4) + 3 * (m + d2 + 4) + (m + d3 + 12)) := by
      linarith only [hB, heC1, heC2, heC3, he12_ub, h13, h23, h6w, hmul, hge]
    have hq1 : 0 ≤ ((d1 : ℤ) - 1) * ((d1 : ℤ) - 1) := mul_self_nonneg _
    have hq2 : 0 ≤ ((d2 : ℤ) - 1) * ((d2 : ℤ) - 1) := mul_self_nonneg _
    have hq3 : 0 ≤ ((d3 : ℤ) - 9) * ((d3 : ℤ) - 9) := mul_self_nonneg _
    have hqm : 0 ≤ ((m : ℤ) - 140) * ((m : ℤ) - 140) := mul_self_nonneg _
    have hq12 : 0 ≤ ((d1 : ℤ) - 1) * ((d2 : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    have hq13 : 0 ≤ ((d1 : ℤ) - 1) * ((d3 : ℤ) - 9) := mul_nonneg (by omega) (by omega)
    have hq23 : 0 ≤ ((d2 : ℤ) - 1) * ((d3 : ℤ) - 9) := mul_nonneg (by omega) (by omega)
    have hm1 : 0 ≤ ((m : ℤ) - 140) * ((d1 : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    have hm2 : 0 ≤ ((m : ℤ) - 140) * ((d2 : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    have hm3 : 0 ≤ ((m : ℤ) - 140) * ((d3 : ℤ) - 9) := mul_nonneg (by omega) (by omega)
    linarith only [hpoly, hm, hd1_lo, hd12, hd3_9, hq1, hq2, hq3, hqm, hq12, hq13, hq23, hm1, hm2, hm3]
lemma hA0_lb (m d1 d2 d3 c0 : ℕ) (h : ((m + d1) + (m + d2) + (m + d3)) / 3 + m / 12 ≤ c0) :
    13 * m + 4 * (d1 + d2 + d3) ≤ 12 * c0 + 19 := by omega
lemma r3h_s1 (m d1 d2 d3 w1M w2M w3M c0 : ℕ)
    (hm_lo : 140 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_8 : d2 ≤ 8) (hd12 : d1 ≤ d2)
    (hd3_9 : 9 ≤ d3) (hsum_le : d1 + d2 + d3 ≤ m / 3) (hw3_le6 : w3M ≤ (m + d3) / 6 + 2)
    (hA0_ge : ((m + d1) + (m + d2) + (m + d3)) / 3 + m / 12 ≤ c0) :
    7 * m / 25 - 28 ≤ c0 - 1 * (min w1M (wBH (m + d1) d1 (m / 17 / 1 - 1)) +
      min w2M (wBH (m + d2) d2 ((m / 17 - 1) / 1 - 1)) +
      min w3M (wBH (m + d3) d3 ((m / 17 - 2 * 1) / 1 - 1))) - (0 + 3 * 1) := by
  simp only [Nat.div_one]
  have hc0 := hA0_lb m d1 d2 d3 c0 hA0_ge; clear hA0_ge
  have hs3 : 3 * (d1 + d2 + d3) ≤ m := by omega
  clear hsum_le
  have hm17 : 8 ≤ m / 17 := by omega
  have hq1 : (m + d1) / (m / 17 - 1 - 1) ≤ 26 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < m / 17 - 1 - 1)).mpr (by omega))
  have hq2 : (m + d2) / (m / 17 - 1 - 1 - 1) ≤ 32 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < m / 17 - 1 - 1 - 1)).mpr (by omega))
  set w1n := min w1M (wBH (m + d1) d1 (m / 17 - 1))
  set w2n := min w2M (wBH (m + d2) d2 (m / 17 - 1 - 1))
  set w3n := min w3M (wBH (m + d3) d3 (m / 17 - 2 * 1 - 1))
  have h1 : w1n ≤ ((m + d1) - (m / 17 - 1) + 2 + (m + d1) / (m / 17 - 1 - 1)) / 3 :=
    le_trans (min_le_right _ _) (wBH_le_b1 (m + d1) d1 (m / 17 - 1))
  have h2 : w2n ≤ ((m + d2) - (m / 17 - 1 - 1) + 2 + (m + d2) / (m / 17 - 1 - 1 - 1)) / 3 :=
    le_trans (min_le_right _ _) (wBH_le_b1 (m + d2) d2 (m / 17 - 1 - 1))
  have h3 : w3n ≤ (m + d3) / 6 + 2 := le_trans (min_le_left _ _) hw3_le6
  clear_value w1n w2n w3n
  have hw1' : 3 * w1n ≤ (m + d1) - (m / 17 - 1) + 2 + 26 := by omega
  have hw2' : 3 * w2n ≤ (m + d2) - (m / 17 - 1 - 1) + 2 + 32 := by omega
  have hw3' : 6 * w3n ≤ m + d3 + 12 := by omega
  clear h1 h2 h3 hq1 hq2 hw3_le6; omega
lemma r3h_s2 (m d1 d2 d3 w1M w2M w3M c0 : ℕ)
    (hm_lo : 140 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_8 : d2 ≤ 8) (hd12 : d1 ≤ d2)
    (hd3_9 : 9 ≤ d3) (hsum_le : d1 + d2 + d3 ≤ m / 3) (hw3_le6 : w3M ≤ (m + d3) / 6 + 2)
    (hA0_ge : ((m + d1) + (m + d2) + (m + d3)) / 3 + m / 12 ≤ c0) :
    11 * m / 20 - 44 ≤ c0 - 1 * (min w1M (wBH (m + d1) d1 ((7 * m / 25 - 28) / 1 - 1)) +
      min w2M (wBH (m + d2) d2 ((7 * m / 25 - 28 - 1) / 1 - 1)) +
      min w3M (wBH (m + d3) d3 ((7 * m / 25 - 28 - 2 * 1) / 1 - 1))) - (0 + 3 * 1 + 3 * 1) := by
  simp only [Nat.div_one]
  have hc0 := hA0_lb m d1 d2 d3 c0 hA0_ge; clear hA0_ge
  have hs3 : 3 * (d1 + d2 + d3) ≤ m := by omega
  clear hsum_le
  set u1 := 7 * m / 25 - 28
  have h1a : 2 * d1 + 3 ≤ u1 - 1 := by omega
  have h1b : u1 - 1 + 3 ≤ m + d1 := by omega
  by_cases hu19 : 19 ≤ u1 - 1 - 1
  · have h2a : 2 * d2 + 3 ≤ u1 - 1 - 1 := by omega
    have h2b : u1 - 1 - 1 + 3 ≤ m + d2 := by omega
    have hd2_1 : 1 ≤ d2 := by omega
    have h1 : min w1M (wBH (m + d1) d1 (u1 - 1)) ≤ ((m + d1) + 5 - (u1 - 1)) / 4 :=
      le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd1_lo h1a h1b)
    have h2 : min w2M (wBH (m + d2) d2 (u1 - 1 - 1)) ≤ ((m + d2) + 5 - (u1 - 1 - 1)) / 4 :=
      le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd2_1 h2a h2b)
    have h3 : min w3M (wBH (m + d3) d3 (u1 - 2 * 1 - 1)) ≤ (m + d3) / 6 + 2 :=
      le_trans (min_le_left _ _) hw3_le6
    have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    rw [one_mul]; refine le_trans ?_ (Nat.sub_le_sub_right (Nat.sub_le_sub_left hsum c0) _); clear h1 h2 h3 hsum hw3_le6
    set q1 := ((m + d1) + 5 - (u1 - 1)) / 4; have hq1 : 4 * q1 ≤ (m + d1) + 5 - (u1 - 1) := Nat.mul_div_le _ _
    set q2 := ((m + d2) + 5 - (u1 - 1 - 1)) / 4; have hq2 : 4 * q2 ≤ (m + d2) + 5 - (u1 - 1 - 1) := Nat.mul_div_le _ _
    set q3 := (m + d3) / 6; have hq3 : 6 * q3 ≤ m + d3 := Nat.mul_div_le _ _
    clear_value q1 q2 q3; omega
  · have hm_small : m ≤ 176 := by omega
    have hq2 : (m + d2) / (u1 - 1 - 1 - 1) ≤ 20 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < u1 - 1 - 1 - 1)).mpr (by omega))
    have h1 : min w1M (wBH (m + d1) d1 (u1 - 1)) ≤ ((m + d1) + 5 - (u1 - 1)) / 4 :=
      le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd1_lo h1a h1b)
    have h2 : min w2M (wBH (m + d2) d2 (u1 - 1 - 1)) ≤ ((m + d2) - (u1 - 1 - 1) + 2 + (m + d2) / (u1 - 1 - 1 - 1)) / 3 :=
      le_trans (min_le_right _ _) (wBH_le_b1 _ _ _)
    have h3 : min w3M (wBH (m + d3) d3 (u1 - 2 * 1 - 1)) ≤ (m + d3) / 6 + 2 :=
      le_trans (min_le_left _ _) hw3_le6
    have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    rw [one_mul]; refine le_trans ?_ (Nat.sub_le_sub_right (Nat.sub_le_sub_left hsum c0) _); clear h1 h2 h3 hsum hw3_le6
    set q1 := ((m + d1) + 5 - (u1 - 1)) / 4; have hq1 : 4 * q1 ≤ (m + d1) + 5 - (u1 - 1) := Nat.mul_div_le _ _
    set q2' := ((m + d2) - (u1 - 1 - 1) + 2 + (m + d2) / (u1 - 1 - 1 - 1)) / 3
    have hq2' : 3 * q2' ≤ (m + d2) - (u1 - 1 - 1) + 2 + 20 := le_trans (Nat.mul_div_le _ _) (by omega)
    set q3 := (m + d3) / 6; have hq3 : 6 * q3 ≤ m + d3 := Nat.mul_div_le _ _
    clear_value q1 q2' q3; clear hq2; omega
lemma r3h_s3 (m d1 d2 d3 w1M w2M w3M c0 : ℕ)
    (hm_lo : 140 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_8 : d2 ≤ 8) (hd12 : d1 ≤ d2)
    (hd3_9 : 9 ≤ d3) (hsum_le : d1 + d2 + d3 ≤ m / 3) (hw3_le6 : w3M ≤ (m + d3) / 6 + 2)
    (hA0_ge : ((m + d1) + (m + d2) + (m + d3)) / 3 + m / 12 ≤ c0) :
    17 * m / 25 - 37 ≤ c0 - 1 * (min w1M (wBH (m + d1) d1 ((11 * m / 20 - 44) / 1 - 1)) +
      min w2M (wBH (m + d2) d2 ((11 * m / 20 - 44 - 1) / 1 - 1)) +
      min w3M (wBH (m + d3) d3 ((11 * m / 20 - 44 - 2 * 1) / 1 - 1))) - (0 + 3 * 1 + 3 * 1 + 3 * 1) := by
  simp only [Nat.div_one]
  have hc0 := hA0_lb m d1 d2 d3 c0 hA0_ge; clear hA0_ge
  have hs3 : 3 * (d1 + d2 + d3) ≤ m := by omega
  clear hsum_le
  set u2 := 11 * m / 20 - 44
  have hd2_1 : 1 ≤ d2 := by omega
  have h1a : 2 * d1 + 3 ≤ u2 - 1 := by omega
  have h1b : u2 - 1 + 3 ≤ m + d1 := by omega
  have h2a : 2 * d2 + 3 ≤ u2 - 1 - 1 := by omega
  have h2b : u2 - 1 - 1 + 3 ≤ m + d2 := by omega
  have h1 : min w1M (wBH (m + d1) d1 (u2 - 1)) ≤ ((m + d1) + 5 - (u2 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd1_lo h1a h1b)
  have h2 : min w2M (wBH (m + d2) d2 (u2 - 1 - 1)) ≤ ((m + d2) + 5 - (u2 - 1 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd2_1 h2a h2b)
  have h3 : min w3M (wBH (m + d3) d3 (u2 - 2 * 1 - 1)) ≤ (m + d3) / 6 + 2 :=
    le_trans (min_le_left _ _) hw3_le6
  have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  rw [one_mul]; refine le_trans ?_ (Nat.sub_le_sub_right (Nat.sub_le_sub_left hsum c0) _); clear h1 h2 h3 hsum hw3_le6
  set q1 := ((m + d1) + 5 - (u2 - 1)) / 4; have hq1 : 4 * q1 ≤ (m + d1) + 5 - (u2 - 1) := Nat.mul_div_le _ _
  set q2 := ((m + d2) + 5 - (u2 - 1 - 1)) / 4; have hq2 : 4 * q2 ≤ (m + d2) + 5 - (u2 - 1 - 1) := Nat.mul_div_le _ _
  set q3 := (m + d3) / 6; have hq3 : 6 * q3 ≤ m + d3 := Nat.mul_div_le _ _
  clear_value q1 q2 q3; omega
lemma r3h_s4 (m d1 d2 d3 w1M w2M w3M c0 : ℕ)
    (hm_lo : 140 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_8 : d2 ≤ 8) (hd12 : d1 ≤ d2)
    (hd3_9 : 9 ≤ d3) (hsum_le : d1 + d2 + d3 ≤ m / 3) (hw3_le6 : w3M ≤ (m + d3) / 6 + 2)
    (hA0_ge : ((m + d1) + (m + d2) + (m + d3)) / 3 + m / 12 ≤ c0) :
    37 * m / 50 - 35 ≤ c0 - 1 * (min w1M (wBH (m + d1) d1 ((17 * m / 25 - 37) / 1 - 1)) +
      min w2M (wBH (m + d2) d2 ((17 * m / 25 - 37 - 1) / 1 - 1)) +
      min w3M (wBH (m + d3) d3 ((17 * m / 25 - 37 - 2 * 1) / 1 - 1))) - (0 + 3 * 1 + 3 * 1 + 3 * 1 + 3 * 1) := by
  simp only [Nat.div_one]
  have hc0 := hA0_lb m d1 d2 d3 c0 hA0_ge; clear hA0_ge
  have hs3 : 3 * (d1 + d2 + d3) ≤ m := by omega
  clear hsum_le
  set u3 := 17 * m / 25 - 37
  have hd2_1 : 1 ≤ d2 := by omega
  have h1a : 2 * d1 + 3 ≤ u3 - 1 := by omega
  have h1b : u3 - 1 + 3 ≤ m + d1 := by omega
  have h2a : 2 * d2 + 3 ≤ u3 - 1 - 1 := by omega
  have h2b : u3 - 1 - 1 + 3 ≤ m + d2 := by omega
  have h1 : min w1M (wBH (m + d1) d1 (u3 - 1)) ≤ ((m + d1) + 5 - (u3 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd1_lo h1a h1b)
  have h2 : min w2M (wBH (m + d2) d2 (u3 - 1 - 1)) ≤ ((m + d2) + 5 - (u3 - 1 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd2_1 h2a h2b)
  have h3 : min w3M (wBH (m + d3) d3 (u3 - 2 * 1 - 1)) ≤ (m + d3) / 6 + 2 :=
    le_trans (min_le_left _ _) hw3_le6
  have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  rw [one_mul]; refine le_trans ?_ (Nat.sub_le_sub_right (Nat.sub_le_sub_left hsum c0) _); clear h1 h2 h3 hsum hw3_le6
  set q1 := ((m + d1) + 5 - (u3 - 1)) / 4; have hq1 : 4 * q1 ≤ (m + d1) + 5 - (u3 - 1) := Nat.mul_div_le _ _
  set q2 := ((m + d2) + 5 - (u3 - 1 - 1)) / 4; have hq2 : 4 * q2 ≤ (m + d2) + 5 - (u3 - 1 - 1) := Nat.mul_div_le _ _
  set q3 := (m + d3) / 6; have hq3 : 6 * q3 ≤ m + d3 := Nat.mul_div_le _ _
  clear_value q1 q2 q3; omega
lemma r3h_s5 (m d1 d2 d3 w1M w2M w3M c0 : ℕ)
    (hm_lo : 140 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_8 : d2 ≤ 8) (hd12 : d1 ≤ d2)
    (hd3_9 : 9 ≤ d3) (hsum_le : d1 + d2 + d3 ≤ m / 3) (hw3_le6 : w3M ≤ (m + d3) / 6 + 2)
    (hA0_ge : ((m + d1) + (m + d2) + (m + d3)) / 3 + m / 12 ≤ c0) :
    39 * m / 50 - 38 ≤ c0 - 1 * (min w1M (wBH (m + d1) d1 ((37 * m / 50 - 35) / 1 - 1)) +
      min w2M (wBH (m + d2) d2 ((37 * m / 50 - 35 - 1) / 1 - 1)) +
      min w3M (wBH (m + d3) d3 ((37 * m / 50 - 35 - 2 * 1) / 1 - 1))) - (0 + 3 * 1 + 3 * 1 + 3 * 1 + 3 * 1 + 3 * 1) := by
  simp only [Nat.div_one]
  have hc0 := hA0_lb m d1 d2 d3 c0 hA0_ge; clear hA0_ge
  have hs3 : 3 * (d1 + d2 + d3) ≤ m := by omega
  clear hsum_le
  set u4 := 37 * m / 50 - 35
  have hd2_1 : 1 ≤ d2 := by omega
  have h1a : 2 * d1 + 3 ≤ u4 - 1 := by omega
  have h1b : u4 - 1 + 3 ≤ m + d1 := by omega
  have h2a : 2 * d2 + 3 ≤ u4 - 1 - 1 := by omega
  have h2b : u4 - 1 - 1 + 3 ≤ m + d2 := by omega
  have h1 : min w1M (wBH (m + d1) d1 (u4 - 1)) ≤ ((m + d1) + 5 - (u4 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd1_lo h1a h1b)
  have h2 : min w2M (wBH (m + d2) d2 (u4 - 1 - 1)) ≤ ((m + d2) + 5 - (u4 - 1 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd2_1 h2a h2b)
  have h3 : min w3M (wBH (m + d3) d3 (u4 - 2 * 1 - 1)) ≤ (m + d3) / 6 + 2 :=
    le_trans (min_le_left _ _) hw3_le6
  have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  rw [one_mul]; refine le_trans ?_ (Nat.sub_le_sub_right (Nat.sub_le_sub_left hsum c0) _); clear h1 h2 h3 hsum hw3_le6
  set q1 := ((m + d1) + 5 - (u4 - 1)) / 4; have hq1 : 4 * q1 ≤ (m + d1) + 5 - (u4 - 1) := Nat.mul_div_le _ _
  set q2 := ((m + d2) + 5 - (u4 - 1 - 1)) / 4; have hq2 : 4 * q2 ≤ (m + d2) + 5 - (u4 - 1 - 1) := Nat.mul_div_le _ _
  set q3 := (m + d3) / 6; have hq3 : 6 * q3 ≤ m + d3 := Nat.mul_div_le _ _
  clear_value q1 q2 q3; omega
set_option maxHeartbeats 400000 in
lemma r3h_4r {m d1 d2 d3 w_cap w1M w2M w3M c0 : ℕ}
    (hm_lo : 140 ≤ m) (hm_hi : m ≤ 554) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3)
    (hd2_8 : d2 ≤ 8) (hd12 : d1 ≤ d2) (hd3_9 : 9 ≤ d3) (hsum_le : d1 + d2 + d3 ≤ m / 3)
    (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T)
    (hBG : BG_T) (hJVZ : JV_T)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m d1) (C2 : CObj B m d2) (C3 : CObj B m d3)
    {R : SG (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3))}
    (f : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft) (hfAdj : ∀ u v, R.Adj u v → B.Adj (f u) (f v))
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v)) (hfD3 : ∀ v, ¬ inC C3 (f v))
    (hM1v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 → ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = f v}))
    (hM2v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d2 → ¬ (cG (2 * k') ⊑ B.induce {z | inC C2 z ∨ z = f v}))
    (hM3v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d3 → ¬ (cG (2 * k') ⊑ B.induce {z | inC C3 z ∨ z = f v}))
    (hw1_all : letI : NeZero (m + d1) := ⟨by omega⟩; ∀ v, (attS C1 (f v)).card ≤ w1M)
    (hw2_all : letI : NeZero (m + d2) := ⟨by omega⟩; ∀ v, (attS C2 (f v)).card ≤ w2M)
    (hw3_all : letI : NeZero (m + d3) := ⟨by omega⟩; ∀ v, (attS C3 (f v)).card ≤ w3M)
    (hw3_le6 : w3M ≤ (m + d3) / 6 + 2)
    (hu0_ge : m / 17 ≤ c0 - w_cap) (hA0_ge : ((m + d1) + (m + d2) + (m + d3)) / 3 + m / 12 ≤ c0)
    (hphi0 : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
      p2L (univ : Finset (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)))
        (fun v => c0 - 1 * min ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap) <
        1 * bipE R univ) : False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
  let aR := m - 1 - d1 - d2 - d3; let bR := m - 2 - d1 - d2 - d3
  have hm5 : 5 ≤ m := by omega
  have hm10 : 10 ≤ m := by omega
  have hd2_1 : 1 ≤ d2 := by omega
  have hd3_1 : 1 ≤ d3 := by omega
  have hcard_u : 3 ≤ (univ : Finset (Fin aR ⊕ Fin bR)).card := by simp [aR, bR]; omega
  have hu0_6 : 6 * 1 ≤ m / 17 := by omega
  have hu1_6 : 6 * 1 ≤ 7 * m / 25 - 28 := by omega
  have hu2_6 : 6 * 1 ≤ 11 * m / 20 - 44 := by omega
  have hu3_6 : 6 * 1 ≤ 17 * m / 25 - 37 := by omega
  have hu4_6 : 6 * 1 ≤ 37 * m / 50 - 35 := by omega
  have hu5_2 : 2 * 1 ≤ 39 * m / 50 - 38 := by omega
  have hvz_d : 1 * ((m + 3) / 2 - 1) ≤ 39 * m / 50 - 38 := by omega
  have hvz_q : 1 * min (m - 1) (max aR bR) * max aR bR ≤ (39 * m / 50 - 38) * (min (m - 1) (max aR bR) + max aR bR - 2) := by
    have hmin_eq : min (m - 1) (max aR bR) = aR := by dsimp only [aR, bR]; omega
    have hmax_eq : max aR bR = aR := by dsimp only [aR, bR]; omega
    rw [hmin_eq, hmax_eq, one_mul]
    set u5 := 39 * m / 50 - 38
    have hu5 : 39 * m ≤ 50 * u5 + 1949 := by omega
    have haR_le : aR ≤ m - 12 := by dsimp only [aR]; omega
    have haR_ge : 80 ≤ aR := by dsimp only [aR]; omega
    have h2a : 2 ≤ aR + aR := by dsimp only [aR]; omega
    have h12m : 12 ≤ m := by omega
    zify [h2a, h12m] at haR_le haR_ge hm_lo hu5 ⊢
    have hsq : 0 ≤ ((aR : ℤ) - 80) * (2 * u5 - aR) := mul_nonneg (by omega) (by omega)
    linarith only [haR_le, haR_ge, hm_lo, hu5, hsq]
  obtain ⟨K0, _, h0_4, h0_c, h0_2c, h0_3c, h0p, h0d⟩ :=
    reex (le_refl 1) (by omega : 2 * 1 ≤ m / 17) hT2 hRb univ
      (fun v => c0 - 1 * min ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap)
      hcard_u
      (fun v _ => by have := min_le_right ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap; omega) hphi0
  have h0u : ∀ v ∈ K0, m / 17 ≤ c0 - 1 * min ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap - 0 :=
    fun v _ => by have := min_le_right ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap; omega
  obtain ⟨K1, h1_4, _, _, _, h1_c, h1_2c, h1_3c, h1u, h1p, h1d⟩ :=
    r3_1rD (u_next := 7 * m / 25 - 28) hm10 hd1_lo hd2_1 hd3_1 (le_refl 1) hu0_6 (by omega)
      hBG hKn hFE hT2 hBp hN2m C1 C2 C3 hRb hRf f hfS hfAdj
      hfD1 hfD2 hfD3 hM1v hM2v hM3v K0 h0_4
      (fun v _ => hw1_all v) (fun v _ => hw2_all v) (fun v _ => hw3_all v)
      h0_c h0_2c h0_3c h0u (by simpa using h0p) h0d
      (r3h_s1 m d1 d2 d3 w1M w2M w3M c0 hm_lo hd1_lo hd1_3 hd2_8 hd12 hd3_9 hsum_le hw3_le6 hA0_ge)
  obtain ⟨K2, h2_4, _, _, _, h2_c, h2_2c, h2_3c, h2u, h2p, h2d⟩ :=
    r3_1rD (u_next := 11 * m / 20 - 44) hm10 hd1_lo hd2_1 hd3_1 (le_refl 1) hu1_6 (by omega)
      hBG hKn hFE hT2 hBp hN2m C1 C2 C3 hRb hRf f hfS hfAdj
      hfD1 hfD2 hfD3 hM1v hM2v hM3v K1 h1_4
      (fun v _ => hw1_all v) (fun v _ => hw2_all v) (fun v _ => hw3_all v)
      h1_c h1_2c h1_3c h1u h1p h1d
      (r3h_s2 m d1 d2 d3 w1M w2M w3M c0 hm_lo hd1_lo hd1_3 hd2_8 hd12 hd3_9 hsum_le hw3_le6 hA0_ge)
  obtain ⟨K3, h3_4, _, _, _, h3_c, h3_2c, h3_3c, h3u, h3p, h3d⟩ :=
    r3_1rD (u_next := 17 * m / 25 - 37) hm10 hd1_lo hd2_1 hd3_1 (le_refl 1) hu2_6 (by omega)
      hBG hKn hFE hT2 hBp hN2m C1 C2 C3 hRb hRf f hfS hfAdj
      hfD1 hfD2 hfD3 hM1v hM2v hM3v K2 h2_4
      (fun v _ => hw1_all v) (fun v _ => hw2_all v) (fun v _ => hw3_all v)
      h2_c h2_2c h2_3c h2u h2p h2d
      (r3h_s3 m d1 d2 d3 w1M w2M w3M c0 hm_lo hd1_lo hd1_3 hd2_8 hd12 hd3_9 hsum_le hw3_le6 hA0_ge)
  obtain ⟨K4, hK4_4, _, _, _, hK4_c, hK4_2c, hK4_3c, hK4_um, hK4_phi, hK4_deg⟩ :=
    r3_1rD (u_next := 37 * m / 50 - 35) hm10 hd1_lo hd2_1 hd3_1 (le_refl 1) hu3_6 (by omega)
      hBG hKn hFE hT2 hBp hN2m C1 C2 C3 hRb hRf f hfS hfAdj
      hfD1 hfD2 hfD3 hM1v hM2v hM3v K3 h3_4
      (fun v _ => hw1_all v) (fun v _ => hw2_all v) (fun v _ => hw3_all v)
      h3_c h3_2c h3_3c h3u h3p h3d
      (r3h_s4 m d1 d2 d3 w1M w2M w3M c0 hm_lo hd1_lo hd1_3 hd2_8 hd12 hd3_9 hsum_le hw3_le6 hA0_ge)
  obtain ⟨K5, hK5_4, _, _, _, hK5_c, hK5_2c, _, hK5_um, hK5_phi, hK5_deg⟩ :=
    r3_1rD (u_next := 39 * m / 50 - 38) hm10 hd1_lo hd2_1 hd3_1 (le_refl 1) hu4_6 hu5_2
      hBG hKn hFE hT2 hBp hN2m C1 C2 C3 hRb hRf f hfS hfAdj
      hfD1 hfD2 hfD3 hM1v hM2v hM3v K4 hK4_4
      (fun v _ => hw1_all v) (fun v _ => hw2_all v) (fun v _ => hw3_all v)
      hK4_c hK4_2c hK4_3c hK4_um hK4_phi hK4_deg
      (r3h_s5 m d1 d2 d3 w1M w2M w3M c0 hm_lo hd1_lo hd1_3 hd2_8 hd12 hd3_9 hsum_le hw3_le6 hA0_ge)
  exact cc_vz hm5 (le_refl 1) hJVZ hRb hRf K5 _ hK5_4 hK5_c hK5_2c
    hK5_um hK5_phi hK5_deg hvz_d hvz_q
def r3EC (m d1 d2 d3 w1 w2 w3 : ℕ) : ℕ :=
  let L1 := m + d1; let L2 := m + d2; let L3 := m + d3
  let bandA (wi di wj dj wk dk : ℕ) :=
    wi + min wj ((m + di + 4 * dj + 7) / 4) + min wk ((m + di + 4 * dk + 7) / 4)
  let bandB (wi Li di wj dj wk dk : ℕ) :=
    min wi ((3 * Li) / 7) + min wj ((2 * m + 2 * di + 7 * dj + 13) / 7) + min wk ((2 * m + 2 * di + 7 * dk + 13) / 7)
  let bandD (wi Li wj Lj wk Lk : ℕ) :=
    min wi ((2 * Li) / 5) + min wj (Lj / 3) + min wk (Lk / 3)
  max (max (max (bandA w1 d1 w2 d2 w3 d3) (bandA w2 d2 w1 d1 w3 d3))
           (max (bandA w3 d3 w1 d1 w2 d2) (bandB w1 L1 d1 w2 d2 w3 d3)))
      (max (max (bandB w2 L2 d2 w1 d1 w3 d3) (bandB w3 L3 d3 w1 d1 w2 d2))
           (max (max (bandD w1 L1 w2 L2 w3 L3) (bandD w2 L2 w1 L1 w3 L3))
                (max (bandD w3 L3 w1 L1 w2 L2) (L1 / 3 + L2 / 3 + L3 / 3))))
lemma r3ec_p (m d1 d2 d3 a1 a2 a3 w1 w2 w3 : ℕ)
    (h1 : a1 ≤ w1) (h2 : a2 ≤ w2) (h3 : a3 ≤ w3)
    (nD12 : ¬ (m + d1 < 3 * a1 ∧ m + d2 < 3 * a2))
    (nD13 : ¬ (m + d1 < 3 * a1 ∧ m + d3 < 3 * a3))
    (nD23 : ¬ (m + d2 < 3 * a2 ∧ m + d3 < 3 * a3))
    (nB12 : ¬ (2 * (m + d1) < 5 * a1 ∧ 7 * (m + d1 + d2 + 2) ≤ 5 * (m + d1) + 7 * a2))
    (nB13 : ¬ (2 * (m + d1) < 5 * a1 ∧ 7 * (m + d1 + d3 + 2) ≤ 5 * (m + d1) + 7 * a3))
    (nB21 : ¬ (2 * (m + d2) < 5 * a2 ∧ 7 * (m + d2 + d1 + 2) ≤ 5 * (m + d2) + 7 * a1))
    (nB23 : ¬ (2 * (m + d2) < 5 * a2 ∧ 7 * (m + d2 + d3 + 2) ≤ 5 * (m + d2) + 7 * a3))
    (nB31 : ¬ (2 * (m + d3) < 5 * a3 ∧ 7 * (m + d3 + d1 + 2) ≤ 5 * (m + d3) + 7 * a1))
    (nB32 : ¬ (2 * (m + d3) < 5 * a3 ∧ 7 * (m + d3 + d2 + 2) ≤ 5 * (m + d3) + 7 * a2))
    (nA12 : ¬ (3 * (m + d1) < 7 * a1 ∧ 4 * (m + d1 + d2 + 2) ≤ 3 * (m + d1) + 4 * a2))
    (nA13 : ¬ (3 * (m + d1) < 7 * a1 ∧ 4 * (m + d1 + d3 + 2) ≤ 3 * (m + d1) + 4 * a3))
    (nA21 : ¬ (3 * (m + d2) < 7 * a2 ∧ 4 * (m + d2 + d1 + 2) ≤ 3 * (m + d2) + 4 * a1))
    (nA23 : ¬ (3 * (m + d2) < 7 * a2 ∧ 4 * (m + d2 + d3 + 2) ≤ 3 * (m + d2) + 4 * a3))
    (nA31 : ¬ (3 * (m + d3) < 7 * a3 ∧ 4 * (m + d3 + d1 + 2) ≤ 3 * (m + d3) + 4 * a1))
    (nA32 : ¬ (3 * (m + d3) < 7 * a3 ∧ 4 * (m + d3 + d2 + 2) ≤ 3 * (m + d3) + 4 * a2)) :
    a1 + a2 + a3 ≤ r3EC m d1 d2 d3 w1 w2 w3 := by
  unfold r3EC; dsimp only
  by_cases hA1 : 3 * (m + d1) < 7 * a1
  · have hq2 : a2 ≤ (m + d1 + 4 * d2 + 7) / 4 := by have : ¬ (4 * (m + d1 + d2 + 2) ≤ 3 * (m + d1) + 4 * a2) := fun h => nA12 ⟨hA1, h⟩; omega
    have hq3 : a3 ≤ (m + d1 + 4 * d3 + 7) / 4 := by have : ¬ (4 * (m + d1 + d3 + 2) ≤ 3 * (m + d1) + 4 * a3) := fun h => nA13 ⟨hA1, h⟩; omega
    exact le_trans (Nat.add_le_add (Nat.add_le_add h1 (le_min h2 hq2)) (le_min h3 hq3))
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  · by_cases hA2 : 3 * (m + d2) < 7 * a2
    · have hq1 : a1 ≤ (m + d2 + 4 * d1 + 7) / 4 := by have : ¬ (4 * (m + d2 + d1 + 2) ≤ 3 * (m + d2) + 4 * a1) := fun h => nA21 ⟨hA2, h⟩; omega
      have hq3 : a3 ≤ (m + d2 + 4 * d3 + 7) / 4 := by have : ¬ (4 * (m + d2 + d3 + 2) ≤ 3 * (m + d2) + 4 * a3) := fun h => nA23 ⟨hA2, h⟩; omega
      have hle : a1 + a2 + a3 ≤ w2 + min w1 ((m + d2 + 4 * d1 + 7) / 4) + min w3 ((m + d2 + 4 * d3 + 7) / 4) := by
        have := le_min h1 hq1; have := le_min h3 hq3; omega
      exact le_trans hle (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    · by_cases hA3 : 3 * (m + d3) < 7 * a3
      · have hq1 : a1 ≤ (m + d3 + 4 * d1 + 7) / 4 := by have : ¬ (4 * (m + d3 + d1 + 2) ≤ 3 * (m + d3) + 4 * a1) := fun h => nA31 ⟨hA3, h⟩; omega
        have hq2 : a2 ≤ (m + d3 + 4 * d2 + 7) / 4 := by have : ¬ (4 * (m + d3 + d2 + 2) ≤ 3 * (m + d3) + 4 * a2) := fun h => nA32 ⟨hA3, h⟩; omega
        have hle : a1 + a2 + a3 ≤ w3 + min w1 ((m + d3 + 4 * d1 + 7) / 4) + min w2 ((m + d3 + 4 * d2 + 7) / 4) := by
          have := le_min h1 hq1; have := le_min h2 hq2; omega
        exact le_trans hle (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
      · by_cases hB1 : 2 * (m + d1) < 5 * a1
        · have hq1 : a1 ≤ (3 * (m + d1)) / 7 := by omega
          have hq2 : a2 ≤ (2 * m + 2 * d1 + 7 * d2 + 13) / 7 := by have : ¬ (7 * (m + d1 + d2 + 2) ≤ 5 * (m + d1) + 7 * a2) := fun h => nB12 ⟨hB1, h⟩; omega
          have hq3 : a3 ≤ (2 * m + 2 * d1 + 7 * d3 + 13) / 7 := by have : ¬ (7 * (m + d1 + d3 + 2) ≤ 5 * (m + d1) + 7 * a3) := fun h => nB13 ⟨hB1, h⟩; omega
          exact le_trans (Nat.add_le_add (Nat.add_le_add (le_min h1 hq1) (le_min h2 hq2)) (le_min h3 hq3))
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        · by_cases hB2 : 2 * (m + d2) < 5 * a2
          · have hq2 : a2 ≤ (3 * (m + d2)) / 7 := by omega
            have hq1 : a1 ≤ (2 * m + 2 * d2 + 7 * d1 + 13) / 7 := by have : ¬ (7 * (m + d2 + d1 + 2) ≤ 5 * (m + d2) + 7 * a1) := fun h => nB21 ⟨hB2, h⟩; omega
            have hq3 : a3 ≤ (2 * m + 2 * d2 + 7 * d3 + 13) / 7 := by have : ¬ (7 * (m + d2 + d3 + 2) ≤ 5 * (m + d2) + 7 * a3) := fun h => nB23 ⟨hB2, h⟩; omega
            have hle : a1 + a2 + a3 ≤ min w2 ((3 * (m + d2)) / 7) + min w1 ((2 * m + 2 * d2 + 7 * d1 + 13) / 7) + min w3 ((2 * m + 2 * d2 + 7 * d3 + 13) / 7) := by
              have := le_min h2 hq2; have := le_min h1 hq1; have := le_min h3 hq3; omega
            exact le_trans hle (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
          · by_cases hB3 : 2 * (m + d3) < 5 * a3
            · have hq3 : a3 ≤ (3 * (m + d3)) / 7 := by omega
              have hq1 : a1 ≤ (2 * m + 2 * d3 + 7 * d1 + 13) / 7 := by have : ¬ (7 * (m + d3 + d1 + 2) ≤ 5 * (m + d3) + 7 * a1) := fun h => nB31 ⟨hB3, h⟩; omega
              have hq2 : a2 ≤ (2 * m + 2 * d3 + 7 * d2 + 13) / 7 := by have : ¬ (7 * (m + d3 + d2 + 2) ≤ 5 * (m + d3) + 7 * a2) := fun h => nB32 ⟨hB3, h⟩; omega
              have hle : a1 + a2 + a3 ≤ min w3 ((3 * (m + d3)) / 7) + min w1 ((2 * m + 2 * d3 + 7 * d1 + 13) / 7) + min w2 ((2 * m + 2 * d3 + 7 * d2 + 13) / 7) := by
                have := le_min h3 hq3; have := le_min h1 hq1; have := le_min h2 hq2; omega
              exact le_trans hle (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
            · by_cases hD1 : m + d1 < 3 * a1
              · have hq1 : a1 ≤ (2 * (m + d1)) / 5 := by omega
                have hq2 : a2 ≤ (m + d2) / 3 := by have : ¬ (m + d2 < 3 * a2) := fun h => nD12 ⟨hD1, h⟩; omega
                have hq3 : a3 ≤ (m + d3) / 3 := by have : ¬ (m + d3 < 3 * a3) := fun h => nD13 ⟨hD1, h⟩; omega
                exact le_trans (Nat.add_le_add (Nat.add_le_add (le_min h1 hq1) (le_min h2 hq2)) (le_min h3 hq3))
                  (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
              · by_cases hD2 : m + d2 < 3 * a2
                · have hq2 : a2 ≤ (2 * (m + d2)) / 5 := by omega
                  have hq1 : a1 ≤ (m + d1) / 3 := by omega
                  have hq3 : a3 ≤ (m + d3) / 3 := by have : ¬ (m + d3 < 3 * a3) := fun h => nD23 ⟨hD2, h⟩; omega
                  have hle : a1 + a2 + a3 ≤ min w2 ((2 * (m + d2)) / 5) + min w1 ((m + d1) / 3) + min w3 ((m + d3) / 3) := by
                    have := le_min h2 hq2; have := le_min h1 hq1; have := le_min h3 hq3; omega
                  exact le_trans hle (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
                · by_cases hD3 : m + d3 < 3 * a3
                  · have hq3 : a3 ≤ (2 * (m + d3)) / 5 := by omega
                    have hq1 : a1 ≤ (m + d1) / 3 := by omega
                    have hq2 : a2 ≤ (m + d2) / 3 := by omega
                    have hle : a1 + a2 + a3 ≤ min w3 ((2 * (m + d3)) / 5) + min w1 ((m + d1) / 3) + min w2 ((m + d2) / 3) := by
                      have := le_min h3 hq3; have := le_min h1 hq1; have := le_min h2 hq2; omega
                    exact le_trans hle (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
                  · have hq1 : a1 ≤ (m + d1) / 3 := by omega
                    have hq2 : a2 ≤ (m + d2) / 3 := by omega
                    have hq3 : a3 ≤ (m + d3) / 3 := by omega
                    exact le_trans (Nat.add_le_add (Nat.add_le_add hq1 hq2) hq3)
                      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
lemma r3ec_lin (m d1 d2 d3 w1 w2 w3 : ℕ)
    (h1 : 2 * w1 ≤ m + d1 + 4) (h2 : 2 * w2 ≤ m + d2 + 4) (h3 : 2 * w3 ≤ m + d3 + 4)
    (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3) :
    r3EC m d1 d2 d3 w1 w2 w3 ≤ max ((16 * m + 6 * d3 + 5 * (d1 + d2)) / 15 + 2) (m + d1 + d2 + d3 + 6) := by
  unfold r3EC; dsimp only
  apply max_le
  · apply max_le
    · apply max_le
      · refine le_trans ?_ (le_max_right _ _); have := min_le_right w2 ((m + d1 + 4 * d2 + 7) / 4); have := min_le_right w3 ((m + d1 + 4 * d3 + 7) / 4); omega
      · refine le_trans ?_ (le_max_right _ _); have := min_le_right w1 ((m + d2 + 4 * d1 + 7) / 4); have := min_le_right w3 ((m + d2 + 4 * d3 + 7) / 4); omega
    · apply max_le
      · refine le_trans ?_ (le_max_right _ _); have := min_le_right w1 ((m + d3 + 4 * d1 + 7) / 4); have := min_le_right w2 ((m + d3 + 4 * d2 + 7) / 4); omega
      · refine le_trans ?_ (le_max_right _ _); have := min_le_right w1 ((3 * (m + d1)) / 7); have := min_le_right w2 ((2 * m + 2 * d1 + 7 * d2 + 13) / 7); have := min_le_right w3 ((2 * m + 2 * d1 + 7 * d3 + 13) / 7); omega
  · apply max_le
    · apply max_le
      · refine le_trans ?_ (le_max_right _ _); have := min_le_right w2 ((3 * (m + d2)) / 7); have := min_le_right w1 ((2 * m + 2 * d2 + 7 * d1 + 13) / 7); have := min_le_right w3 ((2 * m + 2 * d2 + 7 * d3 + 13) / 7); omega
      · refine le_trans ?_ (le_max_right _ _); have := min_le_right w3 ((3 * (m + d3)) / 7); have := min_le_right w1 ((2 * m + 2 * d3 + 7 * d1 + 13) / 7); have := min_le_right w2 ((2 * m + 2 * d3 + 7 * d2 + 13) / 7); omega
    · apply max_le
      · apply max_le
        · refine le_trans ?_ (le_max_left _ _); have := min_le_right w1 ((2 * (m + d1)) / 5); have := min_le_right w2 ((m + d2) / 3); have := min_le_right w3 ((m + d3) / 3); omega
        · refine le_trans ?_ (le_max_left _ _); have := min_le_right w2 ((2 * (m + d2)) / 5); have := min_le_right w1 ((m + d1) / 3); have := min_le_right w3 ((m + d3) / 3); omega
      · apply max_le
        · refine le_trans ?_ (le_max_left _ _); have := min_le_right w3 ((2 * (m + d3)) / 5); have := min_le_right w1 ((m + d1) / 3); have := min_le_right w2 ((m + d2) / 3); omega
        · refine le_trans ?_ (le_max_left _ _); omega
lemma r3l_a (m d1 d2 d3 w1 w2 w3 w_cap w_D c0 eC1 eC2 eC3 e12 e13 e23 cr1 cr2 cr3 eR : ℕ)
    (hm : 200 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_lo : 2 ≤ d2) (hd2_8 : d2 ≤ 8)
    (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3) (hd3_8 : d3 ≤ 8)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + cr1 + cr2 + cr3 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (heC3 : 2 * eC3 ≤ 4 * (m + d3) + (m - 2 - d3) * (m + d3))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (he13 : e13 ≤ (m + d3) * w1 + 3 * (m + d1 + (m + d3)))
    (he23 : e23 ≤ (m + d3) * w2 + 3 * (m + d2 + (m + d3)))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (h5w2 : 5 * w2 ≤ 2 * (m + d2) + 10) (h2w3 : 2 * w3 ≤ m + d3 + 4)
    (hpen : 2 * w_cap + 6 * (w1 + w2 + w3 - w_cap) + 24 * (w_D - w_cap) ≤ 9 * m + 11 * (d1 + d2) + 15 * d3 + 84)
    (hc0 : 255 * c0 ≤ 287 * m + 102 * d3 + 85 * (d1 + d2) + 510 ∨
      17 * c0 ≤ 18 * m + 17 * (d1 + d2 + d3) + 102 ∨
      12 * c0 ≤ 13 * m + 4 * (d1 + d2 + d3)) :
    (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3) - 2) * c0 +
      1 * (2 * w_cap + 6 * (w1 + w2 + w3 - w_cap) + 24 * (w_D - w_cap)) <
      1 * (eR + (cr1 + cr2 + cr3)) := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have h13 : 2 * e13 ≤ (m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h2w1
    have : 2 * ((m + d3) * w1) = (m + d3) * (2 * w1) := by ring
    omega
  have h23 : 5 * e23 ≤ (m + d3) * (2 * (m + d2) + 10) + 15 * (m + d2 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h5w2
    have : 5 * ((m + d3) * w2) = (m + d3) * (5 * w2) := by ring
    omega
  have hsum : m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3) - 2 = 2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3 := by omega
  rw [hsum, one_mul, one_mul]
  suffices h : (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0 + (9 * m + 11 * (d1 + d2) + 15 * d3 + 84) <
      eR + (cr1 + cr2 + cr3) by omega
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := (by omega); have hz_d3 : d3 ≤ m - 2 := (by omega)
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := (by omega)
  have hz_2m5 : 5 ≤ 2 * m := (by omega); have hz_2m51 : 2 * d1 ≤ 2 * m - 5 := (by omega)
  have hz_2m52 : 2 * d2 ≤ 2 * m - 5 - 2 * d1 := (by omega); have hz_2m53 : 2 * d3 ≤ 2 * m - 5 - 2 * d1 - 2 * d2 := (by omega)
  rcases hc0 with hcA | hcB | hcC
  · have hmul : 255 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) ≤
        (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (287 * m + 102 * d3 + 85 * (d1 + d2) + 510) := by
      have := Nat.mul_le_mul_left (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) hcA
      have : 255 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) = (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (255 * c0) := by ring
      omega
    zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_2m5, hz_2m51, hz_2m52, hz_2m53] at hB heC1 heC2 heC3 h12 h13 h23 hmul hm hd1_lo hd1_3 hd2_lo hd2_8 hd12 hd23 hd3_8 ⊢
    by_contra hge
    have hpoly : 850 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
        1275 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
          (4 * (m + d3) + (m - 2 - d3) * (m + d3)) +
          ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
          ((m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3)))) +
        510 * ((m + d3) * (2 * (m + d2) + 10) + 15 * (m + d2 + (m + d3))) +
        10 * (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (287 * m + 102 * d3 + 85 * (d1 + d2) + 510) +
        2550 * (9 * m + 11 * (d1 + d2) + 15 * d3 + 84) := by
      linarith only [hB, heC1, heC2, heC3, h12, h13, h23, hmul, hge]
    have hq1 : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _; have hq2 : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _; have hq3 : 0 ≤ (d3 : ℤ) * d3 := mul_self_nonneg _
    have hq12 : 0 ≤ (d1 : ℤ) * d2 := mul_nonneg (by omega) (by omega); have hq13 : 0 ≤ (d1 : ℤ) * d3 := mul_nonneg (by omega) (by omega); have hq23 : 0 ≤ (d2 : ℤ) * d3 := mul_nonneg (by omega) (by omega)
    have hm1 : 0 ≤ ((d1 : ℤ) - 1) * ((m : ℤ) - 200) := mul_nonneg (by omega) (by omega)
    have hm2 : 0 ≤ ((d2 : ℤ) - 2) * ((m : ℤ) - 200) := mul_nonneg (by omega) (by omega)
    have hm3 : 0 ≤ ((d3 : ℤ) - 2) * ((m : ℤ) - 200) := mul_nonneg (by omega) (by omega)
    have hms : 0 ≤ ((m : ℤ) - 200) * ((m : ℤ) - 200) := mul_self_nonneg _
    linarith only [hpoly, hm, hd1_lo, hd1_3, hd2_lo, hd2_8, hd12, hd23, hd3_8, hq1, hq2, hq3, hq12, hq13, hq23, hm1, hm2, hm3, hms]
  · have hmul : 17 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) ≤
        (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (18 * m + 17 * (d1 + d2 + d3) + 102) := by
      have := Nat.mul_le_mul_left (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) hcB
      have : 17 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) = (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (17 * c0) := by ring
      omega
    zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_2m5, hz_2m51, hz_2m52, hz_2m53] at hB heC1 heC2 heC3 h12 h13 h23 hmul hm hd1_lo hd1_3 hd2_lo hd2_8 hd12 hd23 hd3_8 ⊢
    by_contra hge
    have hpoly : 170 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
        255 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
          (4 * (m + d3) + (m - 2 - d3) * (m + d3)) +
          ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
          ((m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3)))) +
        102 * ((m + d3) * (2 * (m + d2) + 10) + 15 * (m + d2 + (m + d3))) +
        30 * (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (18 * m + 17 * (d1 + d2 + d3) + 102) +
        510 * (9 * m + 11 * (d1 + d2) + 15 * d3 + 84) := by
      linarith only [hB, heC1, heC2, heC3, h12, h13, h23, hmul, hge]
    have hq1 : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _; have hq2 : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _; have hq3 : 0 ≤ (d3 : ℤ) * d3 := mul_self_nonneg _
    have hq12 : 0 ≤ (d1 : ℤ) * d2 := mul_nonneg (by omega) (by omega); have hq13 : 0 ≤ (d1 : ℤ) * d3 := mul_nonneg (by omega) (by omega); have hq23 : 0 ≤ (d2 : ℤ) * d3 := mul_nonneg (by omega) (by omega)
    have hm1 : 0 ≤ (3 - (d1 : ℤ)) * m := mul_nonneg (by omega) (by omega)
    have hm2 : 0 ≤ (8 - (d2 : ℤ)) * m := mul_nonneg (by omega) (by omega)
    have hm3 : 0 ≤ (8 - (d3 : ℤ)) * m := mul_nonneg (by omega) (by omega)
    have hms : 0 ≤ ((m : ℤ) - 200) * ((m : ℤ) - 200) := mul_self_nonneg _
    linarith only [hpoly, hm, hd1_lo, hd1_3, hd2_lo, hd2_8, hd12, hd23, hd3_8, hq1, hq2, hq3, hq12, hq13, hq23, hm1, hm2, hm3, hms]
  · have hmul : 12 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) ≤
        (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (13 * m + 4 * (d1 + d2 + d3)) := by
      have := Nat.mul_le_mul_left (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) hcC
      have : 12 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) = (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (12 * c0) := by ring
      omega
    zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_2m5, hz_2m51, hz_2m52, hz_2m53] at hB heC1 heC2 heC3 h12 h13 h23 hmul hm hd1_lo hd1_3 hd2_lo hd2_8 hd12 hd23 hd3_8 ⊢
    by_contra hge
    have hpoly : 40 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
        60 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
          (4 * (m + d3) + (m - 2 - d3) * (m + d3)) +
          ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
          ((m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3)))) +
        24 * ((m + d3) * (2 * (m + d2) + 10) + 15 * (m + d2 + (m + d3))) +
        10 * (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (13 * m + 4 * (d1 + d2 + d3)) +
        120 * (9 * m + 11 * (d1 + d2) + 15 * d3 + 84) := by
      linarith only [hB, heC1, heC2, heC3, h12, h13, h23, hmul, hge]
    have hq1 : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _; have hq2 : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _; have hq3 : 0 ≤ (d3 : ℤ) * d3 := mul_self_nonneg _
    have hq12 : 0 ≤ (d1 : ℤ) * d2 := mul_nonneg (by omega) (by omega); have hq13 : 0 ≤ (d1 : ℤ) * d3 := mul_nonneg (by omega) (by omega); have hq23 : 0 ≤ (d2 : ℤ) * d3 := mul_nonneg (by omega) (by omega)
    have hm1 : 0 ≤ ((d1 : ℤ) - 1) * ((m : ℤ) - 200) := mul_nonneg (by omega) (by omega)
    have hm2 : 0 ≤ ((d2 : ℤ) - 2) * ((m : ℤ) - 200) := mul_nonneg (by omega) (by omega)
    have hm3 : 0 ≤ ((d3 : ℤ) - 2) * ((m : ℤ) - 200) := mul_nonneg (by omega) (by omega)
    have hms : 0 ≤ ((m : ℤ) - 200) * ((m : ℤ) - 200) := mul_self_nonneg _
    linarith only [hpoly, hm, hd1_lo, hd1_3, hd2_lo, hd2_8, hd12, hd23, hd3_8, hq1, hq2, hq3, hq12, hq13, hq23, hm1, hm2, hm3, hms]
lemma r3l_s1 (m d1 d2 d3 w1M w2M w3M c0 : ℕ)
    (hm_lo : 220 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_lo : 2 ≤ d2) (hd2_8 : d2 ≤ 8)
    (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3) (hd3_8 : d3 ≤ 8)
    (hA0_ge : ((m + d1) + (m + d2) + (m + d3)) / 3 + m / 12 ≤ c0) :
    11 * m / 50 - 31 ≤ c0 - 1 * (min w1M (wBH (m + d1) d1 (m / 17 / 1 - 1)) +
      min w2M (wBH (m + d2) d2 ((m / 17 - 1) / 1 - 1)) +
      min w3M (wBH (m + d3) d3 ((m / 17 - 2 * 1) / 1 - 1))) - (0 + 3 * 1) := by
  simp only [Nat.div_one]
  have hc0 := hA0_lb m d1 d2 d3 c0 hA0_ge; clear hA0_ge
  have hm17 : 12 ≤ m / 17 := by omega
  have h1a : 2 * d1 + 3 ≤ m / 17 - 1 := by omega
  have h1b : m / 17 - 1 + 3 ≤ m + d1 := by omega
  have hq2 : (m + d2) / (m / 17 - 1 - 1 - 1) ≤ 27 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < m / 17 - 1 - 1 - 1)).mpr (by omega))
  have hq3 : (m + d3) / (m / 17 - 2 * 1 - 1 - 1) ≤ 31 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < m / 17 - 2 * 1 - 1 - 1)).mpr (by omega))
  have h1 : min w1M (wBH (m + d1) d1 (m / 17 - 1)) ≤ ((m + d1) + 5 - (m / 17 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd1_lo h1a h1b)
  have h2 : min w2M (wBH (m + d2) d2 (m / 17 - 1 - 1)) ≤ ((m + d2) - (m / 17 - 1 - 1) + 2 + (m + d2) / (m / 17 - 1 - 1 - 1)) / 3 :=
    le_trans (min_le_right _ _) (wBH_le_b1 _ _ _)
  have h3 : min w3M (wBH (m + d3) d3 (m / 17 - 2 * 1 - 1)) ≤ ((m + d3) - (m / 17 - 2 * 1 - 1) + 2 + (m + d3) / (m / 17 - 2 * 1 - 1 - 1)) / 3 :=
    le_trans (min_le_right _ _) (wBH_le_b1 _ _ _)
  have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  rw [one_mul]; refine le_trans ?_ (Nat.sub_le_sub_right (Nat.sub_le_sub_left hsum c0) _); clear h1 h2 h3 hsum
  set q1 := ((m + d1) + 5 - (m / 17 - 1)) / 4; have hq1 : 4 * q1 ≤ (m + d1) + 5 - (m / 17 - 1) := Nat.mul_div_le _ _
  set q2' := ((m + d2) - (m / 17 - 1 - 1) + 2 + (m + d2) / (m / 17 - 1 - 1 - 1)) / 3
  have hq2' : 3 * q2' ≤ (m + d2) - (m / 17 - 1 - 1) + 2 + 27 := le_trans (Nat.mul_div_le _ _) (by omega)
  set q3' := ((m + d3) - (m / 17 - 2 * 1 - 1) + 2 + (m + d3) / (m / 17 - 2 * 1 - 1 - 1)) / 3
  have hq3' : 3 * q3' ≤ (m + d3) - (m / 17 - 2 * 1 - 1) + 2 + 31 := le_trans (Nat.mul_div_le _ _) (by omega)
  clear_value q1 q2' q3'; clear hq2 hq3; omega
lemma r3l_s2 (m d1 d2 d3 w1M w2M w3M c0 : ℕ)
    (hm_lo : 220 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_lo : 2 ≤ d2) (hd2_8 : d2 ≤ 8)
    (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3) (hd3_8 : d3 ≤ 8)
    (hA0_ge : ((m + d1) + (m + d2) + (m + d3)) / 3 + m / 12 ≤ c0) :
    9 * m / 25 - 53 ≤ c0 - 1 * (min w1M (wBH (m + d1) d1 ((11 * m / 50 - 31) / 1 - 1)) +
      min w2M (wBH (m + d2) d2 ((11 * m / 50 - 31 - 1) / 1 - 1)) +
      min w3M (wBH (m + d3) d3 ((11 * m / 50 - 31 - 2 * 1) / 1 - 1))) - (0 + 3 * 1 + 3 * 1) := by
  simp only [Nat.div_one]
  have hc0 := hA0_lb m d1 d2 d3 c0 hA0_ge; clear hA0_ge
  set u1 := 11 * m / 50 - 31
  have hu1_lo : 17 ≤ u1 := by omega
  have h1a : 2 * d1 + 3 ≤ u1 - 1 := by omega
  have h1b : u1 - 1 + 3 ≤ m + d1 := by omega
  have hq2 : (m + d2) / (u1 - 1 - 1 - 1) ≤ 17 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < u1 - 1 - 1 - 1)).mpr (by omega))
  have hq3 : (m + d3) / (u1 - 2 * 1 - 1 - 1) ≤ 19 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < u1 - 2 * 1 - 1 - 1)).mpr (by omega))
  have h1 : min w1M (wBH (m + d1) d1 (u1 - 1)) ≤ ((m + d1) + 5 - (u1 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd1_lo h1a h1b)
  have h2 : min w2M (wBH (m + d2) d2 (u1 - 1 - 1)) ≤ ((m + d2) - (u1 - 1 - 1) + 2 + (m + d2) / (u1 - 1 - 1 - 1)) / 3 :=
    le_trans (min_le_right _ _) (wBH_le_b1 _ _ _)
  have h3 : min w3M (wBH (m + d3) d3 (u1 - 2 * 1 - 1)) ≤ ((m + d3) - (u1 - 2 * 1 - 1) + 2 + (m + d3) / (u1 - 2 * 1 - 1 - 1)) / 3 :=
    le_trans (min_le_right _ _) (wBH_le_b1 _ _ _)
  have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  rw [one_mul]; refine le_trans ?_ (Nat.sub_le_sub_right (Nat.sub_le_sub_left hsum c0) _); clear h1 h2 h3 hsum
  set q1 := ((m + d1) + 5 - (u1 - 1)) / 4; have hq1 : 4 * q1 ≤ (m + d1) + 5 - (u1 - 1) := Nat.mul_div_le _ _
  set q2' := ((m + d2) - (u1 - 1 - 1) + 2 + (m + d2) / (u1 - 1 - 1 - 1)) / 3
  have hq2' : 3 * q2' ≤ (m + d2) - (u1 - 1 - 1) + 2 + 17 := le_trans (Nat.mul_div_le _ _) (by omega)
  set q3' := ((m + d3) - (u1 - 2 * 1 - 1) + 2 + (m + d3) / (u1 - 2 * 1 - 1 - 1)) / 3
  have hq3' : 3 * q3' ≤ (m + d3) - (u1 - 2 * 1 - 1) + 2 + 19 := le_trans (Nat.mul_div_le _ _) (by omega)
  clear_value q1 q2' q3'; clear hq2 hq3; omega
lemma r3l_s3 (m d1 d2 d3 w1M w2M w3M c0 : ℕ)
    (hm_lo : 220 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_lo : 2 ≤ d2) (hd2_8 : d2 ≤ 8)
    (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3) (hd3_8 : d3 ≤ 8)
    (hA0_ge : ((m + d1) + (m + d2) + (m + d3)) / 3 + m / 12 ≤ c0) :
    3 * m / 5 - 57 ≤ c0 - 1 * (min w1M (wBH (m + d1) d1 ((9 * m / 25 - 53) / 1 - 1)) +
      min w2M (wBH (m + d2) d2 ((9 * m / 25 - 53 - 1) / 1 - 1)) +
      min w3M (wBH (m + d3) d3 ((9 * m / 25 - 53 - 2 * 1) / 1 - 1))) - (0 + 3 * 1 + 3 * 1 + 3 * 1) := by
  simp only [Nat.div_one]
  have hc0 := hA0_lb m d1 d2 d3 c0 hA0_ge; clear hA0_ge
  set u2 := 9 * m / 25 - 53
  have hd2_1 : 1 ≤ d2 := by omega
  have hd3_1 : 1 ≤ d3 := by omega
  have h1a : 2 * d1 + 3 ≤ u2 - 1 := by omega
  have h1b : u2 - 1 + 3 ≤ m + d1 := by omega
  have h2a : 2 * d2 + 3 ≤ u2 - 1 - 1 := by omega
  have h2b : u2 - 1 - 1 + 3 ≤ m + d2 := by omega
  have h3a : 2 * d3 + 3 ≤ u2 - 2 * 1 - 1 := by omega
  have h3b : u2 - 2 * 1 - 1 + 3 ≤ m + d3 := by omega
  have h1 : min w1M (wBH (m + d1) d1 (u2 - 1)) ≤ ((m + d1) + 5 - (u2 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd1_lo h1a h1b)
  have h2 : min w2M (wBH (m + d2) d2 (u2 - 1 - 1)) ≤ ((m + d2) + 5 - (u2 - 1 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd2_1 h2a h2b)
  have h3 : min w3M (wBH (m + d3) d3 (u2 - 2 * 1 - 1)) ≤ ((m + d3) + 5 - (u2 - 2 * 1 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd3_1 h3a h3b)
  have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  rw [one_mul]; refine le_trans ?_ (Nat.sub_le_sub_right (Nat.sub_le_sub_left hsum c0) _); clear h1 h2 h3 hsum
  set q1 := ((m + d1) + 5 - (u2 - 1)) / 4; have hq1 : 4 * q1 ≤ (m + d1) + 5 - (u2 - 1) := Nat.mul_div_le _ _
  set q2 := ((m + d2) + 5 - (u2 - 1 - 1)) / 4; have hq2 : 4 * q2 ≤ (m + d2) + 5 - (u2 - 1 - 1) := Nat.mul_div_le _ _
  set q3 := ((m + d3) + 5 - (u2 - 2 * 1 - 1)) / 4; have hq3 : 4 * q3 ≤ (m + d3) + 5 - (u2 - 2 * 1 - 1) := Nat.mul_div_le _ _
  clear_value q1 q2 q3; omega
lemma r3l_s4 (m d1 d2 d3 w1M w2M w3M c0 : ℕ)
    (hm_lo : 220 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_lo : 2 ≤ d2) (hd2_8 : d2 ≤ 8)
    (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3) (hd3_8 : d3 ≤ 8)
    (hA0_ge : ((m + d1) + (m + d2) + (m + d3)) / 3 + m / 12 ≤ c0) :
    39 * m / 50 - 62 ≤ c0 - 1 * (min w1M (wBH (m + d1) d1 ((3 * m / 5 - 57) / 1 - 1)) +
      min w2M (wBH (m + d2) d2 ((3 * m / 5 - 57 - 1) / 1 - 1)) +
      min w3M (wBH (m + d3) d3 ((3 * m / 5 - 57 - 2 * 1) / 1 - 1))) - (0 + 3 * 1 + 3 * 1 + 3 * 1 + 3 * 1) := by
  simp only [Nat.div_one]
  have hc0 := hA0_lb m d1 d2 d3 c0 hA0_ge; clear hA0_ge
  set u3 := 3 * m / 5 - 57
  have hd2_1 : 1 ≤ d2 := by omega
  have hd3_1 : 1 ≤ d3 := by omega
  have h1a : 2 * d1 + 3 ≤ u3 - 1 := by omega
  have h1b : u3 - 1 + 3 ≤ m + d1 := by omega
  have h2a : 2 * d2 + 3 ≤ u3 - 1 - 1 := by omega
  have h2b : u3 - 1 - 1 + 3 ≤ m + d2 := by omega
  have h3a : 2 * d3 + 3 ≤ u3 - 2 * 1 - 1 := by omega
  have h3b : u3 - 2 * 1 - 1 + 3 ≤ m + d3 := by omega
  have h1 : min w1M (wBH (m + d1) d1 (u3 - 1)) ≤ ((m + d1) + 5 - (u3 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd1_lo h1a h1b)
  have h2 : min w2M (wBH (m + d2) d2 (u3 - 1 - 1)) ≤ ((m + d2) + 5 - (u3 - 1 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd2_1 h2a h2b)
  have h3 : min w3M (wBH (m + d3) d3 (u3 - 2 * 1 - 1)) ≤ ((m + d3) + 5 - (u3 - 2 * 1 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd3_1 h3a h3b)
  have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  rw [one_mul]; refine le_trans ?_ (Nat.sub_le_sub_right (Nat.sub_le_sub_left hsum c0) _); clear h1 h2 h3 hsum
  set q1 := ((m + d1) + 5 - (u3 - 1)) / 4; have hq1 : 4 * q1 ≤ (m + d1) + 5 - (u3 - 1) := Nat.mul_div_le _ _
  set q2 := ((m + d2) + 5 - (u3 - 1 - 1)) / 4; have hq2 : 4 * q2 ≤ (m + d2) + 5 - (u3 - 1 - 1) := Nat.mul_div_le _ _
  set q3 := ((m + d3) + 5 - (u3 - 2 * 1 - 1)) / 4; have hq3 : 4 * q3 ≤ (m + d3) + 5 - (u3 - 2 * 1 - 1) := Nat.mul_div_le _ _
  clear_value q1 q2 q3; omega
lemma r3l_s5 (m d1 d2 d3 w1M w2M w3M c0 : ℕ)
    (hm_lo : 220 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_lo : 2 ≤ d2) (hd2_8 : d2 ≤ 8)
    (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3) (hd3_8 : d3 ≤ 8)
    (hA0_ge : ((m + d1) + (m + d2) + (m + d3)) / 3 + m / 12 ≤ c0) :
    9 * m / 10 - 66 ≤ c0 - 1 * (min w1M (wBH (m + d1) d1 ((39 * m / 50 - 62) / 1 - 1)) +
      min w2M (wBH (m + d2) d2 ((39 * m / 50 - 62 - 1) / 1 - 1)) +
      min w3M (wBH (m + d3) d3 ((39 * m / 50 - 62 - 2 * 1) / 1 - 1))) - (0 + 3 * 1 + 3 * 1 + 3 * 1 + 3 * 1 + 3 * 1) := by
  simp only [Nat.div_one]
  have hc0 := hA0_lb m d1 d2 d3 c0 hA0_ge; clear hA0_ge
  set u4 := 39 * m / 50 - 62
  have hd2_1 : 1 ≤ d2 := by omega
  have hd3_1 : 1 ≤ d3 := by omega
  have h1a : 2 * d1 + 3 ≤ u4 - 1 := by omega
  have h1b : u4 - 1 + 3 ≤ m + d1 := by omega
  have h2a : 2 * d2 + 3 ≤ u4 - 1 - 1 := by omega
  have h2b : u4 - 1 - 1 + 3 ≤ m + d2 := by omega
  have h3a : 2 * d3 + 3 ≤ u4 - 2 * 1 - 1 := by omega
  have h3b : u4 - 2 * 1 - 1 + 3 ≤ m + d3 := by omega
  have h1 : min w1M (wBH (m + d1) d1 (u4 - 1)) ≤ ((m + d1) + 5 - (u4 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd1_lo h1a h1b)
  have h2 : min w2M (wBH (m + d2) d2 (u4 - 1 - 1)) ≤ ((m + d2) + 5 - (u4 - 1 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd2_1 h2a h2b)
  have h3 : min w3M (wBH (m + d3) d3 (u4 - 2 * 1 - 1)) ≤ ((m + d3) + 5 - (u4 - 2 * 1 - 1)) / 4 :=
    le_trans (min_le_right _ _) (wBH_le_h33 _ _ _ hd3_1 h3a h3b)
  have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  rw [one_mul]; refine le_trans ?_ (Nat.sub_le_sub_right (Nat.sub_le_sub_left hsum c0) _); clear h1 h2 h3 hsum
  set q1 := ((m + d1) + 5 - (u4 - 1)) / 4; have hq1 : 4 * q1 ≤ (m + d1) + 5 - (u4 - 1) := Nat.mul_div_le _ _
  set q2 := ((m + d2) + 5 - (u4 - 1 - 1)) / 4; have hq2 : 4 * q2 ≤ (m + d2) + 5 - (u4 - 1 - 1) := Nat.mul_div_le _ _
  set q3 := ((m + d3) + 5 - (u4 - 2 * 1 - 1)) / 4; have hq3 : 4 * q3 ≤ (m + d3) + 5 - (u4 - 2 * 1 - 1) := Nat.mul_div_le _ _
  clear_value q1 q2 q3; omega
set_option maxHeartbeats 400000 in
lemma r3l_4r {m d1 d2 d3 w_cap w1M w2M w3M c0 : ℕ}
    (hm_lo : 220 ≤ m) (hm_hi : m ≤ 554) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3)
    (hd2_lo : 2 ≤ d2) (hd2_8 : d2 ≤ 8) (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3) (hd3_8 : d3 ≤ 8)
    (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T)
    (hBG : BG_T) (hJVZ : JV_T)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m d1) (C2 : CObj B m d2) (C3 : CObj B m d3)
    {R : SG (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3))}
    (f : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft) (hfAdj : ∀ u v, R.Adj u v → B.Adj (f u) (f v))
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v)) (hfD3 : ∀ v, ¬ inC C3 (f v))
    (hM1v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 → ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = f v}))
    (hM2v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d2 → ¬ (cG (2 * k') ⊑ B.induce {z | inC C2 z ∨ z = f v}))
    (hM3v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d3 → ¬ (cG (2 * k') ⊑ B.induce {z | inC C3 z ∨ z = f v}))
    (hw1_all : letI : NeZero (m + d1) := ⟨by omega⟩; ∀ v, (attS C1 (f v)).card ≤ w1M)
    (hw2_all : letI : NeZero (m + d2) := ⟨by omega⟩; ∀ v, (attS C2 (f v)).card ≤ w2M)
    (hw3_all : letI : NeZero (m + d3) := ⟨by omega⟩; ∀ v, (attS C3 (f v)).card ≤ w3M)
    (hu0_ge : m / 17 ≤ c0 - w_cap) (hA0_ge : ((m + d1) + (m + d2) + (m + d3)) / 3 + m / 12 ≤ c0)
    (hphi0 : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
      p2L (univ : Finset (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)))
        (fun v => c0 - 1 * min ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap) <
        1 * bipE R univ) : False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
  let aR := m - 1 - d1 - d2 - d3; let bR := m - 2 - d1 - d2 - d3
  have hm5 : 5 ≤ m := by omega
  have hm10 : 10 ≤ m := by omega
  have hd2_1 : 1 ≤ d2 := by omega
  have hd3_1 : 1 ≤ d3 := by omega
  have hcard_u : 3 ≤ (univ : Finset (Fin aR ⊕ Fin bR)).card := by simp [aR, bR]; omega
  have hu0_6 : 6 * 1 ≤ m / 17 := by omega
  have hu1_6 : 6 * 1 ≤ 11 * m / 50 - 31 := by omega
  have hu2_6 : 6 * 1 ≤ 9 * m / 25 - 53 := by omega
  have hu3_6 : 6 * 1 ≤ 3 * m / 5 - 57 := by omega
  have hu4_6 : 6 * 1 ≤ 39 * m / 50 - 62 := by omega
  have hu5_2 : 2 * 1 ≤ 9 * m / 10 - 66 := by omega
  have hvz_d : 1 * ((m + 3) / 2 - 1) ≤ 9 * m / 10 - 66 := by omega
  have hvz_q : 1 * min (m - 1) (max aR bR) * max aR bR ≤ (9 * m / 10 - 66) * (min (m - 1) (max aR bR) + max aR bR - 2) := by
    have hmin_eq : min (m - 1) (max aR bR) = aR := by dsimp only [aR, bR]; omega
    have hmax_eq : max aR bR = aR := by dsimp only [aR, bR]; omega
    rw [hmin_eq, hmax_eq, one_mul]
    set u5 := 9 * m / 10 - 66
    have hu5 : 9 * m ≤ 10 * u5 + 669 := by omega
    have haR_le : aR ≤ m - 6 := by dsimp only [aR]; omega
    have haR_ge : 150 ≤ aR := by dsimp only [aR]; omega
    have h2a : 2 ≤ aR + aR := by dsimp only [aR]; omega
    have h6m : 6 ≤ m := by omega
    zify [h2a, h6m] at haR_le haR_ge hm_lo hu5 ⊢
    have hsq : 0 ≤ ((aR : ℤ) - 150) * (2 * u5 - aR) := mul_nonneg (by omega) (by omega)
    linarith only [haR_le, haR_ge, hm_lo, hu5, hsq]
  obtain ⟨K0, _, h0_4, h0_c, h0_2c, h0_3c, h0p, h0d⟩ :=
    reex (le_refl 1) (by omega : 2 * 1 ≤ m / 17) hT2 hRb univ
      (fun v => c0 - 1 * min ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap)
      hcard_u
      (fun v _ => by have := min_le_right ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap; omega) hphi0
  have h0u : ∀ v ∈ K0, m / 17 ≤ c0 - 1 * min ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap - 0 :=
    fun v _ => by have := min_le_right ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap; omega
  obtain ⟨K1, h1_4, _, _, _, h1_c, h1_2c, h1_3c, h1u, h1p, h1d⟩ :=
    r3_1rD (u_next := 11 * m / 50 - 31) hm10 hd1_lo hd2_1 hd3_1 (le_refl 1) hu0_6 (by omega)
      hBG hKn hFE hT2 hBp hN2m C1 C2 C3 hRb hRf f hfS hfAdj
      hfD1 hfD2 hfD3 hM1v hM2v hM3v K0 h0_4
      (fun v _ => hw1_all v) (fun v _ => hw2_all v) (fun v _ => hw3_all v)
      h0_c h0_2c h0_3c h0u (by simpa using h0p) h0d
      (r3l_s1 m d1 d2 d3 w1M w2M w3M c0 hm_lo hd1_lo hd1_3 hd2_lo hd2_8 hd12 hd23 hd3_8 hA0_ge)
  obtain ⟨K2, h2_4, _, _, _, h2_c, h2_2c, h2_3c, h2u, h2p, h2d⟩ :=
    r3_1rD (u_next := 9 * m / 25 - 53) hm10 hd1_lo hd2_1 hd3_1 (le_refl 1) hu1_6 (by omega)
      hBG hKn hFE hT2 hBp hN2m C1 C2 C3 hRb hRf f hfS hfAdj
      hfD1 hfD2 hfD3 hM1v hM2v hM3v K1 h1_4
      (fun v _ => hw1_all v) (fun v _ => hw2_all v) (fun v _ => hw3_all v)
      h1_c h1_2c h1_3c h1u h1p h1d
      (r3l_s2 m d1 d2 d3 w1M w2M w3M c0 hm_lo hd1_lo hd1_3 hd2_lo hd2_8 hd12 hd23 hd3_8 hA0_ge)
  obtain ⟨K3, h3_4, _, _, _, h3_c, h3_2c, h3_3c, h3u, h3p, h3d⟩ :=
    r3_1rD (u_next := 3 * m / 5 - 57) hm10 hd1_lo hd2_1 hd3_1 (le_refl 1) hu2_6 (by omega)
      hBG hKn hFE hT2 hBp hN2m C1 C2 C3 hRb hRf f hfS hfAdj
      hfD1 hfD2 hfD3 hM1v hM2v hM3v K2 h2_4
      (fun v _ => hw1_all v) (fun v _ => hw2_all v) (fun v _ => hw3_all v)
      h2_c h2_2c h2_3c h2u h2p h2d
      (r3l_s3 m d1 d2 d3 w1M w2M w3M c0 hm_lo hd1_lo hd1_3 hd2_lo hd2_8 hd12 hd23 hd3_8 hA0_ge)
  obtain ⟨K4, hK4_4, _, _, _, hK4_c, hK4_2c, hK4_3c, hK4_um, hK4_phi, hK4_deg⟩ :=
    r3_1rD (u_next := 39 * m / 50 - 62) hm10 hd1_lo hd2_1 hd3_1 (le_refl 1) hu3_6 (by omega)
      hBG hKn hFE hT2 hBp hN2m C1 C2 C3 hRb hRf f hfS hfAdj
      hfD1 hfD2 hfD3 hM1v hM2v hM3v K3 h3_4
      (fun v _ => hw1_all v) (fun v _ => hw2_all v) (fun v _ => hw3_all v)
      h3_c h3_2c h3_3c h3u h3p h3d
      (r3l_s4 m d1 d2 d3 w1M w2M w3M c0 hm_lo hd1_lo hd1_3 hd2_lo hd2_8 hd12 hd23 hd3_8 hA0_ge)
  obtain ⟨K5, hK5_4, _, _, _, hK5_c, hK5_2c, _, hK5_um, hK5_phi, hK5_deg⟩ :=
    r3_1rD (u_next := 9 * m / 10 - 66) hm10 hd1_lo hd2_1 hd3_1 (le_refl 1) hu4_6 hu5_2
      hBG hKn hFE hT2 hBp hN2m C1 C2 C3 hRb hRf f hfS hfAdj
      hfD1 hfD2 hfD3 hM1v hM2v hM3v K4 hK4_4
      (fun v _ => hw1_all v) (fun v _ => hw2_all v) (fun v _ => hw3_all v)
      hK4_c hK4_2c hK4_3c hK4_um hK4_phi hK4_deg
      (r3l_s5 m d1 d2 d3 w1M w2M w3M c0 hm_lo hd1_lo hd1_3 hd2_lo hd2_8 hd12 hd23 hd3_8 hA0_ge)
  exact cc_vz hm5 (le_refl 1) hJVZ hRb hRf K5 _ hK5_4 hK5_c hK5_2c
    hK5_um hK5_phi hK5_deg hvz_d hvz_q
def ePairB (La da wa Lb db : ℕ) : ℕ :=
  if da = 1 ∧ db = 1 then
    if La % 4 = 0 then (La * La) / 2
    else if La % 2 = 1 then ((La - 1) * (La - 1)) / 2
    else ((La - 2) * (La - 2)) / 2
  else Lb * wa + 3 * (La + Lb)
def nMin (a b : ℕ) : ℕ := a - (a - b)
def nMax (a b : ℕ) : ℕ := a + (b - a)
lemma nMin_eq (a b : ℕ) : nMin a b = min a b := by unfold nMin; omega
lemma nMax_eq (a b : ℕ) : nMax a b = max a b := by unfold nMax; omega
def wBHFast (L d k : ℕ) : ℕ :=
  let b1 := (L - k + 2 + L / (k - 1)) / 3
  cond (Nat.ble (k + 1) L)
    (cond (Nat.ble (2 * d + 3) k) (nMin b1 ((L + 2 * d + 3 - k) / (d + 3)))
      (cond (Nat.ble (d + 2) k) (nMin b1 ((2 * L) / (k + 3))) b1))
    b1
lemma wBHFast_eq (L d k : ℕ) : wBHFast L d k = wBH L d k := by
  unfold wBHFast wBH
  simp only [cond_eq_ite, nMin_eq, Nat.ble_eq, Nat.lt_iff_add_one_le]
def r3ECFast (m d1 d2 d3 w1 w2 w3 : ℕ) : ℕ :=
  let L1 := m + d1; let L2 := m + d2; let L3 := m + d3
  let bandA (wi di wj dj wk dk : ℕ) :=
    wi + nMin wj ((m + di + 4 * dj + 7) / 4) + nMin wk ((m + di + 4 * dk + 7) / 4)
  let bandB (wi Li di wj dj wk dk : ℕ) :=
    nMin wi ((3 * Li) / 7) + nMin wj ((2 * m + 2 * di + 7 * dj + 13) / 7) + nMin wk ((2 * m + 2 * di + 7 * dk + 13) / 7)
  let bandD (wi Li wj Lj wk Lk : ℕ) :=
    nMin wi ((2 * Li) / 5) + nMin wj (Lj / 3) + nMin wk (Lk / 3)
  nMax (bandA w1 d1 w2 d2 w3 d3)
    (nMax (bandA w2 d2 w1 d1 w3 d3)
      (nMax (bandA w3 d3 w1 d1 w2 d2)
        (nMax (bandB w1 L1 d1 w2 d2 w3 d3)
          (nMax (bandB w2 L2 d2 w1 d1 w3 d3)
            (nMax (bandB w3 L3 d3 w1 d1 w2 d2)
              (nMax (bandD w1 L1 w2 L2 w3 L3)
                (nMax (bandD w2 L2 w1 L1 w3 L3)
                  (nMax (bandD w3 L3 w1 L1 w2 L2) (L1 / 3 + L2 / 3 + L3 / 3)))))))))
lemma r3ECFast_eq (m d1 d2 d3 w1 w2 w3 : ℕ) :
    r3ECFast m d1 d2 d3 w1 w2 w3 = r3EC m d1 d2 d3 w1 w2 w3 := by
  unfold r3ECFast r3EC
  simp only [nMin_eq, nMax_eq, max_assoc]
def ePairBFast (La da wa Lb db : ℕ) : ℕ :=
  cond (Nat.beq da 1 && Nat.beq db 1)
    (cond (Nat.beq (La % 4) 0) ((La * La) / 2)
      (cond (Nat.beq (La % 2) 1) (((La - 1) * (La - 1)) / 2) (((La - 2) * (La - 2)) / 2)))
    (Lb * wa + 3 * (La + Lb))
lemma ePairBFast_eq (La da wa Lb db : ℕ) : ePairBFast La da wa Lb db = ePairB La da wa Lb db := by
  unfold ePairBFast ePairB
  simp only [cond_eq_ite, Bool.and_eq_true, Nat.beq_eq]
def chkLoF (m d1 d2 d3 : ℕ) : Bool :=
  let L1 := m + d1; let L2 := m + d2; let L3 := m + d3
  let w1 := 2 * (L1 / (d1 + 3)) + nMin 2 (L1 % (d1 + 3))
  let w2 := 2 * (L2 / (d2 + 3)) + nMin 2 (L2 % (d2 + 3))
  let w3 := 2 * (L3 / (d3 + 3)) + nMin 2 (L3 % (d3 + 3))
  let wD0 := nMax (w1 + L2 / 3 + L3 / 3) (nMax (L1 / 3 + w2 + L3 / 3) (L1 / 3 + L2 / 3 + w3))
  let wD := nMin (w1 + w2 + w3) wD0
  let wCap := nMin wD (r3ECFast m d1 d2 d3 w1 w2 w3)
  let eC1 := (4 * L1 + (m - 2 - d1) * L1) / 2
  let eC2 := (4 * L2 + (m - 2 - d2) * L2) / 2
  let eC3 := (4 * L3 + (m - 2 - d3) * L3) / 2
  let e12 := ePairBFast L1 d1 w1 L2 d2
  let e13 := ePairBFast L1 d1 w1 L3 d3
  let e23 := ePairBFast L2 d2 w2 L3 d3
  let aR := m - 1 - d1 - d2 - d3
  let bR := m - 2 - d1 - d2 - d3
  let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let e_sub := eC1 + eC2 + eC3 + e12 + e13 + e23
  let pen := 6 * (w1 + w2 + w3) + 24 * wD - 28 * wCap
  let C := (100 * (E_tot - e_sub - pen) - 1) / (aR + bR - 2)
  let t0 := cond (Nat.beq d3 1) (m / 12) (cond (Nat.beq d2 1 && Nat.ble d3 3) (m / 28) (cond (Nat.beq d2 1 && Nat.beq d3 4) (m / 20) (m / 17)))
  let t1 := cond (Nat.beq d3 1) (m / 7) (cond (Nat.beq d2 1 && Nat.ble d3 3) (m / 17) (cond (Nat.beq d2 1 && Nat.beq d3 4) (m / 10) (m / 5)))
  let t2 := m / 3 - 5
  let w1_0 := nMin w1 (wBHFast L1 d1 (t0 - 1))
  let w2_0 := nMin w2 (wBHFast L2 d2 (t0 - 2))
  let w1_1 := nMin w1 (wBHFast L1 d1 (t1 - 1))
  let w2_1 := nMin w2 (wBHFast L2 d2 (t1 - 2))
  let w3_1 := nMin w3 (wBHFast L3 d3 (t1 - 3))
  let w1_2 := nMin w1 (wBHFast L1 d1 (t2 - 1))
  let w2_2 := nMin w2 (wBHFast L2 d2 (t2 - 2))
  let w3_2 := nMin w3 (wBHFast L3 d3 (t2 - 3))
  let u_req := nMax (100 * ((m + 3) / 2 - 1)) ((100 * aR * aR + (2 * aR - 3)) / (2 * aR - 2))
  let req := nMax (100 * wCap + 100 * t0)
    (nMax (100 * (w1_0 + w2_0 + w3) + 200 + 100 * t1)
      (nMax (100 * (w1_1 + w2_1 + w3_1) + 500 + 100 * t2)
            (100 * (w1_2 + w2_2 + w3_2) + 800 + u_req)))
  Nat.ble req C
lemma chkLoF_spec (m d1 d2 d3 : ℕ) (h : chkLoF m d1 d2 d3 = true) :
    let L1 := m + d1; let L2 := m + d2; let L3 := m + d3
    let w1 := 2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))
    let w2 := 2 * (L2 / (d2 + 3)) + min 2 (L2 % (d2 + 3))
    let w3 := 2 * (L3 / (d3 + 3)) + min 2 (L3 % (d3 + 3))
    let wD0 := max (w1 + L2 / 3 + L3 / 3) (max (L1 / 3 + w2 + L3 / 3) (L1 / 3 + L2 / 3 + w3))
    let wD := min wD0 (w1 + w2 + w3)
    let wCap := min (r3EC m d1 d2 d3 w1 w2 w3) wD
    let eC1 := (4 * L1 + (m - 2 - d1) * L1) / 2
    let eC2 := (4 * L2 + (m - 2 - d2) * L2) / 2
    let eC3 := (4 * L3 + (m - 2 - d3) * L3) / 2
    let aR := m - 1 - d1 - d2 - d3
    let bR := m - 2 - d1 - d2 - d3
    let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
    let e_sub := eC1 + eC2 + eC3 + ePairB L1 d1 w1 L2 d2 + ePairB L1 d1 w1 L3 d3 + ePairB L2 d2 w2 L3 d3
    let pen := 2 * wCap + 6 * (w1 + w2 + w3 - wCap) + 24 * (wD - wCap)
    let C := (100 * (E_tot - e_sub - pen) - 1) / (aR + bR - 2)
    let t0 := if d3 = 1 then m / 12 else if d2 = 1 ∧ d3 ≤ 3 then m / 28 else if d2 = 1 ∧ d3 = 4 then m / 20 else m / 17
    let t1 := if d3 = 1 then m / 7 else if d2 = 1 ∧ d3 ≤ 3 then m / 17 else if d2 = 1 ∧ d3 = 4 then m / 10 else m / 5
    let t2 := m / 3 - 5
    let u3 := C - 100 * (min w1 (wBH L1 d1 (t2 - 1)) + min w2 (wBH L2 d2 (t2 - 2)) + min w3 (wBH L3 d3 (t2 - 3))) - 800
    100 * wCap + 100 * t0 ≤ C ∧
    100 * (min w1 (wBH L1 d1 (t0 - 1)) + min w2 (wBH L2 d2 (t0 - 2)) + w3) + 200 + 100 * t1 ≤ C ∧
    100 * (min w1 (wBH L1 d1 (t1 - 1)) + min w2 (wBH L2 d2 (t1 - 2)) + min w3 (wBH L3 d3 (t1 - 3))) + 500 + 100 * t2 ≤ C ∧
    100 * ((m + 3) / 2 - 1) ≤ u3 ∧
    (100 * aR * aR + (2 * aR - 3)) / (2 * aR - 2) ≤ u3 := by
  unfold chkLoF at h
  have hle := Nat.ble_eq.mp h
  simp only [cond_eq_ite, nMin_eq, nMax_eq, wBHFast_eq, r3ECFast_eq, ePairBFast_eq,
    Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hle
  set L1 := m + d1; set L2 := m + d2; set L3 := m + d3
  set w1 := 2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))
  set w2 := 2 * (L2 / (d2 + 3)) + min 2 (L2 % (d2 + 3))
  set w3 := 2 * (L3 / (d3 + 3)) + min 2 (L3 % (d3 + 3))
  set wD0 := max (w1 + L2 / 3 + L3 / 3) (max (L1 / 3 + w2 + L3 / 3) (L1 / 3 + L2 / 3 + w3))
  have hwD_comm : min (w1 + w2 + w3) wD0 = min wD0 (w1 + w2 + w3) := min_comm _ _
  have hwCap_comm : min (min wD0 (w1 + w2 + w3)) (r3EC m d1 d2 d3 w1 w2 w3) =
      min (r3EC m d1 d2 d3 w1 w2 w3) (min wD0 (w1 + w2 + w3)) := min_comm _ _
  rw [hwD_comm, hwCap_comm] at hle
  set wD := min wD0 (w1 + w2 + w3)
  set wCap := min (r3EC m d1 d2 d3 w1 w2 w3) wD
  have hpen_eq : 6 * (w1 + w2 + w3) + 24 * wD - 28 * wCap =
      2 * wCap + 6 * (w1 + w2 + w3 - wCap) + 24 * (wD - wCap) := by
    have h1 : wCap ≤ wD := min_le_right _ _
    have h2 : wD ≤ w1 + w2 + w3 := min_le_right _ _
    omega
  rw [hpen_eq] at hle
  have hm1 := le_trans (le_max_left _ _) hle
  have hm2 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hle)
  have hm3 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hle))
  have hm4 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hle))
  have hm4a := le_trans (Nat.add_le_add_left (le_max_left _ _) _) hm4
  have hm4b := le_trans (Nat.add_le_add_left (le_max_right _ _) _) hm4
  exact ⟨hm1, hm2, hm3, Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' (by rw [add_assoc] at hm4a; exact hm4a)),
    Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' (by rw [add_assoc] at hm4b; exact hm4b))⟩
def allRange (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allRange f n
lemma allRange_spec (f : ℕ → Bool) : ∀ n k, allRange f n = true → k < n → f k = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, h, hk => by
    have h' := (Bool.and_eq_true _ _).mp h
    by_cases heq : k = n
    · exact heq ▸ h'.1
    · exact allRange_spec f n k h'.2 (by omega)
def c11R (d3 : ℕ) : Bool :=
  allRange (fun a => allRange (fun b => chkLoF (140 + 28 * a + b) 1 1 d3) 28) 15
lemma c11R_s (d3 m : ℕ) (h : c11R d3 = true) (hm1 : 140 ≤ m) (hm2 : m ≤ 554) :
    chkLoF m 1 1 d3 = true := by
  have h1 := allRange_spec _ 15 ((m - 140) / 28) h (by omega)
  have h2 := allRange_spec _ 28 ((m - 140) % 28) h1 (Nat.mod_lt _ (by omega))
  rwa [show 140 + 28 * ((m - 140) / 28) + (m - 140) % 28 = m by omega] at h2
lemma cR3_11_1 : c11R 1 = true := rfl
lemma cR3_11_2 : c11R 2 = true := rfl
lemma cR3_11_3 : c11R 3 = true := rfl
lemma cR3_11_4 : c11R 4 = true := rfl
lemma cR3_11_5 : c11R 5 = true := rfl
lemma cR3_11_6 : c11R 6 = true := rfl
lemma cR3_11_7 : c11R 7 = true := rfl
lemma cR3_11_8 : c11R 8 = true := rfl
def cG2R (base : ℕ) : Bool :=
  allRange (fun i => allRange (fun a => allRange (fun b => allRange (fun c =>
    cond (Nat.ble (a + 1) (b + 2) && Nat.ble b c) (chkLoF (base + i) (a + 1) (b + 2) (c + 2)) true) 7) 7) 3) 10
lemma cG2R_s (base m d1 d2 d3 : ℕ) (h : cG2R base = true)
    (hm1 : base ≤ m) (hm2 : m < base + 10) (hd1a : 1 ≤ d1) (hd1b : d1 ≤ 3) (hd2a : 2 ≤ d2) (hd2b : d2 ≤ 8)
    (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3) (hd3b : d3 ≤ 8) : chkLoF m d1 d2 d3 = true := by
  have h1 := allRange_spec _ 10 (m - base) h (by omega)
  have h2 := allRange_spec _ 3 (d1 - 1) h1 (by omega)
  have h3 := allRange_spec _ 7 (d2 - 2) h2 (by omega)
  have h4 := allRange_spec _ 7 (d3 - 2) h3 (by omega)
  have hcond : (Nat.ble (d1 - 1 + 1) (d2 - 2 + 2) && Nat.ble (d2 - 2) (d3 - 2)) = true :=
    (Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq.mpr (by omega), Nat.ble_eq.mpr (by omega)⟩
  rw [hcond, cond_true, show base + (m - base) = m by omega, show d1 - 1 + 1 = d1 by omega,
    show d2 - 2 + 2 = d2 by omega, show d3 - 2 + 2 = d3 by omega] at h4
  exact h4
lemma cR3_ge2_0 : cG2R 140 = true := rfl
lemma cR3_ge2_1 : cG2R 150 = true := rfl
lemma cR3_ge2_2 : cG2R 160 = true := rfl
lemma cR3_ge2_3 : cG2R 170 = true := rfl
lemma cR3_ge2_4 : cG2R 180 = true := rfl
lemma cR3_ge2_5 : cG2R 190 = true := rfl
lemma cR3_ge2_6 : cG2R 200 = true := rfl
lemma cR3_ge2_7 : cG2R 210 = true := rfl
lemma r3cg (m d1 d2 d3 w1 w2 w3 : ℕ) (hm : 140 ≤ m) (hd1_lo : 1 ≤ d1) (hd2_ge2 : 2 ≤ d2) (hd3_ge2 : 2 ≤ d3) (hd1 : d1 ≤ 3)
    (hw1 : w1 = 2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3))) :
    m ≤ r3EC m d1 d2 d3 w1 w2 w3 ∧
      m ≤ max (w1 + (m + d2) / 3 + (m + d3) / 3) (max ((m + d1) / 3 + w2 + (m + d3) / 3) ((m + d1) / 3 + (m + d2) / 3 + w3)) := by
  have h1 : m ≤ (m + d1) / 3 + (m + d2) / 3 + (m + d3) / 3 := by omega
  have hcap : (m + d1) / 3 + (m + d2) / 3 + (m + d3) / 3 ≤ r3EC m d1 d2 d3 w1 w2 w3 := by
    unfold r3EC; dsimp only
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hw1_ge : (m + d1) / 3 ≤ w1 := by
    rw [hw1]
    have hdiv := Nat.div_add_mod (m + d1) (d1 + 3)
    have hmod := Nat.mod_lt (m + d1) (by omega : 0 < d1 + 3)
    have : (d1 + 3) * ((m + d1) / (d1 + 3)) ≤ 6 * ((m + d1) / (d1 + 3)) := Nat.mul_le_mul_right _ (by omega)
    omega
  exact ⟨le_trans h1 hcap, le_trans (by omega) (le_max_left _ _)⟩
lemma r3_hi_ab (m d1 d2 d3 : ℕ) (hm : 140 ≤ m) (hs : d1 + d2 + d3 ≤ m / 3) :
    2 ≤ (m - 1 - d1 - d2 - d3) + (m - 2 - d1 - d2 - d3) := by omega
lemma r3vz (m d1 d2 d3 u3 : ℕ) (hm : 140 ≤ m) (h1 : d1 ≤ 3) (h2 : d2 ≤ 8) (h3 : d3 ≤ 8)
    (hdiv : (100 * (m - 1 - d1 - d2 - d3) * (m - 1 - d1 - d2 - d3) + (2 * (m - 1 - d1 - d2 - d3) - 3)) /
      (2 * (m - 1 - d1 - d2 - d3) - 2) ≤ u3) :
    100 * min (m - 1) (max (m - 1 - d1 - d2 - d3) (m - 2 - d1 - d2 - d3)) *
        max (m - 1 - d1 - d2 - d3) (m - 2 - d1 - d2 - d3) ≤
      u3 * (min (m - 1) (max (m - 1 - d1 - d2 - d3) (m - 2 - d1 - d2 - d3)) +
        max (m - 1 - d1 - d2 - d3) (m - 2 - d1 - d2 - d3) - 2) := by
  set a := m - 1 - d1 - d2 - d3
  have ha : 100 ≤ a := by omega
  have hmin : min (m - 1) (max a (m - 2 - d1 - d2 - d3)) = a := by omega
  have hmax : max a (m - 2 - d1 - d2 - d3) = a := by omega
  rw [hmin, hmax]
  have hdpos : 0 < 2 * a - 2 := by omega
  have hmul := Nat.mul_le_mul_right (2 * a - 2) hdiv
  have hmod := Nat.div_add_mod (100 * a * a + (2 * a - 3)) (2 * a - 2)
  have hmlt := Nat.mod_lt (100 * a * a + (2 * a - 3)) hdpos
  rw [mul_comm (2 * a - 2)] at hmod
  have h2a : a + a - 2 = 2 * a - 2 := by omega
  have hsub : (2 * a - 3) + 1 = 2 * a - 2 := by omega
  rw [h2a]; linarith only [hmul, hmod, hmlt, hsub]
lemma r3hc (m d1 d2 d3 : ℕ) (hm_lo : 140 ≤ m) (hm_hi : m ≤ 554)
    (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd12 : d1 ≤ d2) (hd2_8 : d2 ≤ 8) (hd23 : d2 ≤ d3) (hd3_8 : d3 ≤ 8)
    (hnsym : ¬ (220 ≤ m ∧ 2 ≤ d2)) : chkLoF m d1 d2 d3 = true := by
  by_cases hd2_1 : d2 = 1
  · subst hd2_1; have hd1_1 : d1 = 1 := (by omega); subst hd1_1
    have hd3c : d3 = 1 ∨ d3 = 2 ∨ d3 = 3 ∨ d3 = 4 ∨ d3 = 5 ∨ d3 = 6 ∨ d3 = 7 ∨ d3 = 8 := by omega
    rcases hd3c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c11R_s 1 m cR3_11_1 hm_lo hm_hi
    · exact c11R_s 2 m cR3_11_2 hm_lo hm_hi
    · exact c11R_s 3 m cR3_11_3 hm_lo hm_hi
    · exact c11R_s 4 m cR3_11_4 hm_lo hm_hi
    · exact c11R_s 5 m cR3_11_5 hm_lo hm_hi
    · exact c11R_s 6 m cR3_11_6 hm_lo hm_hi
    · exact c11R_s 7 m cR3_11_7 hm_lo hm_hi
    · exact c11R_s 8 m cR3_11_8 hm_lo hm_hi
  · have hd2_ge2 : 2 ≤ d2 := by omega
    have hm219 : m ≤ 219 := by omega
    by_cases c0 : m < 150; · exact cG2R_s 140 m d1 d2 d3 cR3_ge2_0 (by omega) c0 hd1_lo hd1_3 hd2_ge2 hd2_8 hd12 hd23 hd3_8
    by_cases c1 : m < 160; · exact cG2R_s 150 m d1 d2 d3 cR3_ge2_1 (by omega) c1 hd1_lo hd1_3 hd2_ge2 hd2_8 hd12 hd23 hd3_8
    by_cases c2 : m < 170; · exact cG2R_s 160 m d1 d2 d3 cR3_ge2_2 (by omega) c2 hd1_lo hd1_3 hd2_ge2 hd2_8 hd12 hd23 hd3_8
    by_cases c3 : m < 180; · exact cG2R_s 170 m d1 d2 d3 cR3_ge2_3 (by omega) c3 hd1_lo hd1_3 hd2_ge2 hd2_8 hd12 hd23 hd3_8
    by_cases c4 : m < 190; · exact cG2R_s 180 m d1 d2 d3 cR3_ge2_4 (by omega) c4 hd1_lo hd1_3 hd2_ge2 hd2_8 hd12 hd23 hd3_8
    by_cases c5 : m < 200; · exact cG2R_s 190 m d1 d2 d3 cR3_ge2_5 (by omega) c5 hd1_lo hd1_3 hd2_ge2 hd2_8 hd12 hd23 hd3_8
    by_cases c6 : m < 210; · exact cG2R_s 200 m d1 d2 d3 cR3_ge2_6 (by omega) c6 hd1_lo hd1_3 hd2_ge2 hd2_8 hd12 hd23 hd3_8
    exact cG2R_s 210 m d1 d2 d3 cR3_ge2_7 (by omega) (by omega) hd1_lo hd1_3 hd2_ge2 hd2_8 hd12 hd23 hd3_8
lemma epEq (L e : ℕ)
    (h : 2 * e ≤ if L % 4 = 0 then L * L else if L % 2 = 1 then (L - 1) * (L - 1) else (L - 2) * (L - 2)) :
    e ≤ if L % 4 = 0 then (L * L) / 2 else if L % 2 = 1 then ((L - 1) * (L - 1)) / 2 else ((L - 2) * (L - 2)) / 2 := by
  split_ifs at h ⊢ <;> omega
lemma cd3 (a b : ℕ) (h : a ≤ 3 * b) : (a + 2) / 3 ≤ b := by omega
lemma r3tb (m d2 d3 : ℕ) (hm : 140 ≤ m) :
    5 ≤ (if d3 = 1 then m / 12 else if d2 = 1 ∧ d3 ≤ 3 then m / 28 else if d2 = 1 ∧ d3 = 4 then m / 20 else m / 17) ∧
    6 ≤ (if d3 = 1 then m / 7 else if d2 = 1 ∧ d3 ≤ 3 then m / 17 else if d2 = 1 ∧ d3 = 4 then m / 10 else m / 5) ∧
    6 ≤ m / 3 - 5 := by
  refine ⟨?_, ?_, by omega⟩ <;> split_ifs <;> omega
lemma w52 (L d : ℕ) (hd : 2 ≤ d) :
    5 * (2 * (L / (d + 3)) + min 2 (L % (d + 3))) ≤ 2 * L + 10 := by
  have : 5 * (L / (d + 3)) ≤ (d + 3) * (L / (d + 3)) := Nat.mul_le_mul_right _ (by omega)
  have := Nat.mul_div_le L (d + 3); have : min 2 (L % (d + 3)) ≤ 2 := min_le_left _ _; omega
set_option maxHeartbeats 800000 in
lemma close_r3 {m d1 d2 d3 : ℕ} (hm_lo : 140 ≤ m) (hm_hi : m ≤ 554) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7)
    (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3) (hle3 : (m + d1) + (m + d2) + (m + d3) ≤ 4 * m - 2)
    (hCB : CB_T) (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T)
    (hBG : BG_T) (hJVZ : JV_T)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (hNM1 : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B))
    (hBe : (4 * m - 1) * (4 * m - 2) ≤
      3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (inl p.1) (inr p.2)).card)
    (C1 : CObj B m d1) (C2 : CObj B m d2) (C3 : CObj B m d3)
    (hd12L : Disjoint C1.lSet C2.lSet) (hd12R : Disjoint C1.rSet C2.rSet)
    (hd13L : Disjoint C1.lSet C3.lSet) (hd13R : Disjoint C1.rSet C3.rSet)
    (hd23L : Disjoint C2.lSet C3.lSet) (hd23R : Disjoint C2.rSet C3.rSet)
    (hNM2 : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z}))
    (hNM3 : ∀ k : ℕ, m ≤ k → k < m + d3 →
      ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z ∧ ¬ inC C2 z}))
    {R : SG (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3))}
    (f : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfLs : ∀ x, ∃ x0 : Fin (4 * m - 1), f (inl x) = inl x0 ∧ x0 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet)
    (hfRs : ∀ y, ∃ y0 : Fin (4 * m - 2), f (inr y) = inr y0 ∧ y0 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet)
    (hfLj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet → ∃ x, f (inl x) = inl x0)
    (hfRj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet → ∃ y, f (inr y) = inr y0)
    (heDc : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C3.lSet ∧ p.2 ∈ C3.rSet ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∈ C3.rSet) ∨ (p.1 ∈ C3.lSet ∧ p.2 ∈ C1.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.lSet ∧ p.2 ∈ C3.rSet) ∨ (p.1 ∈ C3.lSet ∧ p.2 ∈ C2.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet) ∨
         (p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∈ C1.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet) ∨
         (p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∈ C2.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C3.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet) ∨
         (p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∈ C3.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card +
      bipE R univ) :
    False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
  let L1 := m + d1; let L2 := m + d2; let L3 := m + d3
  let aR := m - 1 - d1 - d2 - d3; let bR := m - 2 - d1 - d2 - d3
  have hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R) := by
    intro k hkm hcyc; obtain ⟨emb⟩ := hcyc
    have hcard := Fintype.card_le_of_injective emb emb.injective
    simp [Fintype.card_sum] at hcard; omega
  have hdj12 : ∀ z, ¬ (inC C1 z ∧ inC C2 z) := fun z ⟨h1, h2⟩ => by
    cases z with | inl u => exact Finset.disjoint_left.mp hd12L h1 h2 | inr w => exact Finset.disjoint_left.mp hd12R h1 h2
  have hdj13 : ∀ z, ¬ (inC C1 z ∧ inC C3 z) := fun z ⟨h1, h2⟩ => by
    cases z with | inl u => exact Finset.disjoint_left.mp hd13L h1 h2 | inr w => exact Finset.disjoint_left.mp hd13R h1 h2
  have hdj23 : ∀ z, ¬ (inC C2 z ∧ inC C3 z) := fun z ⟨h1, h2⟩ => by
    cases z with | inl u => exact Finset.disjoint_left.mp hd23L h1 h2 | inr w => exact Finset.disjoint_left.mp hd23R h1 h2
  have hfD1 : ∀ v, ¬ inC C1 (f v) := fun v => by
    cases v with
    | inl x => obtain ⟨x0, hfx, hx0⟩ := hfLs x; rw [hfx]; exact fun h => hx0 (mem_union_left _ (mem_union_left _ h))
    | inr y => obtain ⟨y0, hfy, hy0⟩ := hfRs y; rw [hfy]; exact fun h => hy0 (mem_union_left _ (mem_union_left _ h))
  have hfD2 : ∀ v, ¬ inC C2 (f v) := fun v => by
    cases v with
    | inl x => obtain ⟨x0, hfx, hx0⟩ := hfLs x; rw [hfx]; exact fun h => hx0 (mem_union_left _ (mem_union_right _ h))
    | inr y => obtain ⟨y0, hfy, hy0⟩ := hfRs y; rw [hfy]; exact fun h => hy0 (mem_union_left _ (mem_union_right _ h))
  have hfD3 : ∀ v, ¬ inC C3 (f v) := fun v => by
    cases v with
    | inl x => obtain ⟨x0, hfx, hx0⟩ := hfLs x; rw [hfx]; exact fun h => hx0 (mem_union_right _ h)
    | inr y => obtain ⟨y0, hfy, hy0⟩ := hfRs y; rw [hfy]; exact fun h => hy0 (mem_union_right _ h)
  have hM1v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L1 → ¬ (cG (2 * k') ⊑ B.induce {z | inC C1 z ∨ z = f v}) :=
    fun v k' hk1 hk2 h => hNM1 k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  have hM2v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L2 → ¬ (cG (2 * k') ⊑ B.induce {z | inC C2 z ∨ z = f v}) := by
    intro v k' hk1 hk2 h
    have hcopy : B.induce {z | inC C2 z ∨ z = f v} ⊑ B.induce {z | ¬ inC C1 z} :=
      indSub fun z hz => by
        rcases hz with h2 | h2
        · exact fun h1 => hdj12 z ⟨h1, h2⟩
        · rw [h2]; exact hfD1 v
    exact hNM2 k' hk1 hk2 (h.trans hcopy)
  have hM3v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L3 → ¬ (cG (2 * k') ⊑ B.induce {z | inC C3 z ∨ z = f v}) := by
    intro v k' hk1 hk2 h
    have hcopy : B.induce {z | inC C3 z ∨ z = f v} ⊑ B.induce {z | ¬ inC C1 z ∧ ¬ inC C2 z} :=
      indSub fun z hz => by
        rcases hz with h3 | h3
        · exact ⟨fun h1 => hdj13 z ⟨h1, h3⟩, fun h2 => hdj23 z ⟨h2, h3⟩⟩
        · rw [h3]; exact ⟨hfD1 v, hfD2 v⟩
    exact hNM3 k' hk1 hk2 (h.trans hcopy)
  have hd1m : d1 ≤ m - 2 := by omega
  have hd2m : d2 ≤ m - 2 := by omega
  have hd3m : d3 ≤ m - 2 := by omega
  have heC1 : 2 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
      4 * L1 + (m - 2 - d1) * L1 := by
    have h := cyci_le (by omega) hd1_lo hCB hBp C1
      (fun k hk1 hk2 hc => hNM1 k hk1 hk2 (hc.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
    simp only [hd1m, ↓reduceIte] at h; exact h
  have heC2 : 2 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
      4 * L2 + (m - 2 - d2) * L2 := by
    have h := cyci_le (by omega) (by omega) hCB hBp C2 (fun k hk1 hk2 hc =>
      hNM2 k hk1 hk2 (hc.trans (indSub fun z hz h1 => hdj12 z ⟨h1, hz⟩)))
    simp only [hd2m, ↓reduceIte] at h; exact h
  have heC3 : 2 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C3.lSet ∧ p.2 ∈ C3.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
      4 * L3 + (m - 2 - d3) * L3 := by
    have h := cyci_le (by omega) (by omega) hCB hBp C3 (fun k hk1 hk2 hc =>
      hNM3 k hk1 hk2 (hc.trans (indSub fun z hz => ⟨fun h1 => hdj13 z ⟨h1, hz⟩, fun h2 => hdj23 z ⟨h2, hz⟩⟩)))
    simp only [hd3m, ↓reduceIte] at h; exact h
  set w1M := 2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))
  set w2M := 2 * (L2 / (d2 + 3)) + min 2 (L2 % (d2 + 3))
  set w3M := 2 * (L3 / (d3 + 3)) + min 2 (L3 % (d3 + 3))
  have he12 : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤ L2 * w1M + 3 * (L1 + L2) :=
    twoc_le (by omega) hd1_lo hd12 hCB hBp C1 C2 hd12L hd12R
      (fun k hk1 hk2 hc => hNM1 k hk1 hk2 (hc.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
  have he13 : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C3.rSet) ∨ (p.1 ∈ C3.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤ L3 * w1M + 3 * (L1 + L3) :=
    twoc_le (by omega) hd1_lo (le_trans hd12 hd23) hCB hBp C1 C3 hd13L hd13R
      (fun k hk1 hk2 hc => hNM1 k hk1 hk2 (hc.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
  have he23 : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C2.lSet ∧ p.2 ∈ C3.rSet) ∨ (p.1 ∈ C3.lSet ∧ p.2 ∈ C2.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤ L3 * w2M + 3 * (L2 + L3) :=
    twoc_le (by omega) (by omega) hd23 hCB hBp C2 C3 hd23L hd23R
      (fun k hk1 hk2 hc => hNM2 k hk1 hk2 (hc.trans (indSub fun z hz => by
        rcases hz with h2 | h3
        · exact fun h1 => hdj12 z ⟨h1, h2⟩
        · exact fun h1 => hdj13 z ⟨h1, h3⟩)))
  have hw1_le : ∀ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card ≤ w1M :=
    fun v => cyca_le (by omega) hd1_lo hCB C1 (f v) (hfD1 v) (hM1v v)
  have hw2_le : ∀ v : Fin aR ⊕ Fin bR, (attS C2 (f v)).card ≤ w2M :=
    fun v => cyca_le (by omega) (by omega) hCB C2 (f v) (hfD2 v) (hM2v v)
  have hw3_le : ∀ v : Fin aR ⊕ Fin bR, (attS C3 (f v)).card ≤ w3M :=
    fun v => cyca_le (by omega) (by omega) hCB C3 (f v) (hfD3 v) (hM3v v)
  have hcross1 : ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet) ∨
         (p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∈ C1.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C1 f (C1.lSet ∪ C2.lSet ∪ C3.lSet)ᶜ (C1.rSet ∪ C2.rSet ∪ C3.rSet)ᶜ
      (disjoint_of_subset_right (subset_union_left.trans subset_union_left) disjoint_compl_left)
      (disjoint_of_subset_right (subset_union_left.trans subset_union_left) disjoint_compl_left)
      (fun x => by obtain ⟨x0, hfx, hx0⟩ := hfLs x; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun y => by obtain ⟨y0, hfy, hy0⟩ := hfRs y; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0))
      (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have hcross2 : ∑ v : Fin aR ⊕ Fin bR, (attS C2 (f v)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet) ∨
         (p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∈ C2.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C2 f (C1.lSet ∪ C2.lSet ∪ C3.lSet)ᶜ (C1.rSet ∪ C2.rSet ∪ C3.rSet)ᶜ
      (disjoint_of_subset_right (subset_union_right.trans subset_union_left) disjoint_compl_left)
      (disjoint_of_subset_right (subset_union_right.trans subset_union_left) disjoint_compl_left)
      (fun x => by obtain ⟨x0, hfx, hx0⟩ := hfLs x; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun y => by obtain ⟨y0, hfy, hy0⟩ := hfRs y; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0))
      (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have hcross3 : ∑ v : Fin aR ⊕ Fin bR, (attS C3 (f v)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C3.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet) ∨
         (p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∈ C3.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C3 f (C1.lSet ∪ C2.lSet ∪ C3.lSet)ᶜ (C1.rSet ∪ C2.rSet ∪ C3.rSet)ᶜ
      (disjoint_of_subset_right subset_union_right disjoint_compl_left)
      (disjoint_of_subset_right subset_union_right disjoint_compl_left)
      (fun x => by obtain ⟨x0, hfx, hx0⟩ := hfLs x; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun y => by obtain ⟨y0, hfy, hy0⟩ := hfRs y; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0))
      (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have heR_le : bipE R univ ≤ aR * bR := by
    have h1 := bipE_le_sides R univ
    simp only [mem_univ, filter_true, card_univ, Fintype.card_fin] at h1
    exact h1
  have h2w1 : 2 * w1M ≤ L1 + 4 := by
    dsimp only [w1M]; have : 4 * (L1 / (d1 + 3)) ≤ (d1 + 3) * (L1 / (d1 + 3)) := Nat.mul_le_mul_right _ (by omega)
    have := Nat.mul_div_le L1 (d1 + 3); omega
  have h2w2 : 2 * w2M ≤ L2 + 4 := by
    dsimp only [w2M]; have : 4 * (L2 / (d2 + 3)) ≤ (d2 + 3) * (L2 / (d2 + 3)) := Nat.mul_le_mul_right _ (by omega)
    have := Nat.mul_div_le L2 (d2 + 3); omega
  have h2w3 : 2 * w3M ≤ L3 + 4 := by
    dsimp only [w3M]; have : 4 * (L3 / (d3 + 3)) ≤ (d3 + 3) * (L3 / (d3 + 3)) := Nat.mul_le_mul_right _ (by omega)
    have := Nat.mul_div_le L3 (d3 + 3); omega
  have hcr1_le : ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card ≤ (aR + bR) * w1M := by
    calc _ ≤ ∑ _ : Fin aR ⊕ Fin bR, w1M := sum_le_sum fun v _ => hw1_le v
      _ = (aR + bR) * w1M := by simp [sum_const]
  have hcr2_le : ∑ v : Fin aR ⊕ Fin bR, (attS C2 (f v)).card ≤ (aR + bR) * w2M := by
    calc _ ≤ ∑ _ : Fin aR ⊕ Fin bR, w2M := sum_le_sum fun v _ => hw2_le v
      _ = (aR + bR) * w2M := by simp [sum_const]
  have hcr3_le : ∑ v : Fin aR ⊕ Fin bR, (attS C3 (f v)).card ≤ (aR + bR) * w3M := by
    calc _ ≤ ∑ _ : Fin aR ⊕ Fin bR, w3M := sum_le_sum fun v _ => hw3_le v
      _ = (aR + bR) * w3M := by simp [sum_const]
  set eC1_v := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
    p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card
  set eC2_v := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
    p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card
  set eC3_v := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
    p.1 ∈ C3.lSet ∧ p.2 ∈ C3.rSet ∧ B.Adj (inl p.1) (inr p.2)).card
  set e12_v := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
    ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
      B.Adj (inl p.1) (inr p.2)).card
  set e13_v := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
    ((p.1 ∈ C1.lSet ∧ p.2 ∈ C3.rSet) ∨ (p.1 ∈ C3.lSet ∧ p.2 ∈ C1.rSet)) ∧
      B.Adj (inl p.1) (inr p.2)).card
  set e23_v := (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
    ((p.1 ∈ C2.lSet ∧ p.2 ∈ C3.rSet) ∨ (p.1 ∈ C3.lSet ∧ p.2 ∈ C2.rSet)) ∧
      B.Adj (inl p.1) (inr p.2)).card
  set cr1_v := ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card
  set cr2_v := ∑ v : Fin aR ⊕ Fin bR, (attS C2 (f v)).card
  set cr3_v := ∑ v : Fin aR ⊕ Fin bR, (attS C3 (f v)).card
  set eR_v := bipE R univ
  have hB_sum_v : (4 * m - 1) * (4 * m - 2) ≤
      3 * (eC1_v + eC2_v + eC3_v + e12_v + e13_v + e23_v + cr1_v + cr2_v + cr3_v + eR_v) := by
    rw [heDc, ← hcross1, ← hcross2, ← hcross3] at hBe; exact hBe
  by_cases hd1_4 : 4 ≤ d1
  · have h7w1 : 7 * w1M ≤ 2 * L1 + 14 := by
      dsimp only [w1M]; have : 7 * (L1 / (d1 + 3)) ≤ (d1 + 3) * (L1 / (d1 + 3)) := Nat.mul_le_mul_right _ (by omega)
      have := Nat.mul_div_le L1 (d1 + 3); have : min 2 (L1 % (d1 + 3)) ≤ 2 := min_le_left _ _; omega
    have h7w2 : 7 * w2M ≤ 2 * L2 + 14 := by
      dsimp only [w2M]; have : 7 * (L2 / (d2 + 3)) ≤ (d2 + 3) * (L2 / (d2 + 3)) := Nat.mul_le_mul_right _ (by omega)
      have := Nat.mul_div_le L2 (d2 + 3); have : min 2 (L2 % (d2 + 3)) ≤ 2 := min_le_left _ _; omega
    have h7w3 : 7 * w3M ≤ 2 * L3 + 14 := by
      dsimp only [w3M]; have : 7 * (L3 / (d3 + 3)) ≤ (d3 + 3) * (L3 / (d3 + 3)) := Nat.mul_le_mul_right _ (by omega)
      have := Nat.mul_div_le L3 (d3 + 3); have : min 2 (L3 % (d3 + 3)) ≤ 2 := min_le_left _ _; omega
    exact r3b1_a m d1 d2 d3 w1M w2M w3M eC1_v eC2_v eC3_v e12_v e13_v e23_v cr1_v cr2_v cr3_v eR_v
      hm_lo hd1_4 hd1_hi hd12 hd23 (by omega) hB_sum_v heC1 heC2 heC3 he12 he13 he23 hcr1_le hcr2_le hcr3_le heR_le h7w1 h7w2 h7w3
  have hd1_3 : d1 ≤ 3 := by omega
  by_cases hd2_9 : 9 ≤ d2
  · have h6w2 : 6 * w2M ≤ L2 + 12 := by
      dsimp only [w2M]; have : 12 * (L2 / (d2 + 3)) ≤ (d2 + 3) * (L2 / (d2 + 3)) := Nat.mul_le_mul_right _ (by omega)
      have := Nat.mul_div_le L2 (d2 + 3); have : min 2 (L2 % (d2 + 3)) ≤ 2 := min_le_left _ _; omega
    have h6w3 : 6 * w3M ≤ L3 + 12 := by
      dsimp only [w3M]; have : 12 * (L3 / (d3 + 3)) ≤ (d3 + 3) * (L3 / (d3 + 3)) := Nat.mul_le_mul_right _ (by omega)
      have := Nat.mul_div_le L3 (d3 + 3); have : min 2 (L3 % (d3 + 3)) ≤ 2 := min_le_left _ _; omega
    exact r3b2_a m d1 d2 d3 w1M w2M w3M eC1_v eC2_v eC3_v e12_v e13_v e23_v cr1_v cr2_v cr3_v eR_v
      hm_lo hd1_lo hd1_3 hd2_9 hd23 (by omega) hB_sum_v heC1 heC2 heC3 he12 he13 he23 hcr1_le hcr2_le hcr3_le heR_le h2w1 h6w2 h6w3
  have hd2_8 : d2 ≤ 8 := by omega
  by_cases hsum_hi : m / 3 < d1 + d2 + d3
  · by_cases hd2_1 : d2 = 1
    · subst hd2_1; have hd1_1 : d1 = 1 := (by omega); subst hd1_1
      have hw3_8 : w3M ≤ 8 := by
        dsimp only [w3M, L3]
        have hlt : m + d3 < 4 * (d3 + 3) := by omega
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d3 + 3)).mpr hlt; omega
      have he12_sq : 2 * e12_v ≤ (m + 1) * (m + 1) :=
        eqc_sq (by omega) hFE hBp hN2m C1 C2 hd12L hd12R
      exact r3a1_a m d3 w1M w3M eC1_v eC2_v eC3_v e12_v e13_v e23_v cr1_v cr2_v cr3_v eR_v
        hm_lo (by omega) (by omega) hB_sum_v
        (by simpa [L1, Nat.sub_sub] using heC1) (by simpa [L2, Nat.sub_sub] using heC2) heC3
        he12_sq (by simpa [L1, L3] using he13) (by simpa [L2, L3] using he23)
        hcr1_le hcr2_le hcr3_le heR_le (by simpa [L1] using h2w1) hw3_8
    · have hd2_ge2 : 2 ≤ d2 := by omega
      have hw3_10 : w3M ≤ 10 := by
        dsimp only [w3M, L3]
        have hlt : m + d3 < 5 * (d3 + 3) := by omega
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d3 + 3)).mpr hlt; omega
      have h5w2 : 5 * w2M ≤ 2 * L2 + 10 := by
        dsimp only [w2M]; have : 5 * (L2 / (d2 + 3)) ≤ (d2 + 3) * (L2 / (d2 + 3)) := Nat.mul_le_mul_right _ (by omega)
        have := Nat.mul_div_le L2 (d2 + 3); have : min 2 (L2 % (d2 + 3)) ≤ 2 := min_le_left _ _; omega
      exact r3ag_a m d1 d2 d3 w1M w2M w3M eC1_v eC2_v eC3_v e12_v e13_v e23_v cr1_v cr2_v cr3_v eR_v
        hm_lo hd1_lo hd1_3 hd2_ge2 hd2_8 hd23 (by omega) (by omega) hB_sum_v heC1 heC2 heC3 he12 he13 he23
        hcr1_le hcr2_le hcr3_le heR_le h2w1 h5w2 hw3_10
  have hsum_le3 : d1 + d2 + d3 ≤ m / 3 := by omega
  by_cases hd3_9 : 9 ≤ d3
  · have h6w3 : 6 * w3M ≤ L3 + 12 := by
      dsimp only [w3M]; have : 12 * (L3 / (d3 + 3)) ≤ (d3 + 3) * (L3 / (d3 + 3)) := Nat.mul_le_mul_right _ (by omega)
      have := Nat.mul_div_le L3 (d3 + 3); have : min 2 (L3 % (d3 + 3)) ≤ 2 := min_le_left _ _; omega
    have hw3_le6 : w3M ≤ L3 / 6 + 2 := by omega
    have hgap12 : 2 * (d1 + d2) + 5 < m := by omega
    have hexc12 := j1_le2 (by omega) hd1_lo (by omega) hgap12 hKn hN2m C1 C2 hdj12
      f hfS hfD1 hfD2 hM1v hM2v
    let w_cap := min (w1M + w2M + w3M) (max (L1 / 3 + w2M) (w1M + L2 / 3) + w3M)
    have hwc_le_sum : w_cap ≤ w1M + w2M + w3M := min_le_left _ _
    have hE_sub : (univ.filter fun v : Fin aR ⊕ Fin bR =>
        w_cap < (attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) ⊆
        (univ.filter fun v : Fin aR ⊕ Fin bR =>
          L1 < 3 * (attS C1 (f v)).card ∧ L2 < 3 * (attS C2 (f v)).card) := by
      intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢
      have h1 := hw1_le v; have h2 := hw2_le v; have h3 := hw3_le v
      dsimp only [w_cap] at hv
      have hgt : max (L1 / 3 + w2M) (w1M + L2 / 3) + w3M <
          (attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card := by
        rcases min_choice (w1M + w2M + w3M) (max (L1 / 3 + w2M) (w1M + L2 / 3) + w3M) with h | h
        · rw [h] at hv; linarith only [h1, h2, h3, hv]
        · rwa [h] at hv
      have hm1 : L1 / 3 + w2M ≤ max (L1 / 3 + w2M) (w1M + L2 / 3) := le_max_left _ _
      have hm2 : w1M + L2 / 3 ≤ max (L1 / 3 + w2M) (w1M + L2 / 3) := le_max_right _ _
      have h1' : L1 / 3 < (attS C1 (f v)).card := by linarith only [h2, h3, hgt, hm1]
      have h2' : L2 / 3 < (attS C2 (f v)).card := by linarith only [h1, h3, hgt, hm2]
      exact ⟨by have := Nat.div_add_mod L1 3; have := Nat.mod_lt L1 (by decide : 0 < 3); linarith,
             by have := Nat.div_add_mod L2 3; have := Nat.mod_lt L2 (by decide : 0 < 3); linarith⟩
    have hN_exc : (univ.filter fun v : Fin aR ⊕ Fin bR =>
        w_cap < (attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card).card ≤ 2 :=
      le_trans (card_le_card hE_sub) hexc12
    have hwc_6 : 6 * w_cap ≤ 6 * m + 3 * d1 + 2 * d2 + d3 + 24 := by
      have hle : w_cap ≤ max (L1 / 3 + w2M) (w1M + L2 / 3) + w3M := min_le_right _ _
      have hdL1 := Nat.mul_div_le L1 3; have hdL2 := Nat.mul_div_le L2 3
      rcases max_choice (L1 / 3 + w2M) (w1M + L2 / 3) with h | h
      · rw [h] at hle
        by_cases hd2_1 : d2 = 1
        · subst hd2_1; have hd1_1 : d1 = 1 := (by omega); subst hd1_1; dsimp only [L1, L2, L3] at hle hdL1 h2w2 h6w3 ⊢; linarith only [hle, hdL1, h2w2, h6w3]
        · have h5w2 : 5 * w2M ≤ 2 * L2 + 10 := by
            dsimp only [w2M]; have : 5 * (L2 / (d2 + 3)) ≤ (d2 + 3) * (L2 / (d2 + 3)) := Nat.mul_le_mul_right _ (by omega)
            have := Nat.mul_div_le L2 (d2 + 3); have : min 2 (L2 % (d2 + 3)) ≤ 2 := min_le_left _ _; omega
          dsimp only [L1, L2, L3] at hle hdL1 h5w2 h6w3 ⊢; linarith only [hle, hdL1, h5w2, h6w3, hm_lo, hd2_8]
      · rw [h] at hle; dsimp only [L1, L2, L3] at hle hdL2 h2w1 h6w3 ⊢; linarith only [hle, hdL2, h2w1, h6w3]
    let c0 := max (w_cap + m / 17) ((L1 + L2 + L3) / 3 + m / 12)
    have hc0_cases : 102 * c0 ≤ 108 * m + 51 * d1 + 34 * d2 + 17 * d3 + 408 ∨ 12 * c0 ≤ 13 * m + 4 * (d1 + d2 + d3) := by
      dsimp only [c0]
      rcases max_choice (w_cap + m / 17) ((L1 + L2 + L3) / 3 + m / 12) with h | h
      · left; rw [h]; have := Nat.mul_div_le m 17; linarith only [hwc_6, this]
      · right; rw [h]; have h1 := Nat.mul_div_le (L1 + L2 + L3) 3; have h2 := Nat.mul_div_le m 12; dsimp only [L1, L2, L3] at h1 ⊢; linarith only [h1, h2]
    have he12_if : 2 * e12_v ≤ if d2 = 1 then (m + 1) * (m + 1) else (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
      split_ifs with h21
      · subst h21; have hd1_1 : d1 = 1 := (by omega); subst hd1_1
        exact eqc_sq (by omega) hFE hBp hN2m C1 C2 hd12L hd12R
      · have h1 := Nat.mul_le_mul_left L2 h2w1
        have h2 : 2 * (L2 * w1M) = L2 * (2 * w1M) := by ring
        dsimp only [L1, L2] at he12 h1 h2 ⊢; linarith only [he12, h1, h2]
    clear_value w1M w2M w3M
    have hphi_ineq : (aR + bR - 2) * c0 + 2 * w_cap + 2 * (w1M + w2M + w3M - w_cap) <
        bipE R univ + ∑ v : Fin aR ⊕ Fin bR,
          ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) := by
      rw [sum_add_distrib, sum_add_distrib]
      exact r3h_a m d1 d2 d3 w1M w2M w3M w_cap c0 eC1_v eC2_v eC3_v e12_v e13_v e23_v cr1_v cr2_v cr3_v eR_v
        hm_lo hd1_lo hd1_3 hd2_8 hd12 hd3_9 (by linarith only [hsum_le3, Nat.mul_div_le m 3]) hB_sum_v heC1 heC2 heC3 he12_if he13 he23 h2w1 h2w2 h6w3 hwc_le_sum hc0_cases
    have hphi0 := p2_cap (r3_hi_ab m d1 d2 d3 hm_lo hsum_le3) (le_trans (Nat.le_add_right _ _) (le_max_left _ _)) R
      (fun v => (attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card)
      (fun v => Nat.add_le_add (Nat.add_le_add (hw1_le v) (hw2_le v)) (hw3_le v)) hN_exc hphi_ineq
    exact r3h_4r hm_lo hm_hi hd1_lo hd1_3 hd2_8 hd12 hd3_9 hsum_le3 hKn hFE hT2 hBG hJVZ
      hBp hN2m C1 C2 C3 f hRb hRf hfS (fun u v h => (hfAdj u v).mp h) hfD1 hfD2 hfD3
      hM1v hM2v hM3v hw1_le hw2_le hw3_le hw3_le6
      (Nat.le_sub_of_add_le' (le_max_left _ _)) (le_max_right _ _)
      (by simpa [one_mul] using hphi0)
  have hd3_8 : d3 ≤ 8 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hd3_9)
  have hm10c : 10 ≤ m := by linarith only [hm_lo]
  have hd2_1c : 1 ≤ d2 := le_trans hd1_lo hd12
  have hd3_1c : 1 ≤ d3 := le_trans hd2_1c hd23
  have hg12 : 2 * (d1 + d2) + 5 < m := by linarith only [hm_lo, hd1_3, hd2_8]
  have hg13 : 2 * (d1 + d3) + 5 < m := by linarith only [hm_lo, hd1_3, hd3_8]
  have hg23 : 2 * (d2 + d3) + 5 < m := by linarith only [hm_lo, hd2_8, hd3_8]
  let D12 := univ.filter fun v : Fin aR ⊕ Fin bR => L1 < 3 * (attS C1 (f v)).card ∧ L2 < 3 * (attS C2 (f v)).card
  let D13 := univ.filter fun v : Fin aR ⊕ Fin bR => L1 < 3 * (attS C1 (f v)).card ∧ L3 < 3 * (attS C3 (f v)).card
  let D23 := univ.filter fun v : Fin aR ⊕ Fin bR => L2 < 3 * (attS C2 (f v)).card ∧ L3 < 3 * (attS C3 (f v)).card
  let B12 := univ.filter fun v : Fin aR ⊕ Fin bR => 2 * L1 < 5 * (attS C1 (f v)).card ∧ 7 * (m + d1 + d2 + 2) ≤ 5 * L1 + 7 * (attS C2 (f v)).card
  let B13 := univ.filter fun v : Fin aR ⊕ Fin bR => 2 * L1 < 5 * (attS C1 (f v)).card ∧ 7 * (m + d1 + d3 + 2) ≤ 5 * L1 + 7 * (attS C3 (f v)).card
  let B21 := univ.filter fun v : Fin aR ⊕ Fin bR => 2 * L2 < 5 * (attS C2 (f v)).card ∧ 7 * (m + d2 + d1 + 2) ≤ 5 * L2 + 7 * (attS C1 (f v)).card
  let B23 := univ.filter fun v : Fin aR ⊕ Fin bR => 2 * L2 < 5 * (attS C2 (f v)).card ∧ 7 * (m + d2 + d3 + 2) ≤ 5 * L2 + 7 * (attS C3 (f v)).card
  let B31 := univ.filter fun v : Fin aR ⊕ Fin bR => 2 * L3 < 5 * (attS C3 (f v)).card ∧ 7 * (m + d3 + d1 + 2) ≤ 5 * L3 + 7 * (attS C1 (f v)).card
  let B32 := univ.filter fun v : Fin aR ⊕ Fin bR => 2 * L3 < 5 * (attS C3 (f v)).card ∧ 7 * (m + d3 + d2 + 2) ≤ 5 * L3 + 7 * (attS C2 (f v)).card
  let A12 := univ.filter fun v : Fin aR ⊕ Fin bR => 3 * L1 < 7 * (attS C1 (f v)).card ∧ 4 * (m + d1 + d2 + 2) ≤ 3 * L1 + 4 * (attS C2 (f v)).card
  let A13 := univ.filter fun v : Fin aR ⊕ Fin bR => 3 * L1 < 7 * (attS C1 (f v)).card ∧ 4 * (m + d1 + d3 + 2) ≤ 3 * L1 + 4 * (attS C3 (f v)).card
  let A21 := univ.filter fun v : Fin aR ⊕ Fin bR => 3 * L2 < 7 * (attS C2 (f v)).card ∧ 4 * (m + d2 + d1 + 2) ≤ 3 * L2 + 4 * (attS C1 (f v)).card
  let A23 := univ.filter fun v : Fin aR ⊕ Fin bR => 3 * L2 < 7 * (attS C2 (f v)).card ∧ 4 * (m + d2 + d3 + 2) ≤ 3 * L2 + 4 * (attS C3 (f v)).card
  let A31 := univ.filter fun v : Fin aR ⊕ Fin bR => 3 * L3 < 7 * (attS C3 (f v)).card ∧ 4 * (m + d3 + d1 + 2) ≤ 3 * L3 + 4 * (attS C1 (f v)).card
  let A32 := univ.filter fun v : Fin aR ⊕ Fin bR => 3 * L3 < 7 * (attS C3 (f v)).card ∧ 4 * (m + d3 + d2 + 2) ≤ 3 * L3 + 4 * (attS C2 (f v)).card
  have hD12 : D12.card ≤ 2 := j1_le2 hm10c hd1_lo hd2_1c hg12 hKn hN2m C1 C2 hdj12 f hfS hfD1 hfD2 hM1v hM2v
  have hD13 : D13.card ≤ 2 := j1_le2 hm10c hd1_lo hd3_1c hg13 hKn hN2m C1 C3 hdj13 f hfS hfD1 hfD3 hM1v hM3v
  have hD23 : D23.card ≤ 2 := j1_le2 hm10c hd2_1c hd3_1c hg23 hKn hN2m C2 C3 hdj23 f hfS hfD2 hfD3 hM2v hM3v
  have hB12 : B12.card ≤ 2 := j2_le2 hm10c hd1_lo hd2_1c hKn hN2m C1 C2 hdj12 f hfS hfD1 hfD2 hM1v
  have hB13 : B13.card ≤ 2 := j2_le2 hm10c hd1_lo hd3_1c hKn hN2m C1 C3 hdj13 f hfS hfD1 hfD3 hM1v
  have hB21 : B21.card ≤ 2 := j2_le2 hm10c hd2_1c hd1_lo hKn hN2m C2 C1 (fun z h => hdj12 z ⟨h.2, h.1⟩) f hfS hfD2 hfD1 hM2v
  have hB23 : B23.card ≤ 2 := j2_le2 hm10c hd2_1c hd3_1c hKn hN2m C2 C3 hdj23 f hfS hfD2 hfD3 hM2v
  have hB31 : B31.card ≤ 2 := j2_le2 hm10c hd3_1c hd1_lo hKn hN2m C3 C1 (fun z h => hdj13 z ⟨h.2, h.1⟩) f hfS hfD3 hfD1 hM3v
  have hB32 : B32.card ≤ 2 := j2_le2 hm10c hd3_1c hd2_1c hKn hN2m C3 C2 (fun z h => hdj23 z ⟨h.2, h.1⟩) f hfS hfD3 hfD2 hM3v
  have hA12 : A12.card ≤ 2 := j3_le2 hm10c hd1_lo hd2_1c hKn hN2m C1 C2 hdj12 f hfS hfD1 hfD2 hM1v
  have hA13 : A13.card ≤ 2 := j3_le2 hm10c hd1_lo hd3_1c hKn hN2m C1 C3 hdj13 f hfS hfD1 hfD3 hM1v
  have hA21 : A21.card ≤ 2 := j3_le2 hm10c hd2_1c hd1_lo hKn hN2m C2 C1 (fun z h => hdj12 z ⟨h.2, h.1⟩) f hfS hfD2 hfD1 hM2v
  have hA23 : A23.card ≤ 2 := j3_le2 hm10c hd2_1c hd3_1c hKn hN2m C2 C3 hdj23 f hfS hfD2 hfD3 hM2v
  have hA31 : A31.card ≤ 2 := j3_le2 hm10c hd3_1c hd1_lo hKn hN2m C3 C1 (fun z h => hdj13 z ⟨h.2, h.1⟩) f hfS hfD3 hfD1 hM3v
  have hA32 : A32.card ≤ 2 := j3_le2 hm10c hd3_1c hd2_1c hKn hN2m C3 C2 (fun z h => hdj23 z ⟨h.2, h.1⟩) f hfS hfD3 hfD2 hM3v
  set E_hi := D12 ∪ D13 ∪ D23
  set E_mid := B12 ∪ B13 ∪ B21 ∪ B23 ∪ B31 ∪ B32 ∪ A12 ∪ A13 ∪ A21 ∪ A23 ∪ A31 ∪ A32
  have hEhi_card : E_hi.card ≤ 6 := by
    have h1 := card_union_le (D12 ∪ D13) D23; have h2 := card_union_le D12 D13; linarith only [h1, h2, hD12, hD13, hD23]
  have hEmid_card : E_mid.card ≤ 24 := by
    have h1 := card_union_le B12 B13; have h2 := card_union_le (B12 ∪ B13) B21
    have h3 := card_union_le (B12 ∪ B13 ∪ B21) B23; have h4 := card_union_le (B12 ∪ B13 ∪ B21 ∪ B23) B31
    have h5 := card_union_le (B12 ∪ B13 ∪ B21 ∪ B23 ∪ B31) B32
    have h6 := card_union_le (B12 ∪ B13 ∪ B21 ∪ B23 ∪ B31 ∪ B32) A12
    have h7 := card_union_le (B12 ∪ B13 ∪ B21 ∪ B23 ∪ B31 ∪ B32 ∪ A12) A13
    have h8 := card_union_le (B12 ∪ B13 ∪ B21 ∪ B23 ∪ B31 ∪ B32 ∪ A12 ∪ A13) A21
    have h9 := card_union_le (B12 ∪ B13 ∪ B21 ∪ B23 ∪ B31 ∪ B32 ∪ A12 ∪ A13 ∪ A21) A23
    have h10 := card_union_le (B12 ∪ B13 ∪ B21 ∪ B23 ∪ B31 ∪ B32 ∪ A12 ∪ A13 ∪ A21 ∪ A23) A31
    have h11 := card_union_le (B12 ∪ B13 ∪ B21 ∪ B23 ∪ B31 ∪ B32 ∪ A12 ∪ A13 ∪ A21 ∪ A23 ∪ A31) A32
    linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hB12, hB13, hB21, hB23, hB31, hB32, hA12, hA13, hA21, hA23, hA31, hA32]
  set w_cap := r3EC m d1 d2 d3 w1M w2M w3M
  set w_D := max (w1M + L2 / 3 + L3 / 3) (max (L1 / 3 + w2M + L3 / 3) (L1 / 3 + L2 / 3 + w3M))
  have hcov_hi : ∀ v : Fin aR ⊕ Fin bR, v ∉ E_hi →
      (attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card ≤ w_D := by
    intro v hv
    have n12 : ¬ (L1 < 3 * (attS C1 (f v)).card ∧ L2 < 3 * (attS C2 (f v)).card) := fun h =>
      hv (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
    have n13 : ¬ (L1 < 3 * (attS C1 (f v)).card ∧ L3 < 3 * (attS C3 (f v)).card) := fun h =>
      hv (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
    have n23 : ¬ (L2 < 3 * (attS C2 (f v)).card ∧ L3 < 3 * (attS C3 (f v)).card) := fun h =>
      hv (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    have h1 := hw1_le v; have h2 := hw2_le v; have h3 := hw3_le v
    have hdiv : ∀ a b : ℕ, ¬ (b < 3 * a) → a ≤ b / 3 := fun a b h => (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by rw [mul_comm]; exact Nat.le_of_not_lt h)
    dsimp only [w_D]
    by_cases c1 : L1 < 3 * (attS C1 (f v)).card
    · have hc2 := hdiv _ _ fun h => n12 ⟨c1, h⟩
      have hc3 := hdiv _ _ fun h => n13 ⟨c1, h⟩
      exact le_trans (by linarith only [h1, hc2, hc3]) (le_max_left _ _)
    · by_cases c2 : L2 < 3 * (attS C2 (f v)).card
      · have hc1 := hdiv _ _ c1
        have hc3 := hdiv _ _ fun h => n23 ⟨c2, h⟩
        exact le_trans (by linarith only [hc1, h2, hc3]) (le_trans (le_max_left _ _) (le_max_right _ _))
      · have hc1 := hdiv _ _ c1
        have hc2 := hdiv _ _ c2
        exact le_trans (by linarith only [hc1, hc2, h3]) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hcov_all : ∀ v : Fin aR ⊕ Fin bR, v ∉ E_hi → v ∉ E_mid →
      (attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card ≤ w_cap := by
    intro v hv1 hv2
    let mL := @mem_union_left (Fin aR ⊕ Fin bR) _
    let mR := @mem_union_right (Fin aR ⊕ Fin bR) _
    have hD12n : v ∉ D12 := fun h => hv1 (mL _ (mL _ h))
    have hD13n : v ∉ D13 := fun h => hv1 (mL _ (mR _ h))
    have hD23n : v ∉ D23 := fun h => hv1 (mR _ h)
    have hB12n : v ∉ B12 := fun h => hv2 (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ h)))))))))))
    have hB13n : v ∉ B13 := fun h => hv2 (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mR _ h)))))))))))
    have hB21n : v ∉ B21 := fun h => hv2 (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mR _ h))))))))))
    have hB23n : v ∉ B23 := fun h => hv2 (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mR _ h)))))))))
    have hB31n : v ∉ B31 := fun h => hv2 (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mR _ h))))))))
    have hB32n : v ∉ B32 := fun h => hv2 (mL _ (mL _ (mL _ (mL _ (mL _ (mL _ (mR _ h)))))))
    have hA12n : v ∉ A12 := fun h => hv2 (mL _ (mL _ (mL _ (mL _ (mL _ (mR _ h))))))
    have hA13n : v ∉ A13 := fun h => hv2 (mL _ (mL _ (mL _ (mL _ (mR _ h)))))
    have hA21n : v ∉ A21 := fun h => hv2 (mL _ (mL _ (mL _ (mR _ h))))
    have hA23n : v ∉ A23 := fun h => hv2 (mL _ (mL _ (mR _ h)))
    have hA31n : v ∉ A31 := fun h => hv2 (mL _ (mR _ h))
    have hA32n : v ∉ A32 := fun h => hv2 (mR _ h)
    refine r3ec_p m d1 d2 d3 _ _ _ w1M w2M w3M (hw1_le v) (hw2_le v) (hw3_le v)
      (fun h => hD12n (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => hD13n (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => hD23n (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => hB12n (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => hB13n (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => hB21n (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => hB23n (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => hB31n (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => hB32n (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => hA12n (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => hA13n (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => hA21n (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => hA23n (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => hA31n (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => hA32n (mem_filter.mpr ⟨mem_univ _, h⟩))
  set w_D' := min w_D (w1M + w2M + w3M)
  set w_cap' := min w_cap w_D'
  have hw_cap'_le_wD' : w_cap' ≤ w_D' := min_le_right _ _
  have hw_D'_le_sum : w_D' ≤ w1M + w2M + w3M := min_le_right _ _
  have hcov_hi' : ∀ v, v ∉ E_hi → (attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card ≤ w_D' :=
    fun v hv => le_min (hcov_hi v hv) (Nat.add_le_add (Nat.add_le_add (hw1_le v) (hw2_le v)) (hw3_le v))
  have hcov_all' : ∀ v, v ∉ E_hi → v ∉ E_mid → (attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card ≤ w_cap' :=
    fun v hv1 hv2 => le_min (hcov_all v hv1 hv2) (hcov_hi' v hv1)
  clear_value E_hi E_mid
  clear hcov_hi hcov_all hD12 hD13 hD23 hB12 hB13 hB21 hB23 hB31 hB32 hA12 hA13 hA21 hA23 hA31 hA32
  clear D12 D13 D23 B12 B13 B21 B23 B31 B32 A12 A13 A21 A23 A31 A32
  by_cases hsym : 220 ≤ m ∧ 2 ≤ d2
  · rcases hsym with ⟨hm220, hd2_ge2⟩
    have h5w2 : 5 * w2M ≤ 2 * L2 + 10 := w52 L2 d2 hd2_ge2
    have h6wD : 6 * w_D' ≤ 7 * m + 3 * d3 + 2 * (d1 + d2) + 12 := by
      have h1 : w_D' ≤ w_D := min_le_left _ _
      have hd1 := Nat.mul_div_le (m + d1) 3; have hd2 := Nat.mul_div_le (m + d2) 3; have hd3 := Nat.mul_div_le (m + d3) 3
      dsimp only [w_D, L1, L2, L3] at h1 h2w1 h2w2 h2w3 ⊢
      rcases max_choice (w1M + (m + d2) / 3 + (m + d3) / 3) (max ((m + d1) / 3 + w2M + (m + d3) / 3) ((m + d1) / 3 + (m + d2) / 3 + w3M)) with h | h
      · rw [h] at h1; linarith only [h1, h2w1, hd2, hd3, hd12, hd23]
      · rw [h] at h1
        rcases max_choice ((m + d1) / 3 + w2M + (m + d3) / 3) ((m + d1) / 3 + (m + d2) / 3 + w3M) with h' | h'
        · rw [h'] at h1; linarith only [h1, h2w2, hd1, hd3, hd12, hd23]
        · rw [h'] at h1; linarith only [h1, h2w3, hd1, hd2, hd12, hd23]
    have hwc_lin : w_cap' ≤ max ((16 * m + 6 * d3 + 5 * (d1 + d2)) / 15 + 2) (m + d1 + d2 + d3 + 6) :=
      le_trans (min_le_left _ _) (r3ec_lin m d1 d2 d3 w1M w2M w3M h2w1 h2w2 h2w3 hd12 hd23)
    obtain ⟨hw_cap_ge_m0, hwD_ge_m0⟩ := r3cg m d1 d2 d3 w1M w2M w3M hm_lo hd1_lo hd2_ge2 (le_trans hd2_ge2 hd23) hd1_3 rfl
    have hw_cap_ge_m : m ≤ w_cap := hw_cap_ge_m0
    have hwD_ge_m : m ≤ w_D := hwD_ge_m0
    clear hw_cap_ge_m0 hwD_ge_m0
    have hwc_ch : w_cap' = w_cap ∨ w_cap' = w_D' := min_choice _ _
    have hwD_ch : w_D' = w_D ∨ w_D' = w1M + w2M + w3M := min_choice _ _
    clear_value w1M w2M w3M w_cap w_D w_D' w_cap'
    have hpen_le_9m : 2 * w_cap' + 6 * (w1M + w2M + w3M - w_cap') + 24 * (w_D' - w_cap') ≤
        9 * m + 11 * (d1 + d2) + 15 * d3 + 84 := by
      have hsum_w : 2 * (w1M + w2M + w3M) ≤ 3 * m + d1 + d2 + d3 + 12 := by
        dsimp only [L1, L2, L3] at h2w1 h2w2 h2w3; linarith only [h2w1, h2w2, h2w3]
      rcases hwc_ch with h1 | h1 <;> rcases hwD_ch with h2 | h2
      · rw [h1] at hw_cap'_le_wD' ⊢; rw [h2] at hw_cap'_le_wD' hw_D'_le_sum h6wD ⊢; zify [hw_cap'_le_wD', hw_D'_le_sum, le_trans hw_cap'_le_wD' hw_D'_le_sum] at hsum_w h6wD hw_cap_ge_m ⊢; linarith only [hsum_w, h6wD, hw_cap_ge_m]
      · rw [h1] at hw_cap'_le_wD' ⊢; rw [h2] at hw_cap'_le_wD' h6wD ⊢; zify [hw_cap'_le_wD'] at hsum_w h6wD hw_cap_ge_m ⊢; linarith only [hsum_w, h6wD, hw_cap_ge_m]
      · rw [h1, h2]; rw [h2] at hw_D'_le_sum; simp only [Nat.sub_self, mul_zero, add_zero]; zify [hw_D'_le_sum] at hsum_w hwD_ge_m ⊢; linarith only [hsum_w, hwD_ge_m]
      · rw [h1, h2]; simp only [Nat.sub_self, mul_zero, add_zero]; linarith only [hsum_w]
    set c0 := max (w_cap' + m / 17) ((L1 + L2 + L3) / 3 + m / 12)
    have hc0_w : w_cap' + m / 17 ≤ c0 := le_max_left _ _
    have hc0_A : (L1 + L2 + L3) / 3 + m / 12 ≤ c0 := le_max_right _ _
    have hc0_ch : c0 = w_cap' + m / 17 ∨ c0 = (L1 + L2 + L3) / 3 + m / 12 := max_choice _ _
    clear_value c0
    have hc0_cases : 255 * c0 ≤ 287 * m + 102 * d3 + 85 * (d1 + d2) + 510 ∨
        17 * c0 ≤ 18 * m + 17 * (d1 + d2 + d3) + 102 ∨
        12 * c0 ≤ 13 * m + 4 * (d1 + d2 + d3) := by
      rcases hc0_ch with h | h
      · rw [h]
        have hm17 := Nat.mul_div_le m 17
        rcases max_choice ((16 * m + 6 * d3 + 5 * (d1 + d2)) / 15 + 2) (m + d1 + d2 + d3 + 6) with hm' | hm'
        · left; rw [hm'] at hwc_lin; have h15 := Nat.mul_div_le (16 * m + 6 * d3 + 5 * (d1 + d2)) 15; linarith only [hwc_lin, hm17, h15]
        · right; left; rw [hm'] at hwc_lin; linarith only [hwc_lin, hm17]
      · right; right; rw [h]; have h3 := Nat.mul_div_le (L1 + L2 + L3) 3; have h12 := Nat.mul_div_le m 12; dsimp only [L1, L2, L3] at h3 ⊢; linarith only [h3, h12]
    have hphi_ineq : (aR + bR - 2) * c0 + 1 * (2 * w_cap' + 6 * (w1M + w2M + w3M - w_cap') + 24 * (w_D' - w_cap')) <
        1 * (bipE R univ + ∑ v : Fin aR ⊕ Fin bR,
          ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card)) := by
      rw [sum_add_distrib, sum_add_distrib]
      exact r3l_a m d1 d2 d3 w1M w2M w3M w_cap' w_D' c0 eC1_v eC2_v eC3_v
        e12_v e13_v e23_v cr1_v cr2_v cr3_v eR_v (by omega) hd1_lo hd1_3 hd2_ge2 hd2_8 hd12 hd23 hd3_8
        hB_sum_v heC1 heC2 heC3 he12 he13 he23 h2w1 h5w2 h2w3 hpen_le_9m hc0_cases
    have hphi0 := p2_2b (by omega) (le_refl 1) (by omega)
      hw_cap'_le_wD' hw_D'_le_sum R
      (fun v => (attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card)
      (fun v => Nat.add_le_add (Nat.add_le_add (hw1_le v) (hw2_le v)) (hw3_le v))
      E_hi E_mid hEhi_card hEmid_card hcov_hi' hcov_all' hphi_ineq
    exact r3l_4r hm220 hm_hi hd1_lo hd1_3 hd2_ge2 hd2_8 hd12 hd23 hd3_8
      hKn hFE hT2 hBG hJVZ hBp hN2m C1 C2 C3 f hRb hRf
      hfS (fun u v h => (hfAdj u v).mp h) hfD1 hfD2 hfD3
      hM1v hM2v hM3v hw1_le hw2_le hw3_le (by omega) hc0_A hphi0
  ·
    have hchk : chkLoF m d1 d2 d3 = true :=
      r3hc m d1 d2 d3 hm_lo hm_hi hd1_lo hd1_3 hd12 hd2_8 hd23 hd3_8 hsym
    obtain ⟨hst0, hst1, hst2, hvz_deg, hvz_dir_div⟩ := chkLoF_spec m d1 d2 d3 hchk
    clear hchk
    have hm6c : 6 ≤ m := by linarith only [hm_lo]
    have he12_p : e12_v ≤ ePairB L1 d1 w1M L2 d2 := by
      by_cases h11 : d1 = 1 ∧ d2 = 1
      · rw [ePairB, if_pos h11]; obtain ⟨rfl, rfl⟩ := h11
        exact epEq L1 e12_v (eqc_le hm6c hFE hBp hN2m C1 C2 hd12L hd12R)
      · rw [ePairB, if_neg h11]; exact he12
    have he13_p : e13_v ≤ ePairB L1 d1 w1M L3 d3 := by
      by_cases h11 : d1 = 1 ∧ d3 = 1
      · rw [ePairB, if_pos h11]; obtain ⟨rfl, rfl⟩ := h11
        exact epEq L1 e13_v (eqc_le hm6c hFE hBp hN2m C1 C3 hd13L hd13R)
      · rw [ePairB, if_neg h11]; exact he13
    have he23_p : e23_v ≤ ePairB L2 d2 w2M L3 d3 := by
      by_cases h11 : d2 = 1 ∧ d3 = 1
      · rw [ePairB, if_pos h11]; obtain ⟨rfl, rfl⟩ := h11
        exact epEq L2 e23_v (eqc_le hm6c hFE hBp hN2m C2 C3 hd23L hd23R)
      · rw [ePairB, if_neg h11]; exact he23
    set eC1_b := (4 * L1 + (m - 2 - d1) * L1) / 2
    set eC2_b := (4 * L2 + (m - 2 - d2) * L2) / 2
    set eC3_b := (4 * L3 + (m - 2 - d3) * L3) / 2
    set E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
    set e_sub := eC1_b + eC2_b + eC3_b + ePairB L1 d1 w1M L2 d2 + ePairB L1 d1 w1M L3 d3 + ePairB L2 d2 w2M L3 d3
    set pen := 2 * w_cap' + 6 * (w1M + w2M + w3M - w_cap') + 24 * (w_D' - w_cap')
    set C := (100 * (E_tot - e_sub - pen) - 1) / (aR + bR - 2)
    have hE_tot_le : E_tot ≤ eC1_v + eC2_v + eC3_v + e12_v + e13_v + e23_v + cr1_v + cr2_v + cr3_v + eR_v :=
      cd3 _ _ hB_sum_v
    have heC1' : eC1_v ≤ eC1_b := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [mul_comm]; exact heC1)
    have heC2' : eC2_v ≤ eC2_b := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [mul_comm]; exact heC2)
    have heC3' : eC3_v ≤ eC3_b := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [mul_comm]; exact heC3)
    have hesub_ge : eC1_v + eC2_v + eC3_v + e12_v + e13_v + e23_v ≤ e_sub := by
      dsimp only [e_sub]; linarith only [heC1', heC2', heC3', he12_p, he13_p, he23_p]
    have hmul : (aR + bR - 2) * C ≤ 100 * (E_tot - e_sub - pen) - 1 := Nat.mul_div_le _ _
    have hC0_of : E_tot - e_sub - pen = 0 → C = 0 := fun h0 => by dsimp only [C]; rw [h0]; simp
    set t0 := if d3 = 1 then m / 12 else if d2 = 1 ∧ d3 ≤ 3 then m / 28 else if d2 = 1 ∧ d3 = 4 then m / 20 else m / 17
    set t1 := if d3 = 1 then m / 7 else if d2 = 1 ∧ d3 ≤ 3 then m / 17 else if d2 = 1 ∧ d3 = 4 then m / 10 else m / 5
    set t2 := m / 3 - 5
    obtain ⟨ht0_50, ht1_60, ht2_60⟩ := r3tb m d2 d3 hm_lo
    have ht0_5 : 5 ≤ t0 := ht0_50
    have ht1_6 : 6 ≤ t1 := ht1_60
    have ht2_6 : 6 ≤ t2 := ht2_60
    clear ht0_50 ht1_60 ht2_60
    have hst0' : 100 * w_cap' + 100 * t0 ≤ C := hst0
    have hst1_s : 100 * (min w1M (wBH L1 d1 (t0 - 1)) + min w2M (wBH L2 d2 (t0 - 2)) + w3M) + 200 + 100 * t1 ≤ C := hst1
    have hst2_s : 100 * (min w1M (wBH L1 d1 (t1 - 1)) + min w2M (wBH L2 d2 (t1 - 2)) + min w3M (wBH L3 d3 (t1 - 3))) + 500 + 100 * t2 ≤ C := hst2
    set w1_2 := min w1M (wBH L1 d1 (t2 - 1))
    set w2_2 := min w2M (wBH L2 d2 (t2 - 2))
    set w3_2 := min w3M (wBH L3 d3 (t2 - 3))
    set u3 := C - 100 * (w1_2 + w2_2 + w3_2) - 800
    have hvz_deg' : 100 * ((m + 3) / 2 - 1) ≤ u3 := hvz_deg
    have hvz_div' : (100 * aR * aR + (2 * aR - 3)) / (2 * aR - 2) ≤ u3 := hvz_dir_div
    have hpen_eq : pen = 2 * w_cap' + 6 * (w1M + w2M + w3M - w_cap') + 24 * (w_D' - w_cap') := rfl
    clear hst0 hst1 hst2 hvz_deg hvz_dir_div
    clear_value w1M w2M w3M w_cap w_D w_D' w_cap' eC1_b eC2_b eC3_b E_tot e_sub pen C t0 t1 t2
    have hE_ok : e_sub + pen + 1 ≤ E_tot := by
      by_contra hlt
      have hle : E_tot ≤ e_sub + pen := Nat.le_of_not_lt (fun h => hlt h)
      have h0 : E_tot - e_sub - pen = 0 := by rw [Nat.sub_sub]; exact Nat.sub_eq_zero_of_le hle
      have hC0 := hC0_of h0
      linarith only [hC0, hst0', ht0_5]
    have hphi_ineq : (aR + bR - 2) * C + 100 * (2 * w_cap' + 6 * (w1M + w2M + w3M - w_cap') + 24 * (w_D' - w_cap')) <
        100 * (bipE R univ + ∑ v : Fin aR ⊕ Fin bR,
          ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card)) := by
      rw [← hpen_eq, sum_add_distrib, sum_add_distrib]
      change (aR + bR - 2) * C + 100 * pen < 100 * (eR_v + (cr1_v + cr2_v + cr3_v))
      have hsub : (E_tot - e_sub - pen) + (e_sub + pen) = E_tot := by
        rw [Nat.sub_sub]; exact Nat.sub_add_cancel (by linarith only [hE_ok])
      have h1 : 1 ≤ 100 * (E_tot - e_sub - pen) := by
        have : 1 ≤ E_tot - e_sub - pen := by linarith only [hE_ok, hsub]
        linarith only [this]
      have h2 : (aR + bR - 2) * C + 1 ≤ 100 * (E_tot - e_sub - pen) := by
        have := Nat.sub_add_cancel h1; linarith only [hmul, this]
      linarith only [h2, hsub, hE_tot_le, hesub_ge]
    have habR_lo : 3 ≤ aR + bR := by
      change 3 ≤ (m - 1 - d1 - d2 - d3) + (m - 2 - d1 - d2 - d3)
      have h1 := hm_lo; have h2 := hd1_3; have h3 := hd2_8; have h4 := hd3_8
      clear_value w1_2 w2_2 w3_2 u3; clear hE_ok hphi_ineq hE_tot_le heC1' heC2' heC3' hesub_ge hmul hC0_of he12_p he13_p he23_p heC1 heC2 heC3 he12 he13 he23 hcr1_le hcr2_le hcr3_le heR_le hB_sum_v hcross1 hcross2 hcross3 heDc h2w1 h2w2 h2w3 hpen_eq hst0' hst1_s hst2_s hvz_deg' hvz_div'
      omega
    have hphi0 := p2_2b habR_lo (by decide : 1 ≤ 100) (by linarith only [hst0'])
      hw_cap'_le_wD' hw_D'_le_sum R
      (fun v => (attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card)
      (fun v => Nat.add_le_add (Nat.add_le_add (hw1_le v) (hw2_le v)) (hw3_le v))
      E_hi E_mid hEhi_card hEmid_card hcov_hi' hcov_all' hphi_ineq
    clear E_hi E_mid hEhi_card hEmid_card hcov_hi' hcov_all' hphi_ineq hE_ok hE_tot_le heC1' heC2' heC3'
    clear hesub_ge hmul hC0_of he12_p he13_p he23_p heC1 heC2 heC3 he12 he13 he23 hcr1_le hcr2_le hcr3_le
    clear heR_le hB_sum_v hcross1 hcross2 hcross3 heDc h2w1 h2w2 h2w3 hpen_eq
    obtain ⟨K0, h0s, h0_4, h0_c, h0_2c, h0_3c, h0p, h0d⟩ :=
      reex (by decide : 1 ≤ 100) (by omega : 2 * 100 ≤ 100 * t0) hT2 hRb univ
        (fun v => C - 100 * min ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap')
        (by simp; omega)
        (fun v _ => by
          have := Nat.mul_le_mul_left 100 (min_le_right ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap')
          omega) hphi0
    have h0u : ∀ v ∈ K0, 100 * t0 ≤ C - 100 * min ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap' :=
      fun v _ => by
        have := Nat.mul_le_mul_left 100 (min_le_right ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap')
        omega
    have hst1' : 100 * t1 ≤ C - 100 * (min w1M (wBH L1 d1 ((100 * t0) / 100 - 1)) +
        min w2M (wBH L2 d2 ((100 * t0 - 100) / 100 - 1)) + w3M) - 2 * 100 := by
      have heq1 : (100 * t0) / 100 - 1 = t0 - 1 := by omega
      have heq2 : (100 * t0 - 100) / 100 - 1 = t0 - 2 := by omega
      rw [heq1, heq2]
      exact Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' (by linarith only [hst1_s]))
    obtain ⟨K1, h1_4, _, _, _, h1_c, h1_2c, h1_3c, h1u, h1p, h1d⟩ :=
      r3_prD (by omega) hd1_lo (by omega) (by omega) (by decide : 1 ≤ 100)
        (by omega) (by omega) hBG hKn hFE hT2 hBp hN2m C1 C2 C3
        hRb hRf f hfS (fun u v h => (hfAdj u v).mp h) hfD1 hfD2 hM1v hM2v
        K0 h0_4 (fun v _ => hw1_le v) (fun v _ => hw2_le v) (fun v _ => hw3_le v)
        h0_c h0_2c h0_3c h0u h0p h0d hst1'
    clear h0s h0_4 h0_c h0_2c h0_3c h0u h0p h0d hphi0
    have hst2' : 100 * t2 ≤ C - 100 * (min w1M (wBH L1 d1 ((100 * t1) / 100 - 1)) +
        min w2M (wBH L2 d2 ((100 * t1 - 100) / 100 - 1)) +
        min w3M (wBH L3 d3 ((100 * t1 - 2 * 100) / 100 - 1))) - (2 * 100 + 3 * 100) := by
      have heq1 : (100 * t1) / 100 - 1 = t1 - 1 := by omega
      have heq2 : (100 * t1 - 100) / 100 - 1 = t1 - 2 := by omega
      have heq3 : (100 * t1 - 2 * 100) / 100 - 1 = t1 - 3 := by omega
      rw [heq1, heq2, heq3]
      exact Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' (by linarith only [hst2_s]))
    obtain ⟨K2, h2_4, _, _, _, h2_c, h2_2c, h2_3c, h2u, h2p, h2d⟩ :=
      r3_1rD (by omega) hd1_lo (by omega) (by omega) (by decide : 1 ≤ 100)
        (by omega) (by omega) hBG hKn hFE hT2 hBp hN2m C1 C2 C3
        hRb hRf f hfS (fun u v h => (hfAdj u v).mp h) hfD1 hfD2 hfD3
        hM1v hM2v hM3v K1 h1_4 (fun v _ => hw1_le v) (fun v _ => hw2_le v) (fun v _ => hw3_le v)
        h1_c h1_2c h1_3c h1u h1p h1d hst2'
    clear h1_4 h1_c h1_2c h1_3c h1u h1p h1d
    have hst3' : u3 ≤ C - 100 * (min w1M (wBH L1 d1 ((100 * t2) / 100 - 1)) +
        min w2M (wBH L2 d2 ((100 * t2 - 100) / 100 - 1)) +
        min w3M (wBH L3 d3 ((100 * t2 - 2 * 100) / 100 - 1))) - (2 * 100 + 3 * 100 + 3 * 100) := by
      have heq1 : (100 * t2) / 100 - 1 = t2 - 1 := by omega
      have heq2 : (100 * t2 - 100) / 100 - 1 = t2 - 2 := by omega
      have heq3 : (100 * t2 - 2 * 100) / 100 - 1 = t2 - 3 := by omega
      rw [heq1, heq2, heq3]
    clear_value w1_2 w2_2 w3_2 u3
    have hu3_ge200 : 2 * 100 ≤ u3 := by
      have h1 : 3 ≤ (m + 3) / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith only [hm_lo])
      have h2 : 2 * 100 ≤ 100 * ((m + 3) / 2 - 1) := by
        have := Nat.sub_add_cancel (by linarith only [h1] : 1 ≤ (m + 3) / 2)
        linarith only [h1, this]
      exact le_trans h2 hvz_deg'
    obtain ⟨K3, h3_4, _, _, _, h3_c, h3_2c, _, h3u, h3p, h3d⟩ :=
      r3_1rD (by linarith only [hm_lo]) hd1_lo hd2_1c hd3_1c (by decide : 1 ≤ 100)
        (by linarith only [ht2_6]) hu3_ge200 hBG hKn hFE hT2 hBp hN2m C1 C2 C3
        hRb hRf f hfS (fun u v h => (hfAdj u v).mp h) hfD1 hfD2 hfD3
        hM1v hM2v hM3v K2 h2_4 (fun v _ => hw1_le v) (fun v _ => hw2_le v) (fun v _ => hw3_le v)
        h2_c h2_2c h2_3c h2u h2p h2d hst3'
    exact cc_vz (by linarith only [hm_lo]) (by decide : 1 ≤ 100) hJVZ hRb hRf K3 _ h3_4 h3_c h3_2c
      h3u h3p h3d hvz_deg' (r3vz m d1 d2 d3 u3 hm_lo hd1_3 hd2_8 hd3_8 hvz_div')
noncomputable def liftC {a b a' b' m d : ℕ}
    {B : SG (Fin a ⊕ Fin b)} {G' : SG (Fin a' ⊕ Fin b')}
    (f : (Fin a' ⊕ Fin b') ↪ (Fin a ⊕ Fin b))
    (hfAdj : ∀ u v, G'.Adj u v → B.Adj (f u) (f v))
    (hfL : ∀ x : Fin a', ∃ x0 : Fin a, f (inl x) = inl x0)
    (hfR : ∀ y : Fin b', ∃ y0 : Fin b, f (inr y) = inr y0)
    (C : CObj G' m d) : CObj B m d where
  x := fun i => choose (hfL (C.x i))
  y := fun j => choose (hfR (C.y j))
  hx := fun i j hij => C.hx (inl.inj (f.injective (by
    dsimp only at hij
    rw [choose_spec (hfL (C.x i)), choose_spec (hfL (C.x j)), hij])))
  hy := fun i j hij => C.hy (inr.inj (f.injective (by
    dsimp only at hij
    rw [choose_spec (hfR (C.y i)), choose_spec (hfR (C.y j)), hij])))
  hxy := fun i => by
    have h := hfAdj _ _ (C.hxy i)
    rwa [choose_spec (hfL (C.x i)), choose_spec (hfR (C.y i))] at h
  hyx := fun i => by
    have h := hfAdj _ _ (C.hyx i)
    rwa [choose_spec (hfR (C.y i)), choose_spec (hfL (C.x _))] at h
lemma ed_r2 {a b : ℕ} (B : SG (Fin a ⊕ Fin b))
    (A1 A2 : Finset (Fin a)) (Y1 Y2 : Finset (Fin b))
    (hA12 : Disjoint A1 A2) (hY12 : Disjoint Y1 Y2) :
    (univ.filter fun p : Fin a × Fin b => B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∉ A1 ∪ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∧ B.Adj (inl p.1) (inr p.2)).card := by
  let E := univ.filter fun p : Fin a × Fin b => B.Adj (inl p.1) (inr p.2)
  let c : Fin a × Fin b → Fin 6 := fun p =>
    if p.1 ∈ A1 ∧ p.2 ∈ Y1 then 0
    else if p.1 ∈ A2 ∧ p.2 ∈ Y2 then 1
    else if (p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1) then 2
    else if (p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y1) then 3
    else if (p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y2) then 4
    else 5
  have hsum : E.card = ∑ i : Fin 6, (E.filter fun p => c p = i).card := by
    rw [← card_biUnion]
    · congr 1; ext p; simp [mem_biUnion]
    · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      exact hij ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
  rw [hsum, Fin.sum_univ_six]
  have h0 : E.filter (fun p => c p = 0) = univ.filter (fun p => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and]
    split_ifs <;> simp_all
  have h1 : E.filter (fun p => c p = 1) = univ.filter (fun p => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h2 : E.filter (fun p => c p = 2) = univ.filter (fun p => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h3 : E.filter (fun p => c p = 3) = univ.filter (fun p => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and, mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h4 : E.filter (fun p => c p = 4) = univ.filter (fun p => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and, mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h5 : E.filter (fun p => c p = 5) = univ.filter (fun p => p.1 ∉ A1 ∪ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and, mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  rw [h0, h1, h2, h3, h4, h5]
lemma ed_r3 {a b : ℕ} (B : SG (Fin a ⊕ Fin b))
    (A1 A2 A3 : Finset (Fin a)) (Y1 Y2 Y3 : Finset (Fin b))
    (hA12 : Disjoint A1 A2) (hA13 : Disjoint A1 A3) (hA23 : Disjoint A2 A3)
    (hY12 : Disjoint Y1 Y2) (hY13 : Disjoint Y1 Y3) (hY23 : Disjoint Y2 Y3) :
    (univ.filter fun p : Fin a × Fin b => B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 ∧ p.2 ∈ Y3 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y3)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3 ∧ B.Adj (inl p.1) (inr p.2)).card := by
  have h1 := cfp B (A1 ∪ A2 ∪ A3) (Y1 ∪ Y2 ∪ Y3)
  have hsplit_eq : ∀ (S A B' : Finset (Fin a × Fin b)),
      (∀ p, p ∈ S ↔ p ∈ A ∨ p ∈ B') → (∀ p, ¬ (p ∈ A ∧ p ∈ B')) → S.card = A.card + B'.card := by
    intro S A B' hS hD
    rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun p ha hb => hD p ⟨ha, hb⟩)]
    congr 1; ext p; simp only [mem_union, hS]
  have ha12 := Finset.disjoint_left.mp hA12; have ha13 := Finset.disjoint_left.mp hA13; have ha23 := Finset.disjoint_left.mp hA23
  have hy12 := Finset.disjoint_left.mp hY12; have hy13 := Finset.disjoint_left.mp hY13; have hy23 := Finset.disjoint_left.mp hY23
  have h_in_eq : (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3 ∧ B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 ∧ p.2 ∈ Y3 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card := by
    let S0 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3 ∧ B.Adj (inl p.1) (inr p.2)
    let P1 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)
    let P2 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)
    let P3 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 ∧ p.2 ∈ Y3 ∧ B.Adj (inl p.1) (inr p.2)
    let P12 := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)
    let P13 := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)
    let P23 := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)
    have s1 := hsplit_eq S0 P1 (P2 ∪ P3 ∪ P12 ∪ P13 ∪ P23)
      (fun p => by
        simp only [S0, P1, P2, P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨(h1 | h2) | h3, (y1 | y2) | y3, hadj⟩
          · exact Or.inl ⟨h1, y1, hadj⟩
          · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨h1, y2⟩, hadj⟩)))
          · exact Or.inr (Or.inl (Or.inr ⟨Or.inl ⟨h1, y3⟩, hadj⟩))
          · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨h2, y1⟩, hadj⟩)))
          · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl ⟨h2, y2, hadj⟩))))
          · exact Or.inr (Or.inr ⟨Or.inl ⟨h2, y3⟩, hadj⟩)
          · exact Or.inr (Or.inl (Or.inr ⟨Or.inr ⟨h3, y1⟩, hadj⟩))
          · exact Or.inr (Or.inr ⟨Or.inr ⟨h3, y2⟩, hadj⟩)
          · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨h3, y3, hadj⟩))))
        · rintro (⟨h1, y1, hadj⟩ | ((((⟨h2, y2, hadj⟩ | ⟨h3, y3, hadj⟩) | ⟨⟨h1, y2⟩ | ⟨h2, y1⟩, hadj⟩) | ⟨⟨h1, y3⟩ | ⟨h3, y1⟩, hadj⟩) | ⟨⟨h2, y3⟩ | ⟨h3, y2⟩, hadj⟩))
          · exact ⟨Or.inl (Or.inl h1), Or.inl (Or.inl y1), hadj⟩
          · exact ⟨Or.inl (Or.inr h2), Or.inl (Or.inr y2), hadj⟩
          · exact ⟨Or.inr h3, Or.inr y3, hadj⟩
          · exact ⟨Or.inl (Or.inl h1), Or.inl (Or.inr y2), hadj⟩
          · exact ⟨Or.inl (Or.inr h2), Or.inl (Or.inl y1), hadj⟩
          · exact ⟨Or.inl (Or.inl h1), Or.inr y3, hadj⟩
          · exact ⟨Or.inr h3, Or.inl (Or.inl y1), hadj⟩
          · exact ⟨Or.inl (Or.inr h2), Or.inr y3, hadj⟩
          · exact ⟨Or.inr h3, Or.inl (Or.inr y2), hadj⟩)
      (fun p ⟨h1, hr⟩ => by
        simp only [P1, P2, P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at h1 hr
        rcases hr with ((((⟨h, _⟩ | ⟨h, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩) | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩)
        · exact ha12 h1.1 h
        · exact ha13 h1.1 h
        · exact hy12 h1.2.1 h
        · exact ha12 h1.1 h
        · exact hy13 h1.2.1 h
        · exact ha13 h1.1 h
        · exact ha12 h1.1 h
        · exact ha13 h1.1 h)
    have s2 := hsplit_eq (P2 ∪ P3 ∪ P12 ∪ P13 ∪ P23) P2 (P3 ∪ P12 ∪ P13 ∪ P23)
      (fun p => by simp only [mem_union]; tauto)
      (fun p ⟨h1, hr⟩ => by
        simp only [P2, P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at h1 hr
        rcases hr with (((⟨h, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩) | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩)
        · exact ha23 h1.1 h
        · exact ha12 h h1.1
        · exact hy12 h h1.2.1
        · exact ha12 h h1.1
        · exact ha23 h1.1 h
        · exact hy23 h1.2.1 h
        · exact ha23 h1.1 h)
    have s3 := hsplit_eq (P3 ∪ P12 ∪ P13 ∪ P23) P3 (P12 ∪ P13 ∪ P23)
      (fun p => by simp only [mem_union]; tauto)
      (fun p ⟨h1, hr⟩ => by
        simp only [P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at h1 hr
        rcases hr with ((⟨⟨h, _⟩ | ⟨h, _⟩, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩) | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩)
        · exact ha13 h h1.1
        · exact ha23 h h1.1
        · exact ha13 h h1.1
        · exact hy13 h h1.2.1
        · exact ha23 h h1.1
        · exact hy23 h h1.2.1)
    have s4 := hsplit_eq (P12 ∪ P13 ∪ P23) P12 (P13 ∪ P23)
      (fun p => by simp only [mem_union]; tauto)
      (fun p ⟨hl, hr⟩ => by
        simp only [P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr with ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩ | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩
        · exact hy23 h2 h
        · exact ha13 h1 h
        · exact hy23 h2 h
        · exact ha13 h1 h
        · exact hy13 h2 h
        · exact ha23 h1 h
        · exact hy13 h2 h
        · exact ha23 h1 h)
    have s5 := hsplit_eq (P13 ∪ P23) P13 P23
      (fun p => by simp only [mem_union])
      (fun p ⟨hl, hr⟩ => by
        simp only [P13, P23, mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr.1 with ⟨h, _⟩ | ⟨_, h⟩
        · exact ha12 h1 h
        · exact hy23 h h2
        · exact ha23 h h1
        · exact hy12 h2 h)
    change S0.card = P1.card + P2.card + P3.card + P12.card + P13.card + P23.card
    omega
  have h_cr_eq : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3)) ∧
        B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y3)) ∧ B.Adj (inl p.1) (inr p.2)).card := by
    let C0 := univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3)) ∧ B.Adj (inl p.1) (inr p.2)
    let C1' := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)
    let C2' := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)
    let C3' := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y3)) ∧ B.Adj (inl p.1) (inr p.2)
    have t1 := hsplit_eq C0 C1' (C2' ∪ C3')
      (fun p => by
        simp only [C0, C1', C2', C3', mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨ha, hy⟩ | ⟨ha, hy⟩, hadj⟩
          · rcases ha with (h1 | h2) | h3
            · exact Or.inl ⟨Or.inl ⟨h1, hy⟩, hadj⟩
            · exact Or.inr (Or.inl ⟨Or.inl ⟨h2, hy⟩, hadj⟩)
            · exact Or.inr (Or.inr ⟨Or.inl ⟨h3, hy⟩, hadj⟩)
          · rcases hy with (h1 | h2) | h3
            · exact Or.inl ⟨Or.inr ⟨ha, h1⟩, hadj⟩
            · exact Or.inr (Or.inl ⟨Or.inr ⟨ha, h2⟩, hadj⟩)
            · exact Or.inr (Or.inr ⟨Or.inr ⟨ha, h3⟩, hadj⟩)
        · rintro (⟨⟨h1, hy⟩ | ⟨ha, h1⟩, hadj⟩ | (⟨⟨h2, hy⟩ | ⟨ha, h2⟩, hadj⟩ | ⟨⟨h3, hy⟩ | ⟨ha, h3⟩, hadj⟩))
          · exact ⟨Or.inl ⟨Or.inl (Or.inl h1), hy⟩, hadj⟩
          · exact ⟨Or.inr ⟨ha, Or.inl (Or.inl h1)⟩, hadj⟩
          · exact ⟨Or.inl ⟨Or.inl (Or.inr h2), hy⟩, hadj⟩
          · exact ⟨Or.inr ⟨ha, Or.inl (Or.inr h2)⟩, hadj⟩
          · exact ⟨Or.inl ⟨Or.inr h3, hy⟩, hadj⟩
          · exact ⟨Or.inr ⟨ha, Or.inr h3⟩, hadj⟩)
      (fun p ⟨hl, hr⟩ => by
        simp only [C1', C2', C3', mem_union, mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr with ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩
        · exact ha12 h1 h
        · exact h2 (Or.inl (Or.inr h))
        · exact ha13 h1 h
        · exact h2 (Or.inr h)
        · exact h1 (Or.inl (Or.inr h))
        · exact hy12 h2 h
        · exact h1 (Or.inr h)
        · exact hy13 h2 h)
    have t2 := hsplit_eq (C2' ∪ C3') C2' C3'
      (fun p => by simp only [mem_union])
      (fun p ⟨hl, hr⟩ => by
        simp only [C2', C3', mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr.1 with ⟨h, _⟩ | ⟨_, h⟩
        · exact ha23 h1 h
        · exact h2 (mem_union_right _ h)
        · exact h1 (mem_union_right _ h)
        · exact hy23 h2 h)
    change C0.card = C1'.card + C2'.card + C3'.card
    omega
  omega
end Erdos556EvenFinH1
end
open scoped Classical in
open SimpleGraph Finset Erdos556EvenFinH1 in
open Sum (inl inr) in
open Classical (choose choose_spec) in
theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro hCB hKn hT2 hFE hBG hJVZ m hm_lo hm_hi B hBp _hnoEmpty hN2m hB_hasMid
  by_contra hge
  push Not at hge
  have hex1 : ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ B := by
    obtain ⟨d, hd1, _, hcyc⟩ := hB_hasMid; exact ⟨m + d, by omega, hcyc⟩
  obtain ⟨k1, hk1_spec, hk1_min⟩ : ∃ k1 : ℕ, (m ≤ k1 ∧ cycleGraph (2 * k1) ⊑ B) ∧
      (∀ k : ℕ, m ≤ k → k < k1 → ¬ (cycleGraph (2 * k) ⊑ B)) :=
    ⟨Nat.find hex1, Nat.find_spec hex1, fun k hkm hlt hck => Nat.find_min hex1 hlt ⟨hkm, hck⟩⟩
  have hk1_gt : m < k1 := by
    by_contra hle; have heq : k1 = m := by omega
    rw [heq] at hk1_spec; exact hN2m hk1_spec.2
  have hk1_le7 : k1 ≤ m + 7 := by
    obtain ⟨d, _, hd7, hcyc⟩ := hB_hasMid
    by_contra hgt; exact hk1_min (m + d) (by omega) (by omega) hcyc
  let d1 := k1 - m
  have hd1_lo : 1 ≤ d1 := by omega
  have hd1_hi : d1 ≤ 7 := by omega
  have hmd1 : m + d1 = k1 := by omega
  letI : NeZero (m + d1) := ⟨by omega⟩
  obtain ⟨x1, y1, hx1, hy1, hxy1, hyx1⟩ := unpC (by omega : 2 ≤ m + d1) B hBp (by rw [hmd1]; exact hk1_spec.2)
  let C1 : CObj B m d1 :=
    { x := x1, y := y1, hx := hx1, hy := hy1, hxy := hxy1,
      hyx := fun i => by
        have h := hyx1 i
        have heq : i + 1 = ⟨(i.val + 1) % (m + d1), Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ m + d1)]
          have hi := i.isLt; split_ifs with hlt
          · exact (Nat.mod_eq_of_lt hlt).symm
          · change 0 = (i.val + 1) % (m + d1); have : i.val + 1 = m + d1 := (by omega); rw [this, Nat.mod_self]
        rwa [heq] at h }
  obtain ⟨hka1, hkb1, R1, f1, hR1_bip, hf1_side, hf1_adj, hf1L_sub, hf1R_sub, hf1L_surj, hf1R_surj, hR1_card⟩ :=
    extC B hBp C1.lSet C1.rSet C1.lSet_card C1.rSet_card
  have heq_a1 : 4 * m - 1 - (m + d1) = 3 * m - 1 - d1 := by omega
  have heq_b1 : 4 * m - 2 - (m + d1) = 3 * m - 2 - d1 := by omega
  by_cases hex2 : ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ R1
  ·
    obtain ⟨k2, hk2_spec, hk2_min⟩ : ∃ k2 : ℕ, (m ≤ k2 ∧ cycleGraph (2 * k2) ⊑ R1) ∧
        (∀ k : ℕ, m ≤ k → k < k2 → ¬ (cycleGraph (2 * k) ⊑ R1)) :=
      ⟨Nat.find hex2, Nat.find_spec hex2, fun k hkm hlt hck => Nat.find_min hex2 hlt ⟨hkm, hck⟩⟩
    have hR1_copy : R1 ⊑ B := ⟨⟨⟨f1, fun h => (hf1_adj _ _).mp h⟩, f1.injective⟩⟩
    have hk2_ge1 : k1 ≤ k2 := by
      by_contra hlt; exact hk1_min k2 hk2_spec.1 (by omega) (hk2_spec.2.trans hR1_copy)
    let d2 := k2 - m
    have hd12 : d1 ≤ d2 := by omega
    have hmd2 : m + d2 = k2 := by omega
    letI : NeZero (m + d2) := ⟨by omega⟩
    obtain ⟨x2, y2, hx2, hy2, hxy2, hyx2⟩ := unpC (by omega : 2 ≤ m + d2) R1 hR1_bip (by rw [hmd2]; exact hk2_spec.2)
    let C2_R1 : CObj R1 m d2 :=
      { x := x2, y := y2, hx := hx2, hy := hy2, hxy := hxy2,
        hyx := fun i => by
          have h := hyx2 i
          have heq : i + 1 = ⟨(i.val + 1) % (m + d2), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ m + d2)]
            have hi := i.isLt; split_ifs with hlt
            · exact (Nat.mod_eq_of_lt hlt).symm
            · change 0 = (i.val + 1) % (m + d2); have : i.val + 1 = m + d2 := (by omega); rw [this, Nat.mod_self]
          rwa [heq] at h }
    let C2 : CObj B m d2 := liftC f1 (fun u v h => (hf1_adj u v).mp h)
      (fun x => by obtain ⟨x0, hx0, _⟩ := hf1L_sub x; exact ⟨x0, hx0⟩)
      (fun y => by obtain ⟨y0, hy0, _⟩ := hf1R_sub y; exact ⟨y0, hy0⟩) C2_R1
    have hd12L : Disjoint C1.lSet C2.lSet := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx2
      obtain ⟨x0, hfx, hx0⟩ := hf1L_sub (C2_R1.x i)
      have hspec := choose_spec (show ∃ x0, f1 (inl (C2_R1.x i)) = inl x0 from ⟨x0, hfx⟩)
      have heq : choose (show ∃ x0, f1 (inl (C2_R1.x i)) = inl x0 from ⟨x0, hfx⟩) = x0 :=
        inl.inj (hspec.symm.trans hfx)
      exact hx0 (heq ▸ hx1)
    have hd12R : Disjoint C1.rSet C2.rSet := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy2
      obtain ⟨y0, hfy, hy0⟩ := hf1R_sub (C2_R1.y j)
      have hspec := choose_spec (show ∃ y0, f1 (inr (C2_R1.y j)) = inr y0 from ⟨y0, hfy⟩)
      have heq : choose (show ∃ y0, f1 (inr (C2_R1.y j)) = inr y0 from ⟨y0, hfy⟩) = y0 :=
        inr.inj (hspec.symm.trans hfy)
      exact hy0 (heq ▸ hy1)
    have hNM2 : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inC C1 z}) := by
      intro k hk1 hk2 hcyc
      have hcopy : B.induce {z | ¬ inC C1 z} ⊑ R1 := by
        let g : {z : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) // ¬ inC C1 z} → _ := fun ⟨z, hz⟩ =>
          match z, hz with
          | inl x0, hx0 => inl (choose (hf1L_surj x0 hx0))
          | inr y0, hy0 => inr (choose (hf1R_surj y0 hy0))
        have hfg : ∀ z : {z // ¬ inC C1 z}, f1 (g z) = z.val := by
          rintro ⟨z, hz⟩; cases z with
          | inl x0 => exact choose_spec (hf1L_surj x0 hz)
          | inr y0 => exact choose_spec (hf1R_surj y0 hz)
        refine ⟨⟨⟨g, fun {u v} h => (hf1_adj _ _).mpr (by rw [hfg u, hfg v]; exact h)⟩,
          fun u v h => Subtype.ext (by change g u = g v at h; rw [← hfg u, ← hfg v, h])⟩⟩
      exact hk2_min k hk1 (by omega) (hcyc.trans hcopy)
    have hcard_uL2 : (C1.lSet ∪ C2.lSet).card = (m + d1) + (m + d2) := by
      rw [card_union_of_disjoint hd12L, C1.lSet_card, C2.lSet_card]
    have hcard_uR2 : (C1.rSet ∪ C2.rSet).card = (m + d1) + (m + d2) := by
      rw [card_union_of_disjoint hd12R, C1.rSet_card, C2.rSet_card]
    obtain ⟨hka2, hkb2, R2, f2, hR2_bip, hf2_side, hf2_adj, hf2L_sub, hf2R_sub, hf2L_surj, hf2R_surj, hR2_card⟩ :=
      extC B hBp (C1.lSet ∪ C2.lSet) (C1.rSet ∪ C2.rSet) hcard_uL2 hcard_uR2
    by_cases hex3 : ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ R2
    ·
      obtain ⟨k3, hk3_spec, hk3_min⟩ : ∃ k3 : ℕ, (m ≤ k3 ∧ cycleGraph (2 * k3) ⊑ R2) ∧
          (∀ k : ℕ, m ≤ k → k < k3 → ¬ (cycleGraph (2 * k) ⊑ R2)) :=
        ⟨Nat.find hex3, Nat.find_spec hex3, fun k hkm hlt hck => Nat.find_min hex3 hlt ⟨hkm, hck⟩⟩
      have hR2_to_R1 : R2 ⊑ B.induce {z | ¬ inC C1 z} := by
        refine ⟨⟨⟨fun v => ⟨f2 v, by
          cases v with
          | inl x => obtain ⟨x0, hx0, hnot⟩ := hf2L_sub x; rw [hx0]; exact fun h => hnot (mem_union_left _ h)
          | inr y => obtain ⟨y0, hy0, hnot⟩ := hf2R_sub y; rw [hy0]; exact fun h => hnot (mem_union_left _ h)⟩,
          fun h => (hf2_adj _ _).mp h⟩, fun u v h => f2.injective (congrArg Subtype.val h)⟩⟩
      have hk3_ge2 : k2 ≤ k3 := by
        by_contra hlt; exact hNM2 k3 hk3_spec.1 (by omega) (hk3_spec.2.trans hR2_to_R1)
      let d3 := k3 - m
      have hd23 : d2 ≤ d3 := by omega
      have hmd3 : m + d3 = k3 := by omega
      letI : NeZero (m + d3) := ⟨by omega⟩
      obtain ⟨x3, y3, hx3, hy3, hxy3, hyx3⟩ := unpC (by omega : 2 ≤ m + d3) R2 hR2_bip (by rw [hmd3]; exact hk3_spec.2)
      let C3_R2 : CObj R2 m d3 :=
        { x := x3, y := y3, hx := hx3, hy := hy3, hxy := hxy3,
          hyx := fun i => by
            have h := hyx3 i
            have heq : i + 1 = ⟨(i.val + 1) % (m + d3), Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ m + d3)]
              have hi := i.isLt; split_ifs with hlt
              · exact (Nat.mod_eq_of_lt hlt).symm
              · change 0 = (i.val + 1) % (m + d3); have : i.val + 1 = m + d3 := (by omega); rw [this, Nat.mod_self]
            rwa [heq] at h }
      let C3 : CObj B m d3 := liftC f2 (fun u v h => (hf2_adj u v).mp h)
        (fun x => by obtain ⟨x0, hx0, _⟩ := hf2L_sub x; exact ⟨x0, hx0⟩)
        (fun y => by obtain ⟨y0, hy0, _⟩ := hf2R_sub y; exact ⟨y0, hy0⟩) C3_R2
      have hd13L : Disjoint C1.lSet C3.lSet := by
        rw [Finset.disjoint_left]; intro x hx1 hx3
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx3
        obtain ⟨x0, hfx, hx0⟩ := hf2L_sub (C3_R2.x i)
        have hspec := choose_spec (show ∃ x0, f2 (inl (C3_R2.x i)) = inl x0 from ⟨x0, hfx⟩)
        have heq := inl.inj (hspec.symm.trans hfx)
        exact hx0 (mem_union_left _ (heq ▸ hx1))
      have hd13R : Disjoint C1.rSet C3.rSet := by
        rw [Finset.disjoint_left]; intro y hy1 hy3
        obtain ⟨j, _, rfl⟩ := mem_image.mp hy3
        obtain ⟨y0, hfy, hy0⟩ := hf2R_sub (C3_R2.y j)
        have hspec := choose_spec (show ∃ y0, f2 (inr (C3_R2.y j)) = inr y0 from ⟨y0, hfy⟩)
        have heq := inr.inj (hspec.symm.trans hfy)
        exact hy0 (mem_union_left _ (heq ▸ hy1))
      have hd23L : Disjoint C2.lSet C3.lSet := by
        rw [Finset.disjoint_left]; intro x hx2 hx3
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx3
        obtain ⟨x0, hfx, hx0⟩ := hf2L_sub (C3_R2.x i)
        have hspec := choose_spec (show ∃ x0, f2 (inl (C3_R2.x i)) = inl x0 from ⟨x0, hfx⟩)
        have heq := inl.inj (hspec.symm.trans hfx)
        exact hx0 (mem_union_right _ (heq ▸ hx2))
      have hd23R : Disjoint C2.rSet C3.rSet := by
        rw [Finset.disjoint_left]; intro y hy2 hy3
        obtain ⟨j, _, rfl⟩ := mem_image.mp hy3
        obtain ⟨y0, hfy, hy0⟩ := hf2R_sub (C3_R2.y j)
        have hspec := choose_spec (show ∃ y0, f2 (inr (C3_R2.y j)) = inr y0 from ⟨y0, hfy⟩)
        have heq := inr.inj (hspec.symm.trans hfy)
        exact hy0 (mem_union_right _ (heq ▸ hy2))
      have hNM3 : ∀ k : ℕ, m ≤ k → k < m + d3 →
          ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inC C1 z ∧ ¬ inC C2 z}) := by
        intro k hk1 hk2 hcyc
        have hcopy : B.induce {z | ¬ inC C1 z ∧ ¬ inC C2 z} ⊑ R2 := by
          let g : {z : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) // ¬ inC C1 z ∧ ¬ inC C2 z} → _ := fun ⟨z, hz⟩ =>
            match z, hz with
            | inl x0, hx0 => inl (choose (hf2L_surj x0 (fun h => by
                rcases mem_union.mp h with h1 | h2; exact hx0.1 h1; exact hx0.2 h2)))
            | inr y0, hy0 => inr (choose (hf2R_surj y0 (fun h => by
                rcases mem_union.mp h with h1 | h2; exact hy0.1 h1; exact hy0.2 h2)))
          have hfg : ∀ z : {z // ¬ inC C1 z ∧ ¬ inC C2 z}, f2 (g z) = z.val := by
            rintro ⟨z, hz⟩; cases z with
            | inl x0 => exact choose_spec (hf2L_surj x0 (fun h => by
                rcases mem_union.mp h with h1 | h2; exact hz.1 h1; exact hz.2 h2))
            | inr y0 => exact choose_spec (hf2R_surj y0 (fun h => by
                rcases mem_union.mp h with h1 | h2; exact hz.1 h1; exact hz.2 h2))
          refine ⟨⟨⟨g, fun {u v} h => (hf2_adj _ _).mpr (by rw [hfg u, hfg v]; exact h)⟩,
            fun u v h => Subtype.ext (by change g u = g v at h; rw [← hfg u, ← hfg v, h])⟩⟩
        exact hk3_min k hk1 (by omega) (hcyc.trans hcopy)
      have hcard_uL3 : (C1.lSet ∪ C2.lSet ∪ C3.lSet).card = (m + d1) + (m + d2) + (m + d3) := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13L, hd23L⟩),
          hcard_uL2, C3.lSet_card]
      have hcard_uR3 : (C1.rSet ∪ C2.rSet ∪ C3.rSet).card = (m + d1) + (m + d2) + (m + d3) := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13R, hd23R⟩),
          hcard_uR2, C3.rSet_card]
      obtain ⟨hka3, hkb3, R3, f3, hR3_bip, hf3_side, hf3_adj, hf3L_sub, hf3R_sub, hf3L_surj, hf3R_surj, hR3_card⟩ :=
        extC B hBp (C1.lSet ∪ C2.lSet ∪ C3.lSet) (C1.rSet ∪ C2.rSet ∪ C3.rSet)
          hcard_uL3 hcard_uR3
      have heq_a3 : 4 * m - 1 - ((m + d1) + (m + d2) + (m + d3)) = m - 1 - d1 - d2 - d3 := by omega
      have heq_b3 : 4 * m - 2 - ((m + d1) + (m + d2) + (m + d3)) = m - 2 - d1 - d2 - d3 := by omega
      let e3 : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ≃
          (Fin (4 * m - 1 - ((m + d1) + (m + d2) + (m + d3))) ⊕ Fin (4 * m - 2 - ((m + d1) + (m + d2) + (m + d3)))) :=
        Equiv.sumCongr (finCongr heq_a3.symm) (finCongr heq_b3.symm)
      let R3' : SimpleGraph (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) :=
        { Adj := fun u v => R3.Adj (e3 u) (e3 v), symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h.ne rfl⟩ }
      let f3' : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
        e3.toEmbedding.trans f3
      have hdecomp3 := ed_r3 B C1.lSet C2.lSet C3.lSet C1.rSet C2.rSet C3.rSet
        hd12L hd13L hd23L hd12R hd13R hd23R
      have hR3'_eq : bipE R3' univ =
          (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
            p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet ∧
              B.Adj (inl p.1) (inr p.2)).card := by
        rw [← hR3_card]; unfold bipE
        refine card_bij (fun p _ => (finCongr heq_a3.symm p.1, finCongr heq_b3.symm p.2)) ?_ ?_ ?_
        · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact hp
        · intro p1 _ p2 _ h; exact Prod.ext ((finCongr heq_a3.symm).injective (congrArg Prod.fst h)) ((finCongr heq_b3.symm).injective (congrArg Prod.snd h))
        · intro q hq; refine ⟨((finCongr heq_a3.symm).symm q.1, (finCongr heq_b3.symm).symm q.2), ?_, by simp⟩
          simp only [mem_filter, mem_univ, true_and] at hq ⊢
          change R3.Adj (e3 (inl ((finCongr heq_a3.symm).symm q.1))) (e3 (inr ((finCongr heq_b3.symm).symm q.2)))
          simpa [e3] using hq
      rw [← hR3'_eq] at hdecomp3
      exact close_r3 hm_lo hm_hi hd1_lo hd1_hi hd12 hd23 hkb3 hCB hKn hFE hT2 hBG hJVZ
        hBp hN2m (fun k hk1 hk2 => hk1_min k hk1 (by omega)) hge C1 C2 C3
        hd12L hd12R hd13L hd13R hd23L hd23R hNM2 hNM3
        f3' (fun u v h => by have := hR3_bip (e3 u) (e3 v) h; cases u <;> cases v <;> exact this)
        (fun v => by have := hf3_side (e3 v); cases v <;> simpa [f3', e3] using this)
        (fun u v => hf3_adj (e3 u) (e3 v))
        (fun x => hf3L_sub (finCongr heq_a3.symm x)) (fun y => hf3R_sub (finCongr heq_b3.symm y))
        (fun x0 hx0 => by obtain ⟨x, hx⟩ := hf3L_surj x0 hx0; exact ⟨(finCongr heq_a3.symm).symm x, by simpa [f3', e3] using hx⟩)
        (fun y0 hy0 => by obtain ⟨y, hy⟩ := hf3R_surj y0 hy0; exact ⟨(finCongr heq_b3.symm).symm y, by simpa [f3', e3] using hy⟩)
        hdecomp3
    ·
      have heq_a2 : 4 * m - 1 - ((m + d1) + (m + d2)) = 2 * m - 1 - d1 - d2 := by omega
      have heq_b2 : 4 * m - 2 - ((m + d1) + (m + d2)) = 2 * m - 2 - d1 - d2 := by omega
      let e2 : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ≃
          (Fin (4 * m - 1 - ((m + d1) + (m + d2))) ⊕ Fin (4 * m - 2 - ((m + d1) + (m + d2)))) :=
        Equiv.sumCongr (finCongr heq_a2.symm) (finCongr heq_b2.symm)
      let R2' : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) :=
        { Adj := fun u v => R2.Adj (e2 u) (e2 v), symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h.ne rfl⟩ }
      let f2' : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
        e2.toEmbedding.trans f2
      have hdecomp2 := ed_r2 B C1.lSet C2.lSet C1.rSet C2.rSet hd12L hd12R
      have hR2'_eq : bipE R2' univ =
          (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
            p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∧
              B.Adj (inl p.1) (inr p.2)).card := by
        rw [← hR2_card]; unfold bipE
        refine card_bij (fun p _ => (finCongr heq_a2.symm p.1, finCongr heq_b2.symm p.2)) ?_ ?_ ?_
        · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact hp
        · intro p1 _ p2 _ h; exact Prod.ext ((finCongr heq_a2.symm).injective (congrArg Prod.fst h)) ((finCongr heq_b2.symm).injective (congrArg Prod.snd h))
        · intro q hq; refine ⟨((finCongr heq_a2.symm).symm q.1, (finCongr heq_b2.symm).symm q.2), ?_, by simp⟩
          simp only [mem_filter, mem_univ, true_and] at hq ⊢
          change R2.Adj (e2 (inl ((finCongr heq_a2.symm).symm q.1))) (e2 (inr ((finCongr heq_b2.symm).symm q.2)))
          simpa [e2] using hq
      rw [← hR2'_eq] at hdecomp2
      exact close_r2 hm_lo hm_hi hd1_lo hd1_hi hd12 hkb2 hCB hKn hFE hT2 hBG hJVZ
        hBp hN2m (fun k hk1 hk2 => hk1_min k hk1 (by omega)) hge C1 C2 hd12L hd12R hNM2
        f2' (fun u v h => by have := hR2_bip (e2 u) (e2 v) h; cases u <;> cases v <;> exact this)
        (fun k hkm hcyc => hex3 ⟨k, hkm, hcyc.trans ⟨⟨⟨e2, fun h => h⟩, e2.injective⟩⟩⟩)
        (fun v => by have := hf2_side (e2 v); cases v <;> simpa [f2', e2] using this)
        (fun u v => hf2_adj (e2 u) (e2 v))
        (fun x => hf2L_sub (finCongr heq_a2.symm x)) (fun y => hf2R_sub (finCongr heq_b2.symm y))
        (fun x0 hx0 => by obtain ⟨x, hx⟩ := hf2L_surj x0 hx0; exact ⟨(finCongr heq_a2.symm).symm x, by simpa [f2', e2] using hx⟩)
        (fun y0 hy0 => by obtain ⟨y, hy⟩ := hf2R_surj y0 hy0; exact ⟨(finCongr heq_b2.symm).symm y, by simpa [f2', e2] using hy⟩)
        hdecomp2
  ·
    let e1 : (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) ≃
        (Fin (4 * m - 1 - (m + d1)) ⊕ Fin (4 * m - 2 - (m + d1))) :=
      Equiv.sumCongr (finCongr heq_a1.symm) (finCongr heq_b1.symm)
    let R1' : SimpleGraph (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) :=
      { Adj := fun u v => R1.Adj (e1 u) (e1 v), symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h.ne rfl⟩ }
    let f1' : (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
      e1.toEmbedding.trans f1
    have hR1'_card : (univ.filter fun p : Fin (3 * m - 1 - d1) × Fin (3 * m - 2 - d1) =>
        R1'.Adj (inl p.1) (inr p.2)).card =
        (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
          p.1 ∉ C1.lSet ∧ p.2 ∉ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card := by
      rw [← hR1_card]
      refine card_bij (fun p _ => (finCongr heq_a1.symm p.1, finCongr heq_b1.symm p.2)) ?_ ?_ ?_
      · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact hp
      · intro p1 _ p2 _ h; exact Prod.ext ((finCongr heq_a1.symm).injective (congrArg Prod.fst h)) ((finCongr heq_b1.symm).injective (congrArg Prod.snd h))
      · intro q hq; refine ⟨((finCongr heq_a1.symm).symm q.1, (finCongr heq_b1.symm).symm q.2), ?_, by simp⟩
        simp only [mem_filter, mem_univ, true_and] at hq ⊢
        change R1.Adj (e1 (inl ((finCongr heq_a1.symm).symm q.1))) (e1 (inr ((finCongr heq_b1.symm).symm q.2)))
        simpa [e1] using hq
    exact close_r1 hm_lo hm_hi hd1_lo hd1_hi hCB hKn hFE hT2 hBG hJVZ
      hBp hN2m (fun k hk1 hk2 => hk1_min k hk1 (by omega)) hge C1 f1'
      (fun u v h => by have := hR1_bip (e1 u) (e1 v) h; cases u <;> cases v <;> exact this)
      (fun k hkm hcyc => hex2 ⟨k, hkm, hcyc.trans ⟨⟨⟨e1, fun h => h⟩, e1.injective⟩⟩⟩)
      (fun v => by have := hf1_side (e1 v); cases v <;> simpa [f1', e1] using this)
      (fun u v => hf1_adj (e1 u) (e1 v))
      (fun x => hf1L_sub (finCongr heq_a1.symm x)) (fun y => hf1R_sub (finCongr heq_b1.symm y))
      (fun x0 hx0 => by obtain ⟨x, hx⟩ := hf1L_surj x0 hx0; exact ⟨(finCongr heq_a1.symm).symm x, by simpa [f1', e1] using hx⟩)
      (fun y0 hy0 => by obtain ⟨y, hy⟩ := hf1R_surj y0 hy0; exact ⟨(finCongr heq_b1.symm).symm y, by simpa [f1', e1] using hy⟩)
      hR1'_card
