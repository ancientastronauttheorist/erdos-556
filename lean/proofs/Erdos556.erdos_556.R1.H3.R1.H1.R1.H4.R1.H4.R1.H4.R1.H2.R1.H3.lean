import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
section
open SimpleGraph Finset
open Sum (inl inr)
open Classical (choose choose_spec)
open Fintype (card_sum)
open Nat (mod_lt mod_eq_of_lt mul_div_le)
open scoped Classical
namespace E556H2H3
private lemma fv1 {n : ℕ} [NeZero n] (hn : 2 <= n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  . exact mod_eq_of_lt h
  . have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]
private lemma fin_sub_one_eq_add_one {n : ℕ} [NeZero n] (hn : 2 <= n) (x y : Fin n)
    (h : (y - x).val = 1) : y = x + 1 := by
  have h1 : y - x = 1 := by
    apply Fin.ext
    rw [h, Fin.val_one', mod_eq_of_lt (by omega : 1 < n)]
  exact eq_add_of_sub_eq' h1
private lemma cycleGraph_of_seq {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero (2 * k)] (hk : 2 <= k)
    (f : Fin (2 * k) -> V) (hinj : Function.Injective f)
    (hstep : ∀ t : Fin (2 * k), G.Adj (f t) (f (t + 1))) :
    cycleGraph (2 * k) ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro u v huv
  rcases SimpleGraph.cycleGraph_adj'.mp huv with h | h
  . have hu : u = v + 1 := fin_sub_one_eq_add_one (by omega : 2 <= 2 * k) v u h
    rw [hu]; exact (hstep v).symm
  . have hv : v = u + 1 := fin_sub_one_eq_add_one (by omega : 2 <= 2 * k) u v h
    rw [hv]; exact hstep u
private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α -> Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← card_union_of_disjoint]
  . congr 1; ext x; simp only [mem_union, mem_filter]; tauto
  . rw [Finset.disjoint_left]; intro x h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
private lemma upBC {a b L : ℕ} [NeZero L] (hL : 2 <= L)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hcyc : cycleGraph (2 * L) ⊑ G) :
    ∃ (x : Fin L -> Fin a) (y : Fin L -> Fin b),
      Function.Injective x /\ Function.Injective y ∧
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
    rw [this, Fin.val_one', mod_eq_of_lt (by omega : 1 < 2 * L)]
  have hshift : ∃ f : Fin (2 * L) -> Fin a ⊕ Fin b,
      Function.Injective f /\ (∀ t : Fin (2 * L), G.Adj (f t) (f (t + 1))) /\ (f 0).isLeft := by
    by_cases h0 : (copy 0).isLeft
    . exact ⟨copy, copy.injective, hstep0, h0⟩
    . refine ⟨fun t => copy (t + 1), ?_, ?_, ?_⟩
      . intro u v huv; exact add_right_cancel (copy.injective huv)
      . intro t; exact hstep0 (t + 1)
      . have hadj := hstep0 0
        rcases hbip _ _ hadj with ⟨hl, _⟩ | ⟨_, hr⟩
        . exact (h0 hl).elim
        . simpa using hr
  obtain ⟨f, hfinj, hfstep, hf0⟩ := hshift
  have hpar : ∀ k : ℕ, (hk : k < 2 * L) →
      (k % 2 = 0 -> (f ⟨k, hk⟩).isLeft) /\ (k % 2 = 1 -> (f ⟨k, hk⟩).isRight) := by
    intro k
    induction k with
    | zero => intro hk; refine ⟨fun _ => hf0, fun h => by omega⟩
    | succ k ih =>
      intro hk
      have hk' : k < 2 * L := by omega
      have hprev := ih hk'
      have hsucc : (⟨k, hk'⟩ : Fin (2 * L)) + 1 = ⟨k + 1, hk⟩ := by
        apply Fin.ext; rw [fv1 (by omega : 2 <= 2 * L)]; simp [hk]
      have hadj := hfstep ⟨k, hk'⟩
      rw [hsucc] at hadj
      refine ⟨fun he => ?_, fun ho => ?_⟩
      . have hr : (f ⟨k, hk'⟩).isRight := hprev.2 (by omega)
        rcases hbip _ _ hadj with ⟨hl, _⟩ | ⟨_, hl⟩
        . cases hfk : f ⟨k, hk'⟩ <;> simp [hfk] at hr hl
        . exact hl
      . have hl : (f ⟨k, hk'⟩).isLeft := hprev.1 (by omega)
        rcases hbip _ _ hadj with ⟨_, hr⟩ | ⟨hr, _⟩
        . exact hr
        . cases hfk : f ⟨k, hk'⟩ <;> simp [hfk] at hr hl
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
  let x : Fin L -> Fin a := fun i => choose (hx_ex i)
  let y : Fin L -> Fin b := fun i => choose (hy_ex i)
  have hx_eq : ∀ i : Fin L, f ⟨2 * i.val, by omega⟩ = inl (x i) :=
    fun i => choose_spec (hx_ex i)
  have hy_eq : ∀ i : Fin L, f ⟨2 * i.val + 1, by omega⟩ = inr (y i) :=
    fun i => choose_spec (hy_ex i)
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  . intro i j hij
    have h1 : f ⟨2 * i.val, by omega⟩ = f ⟨2 * j.val, by omega⟩ := by rw [hx_eq i, hx_eq j, hij]
    have h2 : 2 * i.val = 2 * j.val := congrArg Fin.val (hfinj h1)
    exact Fin.ext (by omega)
  . intro i j hij
    have h1 : f ⟨2 * i.val + 1, by omega⟩ = f ⟨2 * j.val + 1, by omega⟩ := by
      rw [hy_eq i, hy_eq j, hij]
    have h2 : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val (hfinj h1)
    exact Fin.ext (by omega)
  . intro i
    have hadj := hfstep ⟨2 * i.val, by omega⟩
    have hsucc : (⟨2 * i.val, by omega⟩ : Fin (2 * L)) + 1 = ⟨2 * i.val + 1, by omega⟩ := by
      apply Fin.ext; rw [fv1 (by omega : 2 <= 2 * L)]
      have hlt : 2 * i.val + 1 < 2 * L := by omega
      simp [hlt]
    rw [hsucc, hx_eq i, hy_eq i] at hadj; exact hadj
  . intro i
    have hi1 : (i + 1).val < L := (i + 1).isLt
    have hadj := hfstep ⟨2 * i.val + 1, by omega⟩
    have hsucc : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * L)) + 1 =
        ⟨2 * (i + 1).val, by omega⟩ := by
      apply Fin.ext; dsimp only
      rw [fv1 (by omega : 2 <= 2 * L), fv1 hL]
      dsimp only; split_ifs <;> omega
    rw [hsucc, hy_eq i, hx_eq (i + 1)] at hadj; exact hadj
private def pbB {a b a' b' : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (fL : Fin a' -> Fin a) (fR : Fin b' -> Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    SimpleGraph (Fin a' ⊕ Fin b') :=
  { Adj := fun u v => match u, v with
      | inl x, inl y => G.Adj (inl (fL x)) (inl (fL y))
      | inl x, inr y => G.Adj (inl (fL x)) (inr (fR y))
      | inr x, inl y => G.Adj (inr (fR x)) (inl (fL y))
      | inr x, inr y => G.Adj (inr (fR x)) (inr (fR y))
    symm := ⟨fun u v h => by cases u <;> cases v <;> exact h.symm⟩
    loopless := ⟨fun u h => by cases u <;> exact h.ne rfl⟩ }
private lemma pbB_isBip {a b a' b' : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (fL : Fin a' -> Fin a) (fR : Fin b' -> Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    ∀ u v, (pbB G fL fR hfL hfR).Adj u v →
      (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft) := by
  intro u v huv; cases u <;> cases v <;> exact hbip _ _ huv
private lemma pbB_copy {a b a' b' : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (fL : Fin a' -> Fin a) (fR : Fin b' -> Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    pbB G fL fR hfL hfR ⊑ G := by
  refine ⟨⟨⟨Sum.map fL fR, fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
  intro u v huv; cases u <;> cases v <;> dsimp only [Sum.map] at huv
  . exact congrArg inl (hfL (Sum.inl.inj huv))
  . cases huv
  . cases huv
  . exact congrArg inr (hfR (Sum.inr.inj huv))
private structure CycO {a b : ℕ} (B : SimpleGraph (Fin a ⊕ Fin b)) (m d : ℕ) where
  x : Fin (m + d) -> Fin a
  y : Fin (m + d) -> Fin b
  hx : Function.Injective x
  hy : Function.Injective y
  hxy : ∀ i : Fin (m + d), B.Adj (inl (x i)) (inr (y i))
  hyx : ∀ i : Fin (m + d), B.Adj (inr (y i))
    (inl (x ⟨(i.val + 1) % (m + d), mod_lt _ (by have := i.isLt; omega)⟩))
private def CycO.lS {a b m d : ℕ} {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C : CycO B m d) : Finset (Fin a) := univ.image C.x
private def CycO.rS {a b m d : ℕ} {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C : CycO B m d) : Finset (Fin b) := univ.image C.y
private lemma CycO.lS_card {a b m d : ℕ} {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C : CycO B m d) : C.lS.card = m + d := by
  rw [CycO.lS, card_image_of_injective _ C.hx, Finset.card_fin]
private lemma CycO.rS_card {a b m d : ℕ} {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C : CycO B m d) : C.rS.card = m + d := by
  rw [CycO.rS, card_image_of_injective _ C.hy, Finset.card_fin]
private def zFin {L : ℕ} [NeZero L] (z : ZMod L) : Fin L := ⟨z.val, ZMod.val_lt z⟩
private lemma zFin_injective {L : ℕ} [NeZero L] : Function.Injective (@zFin L _) :=
  fun _ _ h => ZMod.val_injective L (congrArg Fin.val h)
private noncomputable def attS {a b m d : ℕ} [NeZero (m + d)]
    {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycO B m d) (v : Fin a ⊕ Fin b) :
    Finset (ZMod (m + d)) :=
  match v with
  | inl u => univ.filter fun j : ZMod (m + d) => B.Adj (inl u) (inr (C.y (zFin j)))
  | inr w => univ.filter fun i : ZMod (m + d) => B.Adj (inl (C.x (zFin i))) (inr w)
private def inC {a b m d : ℕ} {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C : CycO B m d) (v : Fin a ⊕ Fin b) : Prop :=
  match v with
  | inl u => u ∈ C.lS
  | inr w => w ∈ C.rS
private lemma attS_forb_step {a b m d : ℕ} (hm : 5 <= m) (hd : 1 <= d)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycO B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hNM : ∀ k : ℕ, m <= k -> k < m + d →
      ¬ (cycleGraph (2 * k) ⊑ B.induce {z | inC C z \/ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x ∈ attS C v, ∀ t : ℕ, 2 <= t -> t <= d + 1 →
      (((x.val + t) % (m + d) : ℕ) : ZMod (m + d)) ∉ attS C v := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro x hx t ht2 htd hx2
  let k := L - t + 1
  have hk_ge : m <= k := by omega
  have hk_lt : k < L := by omega
  have hk2 : 2 <= k := by omega
  let S : Set (Fin a ⊕ Fin b) := {z | inC C z \/ z = v}
  have hmemC_x : ∀ i : Fin L, inl (C.x i) ∈ S := fun i => Or.inl (mem_image_of_mem _ (mem_univ i))
  have hmemC_y : ∀ i : Fin L, inr (C.y i) ∈ S := fun i => Or.inl (mem_image_of_mem _ (mem_univ i))
  have hmem_v : v ∈ S := Or.inr rfl
  have hneq_x : ∀ i : Fin L, inl (C.x i) ≠ v := fun i h => hv (h ▸ mem_image_of_mem _ (mem_univ i))
  have hneq_y : ∀ i : Fin L, inr (C.y i) ≠ v := fun i h => hv (h ▸ mem_image_of_mem _ (mem_univ i))
  apply hNM k hk_ge hk_lt
  cases v with
  | inl u =>
    have hx_adj : B.Adj (inl u) (inr (C.y (zFin x))) := (mem_filter.mp hx).2
    have hx2_adj : B.Adj (inl u) (inr (C.y ⟨(x.val + t) % L, mod_lt _ (by omega)⟩)) := by
      have h2 := (mem_filter.mp hx2).2
      convert h2 using 3
      apply Fin.ext; dsimp only [zFin]
      rw [ZMod.val_natCast_of_lt (mod_lt _ (by omega))]
    let f : Fin (2 * k) -> S := fun idx =>
      if idx.val = 0 then ⟨inl u, hmem_v⟩
      else if idx.val % 2 = 1 then
        ⟨inr (C.y ⟨(x.val + t + idx.val / 2) % L, mod_lt _ (by omega)⟩), hmemC_y _⟩
      else
        ⟨inl (C.x ⟨(x.val + t + idx.val / 2) % L, mod_lt _ (by omega)⟩), hmemC_x _⟩
    letI : NeZero (2 * k) := ⟨by omega⟩
    refine cycleGraph_of_seq hk2 f ?_ ?_
    . intro i j hij
      have hval : (f i).val = (f j).val := congrArg Subtype.val hij
      dsimp only [f] at hval
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      . exact Fin.ext (by omega)
      . simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hjo
        exact absurd hval.symm (hneq_x _)
      . simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hio
        exact absurd hval (hneq_x _)
      . simp only [hi0, hj0, ↓reduceIte] at hval
        have hi := i.isLt; have hj := j.isLt
        by_cases hio : i.val % 2 = 1 <;> by_cases hjo : j.val % 2 = 1
        . simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hy (Sum.inr.inj hval))
          have h1 : i.val / 2 < L := by omega
          have h2 : j.val / 2 < L := by omega
          have hmod : (i.val / 2) % L = (j.val / 2) % L := by
            have : ((x.val + t) + i.val / 2) % L = ((x.val + t) + j.val / 2) % L := heq
            have hsub : ∀ a b c : ℕ, a < L -> b < L -> (c + a) % L = (c + b) % L -> a = b := by
              intro a b c ha hb hab
              have hmod1 : (c % L + a) % L = (c % L + b) % L := by
                rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
              have hcl := mod_lt c (by omega : 0 < L)
              have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
                split_ifs with hlt
                . exact mod_eq_of_lt hlt
                . exact (Nat.mod_eq_sub_mod (by omega)).trans (mod_eq_of_lt (by omega))
              have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
                split_ifs with hlt
                . exact mod_eq_of_lt hlt
                . exact (Nat.mod_eq_sub_mod (by omega)).trans (mod_eq_of_lt (by omega))
              rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
            rw [mod_eq_of_lt h1, mod_eq_of_lt h2]
            exact hsub _ _ (x.val + t) h1 h2 this
          rw [mod_eq_of_lt h1, mod_eq_of_lt h2] at hmod
          exact Fin.ext (by omega)
        . simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        . simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        . simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hx (Sum.inl.inj hval))
          have h1 : i.val / 2 < L := by omega
          have h2 : j.val / 2 < L := by omega
          have hsub : ∀ a b c : ℕ, a < L -> b < L -> (c + a) % L = (c + b) % L -> a = b := by
            intro a b c ha hb hab
            have hcl := mod_lt c (by omega : 0 < L)
            have hmod1 : (c % L + a) % L = (c % L + b) % L := by
              rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
            have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
              split_ifs with hlt
              . exact mod_eq_of_lt hlt
              . exact (Nat.mod_eq_sub_mod (by omega)).trans (mod_eq_of_lt (by omega))
            have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
              split_ifs with hlt
              . exact mod_eq_of_lt hlt
              . exact (Nat.mod_eq_sub_mod (by omega)).trans (mod_eq_of_lt (by omega))
            rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
          have := hsub _ _ (x.val + t) h1 h2 heq
          exact Fin.ext (by omega)
    . intro i
      have hi := i.isLt
      have hsucc := fv1 (by omega : 2 <= 2 * k) i
      change B.Adj (f i).val (f (i + 1)).val
      dsimp only [f]
      by_cases hi0 : i.val = 0
      . have hi1 : (i + 1).val = 1 := by rw [hsucc, if_pos (by omega)]; omega
        simp only [hi0, hi1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
          show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        exact hx2_adj
      . by_cases hilast : i.val = 2 * k - 1
        . have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          have hio : i.val % 2 = 1 := by omega
          simp only [hi0, hio, hi1, ↓reduceIte]
          have hidx : (⟨(x.val + t + i.val / 2) % L, mod_lt _ (by omega)⟩ : Fin L) = zFin x := by
            apply Fin.ext; dsimp only [zFin]
            have hsum : x.val + t + i.val / 2 = x.val + L := by omega
            rw [hsum, Nat.add_mod_right, mod_eq_of_lt (ZMod.val_lt x)]
          rw [hidx]; exact hx_adj.symm
        . have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          have hi1_ne0 : (i + 1).val ≠ 0 := by omega
          by_cases hio : i.val % 2 = 1
          . have hi1_even : (i + 1).val % 2 ≠ 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_even, ↓reduceIte]
            let idx0 : Fin L := ⟨(x.val + t + i.val / 2) % L, mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (i + 1).val / 2 = i.val / 2 + 1 := by omega
            rw [hdiv, Nat.mod_add_mod]; congr 1
          . have hi1_odd : (i + 1).val % 2 = 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_odd, ↓reduceIte]
            have hdiv : (i + 1).val / 2 = i.val / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(x.val + t + i.val / 2) % L, mod_lt _ (by omega)⟩
  | inr w =>
    have hx_adj : B.Adj (inl (C.x (zFin x))) (inr w) := (mem_filter.mp hx).2
    have hx2_adj : B.Adj (inl (C.x ⟨(x.val + t) % L, mod_lt _ (by omega)⟩)) (inr w) := by
      have h2 := (mem_filter.mp hx2).2
      convert h2 using 3
      apply Fin.ext; dsimp only [zFin]
      rw [ZMod.val_natCast_of_lt (mod_lt _ (by omega))]
    let f : Fin (2 * k) -> S := fun idx =>
      if idx.val = 0 then ⟨inr w, hmem_v⟩
      else if idx.val % 2 = 1 then
        ⟨inl (C.x ⟨(x.val + t + idx.val / 2) % L, mod_lt _ (by omega)⟩), hmemC_x _⟩
      else
        ⟨inr (C.y ⟨(x.val + t + (idx.val / 2 - 1)) % L, mod_lt _ (by omega)⟩), hmemC_y _⟩
    letI : NeZero (2 * k) := ⟨by omega⟩
    refine cycleGraph_of_seq hk2 f ?_ ?_
    . intro i j hij
      have hval : (f i).val = (f j).val := congrArg Subtype.val hij
      dsimp only [f] at hval
      have hsub : ∀ a b c : ℕ, a < L -> b < L -> (c + a) % L = (c + b) % L -> a = b := by
        intro a b c ha hb hab
        have hcl := mod_lt c (by omega : 0 < L)
        have hmod1 : (c % L + a) % L = (c % L + b) % L := by
          rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
        have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
          split_ifs with hlt
          . exact mod_eq_of_lt hlt
          . exact (Nat.mod_eq_sub_mod (by omega)).trans (mod_eq_of_lt (by omega))
        have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
          split_ifs with hlt
          . exact mod_eq_of_lt hlt
          . exact (Nat.mod_eq_sub_mod (by omega)).trans (mod_eq_of_lt (by omega))
        rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      . exact Fin.ext (by omega)
      . simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hjo
        exact absurd hval.symm (hneq_y _)
      . simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hio
        exact absurd hval (hneq_y _)
      . simp only [hi0, hj0, ↓reduceIte] at hval
        have hi := i.isLt; have hj := j.isLt
        by_cases hio : i.val % 2 = 1 <;> by_cases hjo : j.val % 2 = 1
        . simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hx (Sum.inl.inj hval))
          have := hsub (i.val / 2) (j.val / 2) (x.val + t) (by omega) (by omega) heq
          exact Fin.ext (by omega)
        . simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        . simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        . simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hy (Sum.inr.inj hval))
          have := hsub (i.val / 2 - 1) (j.val / 2 - 1) (x.val + t) (by omega) (by omega) heq
          exact Fin.ext (by omega)
    . intro i
      have hi := i.isLt
      have hsucc := fv1 (by omega : 2 <= 2 * k) i
      change B.Adj (f i).val (f (i + 1)).val
      dsimp only [f]
      by_cases hi0 : i.val = 0
      . have hi1 : (i + 1).val = 1 := by rw [hsucc, if_pos (by omega)]; omega
        simp only [hi0, hi1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
          show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        exact hx2_adj.symm
      . by_cases hilast : i.val = 2 * k - 1
        . have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          have hio : i.val % 2 = 1 := by omega
          simp only [hi0, hio, hi1, ↓reduceIte]
          have hidx : (⟨(x.val + t + i.val / 2) % L, mod_lt _ (by omega)⟩ : Fin L) = zFin x := by
            apply Fin.ext; dsimp only [zFin]
            have hsum : x.val + t + i.val / 2 = x.val + L := by omega
            rw [hsum, Nat.add_mod_right, mod_eq_of_lt (ZMod.val_lt x)]
          rw [hidx]; exact hx_adj
        . have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          have hi1_ne0 : (i + 1).val ≠ 0 := by omega
          by_cases hio : i.val % 2 = 1
          . have hi1_even : (i + 1).val % 2 ≠ 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_even, ↓reduceIte]
            have hdiv : (i + 1).val / 2 - 1 = i.val / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(x.val + t + i.val / 2) % L, mod_lt _ (by omega)⟩
          . have hi1_odd : (i + 1).val % 2 = 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_odd, ↓reduceIte]
            let idx0 : Fin L := ⟨(x.val + t + (i.val / 2 - 1)) % L, mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (i + 1).val / 2 = (i.val / 2 - 1) + 1 := by omega
            rw [hdiv, Nat.mod_add_mod]; congr 1
private lemma attS_forb2 {a b m d : ℕ} (hm : 5 <= m) (hd : 1 <= d)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycO B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hNM : ∀ k : ℕ, m <= k -> k < m + d →
      ¬ (cycleGraph (2 * k) ⊑ B.induce {z | inC C z \/ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x ∈ attS C v, x + (2 : ZMod (m + d)) ∉ attS C v := by
  letI : NeZero (m + d) := ⟨by omega⟩
  intro x hx hx2
  have hstep := attS_forb_step hm hd C v hv hNM x hx 2 (by omega) (by omega)
  have heq : (((x.val + 2) % (m + d) : ℕ) : ZMod (m + d)) = x + (2 : ZMod (m + d)) := by
    apply ZMod.val_injective (m + d)
    have h2 : (2 : ZMod (m + d)).val = 2 % (m + d) := by
      simpa using (ZMod.val_natCast (n := m + d) 2)
    rw [ZMod.val_natCast_of_lt (mod_lt _ (by omega)), ZMod.val_add, h2, Nat.add_mod_mod]
  exact hstep (heq.symm ▸ hx2)
private lemma cWS {a b m d q : ℕ} (hm : 5 <= m) (hd : 1 <= d)
    (hq1 : 1 <= q) (hqm : q <= m - 2)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycO B m d)
    {v w : Fin a ⊕ Fin b} (hsame : (v.isLeft /\ w.isLeft) \/ (v.isRight /\ w.isRight))
    (P : B.Walk v w) (hP : P.IsPath) (hPlen : P.length = 2 * q)
    (hdj : ∀ z ∈ P.support, ¬ inC C z) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ a₀ ∈ attS C v, ∀ b₀ ∈ attS C w,
      (a₀ - b₀).val = m - 1 - q -> cycleGraph (2 * m) ⊑ B := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro a₀ ha₀ b₀ hb₀ hdiff
  let t := m - 1 - q
  have ht_lt : t < L := by omega
  have ha₀_eq : (⟨(b₀.val + t) % L, mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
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
  have hmod_inj : ∀ r1 r2 : ℕ, r1 <= t -> r2 <= t →
      (b₀.val + r1) % L = (b₀.val + r2) % L -> r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    have hb := ZMod.val_lt b₀
    have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
      split_ifs with hlt
      . exact mod_eq_of_lt hlt
      . exact (Nat.mod_eq_sub_mod (by omega)).trans (mod_eq_of_lt (by omega))
    have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
      split_ifs with hlt
      . exact mod_eq_of_lt hlt
      . exact (Nat.mod_eq_sub_mod (by omega)).trans (mod_eq_of_lt (by omega))
    rw [h1, h2] at heq; split_ifs at heq <;> omega
  cases v with
  | inl u1 =>
    cases w with
    | inr w2 => simp at hsame
    | inl u2 =>
      have ha_adj : B.Adj (inl u1) (inr (C.y (zFin a₀))) := (mem_filter.mp ha₀).2
      have hb_adj : B.Adj (inl u2) (inr (C.y (zFin b₀))) := (mem_filter.mp hb₀).2
      let f : Fin (2 * m) -> Fin a ⊕ Fin b := fun i =>
        if hi : i.val <= 2 * q then P.support[i.val]'(by omega)
        else
          let s := i.val - (2 * q + 1)
          if s % 2 = 0 then inr (C.y ⟨(b₀.val + s / 2) % L, mod_lt _ (by omega)⟩)
          else inl (C.x ⟨(b₀.val + s / 2 + 1) % L, mod_lt _ (by omega)⟩)
      letI : NeZero (2 * m) := ⟨by omega⟩
      refine cycleGraph_of_seq (by omega) f ?_ ?_
      . intro i j hij
        have hi := i.isLt; have hj := j.isLt
        dsimp only [f] at hij
        by_cases hi1 : i.val <= 2 * q <;> by_cases hj1 : j.val <= 2 * q
        . rw [dif_pos hi1, dif_pos hj1] at hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
        . rw [dif_pos hi1, dif_neg hj1] at hij
          have hmemP := hPget i.val (by omega)
          exfalso; apply hdj _ hmemP; rw [hij]
          split_ifs
          . exact mem_image_of_mem _ (mem_univ _)
          . exact mem_image_of_mem _ (mem_univ _)
        . rw [dif_neg hi1, dif_pos hj1] at hij
          have hmemP := hPget j.val (by omega)
          exfalso; apply hdj _ hmemP; rw [← hij]
          split_ifs
          . exact mem_image_of_mem _ (mem_univ _)
          . exact mem_image_of_mem _ (mem_univ _)
        . rw [dif_neg hi1, dif_neg hj1] at hij
          set si := i.val - (2 * q + 1); set sj := j.val - (2 * q + 1)
          by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
          . simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hy (Sum.inr.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
          . simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          . simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          . simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hx (Sum.inl.inj hij))
            have h1 : (b₀.val + (si / 2 + 1)) % L = (b₀.val + (sj / 2 + 1)) % L := by
              convert heq using 2 <;> omega
            have := hmod_inj (si / 2 + 1) (sj / 2 + 1) (by omega) (by omega) h1
            exact Fin.ext (by omega)
      . intro i
        have hi := i.isLt
        have hsucc := fv1 (by omega : 2 <= 2 * m) i
        dsimp only [f]
        by_cases hi1 : i.val < 2 * q
        . have hi1' : i.val <= 2 * q := by omega
          have hi2 : (i + 1).val <= 2 * q := by rw [hsucc, if_pos (by omega)]; omega
          rw [dif_pos hi1', dif_pos hi2]
          have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          convert hPadj i.val hi1 using 2
        . by_cases hi_eq : i.val = 2 * q
          . have hi1' : i.val <= 2 * q := by omega
            have hi2 : (i + 1).val = 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
            rw [dif_pos hi1', dif_neg (by omega)]
            have hleft : P.support[i.val]'(by omega) = inl u2 := by
              convert hPend using 2
            rw [hleft]
            simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
              show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj
          . by_cases hi_last : i.val = 2 * m - 1
            . have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hright : P.support[(i + 1).val]'(by omega) = inl u1 := by
                convert hP0 using 2
              rw [hright]
              have hs_ev : (i.val - (2 * q + 1)) % 2 = 0 := by omega
              have hs_div : (i.val - (2 * q + 1)) / 2 = t := by omega
              rw [if_pos hs_ev, hs_div, ha₀_eq]
              exact ha_adj.symm
            . have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
              rw [dif_neg (by omega), dif_neg (by omega)]
              set si := i.val - (2 * q + 1)
              have hsi1 : (i + 1).val - (2 * q + 1) = si + 1 := by omega
              rw [hsi1]
              by_cases hsev : si % 2 = 0
              . rw [if_pos hsev, if_neg (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (si + 1) / 2 = si / 2 := by omega
                rw [hdiv, Nat.mod_add_mod]
              . rw [if_neg hsev, if_pos (by omega)]
                have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
                rw [hdiv]
                exact C.hxy ⟨(b₀.val + (si / 2 + 1)) % L, mod_lt _ (by omega)⟩
  | inr w1 =>
    cases w with
    | inl u2 => simp at hsame
    | inr w2 =>
      have ha_adj : B.Adj (inl (C.x (zFin a₀))) (inr w1) := (mem_filter.mp ha₀).2
      have hb_adj : B.Adj (inl (C.x (zFin b₀))) (inr w2) := (mem_filter.mp hb₀).2
      let f : Fin (2 * m) -> Fin a ⊕ Fin b := fun i =>
        if hi : i.val <= 2 * q then P.support[i.val]'(by omega)
        else
          let s := i.val - (2 * q + 1)
          if s % 2 = 0 then inl (C.x ⟨(b₀.val + s / 2) % L, mod_lt _ (by omega)⟩)
          else inr (C.y ⟨(b₀.val + s / 2) % L, mod_lt _ (by omega)⟩)
      letI : NeZero (2 * m) := ⟨by omega⟩
      refine cycleGraph_of_seq (by omega) f ?_ ?_
      . intro i j hij
        have hi := i.isLt; have hj := j.isLt
        dsimp only [f] at hij
        by_cases hi1 : i.val <= 2 * q <;> by_cases hj1 : j.val <= 2 * q
        . rw [dif_pos hi1, dif_pos hj1] at hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
        . rw [dif_pos hi1, dif_neg hj1] at hij
          have hmemP := hPget i.val (by omega)
          exfalso; apply hdj _ hmemP; rw [hij]
          split_ifs
          . exact mem_image_of_mem _ (mem_univ _)
          . exact mem_image_of_mem _ (mem_univ _)
        . rw [dif_neg hi1, dif_pos hj1] at hij
          have hmemP := hPget j.val (by omega)
          exfalso; apply hdj _ hmemP; rw [← hij]
          split_ifs
          . exact mem_image_of_mem _ (mem_univ _)
          . exact mem_image_of_mem _ (mem_univ _)
        . rw [dif_neg hi1, dif_neg hj1] at hij
          set si := i.val - (2 * q + 1); set sj := j.val - (2 * q + 1)
          by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
          . simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hx (Sum.inl.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
          . simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          . simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          . simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hy (Sum.inr.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
      . intro i
        have hi := i.isLt
        have hsucc := fv1 (by omega : 2 <= 2 * m) i
        dsimp only [f]
        by_cases hi1 : i.val < 2 * q
        . have hi1' : i.val <= 2 * q := by omega
          have hi2 : (i + 1).val <= 2 * q := by rw [hsucc, if_pos (by omega)]; omega
          rw [dif_pos hi1', dif_pos hi2]
          have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          convert hPadj i.val hi1 using 2
        . by_cases hi_eq : i.val = 2 * q
          . have hi1' : i.val <= 2 * q := by omega
            have hi2 : (i + 1).val = 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
            rw [dif_pos hi1', dif_neg (by omega)]
            have hleft : P.support[i.val]'(by omega) = inr w2 := by
              convert hPend using 2
            rw [hleft]
            simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
              show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj.symm
          . by_cases hi_last : i.val = 2 * m - 1
            . have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hright : P.support[(i + 1).val]'(by omega) = inr w1 := by
                convert hP0 using 2
              rw [hright]
              have hs_ev : (i.val - (2 * q + 1)) % 2 = 0 := by omega
              have hs_div : (i.val - (2 * q + 1)) / 2 = t := by omega
              rw [if_pos hs_ev, hs_div, ha₀_eq]
              exact ha_adj
            . have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
              rw [dif_neg (by omega), dif_neg (by omega)]
              set si := i.val - (2 * q + 1)
              have hsi1 : (i + 1).val - (2 * q + 1) = si + 1 := by omega
              rw [hsi1]
              by_cases hsev : si % 2 = 0
              . rw [if_pos hsev, if_neg (by omega)]
                have hdiv : (si + 1) / 2 = si / 2 := by omega
                rw [hdiv]
                exact C.hxy ⟨(b₀.val + si / 2) % L, mod_lt _ (by omega)⟩
              . rw [if_neg hsev, if_pos (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
                rw [hdiv, Nat.mod_add_mod, Nat.add_assoc]
private lemma cWO {a b m d q : ℕ} (hm : 5 <= m) (hd : 1 <= d)
    (hqm : q <= m - 2)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycO B m d)
    {u1 : Fin a} {w2 : Fin b}
    (P : B.Walk (inl u1) (inr w2)) (hP : P.IsPath) (hPlen : P.length = 2 * q + 1)
    (hdj : ∀ z ∈ P.support, ¬ inC C z) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ a₀ ∈ attS C (inl u1), ∀ b₀ ∈ attS C (inr w2),
      (a₀ - b₀).val = m - 2 - q -> cycleGraph (2 * m) ⊑ B := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro a₀ ha₀ b₀ hb₀ hdiff
  let t := m - 2 - q
  have ha_adj : B.Adj (inl u1) (inr (C.y (zFin a₀))) := (mem_filter.mp ha₀).2
  have hb_adj : B.Adj (inl (C.x (zFin b₀))) (inr w2) := (mem_filter.mp hb₀).2
  have ha₀_eq : (⟨(b₀.val + t) % L, mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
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
  have hmod_inj : ∀ r1 r2 : ℕ, r1 <= t -> r2 <= t →
      (b₀.val + r1) % L = (b₀.val + r2) % L -> r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    have hb := ZMod.val_lt b₀
    have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
      split_ifs with hlt
      . exact mod_eq_of_lt hlt
      . exact (Nat.mod_eq_sub_mod (by omega)).trans (mod_eq_of_lt (by omega))
    have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
      split_ifs with hlt
      . exact mod_eq_of_lt hlt
      . exact (Nat.mod_eq_sub_mod (by omega)).trans (mod_eq_of_lt (by omega))
    rw [h1, h2] at heq; split_ifs at heq <;> omega
  let f : Fin (2 * m) -> Fin a ⊕ Fin b := fun i =>
    if hi : i.val <= 2 * q + 1 then P.support[i.val]'(by omega)
    else
      let s := i.val - (2 * q + 2)
      if s % 2 = 0 then inl (C.x ⟨(b₀.val + s / 2) % L, mod_lt _ (by omega)⟩)
      else inr (C.y ⟨(b₀.val + s / 2) % L, mod_lt _ (by omega)⟩)
  letI : NeZero (2 * m) := ⟨by omega⟩
  refine cycleGraph_of_seq (by omega) f ?_ ?_
  . intro i j hij
    have hi := i.isLt; have hj := j.isLt
    dsimp only [f] at hij
    by_cases hi1 : i.val <= 2 * q + 1 <;> by_cases hj1 : j.val <= 2 * q + 1
    . rw [dif_pos hi1, dif_pos hj1] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
    . rw [dif_pos hi1, dif_neg hj1] at hij
      have hmemP := hPget i.val (by omega)
      exfalso; apply hdj _ hmemP; rw [hij]
      split_ifs
      . exact mem_image_of_mem _ (mem_univ _)
      . exact mem_image_of_mem _ (mem_univ _)
    . rw [dif_neg hi1, dif_pos hj1] at hij
      have hmemP := hPget j.val (by omega)
      exfalso; apply hdj _ hmemP; rw [← hij]
      split_ifs
      . exact mem_image_of_mem _ (mem_univ _)
      . exact mem_image_of_mem _ (mem_univ _)
    . rw [dif_neg hi1, dif_neg hj1] at hij
      set si := i.val - (2 * q + 2); set sj := j.val - (2 * q + 2)
      by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
      . simp only [hsi, hsj, ↓reduceIte] at hij
        have heq := Fin.mk.inj (C.hx (Sum.inl.inj hij))
        have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
        exact Fin.ext (by omega)
      . simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
      . simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
      . simp only [hsi, hsj, ↓reduceIte] at hij
        have heq := Fin.mk.inj (C.hy (Sum.inr.inj hij))
        have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
        exact Fin.ext (by omega)
  . intro i
    have hi := i.isLt
    have hsucc := fv1 (by omega : 2 <= 2 * m) i
    dsimp only [f]
    by_cases hi1 : i.val < 2 * q + 1
    . have hi1' : i.val <= 2 * q + 1 := by omega
      have hi2 : (i + 1).val <= 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
      rw [dif_pos hi1', dif_pos hi2]
      have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
      convert hPadj i.val hi1 using 2
    . by_cases hi_eq : i.val = 2 * q + 1
      . have hi1' : i.val <= 2 * q + 1 := by omega
        have hi2 : (i + 1).val = 2 * q + 2 := by rw [hsucc, if_pos (by omega)]; omega
        rw [dif_pos hi1', dif_neg (by omega)]
        have hleft : P.support[i.val]'(by omega) = inr w2 := by convert hPend using 2
        rw [hleft]
        simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
          show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        have hb_idx : (⟨b₀.val % L, mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
          Fin.ext (mod_eq_of_lt (ZMod.val_lt b₀))
        rw [hb_idx]; exact hb_adj.symm
      . by_cases hi_last : i.val = 2 * m - 1
        . have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have hright : P.support[(i + 1).val]'(by omega) = inl u1 := by convert hP0 using 2
          rw [hright]
          have hs_odd : (i.val - (2 * q + 2)) % 2 ≠ 0 := by omega
          have hs_div : (i.val - (2 * q + 2)) / 2 = t := by omega
          rw [if_neg hs_odd, hs_div, ha₀_eq]
          exact ha_adj.symm
        . have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          rw [dif_neg (by omega), dif_neg (by omega)]
          set si := i.val - (2 * q + 2)
          have hsi1 : (i + 1).val - (2 * q + 2) = si + 1 := by omega
          rw [hsi1]
          by_cases hsev : si % 2 = 0
          . rw [if_pos hsev, if_neg (by omega)]
            have hdiv : (si + 1) / 2 = si / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(b₀.val + si / 2) % L, mod_lt _ (by omega)⟩
          . rw [if_neg hsev, if_pos (by omega)]
            let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
            rw [hdiv, Nat.mod_add_mod, Nat.add_assoc]
private lemma cycle2m_of_two_cycles {a b m d1 d2 : ℕ} (hm : 5 <= m) (hd1 : 1 <= d1) (hd2 : 1 <= d2)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C1 : CycO B m d1) (C2 : CycO B m d2)
    (hdjC : ∀ z, ¬ (inC C1 z /\ inC C2 z))
    {v w : Fin a ⊕ Fin b} (hvw : v ≠ w)
    (hsame : (v.isLeft /\ w.isLeft) \/ (v.isRight /\ w.isRight))
    (hv1 : ¬ inC C1 v) (hv2 : ¬ inC C2 v)
    (hw1 : ¬ inC C1 w) (hw2 : ¬ inC C2 w) :
    letI : NeZero (m + d1) := ⟨by omega⟩
    letI : NeZero (m + d2) := ⟨by omega⟩
    ∀ a1 ∈ attS C1 v, ∀ b1 ∈ attS C1 w,
    ∀ a2 ∈ attS C2 v, ∀ b2 ∈ attS C2 w,
      (a1 - b1).val + (a2 - b2).val = m - 2 -> cycleGraph (2 * m) ⊑ B := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  let L1 := m + d1; let L2 := m + d2
  intro a1 ha1 b1 hb1 a2 ha2 b2 hb2 hsum
  let t1 := (a1 - b1).val; let t2 := (a2 - b2).val
  have build_path : ∀ (d : ℕ) (hd : 1 <= d) (C : CycO B m d)
      (hvC : ¬ inC C v) (hwC : ¬ inC C w),
      letI : NeZero (m + d) := ⟨by omega⟩
      ∀ a₀ ∈ attS C v, ∀ b₀ ∈ attS C w,
        (a₀ - b₀).val <= m - 2 →
        ∃ P : B.Walk v w, P.IsPath /\ P.length = 2 * ((a₀ - b₀).val + 1) ∧
          ∀ z ∈ P.support, z = v \/ z = w \/ inC C z := by
    intro d hd C hvC hwC
    letI : NeZero (m + d) := ⟨by omega⟩
    let L := m + d
    intro a₀ ha₀ b₀ hb₀ htle
    let t := (a₀ - b₀).val
    have ha₀_eq : (⟨(b₀.val + t) % L, mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
      apply Fin.ext; dsimp only [zFin]
      have h1 : (b₀ + (a₀ - b₀)).val = a₀.val := by rw [add_sub_cancel]
      rw [ZMod.val_add] at h1
      exact h1
    have hmod_inj : ∀ r1 r2 : ℕ, r1 <= t -> r2 <= t →
        (b₀.val + r1) % L = (b₀.val + r2) % L -> r1 = r2 := by
      intro r1 r2 hr1 hr2 heq
      have hb := ZMod.val_lt b₀
      have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
        split_ifs with hlt
        . exact mod_eq_of_lt hlt
        . exact (Nat.mod_eq_sub_mod (by omega)).trans (mod_eq_of_lt (by omega))
      have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
        split_ifs with hlt
        . exact mod_eq_of_lt hlt
        . exact (Nat.mod_eq_sub_mod (by omega)).trans (mod_eq_of_lt (by omega))
      rw [h1, h2] at heq; split_ifs at heq <;> omega
    have walk_of_seq : ∀ (n : ℕ) (g : Fin (n + 1) -> Fin a ⊕ Fin b)
        (hg_inj : Function.Injective g)
        (hg_adj : ∀ k : Fin n, B.Adj (g k.castSucc) (g k.succ)),
        ∃ Q : B.Walk (g 0) (g ⟨n, by omega⟩), Q.IsPath /\ Q.length = n ∧
          ∀ z ∈ Q.support, ∃ i : Fin (n + 1), z = g i := by
      intro n
      induction n with
      | zero =>
        intro g _ _
        refine ⟨Walk.nil, Walk.IsPath.nil, rfl, ?_⟩
        intro z hz; simp at hz; exact ⟨0, hz⟩
      | succ n ih =>
        intro g hg_inj hg_adj
        let g' : Fin (n + 1) -> Fin a ⊕ Fin b := fun k => g k.succ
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
        . exact ⟨0, rfl⟩
        . obtain ⟨i, rfl⟩ := hQ's z hz'; exact ⟨i.succ, rfl⟩
    cases v with
    | inl u1 =>
      cases w with
      | inr w2 => simp at hsame
      | inl u2 =>
        have ha_adj : B.Adj (inl u1) (inr (C.y (zFin a₀))) := (mem_filter.mp ha₀).2
        have hb_adj : B.Adj (inl u2) (inr (C.y (zFin b₀))) := (mem_filter.mp hb₀).2
        let g : Fin (2 * (t + 1) + 1) -> Fin a ⊕ Fin b := fun k =>
          if k.val = 0 then inl u2
          else if k.val = 2 * (t + 1) then inl u1
          else
            let s := k.val - 1
            if s % 2 = 0 then inr (C.y ⟨(b₀.val + s / 2) % L, mod_lt _ (by omega)⟩)
            else inl (C.x ⟨(b₀.val + s / 2 + 1) % L, mod_lt _ (by omega)⟩)
        have hginj : Function.Injective g := by
          dsimp only [inC, CycO.lS, CycO.rS] at hvC hwC
          intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [g] at hij
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          . exact Fin.ext (by omega)
          . simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hje hso
            . exact absurd hij hvw.symm
            . have hmem : C.x ⟨(b₀.val + (j.val - 1) / 2 + 1) % L, mod_lt _ (by omega)⟩ ∈ C.lS :=
                mem_image_of_mem C.x (mem_univ _)
              rw [← Sum.inl.inj hij] at hmem; exact absurd hmem hwC
          . simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hie hso
            . exact absurd hij hvw
            . have hmem : C.x ⟨(b₀.val + (i.val - 1) / 2 + 1) % L, mod_lt _ (by omega)⟩ ∈ C.lS :=
                mem_image_of_mem C.x (mem_univ _)
              rw [Sum.inl.inj hij] at hmem; exact absurd hmem hwC
          . simp only [hi0, hj0, ↓reduceIte] at hij
            by_cases hie : i.val = 2 * (t + 1) <;> by_cases hje : j.val = 2 * (t + 1)
            . exact Fin.ext (by omega)
            . simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.x ⟨(b₀.val + (j.val - 1) / 2 + 1) % L, mod_lt _ (by omega)⟩ ∈ C.lS :=
                mem_image_of_mem C.x (mem_univ _)
              rw [← Sum.inl.inj hij] at hmem; exact absurd hmem hvC
            . simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.x ⟨(b₀.val + (i.val - 1) / 2 + 1) % L, mod_lt _ (by omega)⟩ ∈ C.lS :=
                mem_image_of_mem C.x (mem_univ _)
              rw [Sum.inl.inj hij] at hmem; exact absurd hmem hvC
            . simp only [hie, hje, ↓reduceIte] at hij
              set si := i.val - 1; set sj := j.val - 1
              by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
              . simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hy (Sum.inr.inj hij)))
                exact Fin.ext (by omega)
              . simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              . simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              . simp only [hsi, hsj, ↓reduceIte] at hij
                have heq := Fin.mk.inj (C.hx (Sum.inl.inj hij))
                have h1 : (b₀.val + (si / 2 + 1)) % L = (b₀.val + (sj / 2 + 1)) % L := by
                  convert heq using 2 <;> omega
                have := hmod_inj (si / 2 + 1) (sj / 2 + 1) (by omega) (by omega) h1
                exact Fin.ext (by omega)
        have hgadj : ∀ k : Fin (2 * (t + 1)), B.Adj (g k.castSucc) (g k.succ) := by
          intro k; have hk := k.isLt; dsimp only [g]; rw [Fin.val_castSucc, Fin.val_succ]
          by_cases hk0 : k.val = 0
          . simp only [hk0, ↓reduceIte, show (0 : ℕ) ≠ 2 * (t + 1) by omega,
              show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * (t + 1) by omega,
              Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj
          . by_cases hkl : k.val = 2 * t + 1
            . simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 = 2 * (t + 1) by omega, ↓reduceIte]
              have hsev : (k.val - 1) % 2 = 0 := by omega
              have hsdiv : (k.val - 1) / 2 = t := by omega
              rw [if_pos hsev, hsdiv, ha₀_eq]; exact ha_adj.symm
            . simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 ≠ 2 * (t + 1) by omega, ↓reduceIte]
              set s := k.val - 1
              have hs1 : k.val + 1 - 1 = s + 1 := by omega
              rw [hs1]
              by_cases hsev : s % 2 = 0
              . rw [if_pos hsev, if_neg (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + s / 2) % L, mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (s + 1) / 2 = s / 2 := by omega
                rw [hdiv, Nat.mod_add_mod]
              . rw [if_neg hsev, if_pos (by omega)]
                have hdiv : (s + 1) / 2 = s / 2 + 1 := by omega
                rw [hdiv]; exact C.hxy ⟨(b₀.val + (s / 2 + 1)) % L, mod_lt _ (by omega)⟩
        obtain ⟨Q, hQp, hQl, hQs⟩ := walk_of_seq (2 * (t + 1)) g hginj hgadj
        have hg0 : g 0 = inl u2 := by simp [g]
        have hgend : g ⟨2 * (t + 1), by omega⟩ = inl u1 := by simp [g]
        let Q' : B.Walk (inl u2) (inl u1) := Q.copy hg0 hgend
        refine ⟨Q'.reverse, ?_, ?_, ?_⟩
        . exact Walk.IsPath.reverse (by simpa [Q'] using hQp)
        . simp [Q', hQl, Walk.length_reverse, t]
        . intro z hz
          rw [Walk.support_reverse, List.mem_reverse] at hz
          have hz' : z ∈ Q.support := by simpa [Q'] using hz
          obtain ⟨i, rfl⟩ := hQs z hz'
          dsimp only [g]
          split_ifs
          . exact Or.inr (Or.inl rfl)
          . exact Or.inl rfl
          . exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
          . exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
    | inr w1 =>
      cases w with
      | inl u2 => simp at hsame
      | inr w2 =>
        have ha_adj : B.Adj (inl (C.x (zFin a₀))) (inr w1) := (mem_filter.mp ha₀).2
        have hb_adj : B.Adj (inl (C.x (zFin b₀))) (inr w2) := (mem_filter.mp hb₀).2
        let g : Fin (2 * (t + 1) + 1) -> Fin a ⊕ Fin b := fun k =>
          if k.val = 0 then inr w2
          else if k.val = 2 * (t + 1) then inr w1
          else
            let s := k.val - 1
            if s % 2 = 0 then inl (C.x ⟨(b₀.val + s / 2) % L, mod_lt _ (by omega)⟩)
            else inr (C.y ⟨(b₀.val + s / 2) % L, mod_lt _ (by omega)⟩)
        have hginj : Function.Injective g := by
          dsimp only [inC, CycO.lS, CycO.rS] at hvC hwC
          intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [g] at hij
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          . exact Fin.ext (by omega)
          . simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hje hso
            . exact absurd hij hvw.symm
            . have hmem : C.y ⟨(b₀.val + (j.val - 1) / 2) % L, mod_lt _ (by omega)⟩ ∈ C.rS :=
                mem_image_of_mem C.y (mem_univ _)
              rw [← Sum.inr.inj hij] at hmem; exact absurd hmem hwC
          . simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hie hso
            . exact absurd hij hvw
            . have hmem : C.y ⟨(b₀.val + (i.val - 1) / 2) % L, mod_lt _ (by omega)⟩ ∈ C.rS :=
                mem_image_of_mem C.y (mem_univ _)
              rw [Sum.inr.inj hij] at hmem; exact absurd hmem hwC
          . simp only [hi0, hj0, ↓reduceIte] at hij
            by_cases hie : i.val = 2 * (t + 1) <;> by_cases hje : j.val = 2 * (t + 1)
            . exact Fin.ext (by omega)
            . simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.y ⟨(b₀.val + (j.val - 1) / 2) % L, mod_lt _ (by omega)⟩ ∈ C.rS :=
                mem_image_of_mem C.y (mem_univ _)
              rw [← Sum.inr.inj hij] at hmem; exact absurd hmem hvC
            . simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.y ⟨(b₀.val + (i.val - 1) / 2) % L, mod_lt _ (by omega)⟩ ∈ C.rS :=
                mem_image_of_mem C.y (mem_univ _)
              rw [Sum.inr.inj hij] at hmem; exact absurd hmem hvC
            . simp only [hie, hje, ↓reduceIte] at hij
              set si := i.val - 1; set sj := j.val - 1
              by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
              . simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hx (Sum.inl.inj hij)))
                exact Fin.ext (by omega)
              . simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              . simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              . simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hy (Sum.inr.inj hij)))
                exact Fin.ext (by omega)
        have hgadj : ∀ k : Fin (2 * (t + 1)), B.Adj (g k.castSucc) (g k.succ) := by
          intro k; have hk := k.isLt; dsimp only [g]; rw [Fin.val_castSucc, Fin.val_succ]
          by_cases hk0 : k.val = 0
          . simp only [hk0, ↓reduceIte, show (0 : ℕ) ≠ 2 * (t + 1) by omega,
              show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * (t + 1) by omega,
              Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj.symm
          . by_cases hkl : k.val = 2 * t + 1
            . simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 = 2 * (t + 1) by omega, ↓reduceIte]
              have hsev : (k.val - 1) % 2 = 0 := by omega
              have hsdiv : (k.val - 1) / 2 = t := by omega
              rw [if_pos hsev, hsdiv, ha₀_eq]; exact ha_adj
            . simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 ≠ 2 * (t + 1) by omega, ↓reduceIte]
              set s := k.val - 1
              have hs1 : k.val + 1 - 1 = s + 1 := by omega
              rw [hs1]
              by_cases hsev : s % 2 = 0
              . rw [if_pos hsev, if_neg (by omega)]
                have hdiv : (s + 1) / 2 = s / 2 := by omega
                rw [hdiv]; exact C.hxy ⟨(b₀.val + s / 2) % L, mod_lt _ (by omega)⟩
              . rw [if_neg hsev, if_pos (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + s / 2) % L, mod_lt _ (by omega)⟩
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
        . exact Walk.IsPath.reverse (by simpa [Q'] using hQp)
        . simp [Q', hQl, Walk.length_reverse, t]
        . intro z hz
          rw [Walk.support_reverse, List.mem_reverse] at hz
          have hz' : z ∈ Q.support := by simpa [Q'] using hz
          obtain ⟨i, rfl⟩ := hQs z hz'
          dsimp only [g]
          split_ifs
          . exact Or.inr (Or.inl rfl)
          . exact Or.inl rfl
          . exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
          . exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
  by_cases ht1 : t1 <= m - 3
  . obtain ⟨P, hPp, hPl, hPs⟩ := build_path d1 hd1 C1 hv1 hw1 a1 ha1 b1 hb1 (by omega)
    have hdj2 : ∀ z ∈ P.support, ¬ inC C2 z := by
      intro z hz hC2
      rcases hPs z hz with rfl | rfl | hC1
      . exact hv2 hC2
      . exact hw2 hC2
      . exact hdjC z ⟨hC1, hC2⟩
    exact cWS hm hd2 (by omega) (by omega) C2 hsame P hPp hPl hdj2
      a2 ha2 b2 hb2 (by omega)
  . have ht2 : t2 <= m - 3 := by omega
    obtain ⟨P, hPp, hPl, hPs⟩ := build_path d2 hd2 C2 hv2 hw2 a2 ha2 b2 hb2 (by omega)
    have hdj1 : ∀ z ∈ P.support, ¬ inC C1 z := by
      intro z hz hC1
      rcases hPs z hz with rfl | rfl | hC2
      . exact hv1 hC1
      . exact hw1 hC1
      . exact hdjC z ⟨hC1, hC2⟩
    exact cWS hm hd1 (by omega) (by omega) C1 hsame P hPp hPl hdj1
      a1 ha1 b1 hb1 (by omega)
private lemma two_cycle_pigeonhole {a b m d1 d2 : ℕ} (hm : 5 <= m) (hd1 : 1 <= d1) (hd2 : 1 <= d2)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C1 : CycO B m d1) (C2 : CycO B m d2)
    (hdjC : ∀ z, ¬ (inC C1 z /\ inC C2 z))
    {v w : Fin a ⊕ Fin b} (hvw : v ≠ w)
    (hsame : (v.isLeft /\ w.isLeft) \/ (v.isRight /\ w.isRight))
    (hv1 : ¬ inC C1 v) (hv2 : ¬ inC C2 v)
    (hw1 : ¬ inC C1 w) (hw2 : ¬ inC C2 w) :
    letI : NeZero (m + d1) := ⟨by omega⟩
    letI : NeZero (m + d2) := ⟨by omega⟩
    let D1 := (attS C1 v ×ˢ attS C1 w).image (fun p => p.1 - p.2)
    let D2 := (attS C2 v ×ˢ attS C2 w).image (fun p => p.1 - p.2)
    m + d1 + d2 + 2 <= D1.card + D2.card -> cycleGraph (2 * m) ⊑ B := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  intro D1 D2 hsum
  let L1 := m + d1; let L2 := m + d2
  let I1 : Finset (Fin (m - 1)) := univ.filter fun t =>
    (t.val : ZMod L1) ∈ D1
  let I2 : Finset (Fin (m - 1)) := univ.filter fun t =>
    ((m - 2 - t.val : ℕ) : ZMod L2) ∈ D2
  have hD1_split : D1.card <= I1.card + (d1 + 1) := by
    let D1_lo := D1.filter fun z : ZMod L1 => z.val <= m - 2
    let D1_hi := D1.filter fun z : ZMod L1 => ¬ (z.val <= m - 2)
    have hpart : D1.card = D1_lo.card + D1_hi.card :=
      (card_filter_add_not D1 (fun z : ZMod L1 => z.val <= m - 2)).symm
    have hlo_eq : D1_lo.card <= I1.card := by
      refine card_le_card_of_injOn (fun z => ⟨z.val % (m - 1), mod_lt _ (by omega)⟩) ?_ ?_
      . intro z hz
        have hzm : z ∈ D1 /\ z.val <= m - 2 := mem_filter.mp hz
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        dsimp only
        rw [mod_eq_of_lt (by omega : z.val < m - 1), ZMod.natCast_zmod_val]
        exact hzm.1
      . intro z1 hz1 z2 hz2 heq
        have h1 := (mem_filter.mp hz1).2; have h2 := (mem_filter.mp hz2).2
        have hval := congrArg Fin.val heq
        dsimp only at hval
        rw [mod_eq_of_lt (by omega : z1.val < m - 1), mod_eq_of_lt (by omega : z2.val < m - 1)] at hval
        exact ZMod.val_injective L1 hval
    have hhi_le : D1_hi.card <= d1 + 1 := by
      have hsub : D1_hi ⊆ (univ : Finset (ZMod L1)).filter (fun z : ZMod L1 => m - 1 <= z.val) :=
        fun z hz => mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hz).2; omega⟩
      calc D1_hi.card <= ((univ : Finset (ZMod L1)).filter (fun z : ZMod L1 => m - 1 <= z.val)).card :=
            card_le_card hsub
        _ = d1 + 1 := by
            rw [← Finset.card_fin (d1 + 1)]
            refine card_bij (fun z _ => (⟨z.val - (m - 1), by have := ZMod.val_lt z; omega⟩ : Fin (d1 + 1))) ?_ ?_ ?_
            . intro _ _; exact mem_univ _
            . intro z1 hz1 z2 hz2 heq
              have h1 := (mem_filter.mp hz1).2; have h2 := (mem_filter.mp hz2).2
              exact ZMod.val_injective L1 (by have := congrArg Fin.val heq; dsimp only at this; omega)
            . intro j _
              refine ⟨((m - 1 + j.val : ℕ) : ZMod L1), ?_, ?_⟩
              . refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                rw [ZMod.val_natCast_of_lt (by have := j.isLt; omega)]; omega
              . apply Fin.ext; dsimp only
                rw [ZMod.val_natCast_of_lt (by have := j.isLt; omega)]; omega
    omega
  have hD2_split : D2.card <= I2.card + (d2 + 1) := by
    let D2_lo := D2.filter fun z : ZMod L2 => z.val <= m - 2
    let D2_hi := D2.filter fun z : ZMod L2 => ¬ (z.val <= m - 2)
    have hpart : D2.card = D2_lo.card + D2_hi.card :=
      (card_filter_add_not D2 (fun z : ZMod L2 => z.val <= m - 2)).symm
    have hlo_eq : D2_lo.card <= I2.card := by
      refine card_le_card_of_injOn (fun z => ⟨(m - 2 - z.val) % (m - 1), mod_lt _ (by omega)⟩) ?_ ?_
      . intro z hz
        have hzm : z ∈ D2 /\ z.val <= m - 2 := mem_filter.mp hz
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        dsimp only
        rw [mod_eq_of_lt (by omega : m - 2 - z.val < m - 1)]
        have : m - 2 - (m - 2 - z.val) = z.val := by omega
        rw [this, ZMod.natCast_zmod_val]
        exact hzm.1
      . intro z1 hz1 z2 hz2 heq
        have h1 := (mem_filter.mp hz1).2; have h2 := (mem_filter.mp hz2).2
        have hval := congrArg Fin.val heq
        dsimp only at hval
        rw [mod_eq_of_lt (by omega : m - 2 - z1.val < m - 1), mod_eq_of_lt (by omega : m - 2 - z2.val < m - 1)] at hval
        exact ZMod.val_injective L2 (by omega)
    have hhi_le : D2_hi.card <= d2 + 1 := by
      have hsub : D2_hi ⊆ (univ : Finset (ZMod L2)).filter (fun z : ZMod L2 => m - 1 <= z.val) :=
        fun z hz => mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hz).2; omega⟩
      calc D2_hi.card <= ((univ : Finset (ZMod L2)).filter (fun z : ZMod L2 => m - 1 <= z.val)).card :=
            card_le_card hsub
        _ = d2 + 1 := by
            rw [← Finset.card_fin (d2 + 1)]
            refine card_bij (fun z _ => (⟨z.val - (m - 1), by have := ZMod.val_lt z; omega⟩ : Fin (d2 + 1))) ?_ ?_ ?_
            . intro _ _; exact mem_univ _
            . intro z1 hz1 z2 hz2 heq
              have h1 := (mem_filter.mp hz1).2; have h2 := (mem_filter.mp hz2).2
              exact ZMod.val_injective L2 (by have := congrArg Fin.val heq; dsimp only at this; omega)
            . intro j _
              refine ⟨((m - 1 + j.val : ℕ) : ZMod L2), ?_, ?_⟩
              . refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                rw [ZMod.val_natCast_of_lt (by have := j.isLt; omega)]; omega
              . apply Fin.ext; dsimp only
                rw [ZMod.val_natCast_of_lt (by have := j.isLt; omega)]; omega
    omega
  have hinter_pos : 0 < (I1 ∩ I2).card := by
    have hun := Finset.card_union_add_card_inter I1 I2
    have hle : (I1 ∪ I2).card <= m - 1 := by
      calc (I1 ∪ I2).card <= (univ : Finset (Fin (m - 1))).card := card_le_univ _
        _ = m - 1 := Finset.card_fin _
    omega
  obtain ⟨t, ht⟩ := card_pos.mp hinter_pos
  have ht1 : (t.val : ZMod L1) ∈ D1 := (mem_filter.mp (mem_inter.mp ht).1).2
  have ht2 : ((m - 2 - t.val : ℕ) : ZMod L2) ∈ D2 := (mem_filter.mp (mem_inter.mp ht).2).2
  obtain ⟨⟨a1, b1⟩, hab1, h1eq⟩ := mem_image.mp ht1
  obtain ⟨⟨a2, b2⟩, hab2, h2eq⟩ := mem_image.mp ht2
  rw [mem_product] at hab1 hab2
  exact cycle2m_of_two_cycles hm hd1 hd2 C1 C2 hdjC hvw hsame hv1 hv2 hw1 hw2
    a1 hab1.1 b1 hab1.2 a2 hab2.1 b2 hab2.2 (by
      have hv1' : (a1 - b1).val = t.val := by
        rw [h1eq, ZMod.val_natCast_of_lt (by have := t.isLt; omega)]
      have hv2' : (a2 - b2).val = m - 2 - t.val := by
        rw [h2eq, ZMod.val_natCast_of_lt (by have := t.isLt; omega)]
      have := t.isLt; omega)
private lemma card_le_two_of_no_same_side_pair {a b : ℕ} (S : Finset (Fin a ⊕ Fin b))
    (hno : ∀ v ∈ S, ∀ w ∈ S, v ≠ w -> ¬ ((v.isLeft /\ w.isLeft) \/ (v.isRight /\ w.isRight))) :
    S.card <= 2 := by
  let SL := S.filter (fun v => v.isLeft)
  let SR := S.filter (fun v => ¬ v.isLeft)
  have hpart : S.card = SL.card + SR.card := (card_filter_add_not S (fun v => v.isLeft)).symm
  have hL : SL.card <= 1 := by
    rw [Finset.card_le_one]; intro v hv w hw
    by_contra hne
    exact hno v (mem_filter.mp hv).1 w (mem_filter.mp hw).1 hne
      (Or.inl ⟨(mem_filter.mp hv).2, (mem_filter.mp hw).2⟩)
  have hR : SR.card <= 1 := by
    rw [Finset.card_le_one]; intro v hv w hw
    by_contra hne
    have hvr : v.isRight := by cases v <;> simp_all [SR]
    have hwr : w.isRight := by cases w <;> simp_all [SR]
    exact hno v (mem_filter.mp hv).1 w (mem_filter.mp hw).1 hne (Or.inr ⟨hvr, hwr⟩)
  omega
private lemma diff_card_ge_left {L : ℕ} [NeZero L] {S T : Finset (ZMod L)} (hT : T.Nonempty) :
    S.card <= ((S ×ˢ T).image (fun p => p.1 - p.2)).card := by
  obtain ⟨t0, ht0⟩ := hT
  refine card_le_card_of_injOn (fun s => s - t0) ?_ ?_
  . intro s hs; exact mem_coe.mpr (mem_image.mpr ⟨(s, t0), mem_product.mpr ⟨hs, ht0⟩, rfl⟩)
  . intro s1 _ s2 _ heq; exact sub_left_inj.mp heq
private lemma bip_walk_parity {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) :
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
private lemma reindex_bip_finset {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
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
  let toFun : Fin SL.card ⊕ Fin SR.card -> {v : Fin a ⊕ Fin b // v ∈ S} := fun
    | inl i => ⟨inl (eL i).val, (mem_filter.mp (eL i).property).2⟩
    | inr j => ⟨inr (eR j).val, (mem_filter.mp (eR j).property).2⟩
  let invFun : {v : Fin a ⊕ Fin b // v ∈ S} -> Fin SL.card ⊕ Fin SR.card := fun ⟨v, hv⟩ =>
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
private lemma cycle_of_path_and_edge {a b : ℕ} {R : SimpleGraph (Fin a ⊕ Fin b)}
    {x y : Fin a ⊕ Fin b} (hxy : R.Adj x y) (P : R.Walk x y) (hP : P.IsPath)
    {q : ℕ} (hq : 1 <= q) (hPlen : P.length = 2 * q + 1) :
    cycleGraph (2 * (q + 1)) ⊑ R := by
  have hPslen : P.support.length = 2 * (q + 1) := by rw [Walk.length_support, hPlen]; omega
  let f : Fin (2 * (q + 1)) -> Fin a ⊕ Fin b := fun i => P.support[i.val]'(by omega)
  letI : NeZero (2 * (q + 1)) := ⟨by omega⟩
  refine cycleGraph_of_seq (by omega) f ?_ ?_
  . intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hP.support_nodup).mp hij)
  . intro i
    have hi := i.isLt
    have hsucc := fv1 (by omega : 2 <= 2 * (q + 1)) i
    dsimp only [f]
    by_cases hlast : i.val = 2 * q + 1
    . have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
      have hl : P.support[i.val]'(by omega) = y := by
        rw [← Walk.getVert_eq_support_getElem P (by omega), hlast, ← hPlen]
        exact Walk.getVert_length P
      have hr : P.support[(i + 1).val]'(by omega) = x := by
        rw [← Walk.getVert_eq_support_getElem P (by omega), hi1]
        exact Walk.getVert_zero P
      rw [hl, hr]; exact hxy.symm
    . have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
      have h1 : P.support[i.val]'(by omega) = P.getVert i.val :=
        (Walk.getVert_eq_support_getElem P (by omega)).symm
      have h2 : P.support[(i + 1).val]'(by omega) = P.getVert (i.val + 1) := by
        have := (Walk.getVert_eq_support_getElem P (by omega : i.val + 1 <= P.length)).symm
        convert this using 2
      rw [h1, h2]; exact P.adj_getVert_succ (by omega)
private lemma cycle_of_path_and_common_nbr {a b : ℕ} {R : SimpleGraph (Fin a ⊕ Fin b)}
    {x y z : Fin a ⊕ Fin b} (hxz : R.Adj x z) (hzy : R.Adj z y)
    (P : R.Walk x y) (hP : P.IsPath) (hz : z ∉ P.support)
    {q : ℕ} (hq : 1 <= q) (hPlen : P.length = 2 * q) :
    cycleGraph (2 * (q + 1)) ⊑ R := by
  have hPslen : P.support.length = 2 * q + 1 := by rw [Walk.length_support, hPlen]
  let f : Fin (2 * (q + 1)) -> Fin a ⊕ Fin b := fun i =>
    if hi : i.val <= 2 * q then P.support[i.val]'(by omega) else z
  letI : NeZero (2 * (q + 1)) := ⟨by omega⟩
  refine cycleGraph_of_seq (by omega) f ?_ ?_
  . intro i j hij
    have hi := i.isLt; have hj := j.isLt; dsimp only [f] at hij
    by_cases hi1 : i.val <= 2 * q <;> by_cases hj1 : j.val <= 2 * q
    . rw [dif_pos hi1, dif_pos hj1] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hP.support_nodup).mp hij)
    . rw [dif_pos hi1, dif_neg hj1] at hij
      exact absurd (hij ▸ List.getElem_mem (by omega)) hz
    . rw [dif_neg hi1, dif_pos hj1] at hij
      exact absurd (hij.symm ▸ List.getElem_mem (by omega)) hz
    . exact Fin.ext (by omega)
  . intro i
    have hi := i.isLt
    have hsucc := fv1 (by omega : 2 <= 2 * (q + 1)) i
    dsimp only [f]
    by_cases h1 : i.val < 2 * q
    . have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
      rw [dif_pos (by omega), dif_pos (by omega)]
      have hg1 : P.support[i.val]'(by omega) = P.getVert i.val :=
        (Walk.getVert_eq_support_getElem P (by omega)).symm
      have hg2 : P.support[(i + 1).val]'(by omega) = P.getVert (i.val + 1) := by
        have := (Walk.getVert_eq_support_getElem P (by omega : i.val + 1 <= P.length)).symm
        convert this using 2
      rw [hg1, hg2]; exact P.adj_getVert_succ (by omega)
    . by_cases h2 : i.val = 2 * q
      . have hi1 : (i + 1).val = 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
        rw [dif_pos (by omega), dif_neg (by omega)]
        have hl : P.support[i.val]'(by omega) = y := by
          rw [← Walk.getVert_eq_support_getElem P (by omega), h2, ← hPlen]
          exact Walk.getVert_length P
        rw [hl]; exact hzy.symm
      . have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hr : P.support[(i + 1).val]'(by omega) = x := by
          rw [← Walk.getVert_eq_support_getElem P (by omega), hi1]
          exact Walk.getVert_zero P
        rw [hr]; exact hxz.symm
private abbrev BG_T : Prop :=
  ∀ (a b : ℕ), 3 <= a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      ∀ (x y : Fin a ⊕ Fin b), x ≠ y -> ¬ G.Adj x y →
        let Gxy : SimpleGraph (Fin a ⊕ Fin b) := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
        (Gxy.Connected /\ ∀ v : Fin a ⊕ Fin b, (Gxy.induce {w | w ≠ v}).Connected) →
        ∀ k : ℕ, 1 <= k →
          (∀ v : Fin a ⊕ Fin b, v ≠ x -> v ≠ y →
            k + 1 <= (univ.filter fun w : Fin a ⊕ Fin b => G.Adj v w).card) →
          ∃ ℓ : ℕ, 2 <= ℓ /\ ∀ j : ℕ, j < k →
            ∃ P : G.Walk x y, P.IsPath /\ P.length = ℓ + 2 * j
private abbrev KB_T : Prop :=
  ∀ (L : ℕ) [NeZero L], 10 <= L →
    ∀ (S T : Finset (ZMod L)), S.Nonempty -> T.Nonempty →
      (∀ x ∈ S, x + 2 ∉ S) -> (∀ y ∈ T, y + 2 ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      (L < 3 * S.card -> L < 3 * T.card -> 3 * L <= 5 * D.card) ∧
      (2 * L < 5 * S.card -> 2 * L < 5 * T.card -> 5 * L <= 7 * D.card) ∧
      (3 * L < 7 * S.card -> 3 * L < 7 * T.card -> 3 * L <= 4 * D.card) ∧
      (∀ k : ℕ, 3 <= k →
        (∃ a : ZMod L, ∀ t : ℕ, t < k -> a + (t : ZMod L) ∉ D) →
        2 * S.card + T.card <= L - k + 2 + L / (k - 1))
private def p2L {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b -> ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)
private noncomputable def bipEL {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (univ.filter fun p : Fin a × Fin b =>
    inl p.1 ∈ S /\ inr p.2 ∈ S /\ G.Adj (inl p.1) (inr p.2)).card
private abbrev T2_T : Prop :=
  (∀ (D a b u_min : ℕ), 1 <= D -> 2 * D <= u_min -> 3 <= a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b -> ℕ, (∀ v, u_min <= u v) →
      p2L (univ : Finset (Fin a ⊕ Fin b)) u < D * bipEL G univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 4 <= K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        (∀ x y : (K : Set (Fin a ⊕ Fin b)), x ≠ y →
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x /\ z ≠ y}).Connected) ∧
        p2L K u < D * bipEL G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card) ∧
  (∀ (D a b u_min : ℕ), 1 <= D -> 2 * D <= u_min →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      ∀ (u : Fin a ⊕ Fin b -> ℕ) (K E : Finset (Fin a ⊕ Fin b)),
        E ⊆ K -> 3 <= (K \ E).card -> (∀ v ∈ K, u_min <= u v) →
        (∀ v ∈ K, (E.filter (G.Adj v)).card <= 1) →
        p2L K u < D * bipEL G K →
        p2L (K \ E) (fun v => u v - D) < D * bipEL G (K \ E))
private abbrev JVZ_T : Prop :=
  (∀ (m a b : ℕ), 5 <= m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      (∀ k : ℕ, m <= k -> ¬ (cycleGraph (2 * k) ⊑ G)) →
      (univ.filter fun p : Fin a × Fin b =>
        G.Adj (inl p.1) (inr p.2)).card ≤
        if min a b <= m - 1 then a * b
        else if min a b <= 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))) ∧
  (∀ (m a b : ℕ), 5 <= m -> m <= a -> m <= b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      (G.Connected /\ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
      (∀ x : Fin a, (m + 3) / 2 ≤
        (univ.filter fun y : Fin b => G.Adj (inl x) (inr y)).card) →
      (∀ y : Fin b, (m + 3) / 2 ≤
        (univ.filter fun x : Fin a => G.Adj (inl x) (inr y)).card) →
      ∃ k : ℕ, m <= k /\ cycleGraph (2 * k) ⊑ G)
private lemma cOE {V1 V2 : Type*} {G1 : SimpleGraph V1} {G2 : SimpleGraph V2}
    (e : V1 ≃ V2) (hadj : ∀ u v, G2.Adj (e u) (e v) -> G1.Adj u v)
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
private abbrev CB_T : Prop :=
  (∀ (m d : ℕ) (_hm : 5 <= m) (_hd : 1 <= d),
    let L := m + d
    ∀ G : SimpleGraph (Fin L ⊕ Fin L),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      (∀ i : Fin L, G.Adj (inl i) (inr i)) →
      (∀ i : Fin L, G.Adj (inr i) (inl ⟨(i.val + 1) % L, mod_lt _ (by omega)⟩)) →
      (∀ k : ℕ, m <= k -> k < L -> ¬ (cycleGraph (2 * k) ⊑ G)) →
      2 * (univ.filter fun p : Fin L × Fin L =>
        G.Adj (inl p.1) (inr p.2)).card ≤
        if d <= m - 2 then 4 * L + (m - 2 - d) * L else 4 * L) ∧
  (∀ (m d : ℕ) (_hm : 5 <= m) (_hd : 1 <= d),
    let L := m + d
    ∀ S : Finset (Fin L),
      (∀ x ∈ S, ∀ t : ℕ, 2 <= t -> t <= d + 1 →
        (⟨(x.val + t) % L, mod_lt _ (by omega)⟩ : Fin L) ∉ S) →
      S.card <= 2 * (L / (d + 3)) + min 2 (L % (d + 3))) ∧
  (∀ (m d1 d2 : ℕ) (_hm : 5 <= m) (_hd1 : 1 <= d1) (_hd12 : d1 <= d2),
    let L1 := m + d1
    let L2 := m + d2
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (inr ⟨i.val, by omega⟩)
        (inl ⟨(i.val + 1) % L1, by have := mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (inl ⟨L1 + i.val, by omega⟩) (inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (inr ⟨L1 + i.val, by omega⟩)
        (inl ⟨L1 + (i.val + 1) % L2, by have := mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m <= k -> k < L1 -> ¬ (cycleGraph (2 * k) ⊑ G)) →
      (univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 /\ L1 <= p.2.val) \/ (L1 <= p.1.val /\ p.2.val < L1)) ∧
          G.Adj (inl p.1) (inr p.2)).card ≤
        L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2))
private abbrev FE_T : Prop :=
  (∀ (L d : ℕ) [NeZero L], 6 <= L -> 1 <= d →
    ∀ (S T : Finset (ZMod L)), S.Nonempty -> T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 <= t -> t <= d + 1 -> x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 <= t -> t <= d + 1 -> y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      (∀ k : ℕ, 2 * d + 3 <= k -> k < L →
        (∃ a : ZMod L, ∀ t : ℕ, t < k -> a + (t : ZMod L) ∉ D) →
        (d + 3) * (S.card + T.card) <= 2 * (L + 2 * d + 3 - k)) ∧
      (∀ k : ℕ, d + 2 <= k -> k <= 2 * d + 2 -> k < L →
        (∃ a : ZMod L, ∀ t : ℕ, t < k -> a + (t : ZMod L) ∉ D) →
        (k - d) * S.card + (d + 3) * T.card <= 2 * L) ∧
      (d = 1 -> (3 : ZMod L) ∉ D -> (-(3 : ZMod L)) ∉ D -> 5 * (S.card + T.card) <= 4 * L) ∧
      (d = 2 -> (3 : ZMod L) ∉ D -> (4 : ZMod L) ∉ D -> (-(3 : ZMod L)) ∉ D -> (-(4 : ZMod L)) ∉ D →
        3 * (S.card + T.card) <= 2 * L)) ∧
  (∀ (m : ℕ) (_hm : 6 <= m),
    let L := m + 1
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      (∀ i : Fin L, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (inr ⟨i.val, by omega⟩)
        (inl ⟨(i.val + 1) % L, by have := mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (inl ⟨L + i.val, by omega⟩) (inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (inr ⟨L + i.val, by omega⟩)
        (inl ⟨L + (i.val + 1) % L, by have := mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      2 * (univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L /\ L <= p.2.val) \/ (L <= p.1.val /\ p.2.val < L)) ∧
          G.Adj (inl p.1) (inr p.2)).card ≤
        if L % 4 = 0 then L * L else if L % 2 = 1 then (L - 1) * (L - 1) else (L - 2) * (L - 2)) ∧
  (∀ (D a b u_min : ℕ), 1 <= D -> D <= u_min -> 2 <= a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b -> ℕ, (∀ v, u_min <= u v) →
      ((∑ v : Fin a ⊕ Fin b, u v) - (((univ : Finset (Fin a ⊕ Fin b)).image u).max.getD 0)) <
        D * bipEL G univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 3 <= K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        ((∑ v ∈ K, u v) - ((K.image u).max.getD 0)) < D * bipEL G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card)
private def wH33 (L d k : ℕ) : ℕ :=
  let b1 := (L - k + 2 + L / (k - 1)) / 3
  if k < L then
    if 2 * d + 3 <= k then min b1 ((L + 2 * d + 3 - k) / (d + 3))
    else if d + 2 <= k then min b1 ((2 * L) / (k + 3))
    else b1
  else b1
private lemma wH33_le_b1 (L d k : ℕ) :
    wH33 L d k <= (L - k + 2 + L / (k - 1)) / 3 := by
  unfold wH33; split_ifs <;> simp [min_le_left]
private lemma wH33_le_h33 (L d k : ℕ) (hd : 1 <= d) (hk1 : 2 * d + 3 <= k) (hk2 : k + 3 <= L) :
    wH33 L d k <= (L + 5 - k) / 4 := by
  unfold wH33
  rw [if_pos (by omega), if_pos hk1]
  refine le_trans (min_le_right _ _) ?_
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 4)).mpr
  have h1 : (L + 2 * d + 3 - k) / (d + 3) * (d + 3) <= L + 2 * d + 3 - k := Nat.div_mul_le_self _ _
  set q := (L + 2 * d + 3 - k) / (d + 3)
  have h2 : 4 * (L + 2 * d + 3 - k) <= (d + 3) * (L + 5 - k) := by
    have hL3 : k + 3 <= L := hk2
    have hLk : k <= L := by omega
    zify [hLk, show k <= L + 2 * d + 3 by omega, show k <= L + 5 by omega] at hd hL3 ⊢
    nlinarith
  have h3 : 4 * (q * (d + 3)) <= (d + 3) * (L + 5 - k) := le_trans (Nat.mul_le_mul_left 4 h1) h2
  have h4 : (d + 3) * (q * 4) <= (d + 3) * (L + 5 - k) := by linarith
  exact Nat.le_of_mul_le_mul_left h4 (by omega)
private lemma wH33_le_h33_d2 (L d k : ℕ) (hd : 2 <= d) (hk1 : 2 * d + 3 <= k) (hk2 : k + 4 <= L) :
    wH33 L d k <= (L + 7 - k) / 5 := by
  unfold wH33
  rw [if_pos (by omega), if_pos hk1]
  refine le_trans (min_le_right _ _) ?_
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 5)).mpr
  have h1 : (L + 2 * d + 3 - k) / (d + 3) * (d + 3) <= L + 2 * d + 3 - k := Nat.div_mul_le_self _ _
  set q := (L + 2 * d + 3 - k) / (d + 3)
  have h2 : 5 * (L + 2 * d + 3 - k) <= (d + 3) * (L + 7 - k) := by
    have hL4 : k + 4 <= L := hk2
    have hLk : k <= L := by omega
    zify [hLk, show k <= L + 2 * d + 3 by omega, show k <= L + 7 by omega] at hd hL4 ⊢
    nlinarith
  have h3 : 5 * (q * (d + 3)) <= (d + 3) * (L + 7 - k) := le_trans (Nat.mul_le_mul_left 5 h1) h2
  have h4 : (d + 3) * (q * 5) <= (d + 3) * (L + 7 - k) := by linarith
  exact Nat.le_of_mul_le_mul_left h4 (by omega)
private lemma min_kneser_h33_le_unif2 (L d k : ℕ) (hd : 2 <= d) (hk2 : k + 4 <= L) :
    min (2 * (L / (d + 3)) + min 2 (L % (d + 3))) (wH33 L d k) ≤
      max ((L + 7 - k) / 5) ((4 * L) / (k + 4) + 2) := by
  by_cases h2d : 2 * d + 3 <= k
  . exact le_trans (min_le_right _ _) (le_trans (wH33_le_h33_d2 L d k hd h2d hk2) (le_max_left _ _))
  . refine le_trans (min_le_left _ _) (le_trans ?_ (le_max_right _ _))
    have hmin2 : min 2 (L % (d + 3)) <= 2 := min_le_left _ _
    have hdiv : 2 * (L / (d + 3)) <= (4 * L) / (k + 4) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < k + 4)).mpr
      have h1 : (L / (d + 3)) * (d + 3) <= L := Nat.div_mul_le_self L (d + 3)
      have h2 : k + 4 <= 2 * (d + 3) := by omega
      have h3 : 2 * (L / (d + 3)) * (k + 4) <= 2 * (L / (d + 3)) * (2 * (d + 3)) :=
        Nat.mul_le_mul_left _ h2
      nlinarith
    omega
private lemma forb_interval_of_path_family {a b aR bR m d k ℓ : ℕ} (hm : 10 <= m) (hd : 1 <= d) (hk : 3 <= k)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C : CycO B m d)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfA : ∀ u v, R.Adj u v -> B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C (fEmb v))
    {x y : Fin aR ⊕ Fin bR}
    (hpaths : ∀ j : ℕ, j < k →
      ∃ P : R.Walk x y, P.IsPath /\ P.length = ℓ + 2 * j ∧
        2 <= P.length /\ P.length <= (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3)) :
    letI : NeZero (m + d) := ⟨by omega⟩
    let Sx := attS C (fEmb x)
    let Sy := attS C (fEmb y)
    let D := (Sx ×ˢ Sy).image (fun p : ZMod (m + d) × ZMod (m + d) => p.1 - p.2)
    ∃ a0 : ZMod (m + d), ∀ t : ℕ, t < k -> a0 + (t : ZMod (m + d)) ∉ D := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro Sx Sy D
  have hRb : ∀ u v, R.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft) := by
    intro u v huv; have h1 := hBb _ _ (hfA u v huv)
    have hlu := hfS u; have hlv := hfS v
    cases hfu : fEmb u <;> cases hfv : fEmb v
    . rw [hfu, hfv] at h1; simp at h1
    . rw [hfu] at hlu; rw [hfv] at hlv; cases u <;> cases v <;> simp at hlu hlv ⊢
    . rw [hfu] at hlu; rw [hfv] at hlv; cases u <;> cases v <;> simp at hlu hlv ⊢
    . rw [hfu, hfv] at h1; simp at h1
  let mapWalk : ∀ {u v : Fin aR ⊕ Fin bR} (P : R.Walk u v),
      ∃ Q : B.Walk (fEmb u) (fEmb v), (P.IsPath -> Q.IsPath) /\ Q.length = P.length ∧
        ∀ z ∈ Q.support, ¬ inC C z := by
    intro u v P
    let hom : R →g B := ⟨fEmb, fun h => hfA _ _ h⟩
    refine ⟨P.map hom, fun hP => ?_, Walk.length_map hom P, ?_⟩
    . rw [Walk.isPath_def, Walk.support_map]
      exact hP.support_nodup.map fEmb.injective
    . intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz; exact hfDC w
  obtain ⟨P0, _, hP0l, _, _⟩ := hpaths 0 (by omega)
  have hpar0' := bip_walk_parity hRb P0
  by_cases hsame : x.isLeft = y.isLeft
  . have hℓ_even : ℓ % 2 = 0 := by have := hpar0'.mpr hsame; omega
    let q0 := ℓ / 2
    have hq0_ge : 1 <= q0 := by
      obtain ⟨P0', _, h0l, h0ge, _⟩ := hpaths 0 (by omega); omega
    have hq_hi : q0 + (k - 1) <= m - 2 := by
      obtain ⟨Pk, _, hkl, _, hkle⟩ := hpaths (k - 1) (by omega)
      simp only [hsame, ↓reduceIte] at hkle; omega
    let a0 : ℕ := m - 1 - (q0 + (k - 1))
    refine ⟨(a0 : ZMod L), fun t ht hmem => ?_⟩
    obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
    rw [mem_product] at hsr
    let j := (k - 1) - t
    obtain ⟨Pj, hPjp, hPjl, _, _⟩ := hpaths j (by omega)
    obtain ⟨Qj, hQjp, hQjl, hQjdisj⟩ := mapWalk Pj
    have hsame_f : ((fEmb x).isLeft /\ (fEmb y).isLeft) \/ ((fEmb x).isRight /\ (fEmb y).isRight) := by
      have hlu := hfS x; have hlv := hfS y
      cases hfx : fEmb x <;> cases hfy : fEmb y
      . exact Or.inl ⟨rfl, rfl⟩
      . rw [hfx] at hlu; rw [hfy] at hlv; cases hx : x <;> cases hy : y <;> simp [hx, hy] at hsame hlu hlv
      . rw [hfx] at hlu; rw [hfy] at hlv; cases hx : x <;> cases hy : y <;> simp [hx, hy] at hsame hlu hlv
      . exact Or.inr ⟨rfl, rfl⟩
    have hdiff_val : (s - r).val = m - 1 - (q0 + j) := by
      rw [hsreq]
      have hcast : ((a0 : ZMod L) + (t : ZMod L)) = ((a0 + t : ℕ) : ZMod L) := by push_cast; rfl
      rw [hcast, ZMod.val_natCast, mod_eq_of_lt (by omega)]; omega
    exact hB2m (cWS (by omega) hd (by omega) (by omega) C hsame_f Qj (hQjp hPjp)
      (by omega) hQjdisj s hsr.1 r hsr.2 hdiff_val)
  . have hℓ_odd : ℓ % 2 = 1 := by
      have : ¬ (P0.length % 2 = 0) := fun h => hsame (hpar0'.mp h)
      omega
    let q0 := ℓ / 2
    have hq_hi : q0 + (k - 1) <= m - 2 := by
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
              rw [hcast, ZMod.val_natCast, mod_eq_of_lt (by omega)]; omega
            have hs_in : s ∈ attS C (inl ux') := by rw [← hfx_eq]; exact hsr.1
            have hr_in : r ∈ attS C (inr wy') := by rw [← hfy_eq]; exact hsr.2
            exact hB2m (cWO (by omega) hd (by omega) C Qj'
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
                have hle : t <= b_hi := by omega
                rw [Nat.cast_sub hle]; abel
              rw [hneg, ZMod.val_natCast, mod_eq_of_lt (by omega)]; omega
            have hr_in : r ∈ attS C (inl uy') := by rw [← hfy_eq]; exact hsr.2
            have hs_in : s ∈ attS C (inr wx') := by rw [← hfx_eq]; exact hsr.1
            exact hB2m (cWO (by omega) hd (by omega) C Qt'
              (by simpa [Qt'] using Walk.IsPath.reverse (hQtp hPtp))
              (by simp [Qt', hQtl, hPtl]; omega)
              (fun z hz => hQtdisj z (by
                have : z ∈ Qt.reverse.support := by simpa [Qt'] using hz
                rwa [Walk.support_reverse, List.mem_reverse] at this))
              r hr_in s hs_in hdiff_val)
private lemma wH33_contra_of_path_family {a b aR bR m d k ℓ : ℕ} (hm : 10 <= m) (hd : 1 <= d) (hk : 3 <= k)
    (hKneser : KB_T) (hFinEng : FE_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C : CycO B m d)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfA : ∀ u v, R.Adj u v -> B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C (fEmb v))
    (hNMC : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C z \/ z = fEmb v}))
    {x y : Fin aR ⊕ Fin bR}
    (hpaths : ∀ j : ℕ, j < k →
      ∃ P : R.Walk x y, P.IsPath /\ P.length = ℓ + 2 * j ∧
        2 <= P.length /\ P.length <= (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3))
    (hwx : letI : NeZero (m + d) := ⟨by omega⟩; wH33 (m + d) d k < (attS C (fEmb x)).card)
    (hwy : letI : NeZero (m + d) := ⟨by omega⟩; wH33 (m + d) d k < (attS C (fEmb y)).card) :
    False := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  let Sx := attS C (fEmb x)
  let Sy := attS C (fEmb y)
  have hSx : Sx.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hwx; exact Nat.not_lt_zero _ hwx)
  have hSy : Sy.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hwy; exact Nat.not_lt_zero _ hwy)
  have hforb := forb_interval_of_path_family hm hd hk hBb hB2m C fEmb hfS hfA hfDC hpaths
  have hSx_step : ∀ s ∈ Sx, ∀ t : ℕ, 2 <= t -> t <= d + 1 -> s + (t : ZMod L) ∉ Sx := by
    intro s hs t ht1 ht2
    have h1 := attS_forb_step (by omega) hd C (fEmb x) (hfDC x) (hNMC x) s hs t ht1 ht2
    have heq : s + (t : ZMod L) = (((s.val + t) % L : ℕ) : ZMod L) := by
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
    rwa [heq]
  have hSy_step : ∀ s ∈ Sy, ∀ t : ℕ, 2 <= t -> t <= d + 1 -> s + (t : ZMod L) ∉ Sy := by
    intro s hs t ht1 ht2
    have h1 := attS_forb_step (by omega) hd C (fEmb y) (hfDC y) (hNMC y) s hs t ht1 ht2
    have heq : s + (t : ZMod L) = (((s.val + t) % L : ℕ) : ZMod L) := by
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
    rwa [heq]
  have hSx2 : ∀ s ∈ Sx, s + (2 : ZMod L) ∉ Sx :=
    attS_forb2 (by omega) hd C (fEmb x) (hfDC x) (hNMC x)
  have hSy2 : ∀ s ∈ Sy, s + (2 : ZMod L) ∉ Sy :=
    attS_forb2 (by omega) hd C (fEmb y) (hfDC y) (hNMC y)
  have hK1 : 2 * Sx.card + Sy.card <= L - k + 2 + L / (k - 1) :=
    (hKneser L (by omega) Sx Sy hSx hSy hSx2 hSy2).2.2.2 k hk hforb
  have hK2 : 2 * Sy.card + Sx.card <= L - k + 2 + L / (k - 1) := by
    have hpaths' : ∀ j : ℕ, j < k →
        ∃ P : R.Walk y x, P.IsPath /\ P.length = ℓ + 2 * j ∧
          2 <= P.length /\ P.length <= (if y.isLeft = x.isLeft then 2 * m - 4 else 2 * m - 3) := by
      intro j hj; obtain ⟨P, hPp, hPl, h2, hle⟩ := hpaths j hj
      refine ⟨P.reverse, hPp.reverse, by simp [hPl], by simp [h2], ?_⟩
      simp only [Walk.length_reverse]
      by_cases h : x.isLeft = y.isLeft
      . rw [if_pos h] at hle; rw [if_pos h.symm]; exact hle
      . rw [if_neg h] at hle; rw [if_neg (Ne.symm h)]; exact hle
    have hforb' := forb_interval_of_path_family hm hd hk hBb hB2m C fEmb hfS hfA hfDC hpaths'
    exact (hKneser L (by omega) Sy Sx hSy hSx hSy2 hSx2).2.2.2 k hk hforb'
  have hb1 : (L - k + 2 + L / (k - 1)) / 3 < Sx.card /\ (L - k + 2 + L / (k - 1)) / 3 < Sy.card -> False := by
    rintro ⟨h1, h2⟩; omega
  have hfe := hFinEng.1 L d (by omega) hd Sx Sy hSx hSy hSx_step hSy_step
  unfold wH33 at hwx hwy
  split_ifs at hwx hwy with hkL h2d hd2
  . dsimp only at hwx hwy
    rcases min_choice ((L - k + 2 + L / (k - 1)) / 3) ((L + 2 * d + 3 - k) / (d + 3)) with hm' | hm'
    . rw [hm'] at hwx hwy; exact hb1 ⟨hwx, hwy⟩
    . rw [hm'] at hwx hwy
      have hH := hfe.1 k h2d hkL hforb
      have h1 : L + 2 * d + 3 - k < (d + 3) * Sx.card := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d + 3)).mp hwx; nlinarith
      have h2 : L + 2 * d + 3 - k < (d + 3) * Sy.card := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d + 3)).mp hwy; nlinarith
      nlinarith
  . dsimp only at hwx hwy
    rcases min_choice ((L - k + 2 + L / (k - 1)) / 3) ((2 * L) / (k + 3)) with hm' | hm'
    . rw [hm'] at hwx hwy; exact hb1 ⟨hwx, hwy⟩
    . rw [hm'] at hwx hwy
      have hH := hfe.2.1 k hd2 (by omega) hkL hforb
      have h1 : 2 * L < (k + 3) * Sx.card := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 3)).mp hwx; nlinarith
      have h2 : 2 * L < (k + 3) * Sy.card := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 3)).mp hwy; nlinarith
      have hmin_gt : 2 * L < (k + 3) * min Sx.card Sy.card := by
        rcases min_choice Sx.card Sy.card with h | h <;> rw [h] <;> assumption
      have hsum_ge : (k + 3) * min Sx.card Sy.card <= (k - d) * Sx.card + (d + 3) * Sy.card := by
        have hmin1 := Nat.mul_le_mul_left (k - d) (min_le_left Sx.card Sy.card)
        have hmin2 := Nat.mul_le_mul_left (d + 3) (min_le_right Sx.card Sy.card)
        have hadd : (k - d) + (d + 3) = k + 3 := by omega
        calc (k + 3) * min Sx.card Sy.card = ((k - d) + (d + 3)) * min Sx.card Sy.card := by rw [hadd]
          _ = (k - d) * min Sx.card Sy.card + (d + 3) * min Sx.card Sy.card := Nat.add_mul _ _ _
          _ <= (k - d) * Sx.card + (d + 3) * Sy.card := Nat.add_le_add hmin1 hmin2
      omega
  . dsimp only at hwx hwy; exact hb1 ⟨hwx, hwy⟩
  . dsimp only at hwx hwy; exact hb1 ⟨hwx, hwy⟩
private lemma p2L_ge_of_min {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b -> ℕ)
    (u_min : ℕ) (hS2 : 2 <= S.card) (hmin : ∀ v ∈ S, u_min <= u v) :
    (S.card - 2) * u_min <= p2L S u := by
  unfold p2L
  have hne : (S.offDiag.image (fun p => u p.1 + u p.2)).Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact ⟨u x + u y, mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩⟩
  obtain ⟨m_val, hm_eq⟩ := max_of_nonempty hne
  rw [hm_eq]; dsimp only [Option.getD]
  have hm_mem : m_val ∈ S.offDiag.image (fun p => u p.1 + u p.2) := Finset.mem_of_max hm_eq
  obtain ⟨⟨p, q⟩, hpq, hpq_eq⟩ := mem_image.mp hm_mem
  rw [mem_offDiag] at hpq
  have hpair_sub : ({p, q} : Finset (Fin a ⊕ Fin b)) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl; exact hpq.1; exact hpq.2.1
  have hsplit : ∑ v ∈ S, u v = (∑ v ∈ S \ {p, q}, u v) + (u p + u q) := by
    rw [← Finset.sum_sdiff hpair_sub, Finset.sum_pair hpq.2.2]
  have hcard_sd : (S \ {p, q}).card = S.card - 2 := by
    rw [card_sdiff_of_subset hpair_sub, Finset.card_pair hpq.2.2]
  have hsum_ge : (S.card - 2) * u_min <= ∑ v ∈ S \ {p, q}, u v := by
    rw [← hcard_sd, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => hmin v (mem_sdiff.mp hv).1
  dsimp only at hpq_eq; omega
private lemma bipEL_le_sides {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (K : Finset (Fin a ⊕ Fin b)) :
    let KL := univ.filter fun x : Fin a => inl x ∈ K
    let KR := univ.filter fun y : Fin b => inr y ∈ K
    bipEL G K <= KL.card * KR.card := by
  intro KL KR
  unfold bipEL
  have hsub : (univ.filter fun p : Fin a × Fin b =>
      inl p.1 ∈ K /\ inr p.2 ∈ K /\ G.Adj (inl p.1) (inr p.2)) ⊆ KL ×ˢ KR := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp.1⟩,
      mem_filter.mpr ⟨mem_univ _, hp.2.1⟩⟩
  calc _ <= (KL ×ˢ KR).card := card_le_card hsub
    _ = KL.card * KR.card := Finset.card_product KL KR
private lemma cSS {a b : ℕ} (K : Finset (Fin a ⊕ Fin b)) :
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
    . intro v hv; cases v with
      | inl x => exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).1⟩
      | inr _ => have := (mem_filter.mp hv).2; simp at this
    . intro v1 hv1 v2 hv2 heq
      cases v1 with
      | inr _ => have := (mem_filter.mp hv1).2; simp at this
      | inl x1 =>
        cases v2 with
        | inr _ => have := (mem_filter.mp hv2).2; simp at this
        | inl x2 => exact congrArg inl heq
    . intro x hx
      exact ⟨inl x, mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩, rfl⟩
  have hR : SR.card = KR.card := by
    refine card_bij (fun v hv => match v with | inr y => y | inl _ => ⟨0, by
      have := (mem_filter.mp hv).2; simp at this⟩) ?_ ?_ ?_
    . intro v hv; cases v with
      | inr y => exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).1⟩
      | inl _ => have := (mem_filter.mp hv).2; simp at this
    . intro v1 hv1 v2 hv2 heq
      cases v1 with
      | inl _ => have := (mem_filter.mp hv1).2; simp at this
      | inr y1 =>
        cases v2 with
        | inl _ => have := (mem_filter.mp hv2).2; simp at this
        | inr y2 => exact congrArg inr heq
    . intro y hy
      exact ⟨inr y, mem_filter.mpr ⟨(mem_filter.mp hy).2, by simp⟩, rfl⟩
  omega
private lemma bilinear_corner_le (D u aK bK A B : ℕ)
    (ha : aK <= A) (hb : bK <= B) (hua : u <= D * aK) (hub : u <= D * bK) :
    D * aK * bK + u * (A + B) <= D * A * B + u * (aK + bK) := by
  have h1 : (A - aK) * (D * bK - u) >= 0 := Nat.zero_le _
  have h2 : (B - bK) * (D * A - u) >= 0 := Nat.zero_le _
  have huA : u <= D * A := le_trans hua (Nat.mul_le_mul_left D ha)
  zify [ha, hb, hub, huA] at h1 h2 ⊢
  nlinarith
private lemma vz_min_side_le {aR bR m : ℕ} (hm : 5 <= m) (hJVZ : JVZ_T)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hRf : ∀ k : ℕ, m <= k -> ¬ (cycleGraph (2 * k) ⊑ R))
    (K : Finset (Fin aR ⊕ Fin bR))
    (hK_conn : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdeg : ∀ v ∈ K, (m + 3) / 2 <= (K.filter (R.Adj v)).card) :
    (univ.filter fun x : Fin aR => inl x ∈ K).card <= m - 1 ∨
    (univ.filter fun y : Fin bR => inr y ∈ K).card <= m - 1 := by
  by_contra hboth
  push Not at hboth
  let KL := univ.filter fun x : Fin aR => inl x ∈ K
  let KR := univ.filter fun y : Fin bR => inr y ∈ K
  have hma : m <= KL.card := by dsimp only [KL]; omega
  have hmb : m <= KR.card := by dsimp only [KR]; omega
  obtain ⟨e, heL, heR, _⟩ := reindex_bip_finset R hRb K
  let GK : SimpleGraph (Fin KL.card ⊕ Fin KR.card) :=
    { Adj := fun u v => R.Adj (e u).val (e v).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hGK_bip : ∀ u v, GK.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft) := by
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
  have hGK_conn : GK.Connected := cOE e (fun _ _ h => h) hK_conn
  have hGK_2conn : ∀ v : Fin KL.card ⊕ Fin KR.card, (GK.induce {w | w ≠ v}).Connected := by
    intro v
    let ev : {w : Fin KL.card ⊕ Fin KR.card // w ≠ v} ≃
        {z : (K : Set (Fin aR ⊕ Fin bR)) // z ≠ e v} :=
      { toFun := fun ⟨w, hw⟩ => ⟨e w, fun h => hw (e.injective h)⟩
        invFun := fun ⟨z, hz⟩ => ⟨e.symm z, fun h => hz (by rw [← h, e.apply_symm_apply])⟩
        left_inv := fun ⟨w, _⟩ => Subtype.ext (e.symm_apply_apply w)
        right_inv := fun ⟨z, _⟩ => Subtype.ext (e.apply_symm_apply z) }
    exact cOE ev (fun _ _ h => h) (hK_2conn (e v))
  have hGK_degL : ∀ x : Fin KL.card, (m + 3) / 2 ≤
      (univ.filter fun y : Fin KR.card => GK.Adj (inl x) (inr y)).card := by
    intro x
    have hd := hdeg (e (inl x)).val (e (inl x)).property
    have heq : (univ.filter fun y : Fin KR.card => GK.Adj (inl x) (inr y)).card =
        (K.filter (R.Adj (e (inl x)).val)).card := by
      refine card_bij (fun y _ => (e (inr y)).val) ?_ ?_ ?_
      . intro y hy; exact mem_filter.mpr ⟨(e (inr y)).property, (mem_filter.mp hy).2⟩
      . intro y1 _ y2 _ h; exact Sum.inr.inj (e.injective (Subtype.ext h))
      . intro w hw
        have hwK := (mem_filter.mp hw).1; have hadj := (mem_filter.mp hw).2
        have hwR : w.isRight := by
          have hb := hRb _ _ hadj; have hL := heL x
          cases hw_c : (e (inl x)).val <;> cases w <;> simp_all
        let hsym := e.symm ⟨w, hwK⟩
        cases h : hsym with
        | inl i => have := heL i; rw [← h] at this; simp [hsym] at this; cases w <;> simp_all
        | inr j =>
          refine ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          . change R.Adj (e (inl x)).val (e (inr j)).val
            rw [← h]; simpa [hsym] using hadj
          . rw [← h]; simp [hsym]
    omega
  have hGK_degR : ∀ y : Fin KR.card, (m + 3) / 2 ≤
      (univ.filter fun x : Fin KL.card => GK.Adj (inl x) (inr y)).card := by
    intro y
    have hd := hdeg (e (inr y)).val (e (inr y)).property
    have heq : (univ.filter fun x : Fin KL.card => GK.Adj (inl x) (inr y)).card =
        (K.filter (R.Adj (e (inr y)).val)).card := by
      refine card_bij (fun x _ => (e (inl x)).val) ?_ ?_ ?_
      . intro x hx; exact mem_filter.mpr ⟨(e (inl x)).property, (mem_filter.mp hx).2.symm⟩
      . intro x1 _ x2 _ h; exact Sum.inl.inj (e.injective (Subtype.ext h))
      . intro w hw
        have hwK := (mem_filter.mp hw).1; have hadj := (mem_filter.mp hw).2
        have hwL : w.isLeft := by
          have hb := hRb _ _ hadj; have hR := heR y
          cases hw_c : (e (inr y)).val <;> cases w <;> simp_all
        let hsym := e.symm ⟨w, hwK⟩
        cases h : hsym with
        | inr j => have := heR j; rw [← h] at this; simp [hsym] at this; cases w <;> simp_all
        | inl i =>
          refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          . change R.Adj (e (inl i)).val (e (inr y)).val
            rw [← h]; simpa [hsym] using hadj.symm
          . rw [← h]; simp [hsym]
    omega
  obtain ⟨k, hkm, hcyc⟩ := hJVZ.2 m KL.card KR.card hm hma hmb GK hGK_bip ⟨hGK_conn, hGK_2conn⟩
    hGK_degL hGK_degR
  have hcopy : GK ⊑ R := ⟨⟨⟨fun z => (e z).val, fun h => h⟩, fun u v h => e.injective (Subtype.ext h)⟩⟩
  exact hRf k hkm (hcyc.trans hcopy)
private lemma core_close_by_vz {aR bR m D u_cur : ℕ} (hm : 5 <= m) (hD : 1 <= D)
    (hJVZ : JVZ_T)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hRf : ∀ k : ℕ, m <= k -> ¬ (cycleGraph (2 * k) ⊑ R))
    (K : Finset (Fin aR ⊕ Fin bR)) (u : Fin aR ⊕ Fin bR -> ℕ)
    (hK4 : 4 <= K.card)
    (hK_conn : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hK_umin : ∀ v ∈ K, u_cur <= u v)
    (hK_phi : p2L K u < D * bipEL R K)
    (hK_deg : ∀ v ∈ K, u_cur < D * (K.filter (R.Adj v)).card)
    (h_vz : D * ((m + 3) / 2 - 1) <= u_cur)
    (h_thresh : D * min (m - 1) (max aR bR) * max aR bR ≤
      u_cur * (min (m - 1) (max aR bR) + max aR bR - 2)) : False := by
  have hdeg_vz : ∀ v ∈ K, (m + 3) / 2 <= (K.filter (R.Adj v)).card := by
    intro v hv
    have h1 := hK_deg v hv
    have h2 : (m + 3) / 2 - 1 < (K.filter (R.Adj v)).card := by nlinarith
    omega
  have hside := vz_min_side_le hm hJVZ hRb hRf K hK_conn hK_2conn hdeg_vz
  let KL := univ.filter fun x : Fin aR => inl x ∈ K
  let KR := univ.filter fun y : Fin bR => inr y ∈ K
  have hKcard : K.card = KL.card + KR.card := cSS K
  have hedges : bipEL R K <= KL.card * KR.card := bipEL_le_sides R K
  have hphi_ge : (K.card - 2) * u_cur <= p2L K u := p2L_ge_of_min K u u_cur (by omega) hK_umin
  have hlt : u_cur * (KL.card + KR.card - 2) < D * KL.card * KR.card := by
    have : (KL.card + KR.card - 2) * u_cur < D * (KL.card * KR.card) := by
      calc (KL.card + KR.card - 2) * u_cur = (K.card - 2) * u_cur := by rw [hKcard]
        _ <= p2L K u := hphi_ge
        _ < D * bipEL R K := hK_phi
        _ <= D * (KL.card * KR.card) := Nat.mul_le_mul_left D hedges
    nlinarith
  have hKL_le : KL.card <= aR := by
    calc KL.card <= (univ : Finset (Fin aR)).card := card_filter_le _ _
      _ = aR := Finset.card_fin aR
  have hKR_le : KR.card <= bR := by
    calc KR.card <= (univ : Finset (Fin bR)).card := card_filter_le _ _
      _ = bR := Finset.card_fin bR
  have hu_lt_KL : u_cur < D * KL.card := by
    have hKR_ne : KR.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have : KR.card = 0 := by rw [hemp]; rfl
      rw [this, mul_zero] at hlt; omega
    obtain ⟨y, hy⟩ := hKR_ne
    have hyK : inr y ∈ K := (mem_filter.mp hy).2
    have hdeg := hK_deg (inr y) hyK
    have hsub : (K.filter (R.Adj (inr y))).card <= KL.card := by
      have h1 : K.filter (R.Adj (inr y)) ⊆ KL.image inl := by
        intro v hv; have hv1 := (mem_filter.mp hv).1; have hb := hRb _ _ (mem_filter.mp hv).2
        cases v with
        | inl x => exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hv1⟩, rfl⟩
        | inr _ => simp at hb
      calc (K.filter (R.Adj (inr y))).card <= (KL.image Sum.inl).card := card_le_card h1
        _ = KL.card := card_image_of_injective _ (fun _ _ h => Sum.inl.inj h)
    calc u_cur < D * (K.filter (R.Adj (inr y))).card := hdeg
      _ <= D * KL.card := Nat.mul_le_mul_left D hsub
  have hu_lt_KR : u_cur < D * KR.card := by
    have hKL_ne : KL.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have : KL.card = 0 := by rw [hemp]; rfl
      rw [this, mul_zero, zero_mul] at hlt; omega
    obtain ⟨x, hx⟩ := hKL_ne
    have hxK : inl x ∈ K := (mem_filter.mp hx).2
    have hdeg := hK_deg (inl x) hxK
    have hsub : (K.filter (R.Adj (inl x))).card <= KR.card := by
      have h1 : K.filter (R.Adj (inl x)) ⊆ KR.image inr := by
        intro v hv; have hv1 := (mem_filter.mp hv).1; have hb := hRb _ _ (mem_filter.mp hv).2
        cases v with
        | inr y => exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hv1⟩, rfl⟩
        | inl _ => simp at hb
      calc (K.filter (R.Adj (inl x))).card <= (KR.image Sum.inr).card := card_le_card h1
        _ = KR.card := card_image_of_injective _ (fun _ _ h => Sum.inr.inj h)
    calc u_cur < D * (K.filter (R.Adj (inl x))).card := hdeg
      _ <= D * KR.card := Nat.mul_le_mul_left D hsub
  let A := min (m - 1) (max aR bR)
  let Bmax := max aR bR
  have h_thresh' : D * A * Bmax <= u_cur * (A + Bmax - 2) := h_thresh
  rcases hside with hL | hR
  . have hbil := bilinear_corner_le D u_cur KL.card KR.card A Bmax
      (le_min hL (le_trans hKL_le (le_max_left aR bR))) (le_trans hKR_le (le_max_right aR bR))
      (le_of_lt hu_lt_KL) (le_of_lt hu_lt_KR)
    have hge2 : 2 <= KL.card + KR.card := by omega
    have hge2' : 2 <= A + Bmax := by omega
    zify [hge2, hge2'] at hlt h_thresh' hbil
    linarith
  . have hbil := bilinear_corner_le D u_cur KR.card KL.card A Bmax
      (le_min hR (le_trans hKR_le (le_max_right aR bR))) (le_trans hKL_le (le_max_left aR bR))
      (le_of_lt hu_lt_KR) (le_of_lt hu_lt_KL)
    have hge2 : 2 <= KL.card + KR.card := by omega
    have hge2' : 2 <= A + Bmax := by omega
    zify [hge2, hge2'] at hlt h_thresh' hbil
    linarith
private lemma reexC {aR bR D u_new : ℕ} (hD : 1 <= D) (hu2D : 2 * D <= u_new)
    (hTop2 : T2_T)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (S : Finset (Fin aR ⊕ Fin bR)) (u : Fin aR ⊕ Fin bR -> ℕ)
    (hS3 : 3 <= S.card) (humin : ∀ v ∈ S, u_new <= u v)
    (hphi : p2L S u < D * bipEL R S) :
    ∃ K' : Finset (Fin aR ⊕ Fin bR),
      K' ⊆ S /\ 4 <= K'.card ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x /\ z ≠ y}).Connected) ∧
      p2L K' u < D * bipEL R K' ∧
      ∀ v ∈ K', u_new < D * (K'.filter (R.Adj v)).card := by
  obtain ⟨e, heL, heR, _⟩ := reindex_bip_finset R hRb S
  let a1 := (univ.filter fun u : Fin aR => inl u ∈ S).card
  let b1 := (univ.filter fun v : Fin bR => inr v ∈ S).card
  have hab1 : 3 <= a1 + b1 := by
    have := Fintype.card_congr e; simp [card_sum, Fintype.card_coe] at this; omega
  let G1 : SimpleGraph (Fin a1 ⊕ Fin b1) :=
    { Adj := fun x y => R.Adj (e x).val (e y).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hG1_bip : ∀ x y, G1.Adj x y -> (x.isLeft /\ y.isRight) \/ (x.isRight /\ y.isLeft) := by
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
  let fL : Fin a1 -> Fin aR := fun i => match h : (e (inl i)).val with
    | inl x => x
    | inr _ => False.elim (by have := heL i; rw [h] at this; simp at this)
  let fR : Fin b1 -> Fin bR := fun j => match h : (e (inr j)).val with
    | inr y => y
    | inl _ => False.elim (by have := heR j; rw [h] at this; simp at this)
  have hfL_eq : ∀ i : Fin a1, (e (inl i)).val = inl (fL i) := by
    intro i; dsimp only [fL]; split
    . rename_i x hx; exact hx
    . rename_i y hy; exact False.elim (by have := heL i; rw [hy] at this; simp at this)
  have hfR_eq : ∀ j : Fin b1, (e (inr j)).val = inr (fR j) := by
    intro j; dsimp only [fR]; split
    . rename_i y hy; exact hy
    . rename_i x hx; exact False.elim (by have := heR j; rw [hx] at this; simp at this)
  have hfL_inj : Function.Injective fL := fun i1 i2 h =>
    Sum.inl.inj (e.injective (Subtype.ext (by rw [hfL_eq i1, hfL_eq i2, h])))
  have hfR_inj : Function.Injective fR := fun j1 j2 h =>
    Sum.inr.inj (e.injective (Subtype.ext (by rw [hfR_eq j1, hfR_eq j2, h])))
  let u1 : Fin a1 ⊕ Fin b1 -> ℕ := fun z => u (e z).val
  have hu1_min : ∀ z, u_new <= u1 z := fun z => humin (e z).val (e z).property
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
      . rintro ⟨⟨z1, z2⟩, hne, rfl⟩
        exact ⟨((e z1).val, (e z2).val), ⟨(e z1).property, (e z2).property,
          fun h => hne (e.injective (Subtype.ext h))⟩, rfl⟩
      . rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
        exact ⟨(e.symm ⟨v1, hv1⟩, e.symm ⟨v2, hv2⟩),
          fun h => hne (congrArg Subtype.val (e.symm.injective h)), by simp [u1]⟩
    rw [hsum, himg]
  have hedges_eq : bipEL G1 univ = bipEL R S := by
    unfold bipEL
    refine card_bij (fun p _ => (fL p.1, fR p.2)) ?_ ?_ ?_
    . intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨(hfL_eq p.1) ▸ (e (inl p.1)).property, (hfR_eq p.2) ▸ (e (inr p.2)).property,
        by simpa [G1, hfL_eq p.1, hfR_eq p.2] using hp⟩
    . intro p1 _ p2 _ heq; exact Prod.ext (hfL_inj (congrArg Prod.fst heq)) (hfR_inj (congrArg Prod.snd heq))
    . intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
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
          have hfLi : fL i = q.1 := Sum.inl.inj ((hfL_eq i).symm.trans hi_val)
          have hfRj : fR j = q.2 := Sum.inr.inj ((hfR_eq j).symm.trans hj_val)
          refine ⟨(i, j), ?_, Prod.ext hfLi hfRj⟩
          simp only [mem_filter, mem_univ, true_and, G1, hi_val, hj_val]; exact hq.2.2
  obtain ⟨K2, hK2_4, hK2_c, hK2_2c, hK2_3c, hK2_phi, hK2_deg⟩ :=
    hTop2.1 D a1 b1 u_new hD hu2D hab1 G1 hG1_bip u1 hu1_min (by rw [hphi_eq, hedges_eq]; exact hphi)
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
    cOE eK' (fun x y h => by
      change R.Adj (e (eK' x).val).val (e (eK' y).val).val at h
      rwa [heK'_val x, heK'_val y] at h) hK2_c,
    fun x => by
      let ev2 : {z : (K' : Set (Fin aR ⊕ Fin bR)) // z ≠ x} ≃
          {z : (K2 : Set (Fin a1 ⊕ Fin b1)) // z ≠ eK' x} :=
        { toFun := fun ⟨z, hz⟩ => ⟨eK' z, fun h => hz (eK'.injective h)⟩
          invFun := fun ⟨z, hz⟩ => ⟨eK'.symm z, fun h => hz (by rw [← h, eK'.apply_symm_apply])⟩
          left_inv := fun ⟨z, _⟩ => Subtype.ext (eK'.symm_apply_apply z)
          right_inv := fun ⟨z, _⟩ => Subtype.ext (eK'.apply_symm_apply z) }
      exact cOE ev2 (fun p q h => by
        change R.Adj (e (eK' p.val).val).val (e (eK' q.val).val).val at h
        rwa [heK'_val p.val, heK'_val q.val] at h) (hK2_2c (eK' x)),
    fun x y hxy => by
      let ev3 : {z : (K' : Set (Fin aR ⊕ Fin bR)) // z ≠ x /\ z ≠ y} ≃
          {z : (K2 : Set (Fin a1 ⊕ Fin b1)) // z ≠ eK' x /\ z ≠ eK' y} :=
        { toFun := fun w => ⟨eK' w.val, ⟨fun h => w.property.1 (eK'.injective h), fun h => w.property.2 (eK'.injective h)⟩⟩
          invFun := fun w => ⟨eK'.symm w.val, ⟨fun h => w.property.1 (by have h' := congrArg eK' h; rwa [eK'.apply_symm_apply] at h'),
            fun h => w.property.2 (by have h' := congrArg eK' h; rwa [eK'.apply_symm_apply] at h')⟩⟩
          left_inv := fun w => Subtype.ext (eK'.symm_apply_apply w.val)
          right_inv := fun w => Subtype.ext (eK'.apply_symm_apply w.val) }
      exact cOE ev3 (fun p q h => by
        change R.Adj (e (eK' p.val).val).val (e (eK' q.val).val).val at h
        rwa [heK'_val p.val, heK'_val q.val] at h) (hK2_3c (eK' x) (eK' y) (fun h => hxy (eK'.injective h))),
    ?_, ?_⟩
  . have hphi_eq' : p2L K' u = p2L K2 u1 := by
      unfold p2L
      have hsum : ∑ v ∈ K', u v = ∑ z ∈ K2, u1 z :=
        Finset.sum_image (fun _ _ _ _ h => e.injective (Subtype.ext h))
      have himg : (K'.offDiag.image (fun p => u p.1 + u p.2)) =
          (K2.offDiag.image (fun p => u1 p.1 + u1 p.2)) := by
        ext m0; simp only [mem_image, mem_offDiag]
        constructor
        . rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
          obtain ⟨z1, hz1, rfl⟩ := mem_image.mp hv1
          obtain ⟨z2, hz2, rfl⟩ := mem_image.mp hv2
          exact ⟨(z1, z2), ⟨hz1, hz2, fun h => hne (congrArg (fun q => (e q).val) h)⟩, rfl⟩
        . rintro ⟨⟨z1, z2⟩, ⟨hz1, hz2, hne⟩, rfl⟩
          exact ⟨((e z1).val, (e z2).val), ⟨mem_image_of_mem _ hz1,
            mem_image_of_mem _ hz2, fun h => hne (e.injective (Subtype.ext h))⟩, rfl⟩
      rw [hsum, himg]
    have hedges_eq' : bipEL R K' = bipEL G1 K2 := by
      unfold bipEL; symm
      refine card_bij (fun p _ => (fL p.1, fR p.2)) ?_ ?_ ?_
      . intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨(hfL_eq p.1) ▸ mem_image_of_mem _ hp.1, (hfR_eq p.2) ▸ mem_image_of_mem _ hp.2.1,
          by simpa [G1, hfL_eq p.1, hfR_eq p.2] using hp.2.2⟩
      . intro p1 _ p2 _ heq; exact Prod.ext (hfL_inj (congrArg Prod.fst heq)) (hfR_inj (congrArg Prod.snd heq))
      . intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
        obtain ⟨z1, hz1, hz1_eq⟩ := mem_image.mp hq.1
        obtain ⟨z2, hz2, hz2_eq⟩ := mem_image.mp hq.2.1
        cases z1 with
        | inr j => have := heR j; rw [hz1_eq] at this; simp at this
        | inl i =>
          cases z2 with
          | inl i' => have := heL i'; rw [hz2_eq] at this; simp at this
          | inr j =>
            have hfLi : fL i = q.1 := Sum.inl.inj ((hfL_eq i).symm.trans hz1_eq)
            have hfRj : fR j = q.2 := Sum.inr.inj ((hfR_eq j).symm.trans hz2_eq)
            refine ⟨(i, j), ?_, Prod.ext hfLi hfRj⟩
            simp only [mem_filter, mem_univ, true_and, G1, hz1_eq, hz2_eq]
            exact ⟨hz1, hz2, hq.2.2⟩
    rw [hphi_eq', hedges_eq']; exact hK2_phi
  . intro v hv; obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
    have hd2 := hK2_deg z hz
    have hcard_eq : (K'.filter (R.Adj (e z).val)).card = (K2.filter (G1.Adj z)).card := by
      symm; refine card_bij (fun w _ => (e w).val) ?_ (fun _ _ _ _ h => e.injective (Subtype.ext h)) ?_
      . intro w hw; exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hw).1,
          (mem_filter.mp hw).2⟩
      . intro w hw; obtain ⟨w1, hw1, rfl⟩ := mem_image.mp (mem_filter.mp hw).1
        exact ⟨w1, mem_filter.mpr ⟨hw1, (mem_filter.mp hw).2⟩, rfl⟩
    rw [hcard_eq]; exact hd2
private lemma scCS {a b aR bR m d D u_min : ℕ}
    (hm : 10 <= m) (hd : 1 <= d) (hD : 1 <= D) (hu_lo : 4 * D <= u_min)
    (hBipGHLM : BG_T) (hKneser : KB_T) (hFinEng : FE_T) (hTop2 : T2_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C : CycO B m d)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hRf : ∀ k' : ℕ, m <= k' -> ¬ (cycleGraph (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfA : ∀ u v, R.Adj u v -> B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C (fEmb v))
    (hNMC : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C z \/ z = fEmb v}))
    (K : Finset (Fin aR ⊕ Fin bR)) (u : Fin aR ⊕ Fin bR -> ℕ)
    (hK4 : 4 <= K.card)
    (hK_conn : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hK_3conn : ∀ x y : (K : Set (Fin aR ⊕ Fin bR)), x ≠ y →
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x /\ z ≠ y}).Connected)
    (hK_umin : ∀ v ∈ K, u_min <= u v)
    (hK_phi : p2L K u < D * bipEL R K)
    (hK_deg : ∀ v ∈ K, u_min < D * (K.filter (R.Adj v)).card) :
    letI : NeZero (m + d) := ⟨by omega⟩
    let δ := u_min / D + 1
    let k := δ - 2
    ∃ K' : Finset (Fin aR ⊕ Fin bR),
      K' ⊆ K /\ 4 <= K'.card ∧
      (∀ v ∈ K', (attS C (fEmb v)).card <= wH33 (m + d) d k) ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x /\ z ≠ y}).Connected) ∧
      p2L K' (fun v => u v - D) < D * bipEL R K' ∧
      ∀ v ∈ K', u_min - D < D * (K'.filter (R.Adj v)).card := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  let δ := u_min / D + 1
  let k := δ - 2
  let wB := wH33 L d k
  have hδ5 : 5 <= δ := by
    have : 4 <= u_min / D := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
    omega
  have hk3 : 3 <= k := by omega
  have hdeg_δ : ∀ v ∈ K, δ <= (K.filter (R.Adj v)).card := by
    intro v hv
    have h1 := hK_deg v hv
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
    have habK : 3 <= aK + bK := by
      have hcard : aK + bK = K.card := by
        have := Fintype.card_congr e; simp [card_sum, Fintype.card_coe] at this; exact this
      omega
    let x' := e.symm ⟨x, hxK⟩; let y' := e.symm ⟨y, hyK⟩
    have hxy' : x' ≠ y' := fun h => hxy.ne (congrArg Subtype.val (e.symm.injective h))
    let G1 : SimpleGraph (Fin aK ⊕ Fin bK) :=
      { Adj := fun u v => R.Adj (e u).val (e v).val /\ s(u, v) ≠ s(x', y')
        symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun u ⟨h1, _⟩ => h1.ne rfl⟩ }
    have hG1_bip : ∀ u v, G1.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft) := by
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
    have hG1xy_adj : ∀ u v, (G1 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).Adj u v ↔
        R.Adj (e u).val (e v).val := by
      intro u v; simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, G1]
      constructor
      . rintro (⟨h1, _⟩ | ⟨heq, _⟩)
        . exact h1
        . rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          . simpa [x', y'] using hxy
          . simpa [x', y'] using hxy.symm
      . intro h1
        by_cases heq : s(u, v) = s(x', y')
        . exact Or.inr ⟨heq, fun h => h1.ne (congrArg (fun z => (e z).val) h)⟩
        . exact Or.inl ⟨h1, heq⟩
    have hG1xy_conn : (G1 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).Connected :=
      cOE e (fun u v h => (hG1xy_adj u v).mpr h) hK_conn
    have hG1xy_2conn : ∀ v : Fin aK ⊕ Fin bK,
        ((G1 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).induce {w | w ≠ v}).Connected := by
      intro v
      let ev : {w : Fin aK ⊕ Fin bK // w ≠ v} ≃ {z : (K : Set (Fin aR ⊕ Fin bR)) // z ≠ e v} :=
        { toFun := fun ⟨w, hw⟩ => ⟨e w, fun h => hw (e.injective h)⟩
          invFun := fun ⟨z, hz⟩ => ⟨e.symm z, fun h => hz (by rw [← h, e.apply_symm_apply])⟩
          left_inv := fun ⟨w, _⟩ => Subtype.ext (e.symm_apply_apply w)
          right_inv := fun ⟨z, _⟩ => Subtype.ext (e.apply_symm_apply z) }
      exact cOE ev (fun u w h => (hG1xy_adj u.val w.val).mpr h) (hK_2conn (e v))
    have hG1_deg : ∀ v : Fin aK ⊕ Fin bK, v ≠ x' -> v ≠ y' →
        k + 1 <= (univ.filter fun w : Fin aK ⊕ Fin bK => G1.Adj v w).card := by
      intro v hvx hvy
      have hdegv := hdeg_δ (e v).val (e v).property
      have heq : (univ.filter fun w : Fin aK ⊕ Fin bK => G1.Adj v w).card =
          (K.filter (R.Adj (e v).val)).card := by
        refine card_bij (fun w _ => (e w).val) ?_ ?_ ?_
        . intro w hw; exact mem_filter.mpr ⟨(e w).property, (mem_filter.mp hw).2.1⟩
        . intro w1 _ w2 _ h; exact e.injective (Subtype.ext h)
        . intro z hz
          have hzK := (mem_filter.mp hz).1; have hadj := (mem_filter.mp hz).2
          refine ⟨e.symm ⟨z, hzK⟩, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by simp⟩
          . simpa using hadj
          . intro hpair
            rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
            . exact hvx h1
            . exact hvy h1
      omega
    obtain ⟨ℓ, hℓ2, hP_ex⟩ := hBipGHLM aK bK habK G1 hG1_bip x' y' hxy' hG1_notxy
      ⟨hG1xy_conn, hG1xy_2conn⟩ k (by omega) (fun v hvx hvy => by convert hG1_deg v hvx hvy)
    have hpaths : ∀ j : ℕ, j < k →
        ∃ P : R.Walk x y, P.IsPath /\ P.length = ℓ + 2 * j ∧
          2 <= P.length /\ P.length <= (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3) := by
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
      have hle : Q.length <= 2 * m - 3 := by
        by_contra hgt
        have hq_ge : m <= Q.length / 2 + 1 := by omega
        exact hRf (Q.length / 2 + 1) hq_ge (cycle_of_path_and_edge hxy Q hQp (by omega) (by omega))
      refine ⟨Q, hQp, hQl, by omega, ?_⟩
      simp only [hnot_same, ↓reduceIte]; exact hle
    exact wH33_contra_of_path_family hm hd hk3 hKneser hFinEng hBb hB2m C fEmb hfS hfA hfDC
      hNMC hpaths hwx hwy
  have hdist2 : ∀ z ∈ K, ∀ x ∈ E, ∀ y ∈ E, x ≠ y -> R.Adj z x -> R.Adj z y -> False := by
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
    have habKz : 3 <= aKz + bKz := by
      have hcard : aKz + bKz = Kz.card := by
        have := Fintype.card_congr e; simp [card_sum, Fintype.card_coe] at this; exact this
      have hKz_card : Kz.card = K.card - 1 := Finset.card_erase_of_mem hz
      omega
    let x' := e.symm ⟨x, hxKz⟩; let y' := e.symm ⟨y, hyKz⟩
    have hxy' : x' ≠ y' := fun h => hxy (congrArg Subtype.val (e.symm.injective h))
    let G2 : SimpleGraph (Fin aKz ⊕ Fin bKz) :=
      { Adj := fun u v => R.Adj (e u).val (e v).val
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => h.ne rfl⟩ }
    have hG2_bip : ∀ u v, G2.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft) := by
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
      exact cOE ez (fun u v h => h) (hK_2conn ⟨z, hz⟩)
    have hG2xy_conn : (G2 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).Connected :=
      hG2_conn.mono le_sup_left
    have hG2xy_2conn : ∀ v : Fin aKz ⊕ Fin bKz,
        ((G2 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).induce {w | w ≠ v}).Connected := by
      intro v
      have hG2v : (G2.induce {w | w ≠ v}).Connected := by
        let vz : (K : Set (Fin aR ⊕ Fin bR)) := ⟨(e v).val, mem_of_mem_erase (e v).property⟩
        have hvz_ne : ⟨z, hz⟩ ≠ vz := fun h =>
          (mem_erase.mp (e v).property).1 (congrArg Subtype.val h).symm
        let evz : {w : Fin aKz ⊕ Fin bKz // w ≠ v} ≃
            {w : (K : Set (Fin aR ⊕ Fin bR)) // w ≠ ⟨z, hz⟩ /\ w ≠ vz} :=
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
        exact cOE evz (fun u w h => h) (hK_3conn ⟨z, hz⟩ vz hvz_ne)
      exact hG2v.mono (fun u w h => Or.inl h)
    have hG2_deg : ∀ v : Fin aKz ⊕ Fin bKz, v ≠ x' -> v ≠ y' →
        k + 1 <= (univ.filter fun w : Fin aKz ⊕ Fin bKz => G2.Adj v w).card := by
      intro v _ _
      have hdegv := hdeg_δ (e v).val (mem_of_mem_erase (e v).property)
      have hsub : (K.filter (R.Adj (e v).val)).erase z ⊆ Kz.filter (R.Adj (e v).val) := by
        intro w hw; rw [mem_erase, mem_filter] at hw
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hw.1, hw.2.1⟩, hw.2.2⟩
      have heq : (univ.filter fun w : Fin aKz ⊕ Fin bKz => G2.Adj v w).card =
          (Kz.filter (R.Adj (e v).val)).card := by
        refine card_bij (fun w _ => (e w).val) ?_ ?_ ?_
        . intro w hw; exact mem_filter.mpr ⟨(e w).property, (mem_filter.mp hw).2⟩
        . intro w1 _ w2 _ h; exact e.injective (Subtype.ext h)
        . intro w hw
          refine ⟨e.symm ⟨w, (mem_filter.mp hw).1⟩,
            mem_filter.mpr ⟨mem_univ _, by simpa [G2] using (mem_filter.mp hw).2⟩, by simp⟩
      have her : (K.filter (R.Adj (e v).val)).card - 1 <= ((K.filter (R.Adj (e v).val)).erase z).card :=
        Finset.pred_card_le_card_erase
      have hle := card_le_card hsub
      omega
    obtain ⟨ℓ, hℓ2, hP_ex⟩ := hBipGHLM aKz bKz habKz G2 hG2_bip x' y' hxy' hG2_notxy
      ⟨hG2xy_conn, hG2xy_2conn⟩ k (by omega) hG2_deg
    have hsame : x.isLeft = y.isLeft := by
      have h1 := hRb _ _ hzx; have h2 := hRb _ _ hzy
      cases z <;> cases x <;> cases y <;> simp at h1 h2 ⊢
    have hpaths : ∀ j : ℕ, j < k →
        ∃ P : R.Walk x y, P.IsPath /\ P.length = ℓ + 2 * j ∧
          2 <= P.length /\ P.length <= (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3) := by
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
      have hle : Q.length <= 2 * m - 4 := by
        by_contra hgt
        have hq_ge : m <= Q.length / 2 + 1 := by omega
        exact hRf (Q.length / 2 + 1) hq_ge
          (cycle_of_path_and_common_nbr hzx.symm hzy Q hQp hz_notQ (by omega) (by omega))
      refine ⟨Q, hQp, hQl, by omega, ?_⟩
      simp only [hsame, ↓reduceIte]; exact hle
    exact wH33_contra_of_path_family hm hd hk3 hKneser hFinEng hBb hB2m C fEmb hfS hfA hfDC
      hNMC hpaths hwx hwy
  have hE_pack : ∀ v ∈ K, (E.filter (R.Adj v)).card <= 1 := by
    intro v hv; rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    exact hdist2 v hv x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hKE3 : 3 <= (K \ E).card := by
    by_cases hEne : E.Nonempty
    . obtain ⟨e0, he0⟩ := hEne
      have hsub : K.filter (R.Adj e0) ⊆ K \ E := by
        intro w hw
        exact mem_sdiff.mpr ⟨(mem_filter.mp hw).1,
          fun hwE => hdist1 e0 he0 w hwE (mem_filter.mp hw).2⟩
      have hle := card_le_card hsub
      have hdeg := hdeg_δ e0 (hEK he0)
      omega
    . rw [not_nonempty_iff_eq_empty] at hEne
      rw [hEne, Finset.sdiff_empty]; omega
  have hphi_KE : p2L (K \ E) (fun v => u v - D) < D * bipEL R (K \ E) :=
    hTop2.2 D aR bR u_min hD (by omega) R hRb u K E hEK hKE3 hK_umin hE_pack hK_phi
  obtain ⟨K', hK'sub_KE, hK'4, hK'c, hK'2c, hK'3c, hK'phi, hK'deg⟩ :=
    reexC hD (by omega : 2 * D <= u_min - D) hTop2 hRb (K \ E) (fun v => u v - D) hKE3
      (fun v hv => Nat.sub_le_sub_right (hK_umin v (mem_sdiff.mp hv).1) D) hphi_KE
  refine ⟨K', hK'sub_KE.trans sdiff_subset, hK'4, ?_, hK'c, hK'2c, hK'3c, hK'phi, hK'deg⟩
  intro v hv
  have hvNotE : v ∉ E := (mem_sdiff.mp (hK'sub_KE hv)).2
  have hvK : v ∈ K := (hK'sub_KE.trans sdiff_subset) hv
  by_contra hgt; push Not at hgt
  exact hvNotE (mem_filter.mpr ⟨hvK, hgt⟩)
private lemma cfP {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (AC : Finset (Fin a)) (YC : Finset (Fin b)) :
    (univ.filter fun p : Fin a × Fin b => G.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b =>
        p.1 ∈ AC /\ p.2 ∈ YC /\ G.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b =>
        ((p.1 ∈ AC /\ p.2 ∉ YC) \/ (p.1 ∉ AC /\ p.2 ∈ YC)) ∧
          G.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b =>
        p.1 ∉ AC /\ p.2 ∉ YC /\ G.Adj (inl p.1) (inr p.2)).card := by
  let E := univ.filter fun p : Fin a × Fin b => G.Adj (inl p.1) (inr p.2)
  let E1 := univ.filter fun p : Fin a × Fin b =>
    p.1 ∈ AC /\ p.2 ∈ YC /\ G.Adj (inl p.1) (inr p.2)
  let E2 := univ.filter fun p : Fin a × Fin b =>
    ((p.1 ∈ AC /\ p.2 ∉ YC) \/ (p.1 ∉ AC /\ p.2 ∈ YC)) /\ G.Adj (inl p.1) (inr p.2)
  let E3 := univ.filter fun p : Fin a × Fin b =>
    p.1 ∉ AC /\ p.2 ∉ YC /\ G.Adj (inl p.1) (inr p.2)
  have h12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [E1, E2, mem_filter, mem_univ, true_and] at hp1 hp2
    rcases hp2.1 with ⟨_, h⟩ | ⟨h, _⟩
    . exact h hp1.2.1
    . exact h hp1.1
  have h12_3 : Disjoint (E1 ∪ E2) E3 := by
    rw [Finset.disjoint_left]; intro p hp12 hp3
    simp only [E1, E2, E3, mem_union, mem_filter, mem_univ, true_and] at hp12 hp3
    rcases hp12 with h1 | h2
    . exact hp3.1 h1.1
    . rcases h2.1 with ⟨h, _⟩ | ⟨_, h⟩
      . exact hp3.1 h
      . exact hp3.2.1 h
  have hunion : E = (E1 ∪ E2) ∪ E3 := by
    ext p; simp only [E, E1, E2, E3, mem_union, mem_filter, mem_univ, true_and]
    by_cases h1 : p.1 ∈ AC <;> by_cases h2 : p.2 ∈ YC <;> tauto
  change E.card = E1.card + E2.card + E3.card
  rw [hunion, card_union_of_disjoint h12_3, card_union_of_disjoint h12]
private lemma extC {a b k : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (AC : Finset (Fin a)) (YC : Finset (Fin b))
    (hAC : AC.card = k) (hYC : YC.card = k) :
    k <= a /\ k <= b ∧
    ∃ (G' : SimpleGraph (Fin (a - k) ⊕ Fin (b - k)))
      (f : (Fin (a - k) ⊕ Fin (b - k)) ↪ (Fin a ⊕ Fin b)),
      (∀ u v, G'.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) ∧
      (∀ v, (f v).isLeft ↔ v.isLeft) ∧
      (∀ u v, G'.Adj u v ↔ G.Adj (f u) (f v)) ∧
      (∀ x : Fin (a - k), ∃ x0 : Fin a, f (inl x) = inl x0 /\ x0 ∉ AC) ∧
      (∀ y : Fin (b - k), ∃ y0 : Fin b, f (inr y) = inr y0 /\ y0 ∉ YC) ∧
      (∀ x0 : Fin a, x0 ∉ AC -> ∃ x : Fin (a - k), f (inl x) = inl x0) ∧
      (∀ y0 : Fin b, y0 ∉ YC -> ∃ y : Fin (b - k), f (inr y) = inr y0) ∧
      (univ.filter fun p : Fin (a - k) × Fin (b - k) =>
        G'.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b =>
        p.1 ∉ AC /\ p.2 ∉ YC /\ G.Adj (inl p.1) (inr p.2)).card := by
  have hka : k <= a := by
    calc k = AC.card := hAC.symm
      _ <= Fintype.card (Fin a) := card_le_univ _
      _ = a := Fintype.card_fin a
  have hkb : k <= b := by
    calc k = YC.card := hYC.symm
      _ <= Fintype.card (Fin b) := card_le_univ _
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
        . exact congrArg inl (eA.injective (Subtype.ext (Sum.inl.inj huv)))
        . cases huv
        . cases huv
        . exact congrArg inr (eY.injective (Subtype.ext (Sum.inr.inj huv))) }
  let G' : SimpleGraph (Fin (a - k) ⊕ Fin (b - k)) :=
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
  . intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨mem_compl.mp (eA p.1).2, mem_compl.mp (eY p.2).2, hp⟩
  . intro p1 _ p2 _ heq
    exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst heq)))
      (eY.injective (Subtype.ext (congrArg Prod.snd heq)))
  . intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
    refine ⟨(eA.symm ⟨q.1, mem_compl.mpr hq.1⟩, eY.symm ⟨q.2, mem_compl.mpr hq.2.1⟩), ?_, ?_⟩
    . refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change G.Adj (inl (eA (eA.symm ⟨q.1, mem_compl.mpr hq.1⟩)).1)
        (inr (eY (eY.symm ⟨q.2, mem_compl.mpr hq.2.1⟩)).1)
      rw [eA.apply_symm_apply, eY.apply_symm_apply]; exact hq.2.2
    . exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _)) (congrArg Subtype.val (eY.apply_symm_apply _))
private lemma sAEC {a b aR bR m d : ℕ} [NeZero (m + d)]
    {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycO B m d)
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (AL : Finset (Fin a)) (YR : Finset (Fin b))
    (hdjL : Disjoint AL C.lS) (hdjR : Disjoint YR C.rS)
    (hAL_sub : ∀ x : Fin aR, ∃ x0 : Fin a, f (inl x) = inl x0 /\ x0 ∈ AL)
    (hYR_sub : ∀ y : Fin bR, ∃ y0 : Fin b, f (inr y) = inr y0 /\ y0 ∈ YR)
    (hAL_surj : ∀ x0 ∈ AL, ∃ x : Fin aR, f (inl x) = inl x0)
    (hYR_surj : ∀ y0 ∈ YR, ∃ y : Fin bR, f (inr y) = inr y0) :
    (∑ v : Fin aR ⊕ Fin bR, (attS C (f v)).card) =
      (univ.filter fun p : Fin a × Fin b =>
        ((p.1 ∈ C.lS /\ p.2 ∈ YR) \/ (p.1 ∈ AL /\ p.2 ∈ C.rS)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
  let E1 := univ.filter fun p : Fin a × Fin b => p.1 ∈ C.lS /\ p.2 ∈ YR /\ B.Adj (inl p.1) (inr p.2)
  let E2 := univ.filter fun p : Fin a × Fin b => p.1 ∈ AL /\ p.2 ∈ C.rS /\ B.Adj (inl p.1) (inr p.2)
  have hdj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [E1, E2, mem_filter, mem_univ, true_and] at hp1 hp2
    exact Finset.disjoint_left.mp hdjL hp2.1 hp1.1
  have hun : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C.lS /\ p.2 ∈ YR) \/ (p.1 ∈ AL /\ p.2 ∈ C.rS)) ∧
        B.Adj (inl p.1) (inr p.2)) = E1 ∪ E2 := by
    ext p; simp only [E1, E2, mem_union, mem_filter, mem_univ, true_and]; tauto
  rw [hun, card_union_of_disjoint hdj, Fintype.sum_sum_type]
  have hL_sum : (∑ x : Fin aR, (attS C (f (inl x))).card) = E2.card := by
    let gL : Fin aR -> Fin a := fun x => choose (hAL_sub x)
    have hgL_eq : ∀ x, f (inl x) = inl (gL x) := fun x => (choose_spec (hAL_sub x)).1
    have hgL_mem : ∀ x, gL x ∈ AL := fun x => (choose_spec (hAL_sub x)).2
    have hE2_eq : E2 = univ.biUnion (fun x : Fin aR =>
        (attS C (f (inl x))).image (fun j : ZMod (m + d) => (gL x, C.y (zFin j)))) := by
      ext ⟨u, v⟩; simp only [E2, mem_filter, mem_univ, true_and, Finset.mem_biUnion, mem_image]
      constructor
      . rintro ⟨huAL, hvC, hadj⟩
        obtain ⟨x, hfx⟩ := hAL_surj u huAL
        obtain ⟨j, _, rfl⟩ := mem_image.mp hvC
        have hgx : gL x = u := Sum.inl.inj ((hgL_eq x).symm.trans hfx)
        refine ⟨x, (j.val : ZMod (m + d)), ?_, ?_⟩
        . rw [hfx]; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hz : zFin (j.val : ZMod (m + d)) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
          rw [hz]; exact hadj
        . have hz : zFin (j.val : ZMod (m + d)) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
          rw [hgx, hz]
      . rintro ⟨x, j, hj, hpair⟩
        rw [hgL_eq x] at hj
        have hu : gL x = u := congrArg Prod.fst hpair
        have hv : C.y (zFin j) = v := congrArg Prod.snd hpair
        subst hu; subst hv
        exact ⟨hgL_mem x, mem_image_of_mem _ (mem_univ _), (mem_filter.mp hj).2⟩
    rw [hE2_eq, Finset.card_biUnion]
    . refine Finset.sum_congr rfl fun x _ => (card_image_of_injective _ fun j1 j2 h => zFin_injective (C.hy (congrArg Prod.snd h))).symm
    . intro x1 _ x2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨j1, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨j2, _, h2⟩ := mem_image.mp hp2
      have hfst : gL x1 = gL x2 := (congrArg Prod.fst h2).symm
      exact hne (Sum.inl.inj (f.injective (by rw [hgL_eq x1, hgL_eq x2, hfst])))
  have hR_sum : (∑ y : Fin bR, (attS C (f (inr y))).card) = E1.card := by
    let gR : Fin bR -> Fin b := fun y => choose (hYR_sub y)
    have hgR_eq : ∀ y, f (inr y) = inr (gR y) := fun y => (choose_spec (hYR_sub y)).1
    have hgR_mem : ∀ y, gR y ∈ YR := fun y => (choose_spec (hYR_sub y)).2
    have hE1_eq : E1 = univ.biUnion (fun y : Fin bR =>
        (attS C (f (inr y))).image (fun i : ZMod (m + d) => (C.x (zFin i), gR y))) := by
      ext ⟨u, v⟩; simp only [E1, mem_filter, mem_univ, true_and, Finset.mem_biUnion, mem_image]
      constructor
      . rintro ⟨huC, hvYR, hadj⟩
        obtain ⟨y, hfy⟩ := hYR_surj v hvYR
        obtain ⟨i, _, rfl⟩ := mem_image.mp huC
        have hgy : gR y = v := Sum.inr.inj ((hgR_eq y).symm.trans hfy)
        refine ⟨y, (i.val : ZMod (m + d)), ?_, ?_⟩
        . rw [hfy]; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hz : zFin (i.val : ZMod (m + d)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
          rw [hz]; exact hadj
        . have hz : zFin (i.val : ZMod (m + d)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
          rw [hgy, hz]
      . rintro ⟨y, i, hi, hpair⟩
        rw [hgR_eq y] at hi
        have hu : C.x (zFin i) = u := congrArg Prod.fst hpair
        have hv : gR y = v := congrArg Prod.snd hpair
        subst hu; subst hv
        exact ⟨mem_image_of_mem _ (mem_univ _), hgR_mem y, (mem_filter.mp hi).2⟩
    rw [hE1_eq, Finset.card_biUnion]
    . refine Finset.sum_congr rfl fun y _ => (card_image_of_injective _ fun i1 i2 h => zFin_injective (C.hx (congrArg Prod.fst h))).symm
    . intro y1 _ y2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨i1, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨i2, _, h2⟩ := mem_image.mp hp2
      have hsnd : gR y1 = gR y2 := (congrArg Prod.snd h2).symm
      exact hne (Sum.inr.inj (f.injective (by rw [hgR_eq y1, hgR_eq y2, hsnd])))
  omega
private lemma j1Exc {a b aR bR m d1 d2 : ℕ} (hm : 10 <= m) (hd1 : 1 <= d1) (hd2 : 1 <= d2)
    (hgap : 2 * (d1 + d2) + 5 < m) (hKneser : KB_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycO B m d1) (C2 : CycO B m d2)
    (hdjC : ∀ z, ¬ (inC C1 z /\ inC C2 z))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v))
    (hNM1 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ z = f v}))
    (hNM2 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d2 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C2 z \/ z = f v})) :
    letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
    (univ.filter fun v : Fin aR ⊕ Fin bR =>
      m + d1 < 3 * (attS C1 (f v)).card /\ m + d2 < 3 * (attS C2 (f v)).card).card <= 2 := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  apply card_le_two_of_no_same_side_pair
  intro v hv w hw hvw hsame
  obtain ⟨hv1, hv2⟩ := (mem_filter.mp hv).2
  obtain ⟨hw1, hw2⟩ := (mem_filter.mp hw).2
  have hD1 := (hKneser (m + d1) (by omega) (attS C1 (f v)) (attS C1 (f w))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hv1; omega))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw1; omega))
    (attS_forb2 (by omega) hd1 C1 (f v) (hfD1 v) (hNM1 v))
    (attS_forb2 (by omega) hd1 C1 (f w) (hfD1 w) (hNM1 w))).1 hv1 hw1
  have hD2 := (hKneser (m + d2) (by omega) (attS C2 (f v)) (attS C2 (f w))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hv2; omega))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw2; omega))
    (attS_forb2 (by omega) hd2 C2 (f v) (hfD2 v) (hNM2 v))
    (attS_forb2 (by omega) hd2 C2 (f w) (hfD2 w) (hNM2 w))).1 hv2 hw2
  have hsame_f : ((f v).isLeft /\ (f w).isLeft) \/ ((f v).isRight /\ (f w).isRight) := by
    have hfv := hfS v; have hfw := hfS w
    rcases hsame with ⟨hl1, hl2⟩ | ⟨hr1, hr2⟩
    . exact Or.inl ⟨hfv.mpr hl1, hfw.mpr hl2⟩
    . refine Or.inr ⟨?_, ?_⟩
      . cases h : f v with
        | inl _ => exfalso; have : v.isLeft := hfv.mp (by rw [h]; rfl); cases v <;> simp at this hr1
        | inr _ => rfl
      . cases h : f w with
        | inl _ => exfalso; have : w.isLeft := hfw.mp (by rw [h]; rfl); cases w <;> simp at this hr2
        | inr _ => rfl
  exact hB2m (two_cycle_pigeonhole (by omega) hd1 hd2 C1 C2 hdjC (fun h => hvw (f.injective h))
    hsame_f (hfD1 v) (hfD2 v) (hfD1 w) (hfD2 w) (by omega))
private lemma jump2_exc_le_two {a b aR bR m d1 d2 : ℕ} (hm : 10 <= m) (hd1 : 1 <= d1) (hd2 : 1 <= d2)
    (hKneser : KB_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycO B m d1) (C2 : CycO B m d2)
    (hdjC : ∀ z, ¬ (inC C1 z /\ inC C2 z))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v))
    (hNM1 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ z = f v})) :
    letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
    (univ.filter fun v : Fin aR ⊕ Fin bR =>
      2 * (m + d1) < 5 * (attS C1 (f v)).card ∧
      7 * (m + d1 + d2 + 2) <= 5 * (m + d1) + 7 * (attS C2 (f v)).card).card <= 2 := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  apply card_le_two_of_no_same_side_pair
  intro v hv w hw hvw hsame
  obtain ⟨hv1, hv2⟩ := (mem_filter.mp hv).2
  obtain ⟨hw1, hw2⟩ := (mem_filter.mp hw).2
  have hD1 := (hKneser (m + d1) (by omega) (attS C1 (f v)) (attS C1 (f w))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hv1; omega))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw1; omega))
    (attS_forb2 (by omega) hd1 C1 (f v) (hfD1 v) (hNM1 v))
    (attS_forb2 (by omega) hd1 C1 (f w) (hfD1 w) (hNM1 w))).2.1 hv1 hw1
  have hD2 : (attS C2 (f v)).card ≤
      ((attS C2 (f v) ×ˢ attS C2 (f w)).image (fun p => p.1 - p.2)).card :=
    diff_card_ge_left (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw2; omega))
  have hsame_f : ((f v).isLeft /\ (f w).isLeft) \/ ((f v).isRight /\ (f w).isRight) := by
    have hfv := hfS v; have hfw := hfS w
    rcases hsame with ⟨hl1, hl2⟩ | ⟨hr1, hr2⟩
    . exact Or.inl ⟨hfv.mpr hl1, hfw.mpr hl2⟩
    . refine Or.inr ⟨?_, ?_⟩
      . cases h : f v with
        | inl _ => exfalso; have : v.isLeft := hfv.mp (by rw [h]; rfl); cases v <;> simp at this hr1
        | inr _ => rfl
      . cases h : f w with
        | inl _ => exfalso; have : w.isLeft := hfw.mp (by rw [h]; rfl); cases w <;> simp at this hr2
        | inr _ => rfl
  exact hB2m (two_cycle_pigeonhole (by omega) hd1 hd2 C1 C2 hdjC (fun h => hvw (f.injective h))
    hsame_f (hfD1 v) (hfD2 v) (hfD1 w) (hfD2 w) (by omega))
private lemma j3Exc {a b aR bR m d1 d2 : ℕ} (hm : 10 <= m) (hd1 : 1 <= d1) (hd2 : 1 <= d2)
    (hKneser : KB_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycO B m d1) (C2 : CycO B m d2)
    (hdjC : ∀ z, ¬ (inC C1 z /\ inC C2 z))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v))
    (hNM1 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ z = f v})) :
    letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
    (univ.filter fun v : Fin aR ⊕ Fin bR =>
      3 * (m + d1) < 7 * (attS C1 (f v)).card ∧
      4 * (m + d1 + d2 + 2) <= 3 * (m + d1) + 4 * (attS C2 (f v)).card).card <= 2 := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  apply card_le_two_of_no_same_side_pair
  intro v hv w hw hvw hsame
  obtain ⟨hv1, hv2⟩ := (mem_filter.mp hv).2
  obtain ⟨hw1, hw2⟩ := (mem_filter.mp hw).2
  have hD1 := (hKneser (m + d1) (by omega) (attS C1 (f v)) (attS C1 (f w))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hv1; omega))
    (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw1; omega))
    (attS_forb2 (by omega) hd1 C1 (f v) (hfD1 v) (hNM1 v))
    (attS_forb2 (by omega) hd1 C1 (f w) (hfD1 w) (hNM1 w))).2.2.1 hv1 hw1
  have hD2 : (attS C2 (f v)).card ≤
      ((attS C2 (f v) ×ˢ attS C2 (f w)).image (fun p => p.1 - p.2)).card :=
    diff_card_ge_left (card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw2; omega))
  have hsame_f : ((f v).isLeft /\ (f w).isLeft) \/ ((f v).isRight /\ (f w).isRight) := by
    have hfv := hfS v; have hfw := hfS w
    rcases hsame with ⟨hl1, hl2⟩ | ⟨hr1, hr2⟩
    . exact Or.inl ⟨hfv.mpr hl1, hfw.mpr hl2⟩
    . refine Or.inr ⟨?_, ?_⟩
      . cases h : f v with
        | inl _ => exfalso; have : v.isLeft := hfv.mp (by rw [h]; rfl); cases v <;> simp at this hr1
        | inr _ => rfl
      . cases h : f w with
        | inl _ => exfalso; have : w.isLeft := hfw.mp (by rw [h]; rfl); cases w <;> simp at this hr2
        | inr _ => rfl
  exact hB2m (two_cycle_pigeonhole (by omega) hd1 hd2 C1 C2 hdjC (fun h => hvw (f.injective h))
    hsame_f (hfD1 v) (hfD2 v) (hfD1 w) (hfD2 w) (by omega))
private lemma indSub {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hST : ∀ z, S z -> T z) : G.induce S ⊑ G.induce T :=
  ⟨⟨⟨fun z => ⟨z.val, hST z.val z.property⟩, fun h => h⟩,
    fun u v h => Subtype.ext (by
      change (⟨u.val, hST u.val u.property⟩ : T) = ⟨v.val, hST v.val v.property⟩ at h
      exact congrArg (Subtype.val : T -> V) h)⟩⟩
private lemma edR2 {a b : ℕ} (B : SimpleGraph (Fin a ⊕ Fin b))
    (A1 A2 : Finset (Fin a)) (Y1 Y2 : Finset (Fin b))
    (hA12 : Disjoint A1 A2) (hY12 : Disjoint Y1 Y2) :
    (univ.filter fun p : Fin a × Fin b => B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 /\ p.2 ∈ Y1 /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 /\ p.2 ∈ Y2 /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 /\ p.2 ∈ Y2) \/ (p.1 ∈ A2 /\ p.2 ∈ Y1)) /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 /\ p.2 ∉ Y1 ∪ Y2) \/ (p.1 ∉ A1 ∪ A2 /\ p.2 ∈ Y1)) /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 /\ p.2 ∉ Y1 ∪ Y2) \/ (p.1 ∉ A1 ∪ A2 /\ p.2 ∈ Y2)) /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∉ A1 ∪ A2 /\ p.2 ∉ Y1 ∪ Y2 /\ B.Adj (inl p.1) (inr p.2)).card := by
  let E := univ.filter fun p : Fin a × Fin b => B.Adj (inl p.1) (inr p.2)
  let c : Fin a × Fin b -> Fin 6 := fun p =>
    if p.1 ∈ A1 /\ p.2 ∈ Y1 then 0
    else if p.1 ∈ A2 /\ p.2 ∈ Y2 then 1
    else if (p.1 ∈ A1 /\ p.2 ∈ Y2) \/ (p.1 ∈ A2 /\ p.2 ∈ Y1) then 2
    else if (p.1 ∈ A1 /\ p.2 ∉ Y1 ∪ Y2) \/ (p.1 ∉ A1 ∪ A2 /\ p.2 ∈ Y1) then 3
    else if (p.1 ∈ A2 /\ p.2 ∉ Y1 ∪ Y2) \/ (p.1 ∉ A1 ∪ A2 /\ p.2 ∈ Y2) then 4
    else 5
  have hsum : E.card = ∑ i : Fin 6, (E.filter fun p => c p = i).card := by
    rw [← Finset.card_biUnion]
    . congr 1; ext p; simp [Finset.mem_biUnion]
    . intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      exact hij ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
  rw [hsum, Fin.sum_univ_six]
  have h0 : E.filter (fun p => c p = 0) = univ.filter (fun p => p.1 ∈ A1 /\ p.2 ∈ Y1 /\ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and]
    split_ifs <;> simp_all
  have h1 : E.filter (fun p => c p = 1) = univ.filter (fun p => p.1 ∈ A2 /\ p.2 ∈ Y2 /\ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h2 : E.filter (fun p => c p = 2) = univ.filter (fun p => ((p.1 ∈ A1 /\ p.2 ∈ Y2) \/ (p.1 ∈ A2 /\ p.2 ∈ Y1)) /\ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h3 : E.filter (fun p => c p = 3) = univ.filter (fun p => ((p.1 ∈ A1 /\ p.2 ∉ Y1 ∪ Y2) \/ (p.1 ∉ A1 ∪ A2 /\ p.2 ∈ Y1)) /\ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and, mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h4 : E.filter (fun p => c p = 4) = univ.filter (fun p => ((p.1 ∈ A2 /\ p.2 ∉ Y1 ∪ Y2) \/ (p.1 ∉ A1 ∪ A2 /\ p.2 ∈ Y2)) /\ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and, mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h5 : E.filter (fun p => c p = 5) = univ.filter (fun p => p.1 ∉ A1 ∪ A2 /\ p.2 ∉ Y1 ∪ Y2 /\ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and, mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  rw [h0, h1, h2, h3, h4, h5]
private lemma edR3 {a b : ℕ} (B : SimpleGraph (Fin a ⊕ Fin b))
    (A1 A2 A3 : Finset (Fin a)) (Y1 Y2 Y3 : Finset (Fin b))
    (hA12 : Disjoint A1 A2) (hA13 : Disjoint A1 A3) (hA23 : Disjoint A2 A3)
    (hY12 : Disjoint Y1 Y2) (hY13 : Disjoint Y1 Y3) (hY23 : Disjoint Y2 Y3) :
    (univ.filter fun p : Fin a × Fin b => B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 /\ p.2 ∈ Y1 /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 /\ p.2 ∈ Y2 /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 /\ p.2 ∈ Y3 /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 /\ p.2 ∈ Y2) \/ (p.1 ∈ A2 /\ p.2 ∈ Y1)) /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 /\ p.2 ∈ Y3) \/ (p.1 ∈ A3 /\ p.2 ∈ Y1)) /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 /\ p.2 ∈ Y3) \/ (p.1 ∈ A3 /\ p.2 ∈ Y2)) /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 /\ p.2 ∉ Y1 ∪ Y2 ∪ Y3) \/ (p.1 ∉ A1 ∪ A2 ∪ A3 /\ p.2 ∈ Y1)) /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 /\ p.2 ∉ Y1 ∪ Y2 ∪ Y3) \/ (p.1 ∉ A1 ∪ A2 ∪ A3 /\ p.2 ∈ Y2)) /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 /\ p.2 ∉ Y1 ∪ Y2 ∪ Y3) \/ (p.1 ∉ A1 ∪ A2 ∪ A3 /\ p.2 ∈ Y3)) /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∉ A1 ∪ A2 ∪ A3 /\ p.2 ∉ Y1 ∪ Y2 ∪ Y3 /\ B.Adj (inl p.1) (inr p.2)).card := by
  have h1 := cfP B (A1 ∪ A2 ∪ A3) (Y1 ∪ Y2 ∪ Y3)
  have hsplit_eq : ∀ (S A B' : Finset (Fin a × Fin b)),
      (∀ p, p ∈ S ↔ p ∈ A \/ p ∈ B') -> (∀ p, ¬ (p ∈ A /\ p ∈ B')) -> S.card = A.card + B'.card := by
    intro S A B' hS hD
    rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun p ha hb => hD p ⟨ha, hb⟩)]
    congr 1; ext p; simp only [mem_union, hS]
  have ha12 := Finset.disjoint_left.mp hA12; have ha13 := Finset.disjoint_left.mp hA13; have ha23 := Finset.disjoint_left.mp hA23
  have hy12 := Finset.disjoint_left.mp hY12; have hy13 := Finset.disjoint_left.mp hY13; have hy23 := Finset.disjoint_left.mp hY23
  have h_in_eq : (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ A1 ∪ A2 ∪ A3 /\ p.2 ∈ Y1 ∪ Y2 ∪ Y3 /\ B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 /\ p.2 ∈ Y1 /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 /\ p.2 ∈ Y2 /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 /\ p.2 ∈ Y3 /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 /\ p.2 ∈ Y2) \/ (p.1 ∈ A2 /\ p.2 ∈ Y1)) /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 /\ p.2 ∈ Y3) \/ (p.1 ∈ A3 /\ p.2 ∈ Y1)) /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 /\ p.2 ∈ Y3) \/ (p.1 ∈ A3 /\ p.2 ∈ Y2)) /\ B.Adj (inl p.1) (inr p.2)).card := by
    let S0 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∪ A2 ∪ A3 /\ p.2 ∈ Y1 ∪ Y2 ∪ Y3 /\ B.Adj (inl p.1) (inr p.2)
    let P1 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 /\ p.2 ∈ Y1 /\ B.Adj (inl p.1) (inr p.2)
    let P2 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 /\ p.2 ∈ Y2 /\ B.Adj (inl p.1) (inr p.2)
    let P3 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 /\ p.2 ∈ Y3 /\ B.Adj (inl p.1) (inr p.2)
    let P12 := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 /\ p.2 ∈ Y2) \/ (p.1 ∈ A2 /\ p.2 ∈ Y1)) /\ B.Adj (inl p.1) (inr p.2)
    let P13 := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 /\ p.2 ∈ Y3) \/ (p.1 ∈ A3 /\ p.2 ∈ Y1)) /\ B.Adj (inl p.1) (inr p.2)
    let P23 := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 /\ p.2 ∈ Y3) \/ (p.1 ∈ A3 /\ p.2 ∈ Y2)) /\ B.Adj (inl p.1) (inr p.2)
    have s1 := hsplit_eq S0 P1 (P2 ∪ P3 ∪ P12 ∪ P13 ∪ P23)
      (fun p => by
        simp only [S0, P1, P2, P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and]
        constructor
        . rintro ⟨(h1 | h2) | h3, (y1 | y2) | y3, hadj⟩
          . exact Or.inl ⟨h1, y1, hadj⟩
          . exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨h1, y2⟩, hadj⟩)))
          . exact Or.inr (Or.inl (Or.inr ⟨Or.inl ⟨h1, y3⟩, hadj⟩))
          . exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨h2, y1⟩, hadj⟩)))
          . exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl ⟨h2, y2, hadj⟩))))
          . exact Or.inr (Or.inr ⟨Or.inl ⟨h2, y3⟩, hadj⟩)
          . exact Or.inr (Or.inl (Or.inr ⟨Or.inr ⟨h3, y1⟩, hadj⟩))
          . exact Or.inr (Or.inr ⟨Or.inr ⟨h3, y2⟩, hadj⟩)
          . exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨h3, y3, hadj⟩))))
        . rintro (⟨h1, y1, hadj⟩ | ((((⟨h2, y2, hadj⟩ | ⟨h3, y3, hadj⟩) | ⟨⟨h1, y2⟩ | ⟨h2, y1⟩, hadj⟩) | ⟨⟨h1, y3⟩ | ⟨h3, y1⟩, hadj⟩) | ⟨⟨h2, y3⟩ | ⟨h3, y2⟩, hadj⟩))
          . exact ⟨Or.inl (Or.inl h1), Or.inl (Or.inl y1), hadj⟩
          . exact ⟨Or.inl (Or.inr h2), Or.inl (Or.inr y2), hadj⟩
          . exact ⟨Or.inr h3, Or.inr y3, hadj⟩
          . exact ⟨Or.inl (Or.inl h1), Or.inl (Or.inr y2), hadj⟩
          . exact ⟨Or.inl (Or.inr h2), Or.inl (Or.inl y1), hadj⟩
          . exact ⟨Or.inl (Or.inl h1), Or.inr y3, hadj⟩
          . exact ⟨Or.inr h3, Or.inl (Or.inl y1), hadj⟩
          . exact ⟨Or.inl (Or.inr h2), Or.inr y3, hadj⟩
          . exact ⟨Or.inr h3, Or.inl (Or.inr y2), hadj⟩)
      (fun p ⟨h1, hr⟩ => by
        simp only [P1, P2, P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at h1 hr
        rcases hr with ((((⟨h, _⟩ | ⟨h, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩) | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩)
        . exact ha12 h1.1 h
        . exact ha13 h1.1 h
        . exact hy12 h1.2.1 h
        . exact ha12 h1.1 h
        . exact hy13 h1.2.1 h
        . exact ha13 h1.1 h
        . exact ha12 h1.1 h
        . exact ha13 h1.1 h)
    have s2 := hsplit_eq (P2 ∪ P3 ∪ P12 ∪ P13 ∪ P23) P2 (P3 ∪ P12 ∪ P13 ∪ P23)
      (fun p => by simp only [mem_union]; tauto)
      (fun p ⟨h1, hr⟩ => by
        simp only [P2, P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at h1 hr
        rcases hr with (((⟨h, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩) | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩)
        . exact ha23 h1.1 h
        . exact ha12 h h1.1
        . exact hy12 h h1.2.1
        . exact ha12 h h1.1
        . exact ha23 h1.1 h
        . exact hy23 h1.2.1 h
        . exact ha23 h1.1 h)
    have s3 := hsplit_eq (P3 ∪ P12 ∪ P13 ∪ P23) P3 (P12 ∪ P13 ∪ P23)
      (fun p => by simp only [mem_union]; tauto)
      (fun p ⟨h1, hr⟩ => by
        simp only [P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at h1 hr
        rcases hr with ((⟨⟨h, _⟩ | ⟨h, _⟩, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩) | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩)
        . exact ha13 h h1.1
        . exact ha23 h h1.1
        . exact ha13 h h1.1
        . exact hy13 h h1.2.1
        . exact ha23 h h1.1
        . exact hy23 h h1.2.1)
    have s4 := hsplit_eq (P12 ∪ P13 ∪ P23) P12 (P13 ∪ P23)
      (fun p => by simp only [mem_union]; tauto)
      (fun p ⟨hl, hr⟩ => by
        simp only [P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr with ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩ | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩
        . exact hy23 h2 h
        . exact ha13 h1 h
        . exact hy23 h2 h
        . exact ha13 h1 h
        . exact hy13 h2 h
        . exact ha23 h1 h
        . exact hy13 h2 h
        . exact ha23 h1 h)
    have s5 := hsplit_eq (P13 ∪ P23) P13 P23
      (fun p => by simp only [mem_union])
      (fun p ⟨hl, hr⟩ => by
        simp only [P13, P23, mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr.1 with ⟨h, _⟩ | ⟨_, h⟩
        . exact ha12 h1 h
        . exact hy23 h h2
        . exact ha23 h h1
        . exact hy12 h2 h)
    change S0.card = P1.card + P2.card + P3.card + P12.card + P13.card + P23.card
    omega
  have h_cr_eq : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ A1 ∪ A2 ∪ A3 /\ p.2 ∉ Y1 ∪ Y2 ∪ Y3) \/ (p.1 ∉ A1 ∪ A2 ∪ A3 /\ p.2 ∈ Y1 ∪ Y2 ∪ Y3)) ∧
        B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 /\ p.2 ∉ Y1 ∪ Y2 ∪ Y3) \/ (p.1 ∉ A1 ∪ A2 ∪ A3 /\ p.2 ∈ Y1)) /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 /\ p.2 ∉ Y1 ∪ Y2 ∪ Y3) \/ (p.1 ∉ A1 ∪ A2 ∪ A3 /\ p.2 ∈ Y2)) /\ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 /\ p.2 ∉ Y1 ∪ Y2 ∪ Y3) \/ (p.1 ∉ A1 ∪ A2 ∪ A3 /\ p.2 ∈ Y3)) /\ B.Adj (inl p.1) (inr p.2)).card := by
    let C0 := univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ A1 ∪ A2 ∪ A3 /\ p.2 ∉ Y1 ∪ Y2 ∪ Y3) \/ (p.1 ∉ A1 ∪ A2 ∪ A3 /\ p.2 ∈ Y1 ∪ Y2 ∪ Y3)) /\ B.Adj (inl p.1) (inr p.2)
    let C1' := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 /\ p.2 ∉ Y1 ∪ Y2 ∪ Y3) \/ (p.1 ∉ A1 ∪ A2 ∪ A3 /\ p.2 ∈ Y1)) /\ B.Adj (inl p.1) (inr p.2)
    let C2' := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 /\ p.2 ∉ Y1 ∪ Y2 ∪ Y3) \/ (p.1 ∉ A1 ∪ A2 ∪ A3 /\ p.2 ∈ Y2)) /\ B.Adj (inl p.1) (inr p.2)
    let C3' := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 /\ p.2 ∉ Y1 ∪ Y2 ∪ Y3) \/ (p.1 ∉ A1 ∪ A2 ∪ A3 /\ p.2 ∈ Y3)) /\ B.Adj (inl p.1) (inr p.2)
    have t1 := hsplit_eq C0 C1' (C2' ∪ C3')
      (fun p => by
        simp only [C0, C1', C2', C3', mem_union, mem_filter, mem_univ, true_and]
        constructor
        . rintro ⟨⟨ha, hy⟩ | ⟨ha, hy⟩, hadj⟩
          . rcases ha with (h1 | h2) | h3
            . exact Or.inl ⟨Or.inl ⟨h1, hy⟩, hadj⟩
            . exact Or.inr (Or.inl ⟨Or.inl ⟨h2, hy⟩, hadj⟩)
            . exact Or.inr (Or.inr ⟨Or.inl ⟨h3, hy⟩, hadj⟩)
          . rcases hy with (h1 | h2) | h3
            . exact Or.inl ⟨Or.inr ⟨ha, h1⟩, hadj⟩
            . exact Or.inr (Or.inl ⟨Or.inr ⟨ha, h2⟩, hadj⟩)
            . exact Or.inr (Or.inr ⟨Or.inr ⟨ha, h3⟩, hadj⟩)
        . rintro (⟨⟨h1, hy⟩ | ⟨ha, h1⟩, hadj⟩ | (⟨⟨h2, hy⟩ | ⟨ha, h2⟩, hadj⟩ | ⟨⟨h3, hy⟩ | ⟨ha, h3⟩, hadj⟩))
          . exact ⟨Or.inl ⟨Or.inl (Or.inl h1), hy⟩, hadj⟩
          . exact ⟨Or.inr ⟨ha, Or.inl (Or.inl h1)⟩, hadj⟩
          . exact ⟨Or.inl ⟨Or.inl (Or.inr h2), hy⟩, hadj⟩
          . exact ⟨Or.inr ⟨ha, Or.inl (Or.inr h2)⟩, hadj⟩
          . exact ⟨Or.inl ⟨Or.inr h3, hy⟩, hadj⟩
          . exact ⟨Or.inr ⟨ha, Or.inr h3⟩, hadj⟩)
      (fun p ⟨hl, hr⟩ => by
        simp only [C1', C2', C3', mem_union, mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr with ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩
        . exact ha12 h1 h
        . exact h2 (Or.inl (Or.inr h))
        . exact ha13 h1 h
        . exact h2 (Or.inr h)
        . exact h1 (Or.inl (Or.inr h))
        . exact hy12 h2 h
        . exact h1 (Or.inr h)
        . exact hy13 h2 h)
    have t2 := hsplit_eq (C2' ∪ C3') C2' C3'
      (fun p => by simp only [mem_union])
      (fun p ⟨hl, hr⟩ => by
        simp only [C2', C3', mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr.1 with ⟨h, _⟩ | ⟨_, h⟩
        . exact ha23 h1 h
        . exact h2 (mem_union_right _ h)
        . exact h1 (mem_union_right _ h)
        . exact hy23 h2 h)
    change C0.card = C1'.card + C2'.card + C3'.card
    omega
  omega
private def allR (f : ℕ -> Bool) : ℕ -> Bool
  | 0 => true
  | n + 1 => allR f n && f n
private lemma allR_spec (f : ℕ -> Bool) : ∀ n k, allR f n = true -> k < n -> f k = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, h, hk => by
    unfold allR at h
    have ha := (Bool.and_eq_true _ _).mp h
    by_cases heq : k = n
    . subst heq; exact ha.2
    . exact allR_spec f n k ha.1 (by omega)
private def dCS (m d : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    if L % 4 = 0 then L / 2
    else if L % 2 = 1 then (L - 1) / 2
    else (L - 2) / 2
  else if m - 3 <= d then 2
  else (2 * L) / (d + 3)
private def eCS (m d : ℕ) : ℕ :=
  let L := m + d
  if m - 2 <= d then 2 * L
  else 2 * L + (m - 2 - d) * (L / ((d + 3) / 2))
private def iFD (m d1 d2 dx dy : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  let bad : ℕ -> Bool := fun h => decide (m <= h /\ h < m + d1)
  if dx = 0 /\ dy = 0 then false
  else if dx = 0 then bad (1 + dy) || bad (1 + L1 - dy)
  else if dy = 0 then bad (1 + dx) || bad (1 + L2 - dx)
  else
    bad (1 + dx + dy) || bad (1 + dx + L1 - dy) ||
    bad (1 + L2 - dx + dy) || bad (1 + L2 - dx + L1 - dy)
private def mF1 (L W0 : ℕ) : ℕ :=
  if 4 * W0 <= L then 0
  else
    let hi1 := min (W0 / 2) (L / 4)
    let vals : List ℕ :=
      (List.range (hi1 + 1)).flatMap fun n1 =>
        let n3_min := 4 * W0 - L - 3 * n1
        let n3_max := W0 - n1
        if n3_max < n3_min then []
        else
          (List.range (n3_max - n3_min + 1)).map fun k =>
            let n3 := n3_min + k
            (4 * n1 * n1 + W0 * n3) - (2 * n1 * min n1 n3 + 4 * n1 + 2 * n3)
    match vals with
    | [] => 0
    | v :: vs => vs.foldl min v
private def mF2 (L W0 : ℕ) : ℕ :=
  if 4 * W0 <= L then 0
  else
    let c1 := (4 * W0 - L + 2) / 3
    6 * c1 * c1 - 8 * c1
private def aCR (L : ℕ) (surv : ℕ -> Bool) : ℕ :=
  if (List.range L).all surv then L / 2
  else
    match (List.range L).find? (fun i => !(surv i)) with
    | none => L / 2
    | some r0 =>
      let res := (List.range L).foldl (fun (st : ℕ × ℕ) idx =>
        if surv ((r0 + idx) % L) then (st.1 + 1, st.2)
        else (0, st.2 + (st.1 + 1) / 2)) (0, 0)
      res.2 + (res.1 + 1) / 2
private def eEQ (m d : ℕ) : ℕ :=
  let L := m + d
  let smax := dCS m d
  let best :=
    ((List.range (smax + 1)).flatMap fun ns =>
      let zs := ((d + 1) * ns + 1) / 2
      let rem_s := L - (ns + zs)
      let a1 := min ns (L / 4)
      let b1 := ns - a1
      (List.range (smax + 1)).map fun nt =>
        let zt := ((d + 1) * nt + 1) / 2
        let rem_t := L - (nt + zt)
        let a2 := min nt (L / 4)
        let b2 := nt - a2
        let main := if L % 2 = 1 then ns * nt else 2 * (a1 * a2 + b1 * b2)
        main + d * (rem_s + rem_t)).foldl max 0
  2 * best
private def h41cPrimeCaseA (L : ℕ) : ℕ :=
  let M := (L - 1) / 2
  ((List.range (M + 1)).flatMap fun ns =>
    let zs := if ns >= 1 then ns + 1 else 0
    let rem_s := L - (ns + zs)
    (List.range (M + 1)).map fun nt =>
      if ns = M /\ nt = M then 0
      else
        let zt := if nt >= 1 then nt + 1 else 0
        let rem_t := L - (nt + zt)
        ns * nt + rem_s + rem_t).foldl max 0
private abbrev CCE_T : Prop :=
  (∀ (m d : ℕ) [NeZero (m + d)], 5 <= m -> 1 <= d →
    ∀ S : Finset (ZMod (m + d)),
      (∀ x ∈ S, ∀ t : ℕ, 2 <= t -> t <= d + 1 -> x + (t : ZMod (m + d)) ∉ S) →
      S.card <= dCS m d) ∧
  (∀ (m d : ℕ) (_hm : 5 <= m) (_hd : 1 <= d),
    let L := m + d
    ∀ G : SimpleGraph (Fin L ⊕ Fin L),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      (∀ i : Fin L, G.Adj (inl i) (inr i)) →
      (∀ i : Fin L, G.Adj (inr i) (inl ⟨(i.val + 1) % L, mod_lt _ (by omega)⟩)) →
      (∀ k : ℕ, m <= k -> k < L -> ¬ (cycleGraph (2 * k) ⊑ G)) →
      (univ.filter fun p : Fin L × Fin L => G.Adj (inl p.1) (inr p.2)).card ≤
        eCS m d) ∧
  (∀ (m : ℕ) (_hm : 5 <= m),
    let L := m + 1
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      (∀ i : Fin L, G.Adj (inl ⟨i.val, by omega⟩) (inr i)) →
      (∀ i : Fin L, G.Adj (inr i) (inl ⟨(i.val + 1) % L, by have := mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      let S : Finset (Fin L) := univ.filter fun j : Fin L => G.Adj (inl ⟨L, by omega⟩) (inr j)
      let eC := (univ.filter fun p : Fin L × Fin L => G.Adj (inl ⟨p.1.val, by omega⟩) (inr p.2)).card
      eC <= 2 * L + ∑ t ∈ Finset.Icc 3 (L - 2),
        aCR L (fun p =>
          let q := (p + L - t) % L
          let inS : ℕ -> Bool := fun x => decide (⟨x % L, mod_lt _ (by omega)⟩ ∈ S)
          !( (inS (p + 1) && inS (q + 1)) ||
             (inS (p + L - 1) && inS (q + L - 2)) ||
             (inS p && inS (q + 2)) ||
             (inS (p + L - 2) && inS (q + L - 1)) )) ∧
      eC <= 2 * L + ((m - 3) * L - mF1 L S.card) / 2) ∧
  (∀ (m : ℕ) (_hm : 5 <= m),
    let L := m + 2
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      (∀ i : Fin L, G.Adj (inl ⟨i.val, by omega⟩) (inr i)) →
      (∀ i : Fin L, G.Adj (inr i) (inl ⟨(i.val + 1) % L, by have := mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) -> ¬ (cycleGraph (2 * (m + 1)) ⊑ G) →
      let S : Finset (Fin L) := univ.filter fun j : Fin L => G.Adj (inl ⟨L, by omega⟩) (inr j)
      let eC := (univ.filter fun p : Fin L × Fin L => G.Adj (inl ⟨p.1.val, by omega⟩) (inr p.2)).card
      eC <= 2 * L + ((m - 4) * L - mF2 L S.card) / 2) ∧
  (∀ (m d1 d2 : ℕ) (_hm : 5 <= m) (_hd1 : 1 <= d1) (_hd12 : d1 < d2),
    let L1 := m + d1
    let L2 := m + d2
    let H := L1 - d1 - 1
    4 < H →
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (inr ⟨i.val, by omega⟩)
        (inl ⟨(i.val + 1) % L1, by have := mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (inl ⟨L1 + i.val, by omega⟩) (inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (inr ⟨L1 + i.val, by omega⟩)
        (inl ⟨L1 + (i.val + 1) % L2, by have := mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m <= k -> k < L1 -> ¬ (cycleGraph (2 * k) ⊑ G)) →
      let z0 := if L1 % 2 = 0 then 2 else 1
      let e12 := (univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 /\ L1 <= p.2.val) \/ (L1 <= p.1.val /\ p.2.val < L1)) ∧
          G.Adj (inl p.1) (inr p.2)).card
      e12 <= 2 * ((L2 * ((H * dCS m d1 + 2 * L1 - 3 * z0) / 2)) / H) ∧
      (d1 = 1 -> d2 = 2 -> 3 <= H - 1 →
        e12 <= 2 * ((L2 * ((H * ((2 * L1) / 5) + 5 * L1 - 6 * z0) / 2)) / H)) ∧
      (d1 = 1 -> d2 = 3 -> 4 <= H - 1 →
        let ac24 := if L1 % 2 = 0 then 2 * (L1 / 6) else L1 / 3
        e12 <= 2 * ((L2 * ((H * ac24 + 6 * L1 - 7 * z0) / 2)) / H))) ∧
  (∀ (m d : ℕ) (_hm : 5 <= m) (_hd : 2 <= d),
    let L := m + d
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      (∀ i : Fin L, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (inr ⟨i.val, by omega⟩)
        (inl ⟨(i.val + 1) % L, by have := mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (inl ⟨L + i.val, by omega⟩) (inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (inr ⟨L + i.val, by omega⟩)
        (inl ⟨L + (i.val + 1) % L, by have := mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ k : ℕ, m <= k -> k < L -> ¬ (cycleGraph (2 * k) ⊑ G)) →
      (univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L /\ L <= p.2.val) \/ (L <= p.1.val /\ p.2.val < L)) ∧
          G.Adj (inl p.1) (inr p.2)).card <= eEQ m d) ∧
  (∀ (m W1 W2 : ℕ) (_hm : 6 <= m) (_hodd : (m + 1) % 2 = 1),
    let L := m + 1
    let M := (L - 1) / 2
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      (∀ i : Fin L, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (inr ⟨i.val, by omega⟩)
        (inl ⟨(i.val + 1) % L, by have := mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (inl ⟨L + i.val, by omega⟩) (inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (inr ⟨L + i.val, by omega⟩)
        (inl ⟨L + (i.val + 1) % L, by have := mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      (∀ x : Fin L, (univ.filter fun y : Fin L =>
        G.Adj (inl ⟨L + x.val, by omega⟩) (inr ⟨y.val, by omega⟩)).card <= W1) →
      (∀ y : Fin L, (univ.filter fun x : Fin L =>
        G.Adj (inl ⟨L + x.val, by omega⟩) (inr ⟨y.val, by omega⟩)).card <= W2) →
      (∀ x : Fin L, (univ.filter fun y : Fin L =>
        G.Adj (inl ⟨x.val, by omega⟩) (inr ⟨L + y.val, by omega⟩)).card <= W2) →
      (∀ y : Fin L, (univ.filter fun x : Fin L =>
        G.Adj (inl ⟨x.val, by omega⟩) (inr ⟨L + y.val, by omega⟩)).card <= W1) →
      (univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L /\ L <= p.2.val) \/ (L <= p.1.val /\ p.2.val < L)) ∧
          G.Adj (inl p.1) (inr p.2)).card ≤
        2 * max (h41cPrimeCaseA L) (M * M - (M - min W1 W2) * (M - min W1 W2))) ∧
  (∀ (m d1 d2 : ℕ) (_hm : 5 <= m) (_hd1 : 1 <= d1) (_hd12 : d1 <= d2),
    let L1 := m + d1
    let L2 := m + d2
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (inr ⟨i.val, by omega⟩)
        (inl ⟨(i.val + 1) % L1, by have := mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (inl ⟨L1 + i.val, by omega⟩) (inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (inr ⟨L1 + i.val, by omega⟩)
        (inl ⟨L1 + (i.val + 1) % L2, by have := mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m <= k -> k < L1 -> ¬ (cycleGraph (2 * k) ⊑ G)) →
      ∀ (terms : List ((Fin L2 -> ℤ) × (Fin L2 -> ℤ) × (Fin L1 -> ℤ) × (Fin L1 -> ℤ) × ℕ))
        (D_hi M1 : ℤ), 0 < M1 →
        (∀ (x : Fin L2) (y : Fin L1),
          (terms.map fun t => (t.2.2.2.2 : ℤ) *
            (t.1 x * t.1 x + t.2.1 x * t.2.1 x) *
            (t.2.2.1 y * t.2.2.1 y + t.2.2.2.1 y * t.2.2.2.1 y)).sum <= D_hi) →
        (∀ (x x' : Fin L2) (y y' : Fin L1),
          (x ≠ x' \/ y ≠ y') →
          iFD m d1 d2 ((x.val + L2 - x'.val) % L2) ((y.val + L1 - y'.val) % L1) = false →
          (terms.map fun t => (t.2.2.2.2 : ℤ) *
            (t.1 x * t.1 x' + t.2.1 x * t.2.1 x') *
            (t.2.2.1 y * t.2.2.1 y' + t.2.2.2.1 y * t.2.2.2.1 y')).sum <= -M1) →
        (univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
          ((p.1.val < L1 /\ L1 <= p.2.val) \/ (L1 <= p.1.val /\ p.2.val < L1)) ∧
            G.Adj (inl p.1) (inr p.2)).card ≤
          2 * (1 + (D_hi / M1).toNat))
private def wCS (m d : ℕ) : ℕ :=
  min (dCS m d) (2 * ((m + d) / (d + 3)) + min 2 ((m + d) % (d + 3)))
private def wPure (m d k : ℕ) : ℕ :=
  if 3 <= k then min (wCS m d) (wH33 (m + d) d k) else wCS m d
private def cBnd (m d W0 : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then min (eCS m 1) (2 * L + ((m - 3) * L - mF1 L W0) / 2)
  else if d = 2 then min (eCS m 2) (2 * L + ((m - 4) * L - mF2 L W0) / 2)
  else eCS m d
private def eEqD1 (m : ℕ) : ℕ :=
  let L := m + 1
  if L % 4 = 0 then (L * L) / 2
  else if L % 2 = 1 then ((L - 1) * (L - 1)) / 2
  else ((L - 2) * (L - 2)) / 2
private def eXCC (m d1 d2 : ℕ) (useEq2 : Bool) : ℕ :=
  let L1 := m + d1
  let L2 := m + d2
  let base := L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2)
  if d1 = d2 then
    if d1 = 1 then min base (eEqD1 m)
    else if useEq2 then min base (eEQ m d1)
    else base
  else
    let H := m - 1
    let z0 := if L1 % 2 = 0 then 2 else 1
    let v0 := 2 * ((L2 * ((H * dCS m d1 + 2 * L1 - 3 * z0) / 2)) / H)
    let b1 := min base v0
    if d1 = 1 /\ d2 = 2 then
      min b1 (2 * ((L2 * ((H * ((2 * L1) / 5) + 5 * L1 - 6 * z0) / 2)) / H))
    else if d1 = 1 /\ d2 = 3 then
      let ac24 := if L1 % 2 = 0 then 2 * (L1 / 6) else L1 / 3
      min b1 (2 * ((L2 * ((H * ac24 + 6 * L1 - 7 * z0) / 2)) / H))
    else b1
private lemma eXLT (m d1 d2 : ℕ) (useEq2 : Bool) :
    eXCC m d1 d2 useEq2 ≤
      (m + d2) * (2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3))) + 3 * (m + d1 + (m + d2)) := by
  unfold eXCC; dsimp only
  by_cases h12 : d1 = d2
  . rw [if_pos h12]
    by_cases h1 : d1 = 1
    . rw [if_pos h1]; exact min_le_left _ _
    . rw [if_neg h1]
      cases useEq2
      . simp only [Bool.false_eq_true, ↓reduceIte]; exact le_refl _
      . simp only [↓reduceIte]; exact min_le_left _ _
  . rw [if_neg h12]
    by_cases h12a : d1 = 1 /\ d2 = 2
    . rw [if_pos h12a]; exact le_trans (min_le_left _ _) (min_le_left _ _)
    . rw [if_neg h12a]
      by_cases h13a : d1 = 1 /\ d2 = 3
      . rw [if_pos h13a]; exact le_trans (min_le_left _ _) (min_le_left _ _)
      . rw [if_neg h13a]; exact min_le_left _ _
private lemma eXLB (m d1 d2 : ℕ) (hne : d1 ≠ d2) (useEq2 : Bool) :
    eXCC m d1 d2 useEq2 ≤
      2 * (((m + d2) * (((m - 1) * dCS m d1 + 2 * (m + d1) - 3 * (if (m + d1) % 2 = 0 then 2 else 1)) / 2)) / (m - 1)) := by
  unfold eXCC; dsimp only; rw [if_neg hne]
  by_cases h12a : d1 = 1 /\ d2 = 2
  . rw [if_pos h12a]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  . rw [if_neg h12a]
    by_cases h13a : d1 = 1 /\ d2 = 3
    . rw [if_pos h13a]; exact le_trans (min_le_left _ _) (min_le_right _ _)
    . rw [if_neg h13a]; exact min_le_right _ _
private lemma aZF {a b m d : ℕ} [NeZero (m + d)]
    (hm : 5 <= m) (hd : 1 <= d) {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C : CycO B m d) (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hNM : ∀ k' : ℕ, m <= k' -> k' < m + d →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C z \/ z = v})) :
    ∀ x ∈ attS C v, ∀ t : ℕ, 2 <= t -> t <= d + 1 →
      x + (t : ZMod (m + d)) ∉ attS C v := by
  intro x hx t ht1 ht2 hxt
  have hL : 0 < m + d := by omega
  have hval : (x + (t : ZMod (m + d))).val = (x.val + t) % (m + d) := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have heq : (((x.val + t) % (m + d) : ℕ) : ZMod (m + d)) = x + (t : ZMod (m + d)) := by
    rw [← hval, ZMod.natCast_zmod_val]
  exact attS_forb_step hm hd C v hv hNM x hx t ht1 ht2 (by rw [heq]; exact hxt)
private lemma wCSl {a b m d : ℕ} [NeZero (m + d)]
    (hm : 5 <= m) (hd : 1 <= d)
    (hCB : CB_T) (hCC : CCE_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C : CycO B m d) (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hNM : ∀ k' : ℕ, m <= k' -> k' < m + d →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C z \/ z = v})) :
    (attS C v).card <= wCS m d := by
  apply le_min
  . exact hCC.1 m d hm hd (attS C v) (aZF hm hd C v hv hNM)
  . have hcard : ((attS C v).image zFin).card = (attS C v).card :=
      card_image_of_injective _ fun x y h => ZMod.val_injective (m + d) (congrArg Fin.val h)
    rw [← hcard]
    refine hCB.2.1 m d hm hd ((attS C v).image zFin) fun x hx t ht1 ht2 hmem => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, hbeq⟩ := mem_image.mp hmem
    have hval : b = (((a.val + t) % (m + d) : ℕ) : ZMod (m + d)) := by
      apply ZMod.val_injective (m + d)
      rw [ZMod.val_natCast_of_lt (mod_lt _ (by omega))]
      exact congrArg Fin.val hbeq
    exact attS_forb_step hm hd C v hv hNM a ha t ht1 ht2 (hval ▸ hb)
private lemma eCSl {a b m d : ℕ} (hm : 5 <= m) (hd : 1 <= d)
    (hCC : CCE_T) {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (C : CycO B m d)
    (hNM : ∀ k : ℕ, m <= k -> k < m + d -> ¬ (cycleGraph (2 * k) ⊑ B.induce {z | inC C z})) :
    (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lS /\ p.2 ∈ C.rS /\ B.Adj (inl p.1) (inr p.2)).card ≤
      eCS m d := by
  let L := m + d
  let G := pbB B C.x C.y C.hx C.hy
  have hG_bip := pbB_isBip B hBb C.x C.y C.hx C.hy
  have hG_no : ∀ k : ℕ, m <= k -> k < L -> ¬ (cycleGraph (2 * k) ⊑ G) := by
    intro k hk1 hk2 hcyc
    refine hNM k hk1 hk2 (hcyc.trans ?_)
    refine ⟨⟨⟨fun z => match z with
      | inl i => ⟨inl (C.x i), show C.x i ∈ C.lS from mem_image_of_mem C.x (mem_univ i)⟩
      | inr j => ⟨inr (C.y j), show C.y j ∈ C.rS from mem_image_of_mem C.y (mem_univ j)⟩,
      fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
    intro u v h
    cases u with
    | inl i =>
      cases v with
      | inl j => exact congrArg inl (C.hx (Sum.inl.inj (congrArg Subtype.val h)))
      | inr j => exact absurd (congrArg Subtype.val h) (by simp)
    | inr i =>
      cases v with
      | inl j => exact absurd (congrArg Subtype.val h) (by simp)
      | inr j => exact congrArg inr (C.hy (Sum.inr.inj (congrArg Subtype.val h)))
  have hcard : (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lS /\ p.2 ∈ C.rS /\ B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin L × Fin L => G.Adj (inl p.1) (inr p.2)).card := by
    symm
    refine card_bij (fun p _ => (C.x p.1, C.y p.2)) ?_ ?_ ?_
    . intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _), hp⟩
    . intro p1 _ p2 _ heq; exact Prod.ext (C.hx (congrArg Prod.fst heq)) (C.hy (congrArg Prod.snd heq))
    . intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
      obtain ⟨i, _, hi⟩ := mem_image.mp hq.1
      obtain ⟨j, _, hj⟩ := mem_image.mp hq.2.1
      exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, by show B.Adj (inl (C.x i)) (inr (C.y j)); rw [hi, hj]; exact hq.2.2⟩, Prod.ext hi hj⟩
  rw [hcard]
  exact hCC.2.1 m d hm hd G hG_bip (fun i => C.hxy i) (fun i => C.hyx i) hG_no
private def swapG {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) : SimpleGraph (Fin b ⊕ Fin a) where
  Adj u v := G.Adj u.swap v.swap
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => G.loopless.irrefl v.swap h⟩
private lemma swapG_bip {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hb : ∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft)) :
    ∀ u v, (swapG G).Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft) := by
  intro u v h
  have h1 := hb u.swap v.swap h
  cases u <;> cases v <;> simp at h1 ⊢
private def CycO.swap {a b m d : ℕ} {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycO B m d) :
    CycO (swapG B) m d where
  x := C.y
  y := fun i => C.x ⟨(i.val + 1) % (m + d), mod_lt _ (by have := i.isLt; omega)⟩
  hx := C.hy
  hy := fun i j hij => by
    have h1 := Fin.mk.inj (C.hx hij)
    have hi := i.isLt; have hj := j.isLt
    have hi' : (i.val + 1) % (m + d) = if i.val + 1 < m + d then i.val + 1 else 0 := by
      split_ifs with hlt
      . exact mod_eq_of_lt hlt
      . have : i.val + 1 = m + d := by omega
        rw [this, Nat.mod_self]
    have hj' : (j.val + 1) % (m + d) = if j.val + 1 < m + d then j.val + 1 else 0 := by
      split_ifs with hlt
      . exact mod_eq_of_lt hlt
      . have : j.val + 1 = m + d := by omega
        rw [this, Nat.mod_self]
    rw [hi', hj'] at h1; split_ifs at h1 <;> exact Fin.ext (by omega)
  hxy := fun i => by show B.Adj (inr (C.y i)) (inl (C.x ⟨(i.val + 1) % (m + d), _⟩)); exact C.hyx i
  hyx := fun i => by show B.Adj (inl (C.x ⟨(i.val + 1) % (m + d), _⟩)) (inr (C.y ⟨(i.val + 1) % (m + d), _⟩)); exact C.hxy _
private lemma aSC {a b m d : ℕ} [NeZero (m + d)]
    {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycO B m d) (v : Fin a ⊕ Fin b) :
    (attS C.swap v.swap).card = (attS C v).card := by
  have hL : 0 < m + d := NeZero.pos (m + d)
  cases v with
  | inl u =>
    change (attS C.swap (inr u)).card = (attS C (inl u)).card
    unfold attS; congr 1; ext j
    simp only [mem_filter, mem_univ, true_and]
    dsimp only [swapG, CycO.swap]
    simp only [Sum.swap_inl, Sum.swap_inr]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | inr w =>
    change (attS C.swap (inl w)).card = (attS C (inr w)).card
    unfold attS
    refine card_bij (fun j _ => j + (1 : ZMod (m + d))) ?_ ?_ ?_
    . intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
      dsimp only [swapG, CycO.swap] at hj; simp only [Sum.swap_inl, Sum.swap_inr] at hj
      have hval : zFin (j + (1 : ZMod (m + d))) = ⟨(j.val + 1) % (m + d), mod_lt _ hL⟩ := by
        apply Fin.ext; dsimp only [zFin]
        have h1 : (1 : ZMod (m + d)).val = 1 % (m + d) := by simpa using (ZMod.val_natCast (n := m + d) 1)
        rw [ZMod.val_add, h1, Nat.add_mod_mod]
      rw [hval]; exact hj.symm
    . intro j1 _ j2 _ heq; exact add_right_cancel heq
    . intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
      refine ⟨i - (1 : ZMod (m + d)), mem_filter.mpr ⟨mem_univ _, ?_⟩, sub_add_cancel i 1⟩
      have hval : (⟨((i - (1 : ZMod (m + d))).val + 1) % (m + d), mod_lt _ hL⟩ : Fin (m + d)) = zFin i := by
        apply Fin.ext; dsimp only [zFin]
        have h1 : (1 : ZMod (m + d)).val = 1 % (m + d) := by simpa using (ZMod.val_natCast (n := m + d) 1)
        have h2 : ((i - (1 : ZMod (m + d))) + (1 : ZMod (m + d))).val = i.val := by rw [sub_add_cancel]
        rw [ZMod.val_add, h1, Nat.add_mod_mod] at h2; exact h2
      show B.Adj (inr w) (inl (C.x ⟨((i - (1 : ZMod (m + d))).val + 1) % (m + d), _⟩))
      rw [hval]; exact hi.symm
private lemma eSE {a b m d : ℕ} {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycO B m d) :
    (univ.filter fun p : Fin b × Fin a =>
      p.1 ∈ C.swap.lS /\ p.2 ∈ C.swap.rS /\ (swapG B).Adj (inl p.1) (inr p.2)).card =
    (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lS /\ p.2 ∈ C.rS /\ B.Adj (inl p.1) (inr p.2)).card := by
  have hL_eq : C.swap.lS = C.rS := rfl
  have hR_eq : C.swap.rS = C.lS := by
    ext u; simp only [CycO.lS, CycO.rS, CycO.swap, mem_image, mem_univ, true_and]
    constructor
    . rintro ⟨i, hi⟩; exact ⟨⟨(i.val + 1) % (m + d), mod_lt _ (by have := i.isLt; omega)⟩, hi⟩
    . rintro ⟨j, hj⟩
      have hjlt : j.val < m + d := j.isLt
      have hL : 0 < m + d := by omega
      refine ⟨⟨(j.val + (m + d) - 1) % (m + d), mod_lt _ hL⟩, ?_⟩
      have heq : ((j.val + (m + d) - 1) % (m + d) + 1) % (m + d) = j.val := by
        rw [Nat.mod_add_mod]
        have h1 : j.val + (m + d) - 1 + 1 = j.val + (m + d) := by omega
        rw [h1, Nat.add_mod_right, mod_eq_of_lt hjlt]
      have hfin : (⟨((j.val + (m + d) - 1) % (m + d) + 1) % (m + d), mod_lt _ hL⟩ : Fin (m + d)) = j := Fin.ext heq
      rw [hfin]; exact hj
  refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  . intro p hp
    obtain ⟨_, h1, h2, h3⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_univ _, hR_eq ▸ h2, hL_eq ▸ h1, h3.symm⟩
  . intro p1 _ p2 _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  . intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
    refine ⟨(q.2, q.1), mem_filter.mpr ⟨mem_univ _, ?_, ?_, hq.2.2.symm⟩, rfl⟩
    . rw [hL_eq]; exact hq.2.1
    . rw [hR_eq]; exact hq.1
private lemma eCK {a b m d : ℕ} [NeZero (m + d)]
    (hm : 5 <= m) (hd : d = 1 \/ d = 2)
    (hCC : CCE_T) {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (C : CycO B m d) (u0 : Fin a) (hu0 : ¬ inC C (inl u0))
    (hNM : ∀ k : ℕ, m <= k -> k < m + d →
      ¬ (cycleGraph (2 * k) ⊑ B.induce {z | inC C z \/ z = inl u0})) :
    let L := m + d
    let W0 := (attS C (inl u0)).card
    let eC := (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lS /\ p.2 ∈ C.rS /\ B.Adj (inl p.1) (inr p.2)).card
    (d = 1 -> eC <= 2 * L + ((m - 3) * L - mF1 L W0) / 2) ∧
    (d = 2 -> eC <= 2 * L + ((m - 4) * L - mF2 L W0) / 2) := by
  let L := m + d
  let W0 := (attS C (inl u0)).card
  let eC := (univ.filter fun p : Fin a × Fin b =>
    p.1 ∈ C.lS /\ p.2 ∈ C.rS /\ B.Adj (inl p.1) (inr p.2)).card
  let fL : Fin (L + 1) -> Fin a := fun i =>
    if h : i.val < L then C.x ⟨i.val, h⟩ else u0
  have hfL : Function.Injective fL := by
    intro i j hij; dsimp only [fL] at hij
    by_cases hi : i.val < L <;> by_cases hj : j.val < L
    . rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C.hx hij))
    . rw [dif_pos hi, dif_neg hj] at hij
      exact absurd (hij ▸ mem_image_of_mem C.x (mem_univ _)) hu0
    . rw [dif_neg hi, dif_pos hj] at hij
      exact absurd (hij.symm ▸ mem_image_of_mem C.x (mem_univ _)) hu0
    . exact Fin.ext (by omega)
  let G := pbB B fL C.y hfL C.hy
  have hG_bip := pbB_isBip B hBb fL C.y hfL C.hy
  have hG_noMid : ∀ k : ℕ, m <= k -> k < L -> ¬ (cycleGraph (2 * k) ⊑ G) := by
    intro k hk1 hk2 hcyc
    refine hNM k hk1 hk2 (hcyc.trans ?_)
    refine ⟨⟨⟨fun z => match z with
      | inl i => ⟨inl (fL i), by
          dsimp only [fL]; split_ifs with hi
          . exact Or.inl (mem_image_of_mem _ (mem_univ _))
          . exact Or.inr rfl⟩
      | inr j => ⟨inr (C.y j), Or.inl (mem_image_of_mem _ (mem_univ _))⟩, ?_⟩, ?_⟩⟩
    . intro u v h; cases u <;> cases v <;> exact h
    . intro u v h
      cases u with
      | inl i =>
        cases v with
        | inl j => exact congrArg inl (hfL (Sum.inl.inj (congrArg Subtype.val h)))
        | inr j => exact absurd (congrArg Subtype.val h) (by simp)
      | inr i =>
        cases v with
        | inl j => exact absurd (congrArg Subtype.val h) (by simp)
        | inr j => exact congrArg inr (C.hy (Sum.inr.inj (congrArg Subtype.val h)))
  have hG_xy : ∀ i : Fin L, G.Adj (inl ⟨i.val, by omega⟩) (inr i) := by
    intro i; show B.Adj (inl (fL ⟨i.val, by omega⟩)) (inr (C.y i))
    dsimp only [fL]; rw [dif_pos i.isLt]; exact C.hxy i
  have hG_yx : ∀ i : Fin L, G.Adj (inr i)
      (inl ⟨(i.val + 1) % L, by have := mod_lt (i.val + 1) (by omega : 0 < L); omega⟩) := by
    intro i; show B.Adj (inr (C.y i)) (inl (fL ⟨(i.val + 1) % L, _⟩))
    have hlt := mod_lt (i.val + 1) (by omega : 0 < L)
    dsimp only [fL]; rw [dif_pos hlt]; exact C.hyx i
  have hS_eq : (univ.filter fun j : Fin L => G.Adj (inl ⟨L, by omega⟩) (inr j)).card = W0 := by
    dsimp only [W0, attS]
    refine card_bij (fun j _ => (j.val : ZMod L)) ?_ ?_ ?_
    . intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have hz : zFin (j.val : ZMod L) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
      rw [hz]; change B.Adj (inl (fL ⟨L, by omega⟩)) (inr (C.y j)) at hj
      dsimp only [fL] at hj; rw [dif_neg (by omega)] at hj; exact hj
    . intro j1 _ j2 _ h
      have h1 := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt j1.isLt, ZMod.val_natCast_of_lt j2.isLt] at h1
      exact Fin.ext h1
    . intro z hz; simp only [mem_filter, mem_univ, true_and] at hz
      refine ⟨zFin z, mem_filter.mpr ⟨mem_univ _, ?_⟩, ZMod.natCast_zmod_val z⟩
      show B.Adj (inl (fL ⟨L, by omega⟩)) (inr (C.y (zFin z)))
      dsimp only [fL]; rw [dif_neg (by omega)]; exact hz
  have heC_eq : eC = (univ.filter fun p : Fin L × Fin L =>
      G.Adj (inl ⟨p.1.val, by omega⟩) (inr p.2)).card := by
    dsimp only [eC]; symm
    refine card_bij (fun p _ => (C.x p.1, C.y p.2)) ?_ ?_ ?_
    . intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      change B.Adj (inl (fL ⟨p.1.val, by omega⟩)) (inr (C.y p.2)) at hp
      dsimp only [fL] at hp; rw [dif_pos p.1.isLt] at hp
      exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _), hp⟩
    . intro p1 _ p2 _ heq; exact Prod.ext (C.hx (congrArg Prod.fst heq)) (C.hy (congrArg Prod.snd heq))
    . intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
      obtain ⟨i, _, hi⟩ := mem_image.mp hq.1
      obtain ⟨j, _, hj⟩ := mem_image.mp hq.2.1
      refine ⟨(i, j), mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext hi hj⟩
      show B.Adj (inl (fL ⟨i.val, by omega⟩)) (inr (C.y j))
      dsimp only [fL]; rw [dif_pos i.isLt, hi, hj]; exact hq.2.2
  constructor
  . intro hd1; subst hd1
    have hkill := (hCC.2.2.1 m hm G hG_bip hG_xy hG_yx (hG_noMid m (le_refl m) (by omega))).2
    change (univ.filter fun p : Fin L × Fin L => G.Adj (inl ⟨p.1.val, by omega⟩) (inr p.2)).card ≤
      2 * L + ((m - 3) * L - mF1 L (univ.filter fun j : Fin L => G.Adj (inl ⟨L, by omega⟩) (inr j)).card) / 2 at hkill
    rw [hS_eq, ← heC_eq] at hkill; exact hkill
  . intro hd2; subst hd2
    have hkill := hCC.2.2.2.1 m hm G hG_bip hG_xy hG_yx
      (hG_noMid m (le_refl m) (by omega)) (hG_noMid (m + 1) (by omega) (by omega))
    change (univ.filter fun p : Fin L × Fin L => G.Adj (inl ⟨p.1.val, by omega⟩) (inr p.2)).card ≤
      2 * L + ((m - 4) * L - mF2 L (univ.filter fun j : Fin L => G.Adj (inl ⟨L, by omega⟩) (inr j)).card) / 2 at hkill
    rw [hS_eq, ← heC_eq] at hkill; exact hkill
private lemma eC_le_cBnd_of_v {a b m d : ℕ} (hm : 5 <= m) (hd : 1 <= d)
    (hCC : CCE_T) {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (C : CycO B m d) (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hNM : ∀ k : ℕ, m <= k -> k < m + d →
      ¬ (cycleGraph (2 * k) ⊑ B.induce {z | inC C z \/ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lS /\ p.2 ∈ C.rS /\ B.Adj (inl p.1) (inr p.2)).card ≤
      cBnd m d (attS C v).card := by
  letI : NeZero (m + d) := ⟨by omega⟩
  have hnoC : ∀ k : ℕ, m <= k -> k < m + d -> ¬ (cycleGraph (2 * k) ⊑ B.induce {z | inC C z}) :=
    fun k hk1 hk2 h => hNM k hk1 hk2 (h.trans (indSub (fun _ hz => Or.inl hz)))
  have heSharp := eCSl hm hd hCC hBb C hnoC
  have hswap_inC : ∀ w : Fin b ⊕ Fin a, inC C.swap w ↔ inC C w.swap := by
    intro w; cases w with
    | inl y => rfl
    | inr x =>
      change x ∈ C.swap.rS ↔ x ∈ C.lS
      simp only [CycO.lS, CycO.rS, CycO.swap, mem_image, mem_univ, true_and]
      constructor
      . rintro ⟨i, hi⟩; exact ⟨⟨(i.val + 1) % (m + d), mod_lt _ (by have := i.isLt; omega)⟩, hi⟩
      . rintro ⟨j, hj⟩
        have hL : 0 < m + d := by have := j.isLt; omega
        refine ⟨⟨(j.val + (m + d) - 1) % (m + d), mod_lt _ hL⟩, ?_⟩
        have heq : ((j.val + (m + d) - 1) % (m + d) + 1) % (m + d) = j.val := by
          have hjlt := j.isLt; rw [Nat.mod_add_mod]
          have hadd : j.val + (m + d) - 1 + 1 = j.val + (m + d) := by omega
          rw [hadd, Nat.add_mod_right, mod_eq_of_lt hjlt]
        have hfin : (⟨((j.val + (m + d) - 1) % (m + d) + 1) % (m + d), mod_lt _ hL⟩ : Fin (m + d)) = j := Fin.ext heq
        rw [hfin]; exact hj
  have hNMS : ∀ w0 : Fin b, v = inr w0 →
      ∀ k : ℕ, m <= k -> k < m + d →
      ¬ (cycleGraph (2 * k) ⊑ (swapG B).induce {z | inC C.swap z \/ z = inl w0}) := by
    intro w0 hvw k hk1 hk2 hcyc
    refine hNM k hk1 hk2 (hcyc.trans ?_)
    refine ⟨⟨⟨fun z => ⟨z.val.swap, by
      rcases z.property with h1 | h2
      . exact Or.inl ((hswap_inC z.val).mp h1)
      . exact Or.inr (by rw [h2, hvw]; rfl)⟩, fun {u v} h => h⟩, ?_⟩⟩
    intro u v h
    have h' : u.val.swap = v.val.swap := congrArg Subtype.val h
    exact Subtype.ext (by have h'' := congrArg Sum.swap h'; simpa using h'')
  unfold cBnd
  by_cases hd1 : d = 1
  . subst hd1; rw [if_pos rfl]; apply le_min heSharp
    cases hv_eq : v with
    | inl u0 =>
      rw [hv_eq] at hv hNM
      exact (eCK hm (Or.inl rfl) hCC hBb C u0 hv hNM).1 rfl
    | inr w0 =>
      have hv' : ¬ inC C.swap (inl w0) := by
        rw [hswap_inC]; simpa [hv_eq] using hv
      have hkill := (eCK hm (Or.inl rfl) hCC (swapG_bip hBb) C.swap w0 hv' (hNMS w0 hv_eq)).1 rfl
      have hkill' : (univ.filter fun p : Fin b × Fin a =>
          p.1 ∈ C.swap.lS /\ p.2 ∈ C.swap.rS /\ (swapG B).Adj (inl p.1) (inr p.2)).card ≤
          2 * (m + 1) + ((m - 3) * (m + 1) - mF1 (m + 1) (attS C.swap (inl w0)).card) / 2 := hkill
      rw [eSE C, show (attS C.swap (inl w0)).card = (attS C (inr w0)).card from aSC C (inr w0)] at hkill'
      exact hkill'
  . rw [if_neg hd1]
    by_cases hd2 : d = 2
    . subst hd2; rw [if_pos rfl]; apply le_min heSharp
      cases hv_eq : v with
      | inl u0 =>
        rw [hv_eq] at hv hNM
        exact (eCK hm (Or.inr rfl) hCC hBb C u0 hv hNM).2 rfl
      | inr w0 =>
        have hv' : ¬ inC C.swap (inl w0) := by
          rw [hswap_inC]; simpa [hv_eq] using hv
        have hkill := (eCK hm (Or.inr rfl) hCC (swapG_bip hBb) C.swap w0 hv' (hNMS w0 hv_eq)).2 rfl
        have hkill' : (univ.filter fun p : Fin b × Fin a =>
            p.1 ∈ C.swap.lS /\ p.2 ∈ C.swap.rS /\ (swapG B).Adj (inl p.1) (inr p.2)).card ≤
            2 * (m + 2) + ((m - 4) * (m + 2) - mF2 (m + 2) (attS C.swap (inl w0)).card) / 2 := hkill
        rw [eSE C, show (attS C.swap (inl w0)).card = (attS C (inr w0)).card from aSC C (inr w0)] at hkill'
        exact hkill'
    . rw [if_neg hd2]; exact heSharp
private lemma exists_W_cBnd {a b aR bR m d : ℕ}
    (hm : 10 <= m) (hd : 1 <= d) (hd2 : d <= 2) (hab : 1 <= aR + bR)
    (hCB : CB_T) (hCC : CCE_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (C : CycO B m d)
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfD : ∀ v, ¬ inC C (f v))
    (hNM : ∀ v, ∀ k : ℕ, m <= k -> k < m + d →
      ¬ (cycleGraph (2 * k) ⊑ B.induce {z | inC C z \/ z = f v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∃ W : ℕ, (m + d) / 4 <= W /\ W <= wCS m d ∧
      (∀ v : Fin aR ⊕ Fin bR, (attS C (f v)).card <= W) ∧
      (univ.filter fun p : Fin a × Fin b =>
        p.1 ∈ C.lS /\ p.2 ∈ C.rS /\ B.Adj (inl p.1) (inr p.2)).card ≤
        cBnd m d W := by
  letI : NeZero (m + d) := ⟨by omega⟩
  have hne : (univ : Finset (Fin aR ⊕ Fin bR)).Nonempty := by
    have hcard : (univ : Finset (Fin aR ⊕ Fin bR)).card = aR + bR := by simp
    exact card_pos.mp (by omega)
  obtain ⟨v0, _, hv0_max⟩ := Finset.exists_max_image univ (fun v => (attS C (f v)).card) hne
  have hv0_le : (attS C (f v0)).card <= wCS m d :=
    wCSl (by omega) hd hCB hCC C (f v0) (hfD v0) (hNM v0)
  by_cases hbig : (m + d) / 4 <= (attS C (f v0)).card
  . exact ⟨(attS C (f v0)).card, hbig, hv0_le, fun v => hv0_max v (mem_univ v),
      eC_le_cBnd_of_v (by omega) hd hCC hBb C (f v0) (hfD v0) (hNM v0)⟩
  . have hq_le : (m + d) / 4 <= wCS m d := by
      have hw1 : (m + d) / 4 <= dCS m d := by
        rcases (show d = 1 \/ d = 2 by omega) with rfl | rfl <;> (unfold dCS; dsimp only; split_ifs <;> omega)
      have hw2 : (m + d) / 4 <= 2 * ((m + d) / (d + 3)) + min 2 ((m + d) % (d + 3)) := by
        have hdiv := Nat.div_add_mod (m + d) (d + 3)
        have hmod := mod_lt (m + d) (by omega : 0 < d + 3)
        have : (d + 3) * ((m + d) / (d + 3)) <= 5 * ((m + d) / (d + 3)) := Nat.mul_le_mul_right _ (by omega)
        omega
      exact le_min hw1 hw2
    have heC := eCSl (by omega) hd hCC hBb C (fun k hk1 hk2 h => hNM v0 k hk1 hk2 (h.trans (indSub (fun _ hz => Or.inl hz))))
    have hcb : cBnd m d ((m + d) / 4) = eCS m d := by
      unfold cBnd
      by_cases hd1 : d = 1
      . subst hd1; rw [if_pos rfl]
        have hf0 : mF1 (m + 1) ((m + 1) / 4) = 0 := by unfold mF1; rw [if_pos (by omega)]
        rw [hf0, Nat.sub_zero]; apply min_eq_left
        unfold eCS; dsimp only; rw [if_neg (by omega)]
        have h1 : 2 * ((m - 3) * ((m + 1) / 2)) <= (m - 3) * (m + 1) := by
          have := mul_div_le (m + 1) 2; nlinarith
        have h2 : (m - 3) * ((m + 1) / 2) <= ((m - 3) * (m + 1)) / 2 :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        have hm3 : m - 2 - 1 = m - 3 := by omega
        rw [hm3]; change 2 * (m + 1) + (m - 3) * ((m + 1) / 2) <= _; omega
      . rw [if_neg hd1]
        have hd2' : d = 2 := by omega
        subst hd2'; rw [if_pos rfl]
        have hf0 : mF2 (m + 2) ((m + 2) / 4) = 0 := by unfold mF2; rw [if_pos (by omega)]
        rw [hf0, Nat.sub_zero]; apply min_eq_left
        unfold eCS; dsimp only; rw [if_neg (by omega)]
        have h1 : 2 * ((m - 4) * ((m + 2) / 2)) <= (m - 4) * (m + 2) := by
          have := mul_div_le (m + 2) 2; nlinarith
        have h2 : (m - 4) * ((m + 2) / 2) <= ((m - 4) * (m + 2)) / 2 :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        have hm4 : m - 2 - 2 = m - 4 := by omega
        rw [hm4]; change 2 * (m + 2) + (m - 4) * ((m + 2) / 2) <= _; omega
    exact ⟨(m + d) / 4, le_refl _, hq_le, fun v => le_trans (hv0_max v (mem_univ v)) (by omega), by rw [hcb]; exact heC⟩
private lemma eXCl {a b m d1 d2 : ℕ} (hm : 10 <= m) (hd1 : 1 <= d1) (hd12 : d1 <= d2)
    (useEq2 : Bool)
    (hCB : CB_T) (hFE : FE_T) (hCC : CCE_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (C1 : CycO B m d1) (C2 : CycO B m d2)
    (hdjL : Disjoint C1.lS C2.lS) (hdjR : Disjoint C1.rS C2.rS)
    (hNM : ∀ k : ℕ, m <= k -> k < m + d1 →
      ¬ (cycleGraph (2 * k) ⊑ B.induce {z | inC C1 z \/ inC C2 z})) :
    (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lS /\ p.2 ∈ C2.rS) \/ (p.1 ∈ C2.lS /\ p.2 ∈ C1.rS)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤
      eXCC m d1 d2 useEq2 := by
  let L1 := m + d1; let L2 := m + d2
  let e12 := (univ.filter fun p : Fin a × Fin b =>
    ((p.1 ∈ C1.lS /\ p.2 ∈ C2.rS) \/ (p.1 ∈ C2.lS /\ p.2 ∈ C1.rS)) ∧
      B.Adj (inl p.1) (inr p.2)).card
  let fL : Fin (L1 + L2) -> Fin a := fun i =>
    if h : i.val < L1 then C1.x ⟨i.val, h⟩ else C2.x ⟨i.val - L1, by have := i.isLt; omega⟩
  let fR : Fin (L1 + L2) -> Fin b := fun j =>
    if h : j.val < L1 then C1.y ⟨j.val, h⟩ else C2.y ⟨j.val - L1, by have := j.isLt; omega⟩
  have hfL : Function.Injective fL := by
    intro i j hij; dsimp only [fL] at hij
    by_cases hi : i.val < L1 <;> by_cases hj : j.val < L1
    . rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C1.hx hij))
    . rw [dif_pos hi, dif_neg hj] at hij
      have h1 : C1.x ⟨i.val, hi⟩ ∈ C1.lS := mem_image_of_mem C1.x (mem_univ _)
      rw [hij] at h1; exact absurd (mem_image_of_mem C2.x (mem_univ _)) (Finset.disjoint_left.mp hdjL h1)
    . rw [dif_neg hi, dif_pos hj] at hij
      have h1 : C1.x ⟨j.val, hj⟩ ∈ C1.lS := mem_image_of_mem C1.x (mem_univ _)
      rw [← hij] at h1; exact absurd (mem_image_of_mem C2.x (mem_univ _)) (Finset.disjoint_left.mp hdjL h1)
    . rw [dif_neg hi, dif_neg hj] at hij; exact Fin.ext (by have := Fin.mk.inj (C2.hx hij); omega)
  have hfR : Function.Injective fR := by
    intro i j hij; dsimp only [fR] at hij
    by_cases hi : i.val < L1 <;> by_cases hj : j.val < L1
    . rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C1.hy hij))
    . rw [dif_pos hi, dif_neg hj] at hij
      have h1 : C1.y ⟨i.val, hi⟩ ∈ C1.rS := mem_image_of_mem C1.y (mem_univ _)
      rw [hij] at h1; exact absurd (mem_image_of_mem C2.y (mem_univ _)) (Finset.disjoint_left.mp hdjR h1)
    . rw [dif_neg hi, dif_pos hj] at hij
      have h1 : C1.y ⟨j.val, hj⟩ ∈ C1.rS := mem_image_of_mem C1.y (mem_univ _)
      rw [← hij] at h1; exact absurd (mem_image_of_mem C2.y (mem_univ _)) (Finset.disjoint_left.mp hdjR h1)
    . rw [dif_neg hi, dif_neg hj] at hij; exact Fin.ext (by have := Fin.mk.inj (C2.hy hij); omega)
  let G := pbB B fL fR hfL hfR
  have hG_bip := pbB_isBip B hBb fL fR hfL hfR
  have hG_no : ∀ k : ℕ, m <= k -> k < L1 -> ¬ (cycleGraph (2 * k) ⊑ G) := by
    intro k hk1 hk2 hcyc
    refine hNM k hk1 hk2 (hcyc.trans ?_)
    refine ⟨⟨⟨fun z => match z with
      | inl i => ⟨inl (fL i), by
          dsimp only [fL]; split_ifs with hi
          . exact Or.inl (mem_image_of_mem _ (mem_univ _))
          . exact Or.inr (mem_image_of_mem _ (mem_univ _))⟩
      | inr j => ⟨inr (fR j), by
          dsimp only [fR]; split_ifs with hj
          . exact Or.inl (mem_image_of_mem _ (mem_univ _))
          . exact Or.inr (mem_image_of_mem _ (mem_univ _))⟩, fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
    intro u v h
    cases u with
    | inl i => cases v with
      | inl j => exact congrArg inl (hfL (Sum.inl.inj (congrArg Subtype.val h)))
      | inr j => cases congrArg Subtype.val h
    | inr i => cases v with
      | inl j => cases congrArg Subtype.val h
      | inr j => exact congrArg inr (hfR (Sum.inr.inj (congrArg Subtype.val h)))
  have h1a : ∀ i : Fin L1, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩) := fun i => by
    show B.Adj (inl (fL ⟨i.val, _⟩)) (inr (fR ⟨i.val, _⟩)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos i.isLt]; exact C1.hxy i
  have h1b : ∀ i : Fin L1, G.Adj (inr ⟨i.val, by omega⟩) (inl ⟨(i.val + 1) % L1, by have := mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩) := fun i => by
    have hlt := mod_lt (i.val + 1) (by omega : 0 < L1)
    show B.Adj (inr (fR ⟨i.val, _⟩)) (inl (fL ⟨(i.val + 1) % L1, _⟩)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos hlt]; exact C1.hyx i
  have h2a : ∀ i : Fin L2, G.Adj (inl ⟨L1 + i.val, by omega⟩) (inr ⟨L1 + i.val, by omega⟩) := fun i => by
    show B.Adj (inl (fL ⟨L1 + i.val, _⟩)) (inr (fR ⟨L1 + i.val, _⟩)); dsimp only [fL, fR]
    rw [dif_neg (by omega), dif_neg (by omega)]; simpa [Nat.add_sub_cancel_left] using C2.hxy i
  have h2b : ∀ i : Fin L2, G.Adj (inr ⟨L1 + i.val, by omega⟩) (inl ⟨L1 + (i.val + 1) % L2, by have := mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩) := fun i => by
    show B.Adj (inr (fR ⟨L1 + i.val, _⟩)) (inl (fL ⟨L1 + (i.val + 1) % L2, _⟩)); dsimp only [fL, fR]
    rw [dif_neg (by omega), dif_neg (by omega)]; simpa [Nat.add_sub_cancel_left] using C2.hyx i
  have hcard : e12 = (univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
      ((p.1.val < L1 /\ L1 <= p.2.val) \/ (L1 <= p.1.val /\ p.2.val < L1)) /\ G.Adj (inl p.1) (inr p.2)).card := by
    dsimp only [e12]; symm
    refine card_bij (fun p _ => (fL p.1, fR p.2)) ?_ ?_ ?_
    . intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨?_, hp.2⟩
      rcases hp.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      . left; dsimp only [fL, fR]; rw [dif_pos h1, dif_neg (by omega)]
        exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
      . right; dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos h2]
        exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
    . intro p1 _ p2 _ heq; exact Prod.ext (hfL (congrArg Prod.fst heq)) (hfR (congrArg Prod.snd heq))
    . intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
      rcases hq.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      . obtain ⟨i, _, hi⟩ := mem_image.mp h1; obtain ⟨j, _, hj⟩ := mem_image.mp h2
        refine ⟨(⟨i.val, by have := i.isLt; omega⟩, ⟨L1 + j.val, by have := j.isLt; omega⟩), mem_filter.mpr ⟨mem_univ _, Or.inl ⟨i.isLt, Nat.le_add_right L1 j.val⟩, ?_⟩, ?_⟩
        . show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_neg (by omega)]
          simp only [Nat.add_sub_cancel_left]; rw [hi, hj]; exact hq.2
        . apply Prod.ext <;> dsimp only [fL, fR]
          . rw [dif_pos i.isLt]; exact hi
          . rw [dif_neg (by omega)]; simp only [Nat.add_sub_cancel_left]; exact hj
      . obtain ⟨i, _, hi⟩ := mem_image.mp h1; obtain ⟨j, _, hj⟩ := mem_image.mp h2
        refine ⟨(⟨L1 + i.val, by have := i.isLt; omega⟩, ⟨j.val, by have := j.isLt; omega⟩), mem_filter.mpr ⟨mem_univ _, Or.inr ⟨Nat.le_add_right L1 i.val, j.isLt⟩, ?_⟩, ?_⟩
        . show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos j.isLt]
          simp only [Nat.add_sub_cancel_left]; rw [hi, hj]; exact hq.2
        . apply Prod.ext <;> dsimp only [fL, fR]
          . rw [dif_neg (by omega)]; simp only [Nat.add_sub_cancel_left]; exact hi
          . rw [dif_pos j.isLt]; exact hj
  have hbase : e12 <= L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2) := by
    rw [hcard]
    exact hCB.2.2 m d1 d2 (by omega) hd1 hd12 G hG_bip h1a h1b h2a h2b hG_no
  change e12 <= eXCC m d1 d2 useEq2
  unfold eXCC; dsimp only
  by_cases heq : d1 = d2
  . subst heq; rw [if_pos rfl]
    by_cases hd1_1 : d1 = 1
    . subst hd1_1; rw [if_pos rfl]
      apply le_min hbase
      have h2 := hFE.2.1 m (by omega) G hG_bip h1a h1b h2a h2b (hG_no m (le_refl m) (by omega))
      rw [← hcard] at h2
      unfold eEqD1; dsimp only at h2 ⊢; split_ifs at h2 ⊢ <;>
        exact (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith only [h2])
    . rw [if_neg hd1_1]
      cases useEq2 with
      | false => simpa using hbase
      | true =>
        simp only [↓reduceIte]
        apply le_min hbase
        rw [hcard]
        exact hCC.2.2.2.2.2.1 m d1 (by omega) (by omega) G hG_bip h1a h1b h2a h2b hG_no
  . rw [if_neg heq]
    have hlt : d1 < d2 := lt_of_le_of_ne hd12 heq
    have hH : 4 < (m + d1) - d1 - 1 := by omega
    obtain ⟨h0, h12, h13⟩ := hCC.2.2.2.2.1 m d1 d2 (by omega) hd1 hlt hH G hG_bip h1a h1b h2a h2b hG_no
    have hHeq : (m + d1) - d1 - 1 = m - 1 := by omega
    rw [hHeq] at h0 h12 h13
    rw [← hcard] at h0 h12 h13
    have hb1 : e12 <= min (L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2))
        (2 * ((L2 * (((m - 1) * dCS m d1 + 2 * L1 - 3 * (if L1 % 2 = 0 then 2 else 1)) / 2)) / (m - 1))) :=
      le_min hbase h0
    by_cases h12c : d1 = 1 /\ d2 = 2
    . rw [if_pos h12c]; exact le_min hb1 (h12 h12c.1 h12c.2 (by omega))
    . rw [if_neg h12c]
      by_cases h13c : d1 = 1 /\ d2 = 3
      . rw [if_pos h13c]; exact le_min hb1 (h13 h13c.1 h13c.2 (by omega))
      . rw [if_neg h13c]; exact hb1
private lemma bPL {a b a_lim : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hG_bip : ∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (H : Finset (Fin a ⊕ Fin b))
    (hside : (H.filter (fun v => v.isLeft)).card <= a_lim \/ (H.filter (fun v => v.isRight)).card <= a_lim)
    {x y : Fin a ⊕ Fin b} (P : G.Walk x y) (hPp : P.IsPath)
    (hP_sub : ∀ z ∈ P.support, z ∈ H) :
    P.length <= 2 * a_lim := by
  have hcnt : ∀ (n : ℕ) {u v : Fin a ⊕ Fin b} (W : G.Walk u v), W.length = n →
      W.length <= 2 * W.support.countP (fun z => z.isLeft) ∧
      W.length <= 2 * W.support.countP (fun z => z.isRight) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u v W hWn
      cases W with
      | nil => simp
      | cons h12 W1 =>
        cases W1 with
        | nil =>
          simp only [Walk.length_cons, Walk.length_nil, Walk.support_cons,
            Walk.support_nil, List.countP_cons, List.countP_nil]
          cases u <;> cases v <;> rcases hG_bip _ _ h12 with ⟨hL, hR⟩ | ⟨hR, hL⟩ <;> simp at hL hR ⊢
        | cons h24 W2 =>
          rename_i u2 u4
          have hlen : (Walk.cons h12 (Walk.cons h24 W2)).length = W2.length + 2 := rfl
          obtain ⟨hL2, hR2⟩ := ih W2.length (by omega) W2 rfl
          have hsup : (Walk.cons h12 (Walk.cons h24 W2)).support = u :: u2 :: W2.support := rfl
          rw [hsup, hlen, List.countP_cons, List.countP_cons, List.countP_cons, List.countP_cons]
          cases u <;> cases u2 <;> rcases hG_bip _ _ h12 with ⟨hL, hR⟩ | ⟨hR, hL⟩ <;> simp at hL hR ⊢ <;> omega
  obtain ⟨hL, hR⟩ := hcnt P.length P rfl
  have hcard_L : P.support.countP (fun z => z.isLeft) <= (H.filter (fun v => v.isLeft)).card := by
    have hnodup : (P.support.filter (fun z => z.isLeft)).Nodup := hPp.support_nodup.filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnodup]
    refine card_le_card fun z hz => ?_
    rw [List.mem_toFinset, List.mem_filter] at hz
    exact mem_filter.mpr ⟨hP_sub z hz.1, hz.2⟩
  have hcard_R : P.support.countP (fun z => z.isRight) <= (H.filter (fun v => v.isRight)).card := by
    have hnodup : (P.support.filter (fun z => z.isRight)).Nodup := hPp.support_nodup.filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnodup]
    refine card_le_card fun z hz => ?_
    rw [List.mem_toFinset, List.mem_filter] at hz
    exact mem_filter.mpr ⟨hP_sub z hz.1, hz.2⟩
  rcases hside with h1 | h2 <;> omega
private lemma a2Exc {a b aR bR m d t a_lim k : ℕ}
    (hm : 10 <= m) (hd : 1 <= d) (ha_le : a_lim <= m - 1) (hk3 : 3 <= k)
    (hkt : k <= if a_lim <= m - 2 then t - 1 else t - 2)
    (hCB : CB_T) (hCC : CCE_T)
    (hBG : BG_T) (hKn : KB_T) (hFE : FE_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C : CycO B m d)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hRf : ∀ k' : ℕ, m <= k' -> ¬ (cycleGraph (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfA : ∀ u v, R.Adj u v -> B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C (fEmb v))
    (hNMC : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C z \/ z = fEmb v}))
    (H : Finset (Fin aR ⊕ Fin bR)) (hH4 : 4 <= H.card)
    (hHside : (H.filter (fun v => v.isLeft)).card <= a_lim \/ (H.filter (fun v => v.isRight)).card <= a_lim)
    (hHc : (R.induce (H : Set (Fin aR ⊕ Fin bR))).Connected)
    (hH2c : ∀ x : (H : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (H : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdeg : ∀ v ∈ H, t <= (H.filter (R.Adj v)).card) :
    letI : NeZero (m + d) := ⟨by omega⟩
    (H.filter fun v => wPure m d k < (attS C (fEmb v)).card).card <= 2 := by
  letI : NeZero (m + d) := ⟨by omega⟩
  apply card_le_two_of_no_same_side_pair
  intro x hx y hy hxy hsame
  have hxH := (mem_filter.mp hx).1; have hyH := (mem_filter.mp hy).1
  have hwx_p : wPure m d k < (attS C (fEmb x)).card := (mem_filter.mp hx).2
  have hwy_p : wPure m d k < (attS C (fEmb y)).card := (mem_filter.mp hy).2
  have hwx_cap := wCSl (by omega) hd hCB hCC C (fEmb x) (hfDC x) (hNMC x)
  have hwy_cap := wCSl (by omega) hd hCB hCC C (fEmb y) (hfDC y) (hNMC y)
  have hwx : wH33 (m + d) d k < (attS C (fEmb x)).card := by
    unfold wPure at hwx_p; rw [if_pos hk3] at hwx_p
    rcases min_choice (wCS m d) (wH33 (m + d) d k) with h | h <;> rw [h] at hwx_p <;> omega
  have hwy : wH33 (m + d) d k < (attS C (fEmb y)).card := by
    unfold wPure at hwy_p; rw [if_pos hk3] at hwy_p
    rcases min_choice (wCS m d) (wH33 (m + d) d k) with h | h <;> rw [h] at hwy_p <;> omega
  have hnotxy : ¬ R.Adj x y := by
    intro hadj
    rcases hRb x y hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . rcases hsame with ⟨_, hyL⟩ | ⟨hxR, _⟩
      . cases y <;> simp at h2 hyL
      . cases x <;> simp at h1 hxR
    . rcases hsame with ⟨hxL, _⟩ | ⟨_, hyR⟩
      . cases x <;> simp at h1 hxL
      . cases y <;> simp at h2 hyR
  have hsame_eq : x.isLeft = y.isLeft := by
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases x <;> cases y <;> simp at h1 h2 ⊢
  obtain ⟨e, heL, heR, _⟩ := reindex_bip_finset R hRb H
  let aH := (univ.filter fun u : Fin aR => inl u ∈ H).card
  let bH := (univ.filter fun v : Fin bR => inr v ∈ H).card
  have habH : 3 <= aH + bH := by
    have hcard : aH + bH = H.card := by
      have := Fintype.card_congr e; simp [card_sum, Fintype.card_coe] at this; exact this
    omega
  let x' := e.symm ⟨x, hxH⟩; let y' := e.symm ⟨y, hyH⟩
  have hxy' : x' ≠ y' := fun h => hxy (congrArg Subtype.val (e.symm.injective h))
  let G0 : SimpleGraph (Fin aH ⊕ Fin bH) :=
    { Adj := fun u v => R.Adj (e u).val (e v).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hG0_bip : ∀ u v, G0.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft) := by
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
  have hG0_notxy : ¬ G0.Adj x' y' := by
    change ¬ R.Adj (e (e.symm ⟨x, hxH⟩)).val (e (e.symm ⟨y, hyH⟩)).val; simp [hnotxy]
  have hG0xy_conn : (G0 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).Connected :=
    cOE e (fun _ _ h => Or.inl h) hHc
  have hG0xy_2conn : ∀ v : Fin aH ⊕ Fin bH,
      ((G0 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).induce {w | w ≠ v}).Connected := by
    intro v
    let ev : {w : Fin aH ⊕ Fin bH // w ≠ v} ≃ {z : (H : Set (Fin aR ⊕ Fin bR)) // z ≠ e v} :=
      { toFun := fun ⟨w, hw⟩ => ⟨e w, fun h => hw (e.injective h)⟩
        invFun := fun ⟨z, hz⟩ => ⟨e.symm z, fun h => hz (by rw [← h, e.apply_symm_apply])⟩
        left_inv := fun ⟨w, _⟩ => Subtype.ext (e.symm_apply_apply w)
        right_inv := fun ⟨z, _⟩ => Subtype.ext (e.apply_symm_apply z) }
    exact cOE ev (fun _ _ h => Or.inl h) (hH2c (e v))
  have ht_ge : 3 <= t - 1 := by split_ifs at hkt <;> omega
  have hG0_deg : ∀ v : Fin aH ⊕ Fin bH, v ≠ x' -> v ≠ y' →
      (t - 1) + 1 <= (univ.filter fun w : Fin aH ⊕ Fin bH => G0.Adj v w).card := by
    intro v _ _
    have hdv : t <= (H.filter (R.Adj (e v).val)).card := hdeg (e v).val (e v).property
    have hcard_eq : (univ.filter fun w : Fin aH ⊕ Fin bH => G0.Adj v w).card =
        (H.filter (R.Adj (e v).val)).card := by
      refine card_bij (fun w _ => (e w).val) ?_ ?_ ?_
      . intro w hw; exact mem_filter.mpr ⟨(e w).property, (mem_filter.mp hw).2⟩
      . intro w1 _ w2 _ heq; exact e.injective (Subtype.ext heq)
      . intro z hz; obtain ⟨hzH, hadj⟩ := mem_filter.mp hz
        exact ⟨e.symm ⟨z, hzH⟩, mem_filter.mpr ⟨mem_univ _, by change R.Adj (e v).val (e (e.symm ⟨z, hzH⟩)).val; simp [hadj]⟩, by simp⟩
    omega
  obtain ⟨ℓ, hℓ2, hpaths⟩ := hBG aH bH habH G0 hG0_bip x' y' hxy' hG0_notxy
    ⟨hG0xy_conn, hG0xy_2conn⟩ (t - 1) (by omega) hG0_deg
  have hlift : ∀ j : ℕ, j < t - 1 -> ∃ P : R.Walk x y, P.IsPath /\ P.length = ℓ + 2 * j /\ P.length <= 2 * a_lim := by
    intro j hj
    obtain ⟨P, hPp, hPl⟩ := hpaths j hj
    let emb : G0 ↪g R := ⟨⟨fun w => (e w).val, fun _ _ h => e.injective (Subtype.ext h)⟩, Iff.rfl⟩
    let Q : R.Walk x y := (P.map emb.toHom).copy (by simp [emb, x']) (by simp [emb, y'])
    have hQp : Q.IsPath := by
      have h1 : (P.map emb.toHom).IsPath := by
        rw [Walk.isPath_def, Walk.support_map]
        exact hPp.support_nodup.map emb.injective
      simpa [Q] using h1
    have hQsub : ∀ z ∈ Q.support, z ∈ H := by
      intro z hz
      have hz' : z ∈ (P.map emb.toHom).support := by simpa [Q] using hz
      rw [Walk.support_map, List.mem_map] at hz'
      obtain ⟨w, _, rfl⟩ := hz'; exact (e w).property
    exact ⟨Q, hQp, by simp [Q, hPl], bPL hRb H hHside Q hQp hQsub⟩
  have hpathsR : ∀ j : ℕ, j < k →
      ∃ P : R.Walk x y, P.IsPath /\ P.length = ℓ + 2 * j ∧
        2 <= P.length /\ P.length <= (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3) := by
    intro j hj
    have hj_t : j < t - 1 := by split_ifs at hkt <;> omega
    obtain ⟨P, hPp, hPl, hPle⟩ := hlift j hj_t
    refine ⟨P, hPp, hPl, by omega, ?_⟩
    rw [if_pos hsame_eq]
    by_cases ha2 : a_lim <= m - 2
    . omega
    . rw [if_neg ha2] at hkt
      have hlt_j : 2 * j + 2 <= 2 * (t - 2) := by omega
      obtain ⟨P_top, _, hPl_top, hPle_top⟩ := hlift (t - 2) (by omega)
      omega
  exact wH33_contra_of_path_family hm hd hk3 hKn hFE hBb hB2m C
    fEmb hfS hfA hfDC hNMC hpathsR hwx hwy
private def wStep (m d q : ℕ) : ℕ :=
  if 4 <= q then wPure m d (q - 1)
  else if d = 1 /\ q = 3 then min (wCS m 1) ((2 * (m + 1)) / 5)
  else wCS m d
private lemma scSF {a b aR bR m d D u_min : ℕ}
    (hm : 10 <= m) (hd : 1 <= d) (hD : 1 <= D) (hu_lo : 3 * D <= u_min)
    (hq_ok : 4 <= u_min / D \/ (d = 1 /\ u_min / D = 3))
    (hCB : CB_T) (hCC : CCE_T)
    (hBG : BG_T) (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C : CycO B m d)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hRf : ∀ k' : ℕ, m <= k' -> ¬ (cycleGraph (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfA : ∀ u v, R.Adj u v -> B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C (fEmb v))
    (hNMC : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C z \/ z = fEmb v}))
    (K : Finset (Fin aR ⊕ Fin bR)) (u : Fin aR ⊕ Fin bR -> ℕ)
    (hK4 : 4 <= K.card)
    (hKc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hK3c : ∀ x y : (K : Set (Fin aR ⊕ Fin bR)), x ≠ y →
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x /\ z ≠ y}).Connected)
    (hKum : ∀ v ∈ K, u_min <= u v)
    (hKph : p2L K u < D * bipEL R K)
    (hKdg : ∀ v ∈ K, u_min < D * (K.filter (R.Adj v)).card) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∃ K' : Finset (Fin aR ⊕ Fin bR),
      K' ⊆ K /\ 3 <= K'.card ∧
      (∀ v ∈ K', (attS C (fEmb v)).card <= wStep m d (u_min / D)) ∧
      p2L K' (fun v => u v - D) < D * bipEL R K' := by
  letI : NeZero (m + d) := ⟨by omega⟩
  rcases hq_ok with hq4 | ⟨rfl, hq3⟩
  . have hu4 : 4 * D <= u_min := by
      have h1 := Nat.mul_le_mul_left D hq4; have h2 := mul_div_le u_min D; linarith only [h1, h2]
    obtain ⟨K', hK'K, hK'4, hK'w, _, _, _, hK'phi, _⟩ :=
      scCS hm hd hD hu4 hBG hKn hFE hT2 hBb hB2m C hRb hRf
        fEmb hfS hfA hfDC hNMC K u hK4 hKc hK2c hK3c hKum hKph hKdg
    refine ⟨K', hK'K, by omega, fun v hv => ?_, hK'phi⟩
    unfold wStep; rw [if_pos hq4]
    unfold wPure; rw [if_pos (by omega)]
    have hk_eq : u_min / D + 1 - 2 = u_min / D - 1 := by omega
    have hw1 := hK'w v hv; rw [hk_eq] at hw1
    exact le_min (wCSl (by omega) hd hCB hCC C (fEmb v) (hfDC v) (hNMC v)) hw1
  ·
    let L := m + 1
    let wT := (2 * L) / 5
    have hdeg_4 : ∀ v ∈ K, 4 <= (K.filter (R.Adj v)).card := fun v hv => by
      have h2 := Nat.div_lt_of_lt_mul (hKdg v hv); omega
    let E : Finset (Fin aR ⊕ Fin bR) := K.filter fun v => wT < (attS C (fEmb v)).card
    have hEK : E ⊆ K := filter_subset _ _
    have hE_indep : ∀ x ∈ E, ∀ y ∈ E, ¬ R.Adj x y := by
      intro x hx y hy hxy
      have hxK := hEK hx; have hyK := hEK hy
      have hwx_T : wT < (attS C (fEmb x)).card := (mem_filter.mp hx).2
      have hwy_T : wT < (attS C (fEmb y)).card := (mem_filter.mp hy).2
      have hwB_le : wH33 L 1 3 <= wT := by
        unfold wH33; rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        refine le_trans (min_le_right _ _) ?_; dsimp only [wT]; omega
      have hwx : wH33 L 1 3 < (attS C (fEmb x)).card := lt_of_le_of_lt hwB_le hwx_T
      have hwy : wH33 L 1 3 < (attS C (fEmb y)).card := lt_of_le_of_lt hwB_le hwy_T
      obtain ⟨e, heL, heR, _⟩ := reindex_bip_finset R hRb K
      let aK := (univ.filter fun u : Fin aR => inl u ∈ K).card
      let bK := (univ.filter fun v : Fin bR => inr v ∈ K).card
      have habK : 3 <= aK + bK := by
        have hcard : aK + bK = K.card := by
          have := Fintype.card_congr e; simp [card_sum, Fintype.card_coe] at this; exact this
        omega
      let x' := e.symm ⟨x, hxK⟩; let y' := e.symm ⟨y, hyK⟩
      have hxy' : x' ≠ y' := fun h => hxy.ne (congrArg Subtype.val (e.symm.injective h))
      let G1 : SimpleGraph (Fin aK ⊕ Fin bK) :=
        { Adj := fun u v => R.Adj (e u).val (e v).val /\ s(u, v) ≠ s(x', y')
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
          loopless := ⟨fun _ ⟨h1, _⟩ => h1.ne rfl⟩ }
      have hG1_bip : ∀ u v, G1.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft) := by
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
      have hG1xy_adj : ∀ u v, (G1 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).Adj u v ↔ R.Adj (e u).val (e v).val := by
        intro u v; simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, G1]
        constructor
        . rintro (⟨h1, _⟩ | ⟨heq, _⟩)
          . exact h1
          . rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            . simpa [x', y'] using hxy
            . simpa [x', y'] using hxy.symm
        . intro h1
          by_cases heq : s(u, v) = s(x', y')
          . exact Or.inr ⟨heq, fun h => h1.ne (congrArg (fun z => (e z).val) h)⟩
          . exact Or.inl ⟨h1, heq⟩
      have hG1xy_conn : (G1 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).Connected :=
        cOE e (fun u v h => (hG1xy_adj u v).mpr h) hKc
      have hG1xy_2conn : ∀ v : Fin aK ⊕ Fin bK,
          ((G1 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).induce {w | w ≠ v}).Connected := by
        intro v
        let ev : {w : Fin aK ⊕ Fin bK // w ≠ v} ≃ {z : (K : Set (Fin aR ⊕ Fin bR)) // z ≠ e v} :=
          { toFun := fun ⟨w, hw⟩ => ⟨e w, fun h => hw (e.injective h)⟩
            invFun := fun ⟨z, hz⟩ => ⟨e.symm z, fun h => hz (by rw [← h, e.apply_symm_apply])⟩
            left_inv := fun ⟨w, _⟩ => Subtype.ext (e.symm_apply_apply w)
            right_inv := fun ⟨z, _⟩ => Subtype.ext (e.apply_symm_apply z) }
        exact cOE ev (fun u w h => (hG1xy_adj u.val w.val).mpr h) (hK2c (e v))
      have hG1_deg : ∀ v : Fin aK ⊕ Fin bK, v ≠ x' -> v ≠ y' →
          3 + 1 <= (univ.filter fun w : Fin aK ⊕ Fin bK => G1.Adj v w).card := by
        intro v hvx hvy
        have hdv : 4 <= (K.filter (R.Adj (e v).val)).card := hdeg_4 (e v).val (e v).property
        have hcard_eq : (univ.filter fun w : Fin aK ⊕ Fin bK => G1.Adj v w).card =
            (K.filter (R.Adj (e v).val)).card := by
          refine card_bij (fun w _ => (e w).val) ?_ ?_ ?_
          . intro w hw; exact mem_filter.mpr ⟨(e w).property, (mem_filter.mp hw).2.1⟩
          . intro w1 _ w2 _ heq; exact e.injective (Subtype.ext heq)
          . intro z hz; obtain ⟨hzK, hadj⟩ := mem_filter.mp hz
            refine ⟨e.symm ⟨z, hzK⟩, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by simp⟩
            . change R.Adj (e v).val (e (e.symm ⟨z, hzK⟩)).val; simp [hadj]
            . intro hseq
              rcases Sym2.eq_iff.mp hseq with ⟨h1, _⟩ | ⟨h1, _⟩
              . exact hvx h1
              . exact hvy h1
        omega
      obtain ⟨ℓ, hℓ2, hpaths⟩ := hBG aK bK habK G1 hG1_bip x' y' hxy' hG1_notxy
        ⟨hG1xy_conn, hG1xy_2conn⟩ 3 (by omega) (fun v hvx hvy => by convert hG1_deg v hvx hvy)
      have hnot_same : ¬ (x.isLeft = y.isLeft) := by
        have hb := hRb _ _ hxy; cases x <;> cases y <;> simp at hb ⊢
      have hpathsR : ∀ j : ℕ, j < 3 →
          ∃ P : R.Walk x y, P.IsPath /\ P.length = ℓ + 2 * j ∧
            2 <= P.length /\ P.length <= (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3) := by
        intro j hj
        obtain ⟨P, hPp, hPl⟩ := hpaths j hj
        let hom : G1 →g R := ⟨fun w => (e w).val, fun h => h.1⟩
        let Q : R.Walk x y := (P.map hom).copy (by simp [hom, x']) (by simp [hom, y'])
        have hQp : Q.IsPath := by
          have h1 : (P.map hom).IsPath := by
            rw [Walk.isPath_def, Walk.support_map]
            exact hPp.support_nodup.map fun _ _ h => e.injective (Subtype.ext h)
          simpa [Q] using h1
        have hQl : Q.length = ℓ + 2 * j := by simp [Q, hPl]
        have hodd : Q.length % 2 = 1 := by
          have hpar := bip_walk_parity hRb Q
          have : ¬ (Q.length % 2 = 0) := fun h => hnot_same (hpar.mp h)
          omega
        have hle : Q.length <= 2 * m - 3 := by
          by_contra hgt
          exact hRf (Q.length / 2 + 1) (by omega) (cycle_of_path_and_edge hxy Q hQp (by omega) (by omega))
        refine ⟨Q, hQp, hQl, by omega, ?_⟩
        rw [if_neg hnot_same]; exact hle
      exact wH33_contra_of_path_family hm (le_refl 1) (le_refl 3) hKn hFE hBb hB2m C
        fEmb hfS hfA hfDC hNMC hpathsR hwx hwy
    have hE_deg1 : ∀ v ∈ K, (E.filter (R.Adj v)).card <= 1 := by
      intro v hvK
      by_contra hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (E.filter (R.Adj v)).card)
      have hxE := (mem_filter.mp hx).1; have hyE := (mem_filter.mp hy).1
      have hxv := (mem_filter.mp hx).2; have hyv := (mem_filter.mp hy).2
      have hwx : wT < (attS C (fEmb x)).card := (mem_filter.mp hxE).2
      have hwy : wT < (attS C (fEmb y)).card := (mem_filter.mp hyE).2
      have hsame : ((fEmb x).isLeft /\ (fEmb y).isLeft) \/ ((fEmb x).isRight /\ (fEmb y).isRight) := by
        have hfx := hfS x; have hfy := hfS y
        rcases hRb v x hxv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        . rcases hRb v y hyv with ⟨_, hyR⟩ | ⟨hvR, _⟩
          . right
            constructor
            . cases hx' : fEmb x with | inl _ => exfalso; have := hfx.mp (by rw [hx']; rfl); cases x <;> simp at this h2 | inr _ => rfl
            . cases hy' : fEmb y with | inl _ => exfalso; have := hfy.mp (by rw [hy']; rfl); cases y <;> simp at this hyR | inr _ => rfl
          . cases v <;> simp at h1 hvR
        . rcases hRb v y hyv with ⟨hvL, _⟩ | ⟨_, hyL⟩
          . cases v <;> simp at h1 hvL
          . exact Or.inl ⟨hfx.mpr h2, hfy.mpr hyL⟩
      have hQ_p : (Walk.cons (hfA x v hxv.symm)
          (Walk.cons (hfA v y hyv) Walk.nil)).IsPath := by
        rw [Walk.isPath_def]; simp only [Walk.support_cons, Walk.support_nil]
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
        . simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h)
          . exact hxv.ne.symm (fEmb.injective h)
          . exact hxy (fEmb.injective h)
        . simp only [List.mem_singleton]; intro h; exact hyv.ne (fEmb.injective h)
      let Sx := attS C (fEmb x); let Sy := attS C (fEmb y)
      let D := (Sx ×ˢ Sy).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      have hforb_neg3 : -(3 : ZMod L) ∉ D := by
        intro hmem; obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
        rw [mem_product] at hsr
        have hdv : (s - r).val = m - 2 := by
          rw [hsreq]; have h1 : -(3 : ZMod L) = ((m - 2 : ℕ) : ZMod L) := by
            have : (m - 2 : ℕ) + 3 = L := by omega
            have h0 : (((m - 2 : ℕ) + 3 : ℕ) : ZMod L) = 0 := by rw [this]; exact ZMod.natCast_self L
            push_cast at h0; exact (eq_neg_of_add_eq_zero_left (by linear_combination h0)).symm
          rw [h1, ZMod.val_natCast, mod_eq_of_lt (by omega)]
        exact hB2m (cWS (by omega) (le_refl 1) (by omega) (by omega) C hsame _ hQ_p rfl
          (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl; exact hfDC x; exact hfDC v; exact hfDC y)
          s hsr.1 r hsr.2 hdv)
      have hforb_pos3 : (3 : ZMod L) ∉ D := by
        intro hmem; obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
        rw [mem_product] at hsr
        have hdv : (r - s).val = m - 2 := by
          have hrs : r - s = -(s - r) := by abel
          rw [hrs, hsreq]; have h1 : -(3 : ZMod L) = ((m - 2 : ℕ) : ZMod L) := by
            have : (m - 2 : ℕ) + 3 = L := by omega
            have h0 : (((m - 2 : ℕ) + 3 : ℕ) : ZMod L) = 0 := by rw [this]; exact ZMod.natCast_self L
            push_cast at h0; exact (eq_neg_of_add_eq_zero_left (by linear_combination h0)).symm
          rw [h1, ZMod.val_natCast, mod_eq_of_lt (by omega)]
        have hQr_p : (Walk.cons (hfA y v hyv.symm)
            (Walk.cons (hfA v x hxv) Walk.nil)).IsPath := by
          rw [Walk.isPath_def]; simp only [Walk.support_cons, Walk.support_nil]
          refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
          . simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h)
            . exact hyv.ne.symm (fEmb.injective h)
            . exact hxy.symm (fEmb.injective h)
          . simp only [List.mem_singleton]; intro h; exact hxv.ne (fEmb.injective h)
        have hsame' : ((fEmb y).isLeft /\ (fEmb x).isLeft) \/ ((fEmb y).isRight /\ (fEmb x).isRight) :=
          hsame.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
        exact hB2m (cWS (by omega) (le_refl 1) (by omega) (by omega) C hsame' _ hQr_p rfl
          (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl; exact hfDC y; exact hfDC v; exact hfDC x)
          r hsr.2 s hsr.1 hdv)
      change wT < Sx.card at hwx; change wT < Sy.card at hwy
      have hSx_ne : Sx.Nonempty := card_pos.mp (by omega)
      have hSy_ne : Sy.Nonempty := card_pos.mp (by omega)
      have hSx_step : ∀ s ∈ Sx, ∀ t : ℕ, 2 <= t -> t <= 2 -> s + (t : ZMod L) ∉ Sx := fun s hs t ht1 ht2 => by
        have ht : t = 2 := (by omega); rw [ht]; exact attS_forb2 (by omega) (le_refl 1) C (fEmb x) (hfDC x) (hNMC x) s hs
      have hSy_step : ∀ s ∈ Sy, ∀ t : ℕ, 2 <= t -> t <= 2 -> s + (t : ZMod L) ∉ Sy := fun s hs t ht1 ht2 => by
        have ht : t = 2 := (by omega); rw [ht]; exact attS_forb2 (by omega) (le_refl 1) C (fEmb y) (hfDC y) (hNMC y) s hs
      have h5 := (hFE.1 L 1 (by omega) (le_refl 1) Sx Sy hSx_ne hSy_ne hSx_step hSy_step).2.2.1 rfl hforb_pos3 hforb_neg3
      dsimp only [wT, L] at hwx hwy; omega
    have hKs3 : 3 <= (K \ E).card := by
      obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < K.card)
      have hd0 := hdeg_4 v0 hv0
      by_cases hv0E : v0 ∈ E
      . have hsub : K.filter (R.Adj v0) ⊆ K \ E := fun z hz => by
          obtain ⟨hzK, hadj⟩ := mem_filter.mp hz
          exact mem_sdiff.mpr ⟨hzK, fun hzE => hE_indep v0 hv0E z hzE hadj⟩
        have := card_le_card hsub; omega
      . have hsub : (K.filter (R.Adj v0)) \ (E.filter (R.Adj v0)) ⊆ K \ E := fun z hz => by
          obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
          obtain ⟨hzK, hadj⟩ := mem_filter.mp h1
          exact mem_sdiff.mpr ⟨hzK, fun hzE => h2 (mem_filter.mpr ⟨hzE, hadj⟩)⟩
        have h1 := hE_deg1 v0 hv0
        have h2 : (K.filter (R.Adj v0)).card <= ((K.filter (R.Adj v0)) \ (E.filter (R.Adj v0))).card + (E.filter (R.Adj v0)).card :=
          le_trans (card_le_card fun z hz => by by_cases h : z ∈ E.filter (R.Adj v0) <;> simp [hz, h]) (card_union_le _ _)
        have h3 := card_le_card hsub; omega
    have hphi' := hT2.2 D aR bR u_min hD (by omega) R hRb u K E hEK hKs3 hKum hE_deg1 hKph
    refine ⟨K \ E, sdiff_subset, hKs3, ?_, hphi'⟩
    intro v hv
    have hvK := (mem_sdiff.mp hv).1; have hvE := (mem_sdiff.mp hv).2
    have hle_T : (attS C (fEmb v)).card <= wT := by
      by_contra hlt; exact hvE (mem_filter.mpr ⟨hvK, Nat.lt_of_not_ge hlt⟩)
    unfold wStep; rw [if_neg (by omega), if_pos ⟨rfl, hq3⟩]
    exact le_min (wCSl (by omega) (le_refl 1) hCB hCC C (fEmb v) (hfDC v) (hNMC v)) hle_T
private lemma phi2_avg_le {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (hS : 2 <= S.card)
    (u : Fin a ⊕ Fin b -> ℕ) :
    S.card * p2L S u <= (S.card - 2) * ∑ v ∈ S, u v := by
  unfold p2L
  set M := (S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0
  have hleM : ∀ p ∈ S.offDiag, u p.1 + u p.2 <= M := by
    intro p hp
    have hmem : u p.1 + u p.2 ∈ S.offDiag.image (fun p => u p.1 + u p.2) :=
      mem_image_of_mem _ hp
    have hne : (S.offDiag.image (fun p => u p.1 + u p.2)).Nonempty := ⟨_, hmem⟩
    obtain ⟨m0, hm0⟩ := max_of_nonempty hne
    have hM_eq : M = m0 := by dsimp only [M]; rw [hm0]; rfl
    rw [hM_eq]; exact le_max_of_eq hmem hm0
  have hsum_le : ∑ p ∈ S.offDiag, (u p.1 + u p.2) <= S.offDiag.card * M := by
    calc ∑ p ∈ S.offDiag, (u p.1 + u p.2)
        <= ∑ _ ∈ S.offDiag, M := sum_le_sum hleM
      _ = S.offDiag.card * M := by rw [sum_const, smul_eq_mul]
  have hoff_card : S.offDiag.card = S.card * (S.card - 1) := by
    rw [offDiag_card]; cases h : S.card with
    | zero => omega
    | succ n => simp [Nat.mul_succ]
  have hsum_off : ∑ p ∈ S.offDiag, (u p.1 + u p.2) = 2 * (S.card - 1) * ∑ v ∈ S, u v := by
    rw [sum_add_distrib]
    have h1 : ∑ p ∈ S.offDiag, u p.1 = (S.card - 1) * ∑ v ∈ S, u v := by
      have hpair : ∑ p ∈ S ×ˢ S, u p.1 = S.card * ∑ v ∈ S, u v := by
        rw [sum_product]; dsimp only; simp_rw [sum_const, smul_eq_mul]; rw [← mul_sum]
      have hdiag : ∑ p ∈ S.diag, u p.1 = ∑ v ∈ S, u v := by
        rw [sum_diag]
      have hdj_od : Disjoint S.offDiag S.diag :=
        Finset.disjoint_left.mpr fun p hp1 hp2 => (mem_offDiag.mp hp1).2.2 (mem_diag.mp hp2).2
      have hdu : S.offDiag ∪ S.diag = S ×ˢ S := by ext ⟨a, b⟩; by_cases h : a = b <;> simp [h]
      have hsplit : ∑ p ∈ S ×ˢ S, u p.1 = (∑ p ∈ S.offDiag, u p.1) + ∑ p ∈ S.diag, u p.1 := by
        rw [← sum_union hdj_od, hdu]
      rw [hpair, hdiag] at hsplit
      have : S.card * ∑ v ∈ S, u v = (S.card - 1) * ∑ v ∈ S, u v + ∑ v ∈ S, u v := by
        cases h : S.card with
        | zero => omega
        | succ n => simp [Nat.succ_mul]
      omega
    have h2 : ∑ p ∈ S.offDiag, u p.2 = (S.card - 1) * ∑ v ∈ S, u v := by
      have hpair : ∑ p ∈ S ×ˢ S, u p.2 = S.card * ∑ v ∈ S, u v := by
        rw [sum_product]; dsimp only; rw [sum_const, smul_eq_mul]
      have hdiag : ∑ p ∈ S.diag, u p.2 = ∑ v ∈ S, u v := by
        rw [sum_diag]
      have hdj_od : Disjoint S.offDiag S.diag :=
        Finset.disjoint_left.mpr fun p hp1 hp2 => (mem_offDiag.mp hp1).2.2 (mem_diag.mp hp2).2
      have hdu : S.offDiag ∪ S.diag = S ×ˢ S := by ext ⟨a, b⟩; by_cases h : a = b <;> simp [h]
      have hsplit : ∑ p ∈ S ×ˢ S, u p.2 = (∑ p ∈ S.offDiag, u p.2) + ∑ p ∈ S.diag, u p.2 := by
        rw [← sum_union hdj_od, hdu]
      rw [hpair, hdiag] at hsplit
      have : S.card * ∑ v ∈ S, u v = (S.card - 1) * ∑ v ∈ S, u v + ∑ v ∈ S, u v := by
        cases h : S.card with
        | zero => omega
        | succ n => simp [Nat.succ_mul]
      omega
    rw [h1, h2]; ring
  rw [hoff_card, hsum_off] at hsum_le
  have h2sum : 2 * ∑ v ∈ S, u v <= S.card * M := by
    have hpos : 0 < S.card - 1 := by omega
    have hmul : (S.card - 1) * (2 * ∑ v ∈ S, u v) <= (S.card - 1) * (S.card * M) := by
      linarith only [hsum_le]
    exact Nat.le_of_mul_le_mul_left hmul hpos
  rw [Nat.mul_sub_left_distrib]
  have hsub : S.card * ∑ v ∈ S, u v - 2 * ∑ v ∈ S, u v = (S.card - 2) * ∑ v ∈ S, u v := by
    rw [Nat.sub_mul]
  exact le_trans (Nat.sub_le_sub_left h2sum _) (le_of_eq hsub)
private lemma p2AC {aR bR D lam C w_cap eP J E_rem : ℕ}
    (hab : 3 <= aR + bR) (hlam_ge : (aR + bR) * D <= (aR + bR - 2) * lam)
    (hC_ge : lam * w_cap <= C)
    (R : SimpleGraph (Fin aR ⊕ Fin bR)) (w : Fin aR ⊕ Fin bR -> ℕ)
    (hsum_w : ∑ v : Fin aR ⊕ Fin bR, w v <= (∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap) + eP)
    (hE_rem : E_rem <= bipEL R univ + ∑ v : Fin aR ⊕ Fin bR, w v)
    (hJ : bipEL R univ <= J)
    (hC_lt : (aR + bR - 2) * (aR + bR) * C + ((aR + bR - 2) * lam - (aR + bR) * D) * J +
      (aR + bR - 2) * lam * eP < (aR + bR - 2) * lam * E_rem) :
    p2L (univ : Finset (Fin aR ⊕ Fin bR)) (fun v => C - lam * min (w v) w_cap) <
      D * bipEL R univ := by
  set N := aR + bR
  have hN_eq : (univ : Finset (Fin aR ⊕ Fin bR)).card = N := by simp [N]
  have havg := phi2_avg_le (univ : Finset (Fin aR ⊕ Fin bR)) (by rw [hN_eq]; omega)
    (fun v => C - lam * min (w v) w_cap)
  rw [hN_eq] at havg
  have hsum_u : (∑ v : Fin aR ⊕ Fin bR, (C - lam * min (w v) w_cap)) +
      lam * ∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap = N * C := by
    rw [mul_sum, ← sum_add_distrib]
    have hpt : ∀ v : Fin aR ⊕ Fin bR, (C - lam * min (w v) w_cap) + lam * min (w v) w_cap = C := fun v =>
      Nat.sub_add_cancel (le_trans (Nat.mul_le_mul_left lam (min_le_right _ _)) hC_ge)
    simp only [hpt, sum_const, hN_eq, smul_eq_mul]
  have h1 : (N - 2) * (∑ v : Fin aR ⊕ Fin bR, (C - lam * min (w v) w_cap)) +
      (N - 2) * lam * ∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap = (N - 2) * N * C := by
    have := congrArg (fun x => (N - 2) * x) hsum_u
    linarith only [this]
  have h2 : (N - 2) * lam * E_rem <= (N - 2) * lam * bipEL R univ +
      (N - 2) * lam * ∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap + (N - 2) * lam * eP := by
    have hle : E_rem <= bipEL R univ + (∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap) + eP := by
      linarith only [hE_rem, hsum_w]
    have := Nat.mul_le_mul_left ((N - 2) * lam) hle
    linarith only [this]
  have h3 : ((N - 2) * lam - N * D) * bipEL R univ ≤
      ((N - 2) * lam - N * D) * J := Nat.mul_le_mul_left _ hJ
  have h4 : ((N - 2) * lam - N * D) * bipEL R univ + N * D * bipEL R univ =
      (N - 2) * lam * bipEL R univ := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hlam_ge]
  have hlt_N : N * p2L (univ : Finset (Fin aR ⊕ Fin bR)) (fun v => C - lam * min (w v) w_cap) <
      N * (D * bipEL R univ) := by
    linarith only [havg, h1, h2, h3, h4, hC_lt]
  exact Nat.lt_of_mul_lt_mul_left hlt_N
private lemma a3C {a b a_max : ℕ} (ha2 : 2 <= a_max)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (K : Finset (Fin a ⊕ Fin b)) (hKne : K.Nonempty)
    (hKL : (K.filter (fun v => v.isLeft)).card <= a_max)
    (hdeg : ∀ v ∈ K, (a_max + 4) / 2 <= (K.filter (G.Adj v)).card) :
    4 <= K.card ∧
      (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
      (∀ x : (K : Set (Fin a ⊕ Fin b)),
        ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) := by
  set t := (a_max + 4) / 2
  have ht3 : 3 <= t := by omega
  have h2t : a_max + 3 <= 2 * t := by omega
  have hside_ge : 3 <= (K.filter (fun v => v.isLeft)).card /\ 3 <= (K.filter (fun v => v.isRight)).card := by
    obtain ⟨v0, hv0⟩ := hKne
    have hd0 : 3 <= (K.filter (G.Adj v0)).card := le_trans ht3 (hdeg v0 hv0)
    obtain ⟨w0, hw0⟩ := card_pos.mp (by omega : 0 < (K.filter (G.Adj v0)).card)
    have hw0K := (mem_filter.mp hw0).1; have hvw0 := (mem_filter.mp hw0).2
    have hdw : 3 <= (K.filter (G.Adj w0)).card := le_trans ht3 (hdeg w0 hw0K)
    rcases hbip v0 w0 hvw0 with ⟨hvL, hwR⟩ | ⟨hvR, hwL⟩
    . refine ⟨le_trans hdw (card_le_card fun z hz => mem_filter.mpr
        ⟨(mem_filter.mp hz).1, by rcases hbip w0 z (mem_filter.mp hz).2 with ⟨h, _⟩ | ⟨_, h⟩; cases w0 <;> simp at hwR h; exact h⟩),
        le_trans hd0 (card_le_card fun z hz => mem_filter.mpr
        ⟨(mem_filter.mp hz).1, by rcases hbip v0 z (mem_filter.mp hz).2 with ⟨_, h⟩ | ⟨h, _⟩; exact h; cases v0 <;> simp at hvL h⟩)⟩
    . refine ⟨le_trans hd0 (card_le_card fun z hz => mem_filter.mpr
        ⟨(mem_filter.mp hz).1, by rcases hbip v0 z (mem_filter.mp hz).2 with ⟨h, _⟩ | ⟨_, h⟩; cases v0 <;> simp at hvR h; exact h⟩),
        le_trans hdw (card_le_card fun z hz => mem_filter.mpr
        ⟨(mem_filter.mp hz).1, by rcases hbip w0 z (mem_filter.mp hz).2 with ⟨_, h⟩ | ⟨h, _⟩; exact h; cases w0 <;> simp at hwL h⟩)⟩
  have hK4 : 4 <= K.card := by
    have hsum : K.card = (K.filter (fun v => v.isLeft)).card + (K.filter (fun v => v.isRight)).card := by
      rw [← card_union_of_disjoint]
      . congr 1; ext v; cases v <;> simp
      . rw [Finset.disjoint_left]; intro v h1 h2; cases v <;> simp at h1 h2
    omega
  have hconn_sdiff : ∀ S : Finset (Fin a ⊕ Fin b), S ⊆ K -> S.card <= 1 →
      (G.induce ((K \ S : Finset _) : Set (Fin a ⊕ Fin b))).Connected := by
    intro S hSK hS1
    set K' := K \ S
    set SL := (S.filter (fun v => v.isLeft)).card
    set SR := (S.filter (fun v => v.isRight)).card
    have hS_split : S.card = SL + SR := by
      rw [← card_union_of_disjoint]
      . congr 1; ext v; cases v <;> simp
      . rw [Finset.disjoint_left]; intro v h1 h2; cases v <;> simp at h1 h2
    have hK'L_le : (K'.filter (fun v => v.isLeft)).card <= a_max - SL := by
      have hdj : Disjoint (K'.filter (fun v => v.isLeft)) (S.filter (fun v => v.isLeft)) := by
        rw [Finset.disjoint_left]; intro v h1 h2; simp only [mem_filter, K', mem_sdiff] at h1 h2; exact h1.1.2 h2.1
      have hsub2 : (K'.filter (fun v => v.isLeft)) ∪ (S.filter (fun v => v.isLeft)) ⊆ K.filter (fun v => v.isLeft) := by
        intro v hv; simp only [mem_union, mem_filter, K', mem_sdiff] at hv ⊢
        rcases hv with ⟨⟨h, _⟩, hl⟩ | ⟨h, hl⟩
        . exact ⟨h, hl⟩
        . exact ⟨hSK h, hl⟩
      have hc := card_le_card hsub2
      rw [card_union_of_disjoint hdj] at hc; omega
    have hK'R_ne : (K'.filter (fun v => v.isRight)).Nonempty := by
      have hsub : (K.filter (fun v => v.isRight)) \ (S.filter (fun v => v.isRight)) ⊆ K'.filter (fun v => v.isRight) := by
        intro v hv; simp only [mem_sdiff, mem_filter, K'] at hv ⊢; exact ⟨⟨hv.1.1, fun h => hv.2 ⟨h, hv.1.2⟩⟩, hv.1.2⟩
      have hc : (K.filter (fun v => v.isRight)).card - SR <= (K'.filter (fun v => v.isRight)).card := by
        have h2 : (K.filter (fun v => v.isRight)).card <= ((K.filter (fun v => v.isRight)) \ (S.filter (fun v => v.isRight))).card + (S.filter (fun v => v.isRight)).card :=
          le_trans (card_le_card fun z hz => by by_cases h : z ∈ S.filter (fun v => v.isRight) <;> simp [hz, h]) (card_union_le _ _)
        have hle := card_le_card hsub; omega
      exact card_pos.mp (by omega)
    have hdeg_L : ∀ v ∈ K', v.isLeft -> 1 <= (K'.filter (G.Adj v)).card := by
      intro v hv hvL; have hvK := (mem_sdiff.mp hv).1
      have hsub : K.filter (G.Adj v) ⊆ K'.filter (G.Adj v) ∪ S.filter (fun v => v.isRight) := by
        intro w hw; simp only [mem_union, mem_filter, K', mem_sdiff] at hw ⊢
        by_cases hwS : w ∈ S
        . right; refine ⟨hwS, ?_⟩; rcases hbip v w hw.2 with ⟨_, h⟩ | ⟨h, _⟩; exact h; cases v <;> simp at hvL h
        . left; exact ⟨⟨hw.1, hwS⟩, hw.2⟩
      have hc := le_trans (card_le_card hsub) (card_union_le _ _)
      have := hdeg v hvK; omega
    have hdeg_R : ∀ v ∈ K', v.isRight -> t - SL <= (K'.filter (G.Adj v)).card := by
      intro v hv hvR; have hvK := (mem_sdiff.mp hv).1
      have hsub : K.filter (G.Adj v) ⊆ K'.filter (G.Adj v) ∪ S.filter (fun v => v.isLeft) := by
        intro w hw; simp only [mem_union, mem_filter, K', mem_sdiff] at hw ⊢
        by_cases hwS : w ∈ S
        . right; refine ⟨hwS, ?_⟩; rcases hbip v w hw.2 with ⟨h, _⟩ | ⟨_, h⟩; cases v <;> simp at hvR h; exact h
        . left; exact ⟨⟨hw.1, hwS⟩, hw.2⟩
      have hc := le_trans (card_le_card hsub) (card_union_le _ _)
      have := hdeg v hvK; omega
    have hR_reach : ∀ r1 r2 : (K' : Set (Fin a ⊕ Fin b)), r1.val.isRight -> r2.val.isRight →
        (G.induce (K' : Set (Fin a ⊕ Fin b))).Reachable r1 r2 := by
      intro r1 r2 hr1 hr2
      let N1 := K'.filter (G.Adj r1.val); let N2 := K'.filter (G.Adj r2.val)
      have hN1_sub : N1 ⊆ K'.filter (fun v => v.isLeft) := fun w hw => mem_filter.mpr
        ⟨(mem_filter.mp hw).1, by rcases hbip r1.val w (mem_filter.mp hw).2 with ⟨h, _⟩ | ⟨_, h⟩; cases hr1_eq : r1.val <;> simp [hr1_eq] at hr1 h; exact h⟩
      have hN2_sub : N2 ⊆ K'.filter (fun v => v.isLeft) := fun w hw => mem_filter.mpr
        ⟨(mem_filter.mp hw).1, by rcases hbip r2.val w (mem_filter.mp hw).2 with ⟨h, _⟩ | ⟨_, h⟩; cases hr2_eq : r2.val <;> simp [hr2_eq] at hr2 h; exact h⟩
      have hN1_c : t - SL <= N1.card := hdeg_R r1.val r1.property hr1
      have hN2_c : t - SL <= N2.card := hdeg_R r2.val r2.property hr2
      have hne_inter : (N1 ∩ N2).Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
        have hdj : Disjoint N1 N2 := Finset.disjoint_iff_inter_eq_empty.mpr hemp
        have hc := card_le_card (union_subset hN1_sub hN2_sub)
        rw [card_union_of_disjoint hdj] at hc; omega
      obtain ⟨w, hw⟩ := hne_inter
      have hw1 := mem_filter.mp (mem_inter.mp hw).1
      have hw2 := mem_filter.mp (mem_inter.mp hw).2
      let w' : (K' : Set (Fin a ⊕ Fin b)) := ⟨w, hw1.1⟩
      have ha1 : (G.induce (K' : Set (Fin a ⊕ Fin b))).Adj r1 w' := hw1.2
      have ha2 : (G.induce (K' : Set (Fin a ⊕ Fin b))).Adj w' r2 := hw2.2.symm
      exact ha1.reachable.trans ha2.reachable
    have htoR : ∀ u : (K' : Set (Fin a ⊕ Fin b)), ∃ r : (K' : Set (Fin a ⊕ Fin b)),
        r.val.isRight /\ (G.induce (K' : Set (Fin a ⊕ Fin b))).Reachable u r := by
      intro u
      cases hu : u.val with
      | inr y => exact ⟨u, by simp [hu], SimpleGraph.Reachable.refl u⟩
      | inl x =>
        have hpos : 0 < (K'.filter (G.Adj u.val)).card := by
          have := hdeg_L u.val u.property (by simp [hu]); omega
        obtain ⟨r, hr⟩ := card_pos.mp hpos
        have hrK := (mem_filter.mp hr).1; have hur := (mem_filter.mp hr).2
        have hrR : r.isRight := by rcases hbip u.val r hur with ⟨_, h⟩ | ⟨h, _⟩; exact h; simp [hu] at h
        exact ⟨⟨r, hrK⟩, hrR, SimpleGraph.Adj.reachable hur⟩
    obtain ⟨r0, hr0⟩ := hK'R_ne
    haveI : Nonempty (K' : Set (Fin a ⊕ Fin b)) := ⟨⟨r0, (mem_filter.mp hr0).1⟩⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    obtain ⟨ru, hruR, hru⟩ := htoR u; obtain ⟨rv, hrvR, hrv⟩ := htoR v
    exact hru.trans ((hR_reach ru rv hruR hrvR).trans hrv.symm)
  refine ⟨hK4, ?_, ?_⟩
  . have h0 := hconn_sdiff ∅ (Finset.empty_subset K) (by simp)
    have heq : ((K \ ∅ : Finset _) : Set (Fin a ⊕ Fin b)) = (K : Set (Fin a ⊕ Fin b)) := by simp
    exact heq ▸ h0
  . intro x
    have h1 := hconn_sdiff {x.val} (Finset.singleton_subset_iff.mpr x.property) (by simp)
    let e : ((K \ {x.val} : Finset _) : Set (Fin a ⊕ Fin b)) ≃ {z : (K : Set (Fin a ⊕ Fin b)) // z ≠ x} :=
      { toFun := fun z => ⟨⟨z.val, (mem_sdiff.mp z.property).1⟩, fun h =>
          (mem_sdiff.mp z.property).2 (mem_singleton.mpr (congrArg Subtype.val h))⟩
        invFun := fun z => ⟨z.val.val, mem_sdiff.mpr ⟨z.val.property,
          Finset.notMem_singleton.mpr (fun h => z.property (Subtype.ext h))⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
    exact cOE e.symm (fun _ _ h => h) h1
private lemma a3M {a b a_max : ℕ} (ha2 : 2 <= a_max)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (K : Finset (Fin a ⊕ Fin b)) (hKne : K.Nonempty)
    (hmin : (K.filter (fun v => v.isLeft)).card <= a_max \/ (K.filter (fun v => v.isRight)).card <= a_max)
    (hdeg : ∀ v ∈ K, (a_max + 4) / 2 <= (K.filter (G.Adj v)).card) :
    4 <= K.card ∧
      (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
      (∀ x : (K : Set (Fin a ⊕ Fin b)),
        ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) := by
  rcases hmin with hL | hR
  . exact a3C ha2 G hbip K hKne hL hdeg
  . let Ks : Finset (Fin b ⊕ Fin a) := K.image Sum.swap
    have hKs_ne : Ks.Nonempty := hKne.image Sum.swap
    have hKsL : (Ks.filter (fun v => v.isLeft)).card <= a_max := by
      have hEq : (Ks.filter (fun v => v.isLeft)).card = (K.filter (fun v => v.isRight)).card := by
        refine card_bij (fun v _ => v.swap) ?_ ?_ ?_
        . intro v hv; obtain ⟨hvKs, hvL⟩ := mem_filter.mp hv
          obtain ⟨u, huK, rfl⟩ := mem_image.mp hvKs
          exact mem_filter.mpr ⟨by simpa using huK, by cases u <;> simp at hvL ⊢⟩
        . intro v1 _ v2 _ h; have h' := congrArg Sum.swap h; simpa using h'
        . intro u hu; obtain ⟨huK, huR⟩ := mem_filter.mp hu
          exact ⟨u.swap, mem_filter.mpr ⟨mem_image_of_mem _ huK, by cases u <;> simp at huR ⊢⟩, by simp⟩
      omega
    have hKs_deg : ∀ v ∈ Ks, (a_max + 4) / 2 <= (Ks.filter ((swapG G).Adj v)).card := by
      intro v hv; obtain ⟨u, huK, rfl⟩ := mem_image.mp hv
      have hEq : (Ks.filter ((swapG G).Adj u.swap)).card = (K.filter (G.Adj u)).card := by
        refine card_bij (fun w _ => w.swap) ?_ ?_ ?_
        . intro w hw; obtain ⟨hwKs, hadj⟩ := mem_filter.mp hw
          obtain ⟨z, hzK, rfl⟩ := mem_image.mp hwKs
          exact mem_filter.mpr ⟨by simpa using hzK, by simpa [swapG] using hadj⟩
        . intro w1 _ w2 _ h; have h' := congrArg Sum.swap h; simpa using h'
        . intro z hz; obtain ⟨hzK, hadj⟩ := mem_filter.mp hz
          exact ⟨z.swap, mem_filter.mpr ⟨mem_image_of_mem _ hzK, by simpa [swapG] using hadj⟩, by simp⟩
      rw [hEq]; exact hdeg u huK
    obtain ⟨h4, hc, h2c⟩ := a3C ha2 (swapG G) (swapG_bip hbip) Ks hKs_ne hKsL hKs_deg
    have hcard_eq : Ks.card = K.card := card_image_of_injective K (fun a b h => by have h' := congrArg Sum.swap h; simpa using h')
    let es : (Ks : Set (Fin b ⊕ Fin a)) ≃ (K : Set (Fin a ⊕ Fin b)) :=
      { toFun := fun z => ⟨z.val.swap, by obtain ⟨u, huK, hu⟩ := mem_image.mp z.property; simpa [← hu] using huK⟩
        invFun := fun z => ⟨z.val.swap, mem_image_of_mem _ z.property⟩
        left_inv := fun z => Subtype.ext (Sum.swap_swap z.val)
        right_inv := fun z => Subtype.ext (Sum.swap_swap z.val) }
    refine ⟨by omega, cOE es.symm (fun _ _ h => by simpa [swapG, es] using h) hc, fun x => ?_⟩
    let ex : {z : (Ks : Set (Fin b ⊕ Fin a)) // z ≠ es.symm x} ≃ {z : (K : Set (Fin a ⊕ Fin b)) // z ≠ x} :=
      { toFun := fun z => ⟨es z.val, fun h => z.property (es.injective (by rw [h, es.apply_symm_apply]))⟩
        invFun := fun z => ⟨es.symm z.val, fun h => z.property (es.symm.injective h)⟩
        left_inv := fun z => Subtype.ext (es.symm_apply_apply z.val)
        right_inv := fun z => Subtype.ext (es.apply_symm_apply z.val) }
    exact cOE ex.symm (fun _ _ h => by simpa [swapG, ex, es] using h) (h2c (es.symm x))
private def eBC (s d : ℕ) : ℕ :=
  if s <= 2 * d then (s / 2) * ((s + 1) / 2) else d * (s - d)
private lemma bEL {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hb : ∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (S : Finset (Fin a ⊕ Fin b)) (v : Fin a ⊕ Fin b) (hv : v ∈ S) :
    bipEL G S <= bipEL G (S.erase v) + (S.filter (G.Adj v)).card := by
  unfold bipEL
  let E := univ.filter fun p : Fin a × Fin b =>
    inl p.1 ∈ S /\ inr p.2 ∈ S /\ G.Adj (inl p.1) (inr p.2)
  let E1 := univ.filter fun p : Fin a × Fin b =>
    inl p.1 ∈ S.erase v /\ inr p.2 ∈ S.erase v /\ G.Adj (inl p.1) (inr p.2)
  let E2 := univ.filter fun p : Fin a × Fin b =>
    (inl p.1 = v \/ inr p.2 = v) /\ inl p.1 ∈ S /\ inr p.2 ∈ S /\ G.Adj (inl p.1) (inr p.2)
  have hsub : E ⊆ E1 ∪ E2 := by
    intro p hp; simp only [E, E1, E2, mem_union, mem_filter, mem_univ, true_and, mem_erase] at hp ⊢
    by_cases h1 : inl p.1 = v \/ inr p.2 = v
    . exact Or.inr ⟨h1, hp⟩
    . push_neg at h1; exact Or.inl ⟨⟨h1.1, hp.1⟩, ⟨h1.2, hp.2.1⟩, hp.2.2⟩
  have hE2_le : E2.card <= (S.filter (G.Adj v)).card := by
    cases v with
    | inl x =>
      refine card_le_card_of_injOn (fun p => inr p.2) ?_ ?_
      . intro p hp; simp only [E2, mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
        rcases hp.1 with h1 | h2
        . have hx : p.1 = x := Sum.inl.inj h1; exact ⟨hp.2.2.1, hx ▸ hp.2.2.2⟩
        . exact absurd h2 (by simp)
      . intro p1 hp1 p2 hp2 heq
        have h1 := (mem_filter.mp hp1).2.1; have h2 := (mem_filter.mp hp2).2.1
        rcases h1 with h1 | h1; swap; · exact absurd h1 (by simp)
        rcases h2 with h2 | h2; swap; · exact absurd h2 (by simp)
        exact Prod.ext (Sum.inl.inj (h1.trans h2.symm)) (Sum.inr.inj heq)
    | inr y =>
      refine card_le_card_of_injOn (fun p => inl p.1) ?_ ?_
      . intro p hp; simp only [E2, mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
        rcases hp.1 with h1 | h2
        . exact absurd h1 (by simp)
        . have hy : p.2 = y := Sum.inr.inj h2; exact ⟨hp.2.1, (hy ▸ hp.2.2.2).symm⟩
      . intro p1 hp1 p2 hp2 heq
        have h1 := (mem_filter.mp hp1).2.1; have h2 := (mem_filter.mp hp2).2.1
        rcases h1 with h1 | h1; · exact absurd h1 (by simp)
        rcases h2 with h2 | h2; · exact absurd h2 (by simp)
        exact Prod.ext (Sum.inl.inj heq) (Sum.inr.inj (h1.trans h2.symm))
  exact le_trans (card_le_card hsub) (le_trans (card_union_le E1 E2) (Nat.add_le_add_left hE2_le _))
private lemma bHS {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (S : Finset (Fin a ⊕ Fin b)) :
    bipEL G S <= (S.card / 2) * ((S.card + 1) / 2) := by
  have h1 := bipEL_le_sides G S
  have h2 := cSS S
  set sL := (univ.filter fun x : Fin a => inl x ∈ S).card
  set sR := (univ.filter fun y : Fin b => inr y ∈ S).card
  have hsq : sL * sR <= ((sL + sR) / 2) * ((sL + sR + 1) / 2) := by
    have hm := Nat.div_add_mod (sL + sR) 2
    have hlt := mod_lt (sL + sR) (by decide : 0 < 2)
    set q := (sL + sR) / 2; set r := (sL + sR) % 2
    have hsr : sL + sR = 2 * q + r := by omega
    have hr : r = 0 \/ r = 1 := by omega
    rcases hr with hr0 | hr1
    . have hq1 : (sL + sR + 1) / 2 = q := by omega
      change sL * sR <= q * ((sL + sR + 1) / 2); rw [hq1]
      have hsrZ : (sL : ℤ) + sR = 2 * q := by omega
      zify; nlinarith only [hsrZ, sq_nonneg ((sL : ℤ) - q)]
    . have hq1 : (sL + sR + 1) / 2 = q + 1 := by omega
      change sL * sR <= q * ((sL + sR + 1) / 2); rw [hq1]
      have hsrZ : (sL : ℤ) + sR = 2 * q + 1 := by omega
      zify
      by_cases hle : (sL : ℤ) <= q
      . nlinarith only [hsrZ, hle]
      . have hge : (q : ℤ) + 1 <= sL := by omega
        nlinarith only [hsrZ, hge]
  rw [h2]; exact le_trans h1 hsq
private lemma bipEdges_le_eBC_of_side {a b d : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b))
    (hmin : (univ.filter fun x : Fin a => inl x ∈ S).card <= d ∨
            (univ.filter fun y : Fin b => inr y ∈ S).card <= d) :
    bipEL G S <= eBC S.card d := by
  unfold eBC
  by_cases hle : S.card <= 2 * d
  . rw [if_pos hle]; exact bHS G S
  . rw [if_neg hle]
    have h1 := bipEL_le_sides G S
    have h2 := cSS S
    set sL := (univ.filter fun x : Fin a => inl x ∈ S).card
    set sR := (univ.filter fun y : Fin b => inr y ∈ S).card
    change bipEL G S <= sL * sR at h1
    rcases hmin with hL | hR
    . have hquad : sL * (S.card - sL) <= d * (S.card - d) := by
        zify [show sL <= S.card by omega, show d <= S.card by omega]; nlinarith
      have hsr : sR = S.card - sL := by omega
      rw [hsr] at h1; exact le_trans h1 hquad
    . have hquad : sR * (S.card - sR) <= d * (S.card - d) := by
        zify [show sR <= S.card by omega, show d <= S.card by omega]; nlinarith
      have hsl : sL = S.card - sR := by omega
      rw [hsl, mul_comm] at h1; exact le_trans h1 hquad
private noncomputable def peelT {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (t : ℕ) :
    Finset (Fin a ⊕ Fin b) -> Finset (Fin a ⊕ Fin b) :=
  fun S =>
    if h : ∃ v ∈ S, (S.filter (G.Adj v)).card < t then
      let v := choose h
      have _hlt : (S.erase v).card < S.card := card_erase_lt_of_mem (choose_spec h).1
      peelT G t (S.erase v)
    else S
termination_by S => S.card
private lemma pTS {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hb : ∀ u v, G.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (t : ℕ) (S : Finset (Fin a ⊕ Fin b)) :
    peelT G t S ⊆ S ∧
    (∀ v ∈ peelT G t S, t <= ((peelT G t S).filter (G.Adj v)).card) ∧
    bipEL G S <= bipEL G (peelT G t S) + (t - 1) * (S.card - (peelT G t S).card) ∧
    (peelT G t S = ∅ -> bipEL G S <= eBC S.card (t - 1)) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    unfold peelT
    split_ifs with h
    . rw [← hn]
      set v := choose h
      have hvS : v ∈ S := (choose_spec h).1
      have hdv : (S.filter (G.Adj v)).card < t := (choose_spec h).2
      have her_lt : (S.erase v).card < n := by rw [← hn]; exact card_erase_lt_of_mem hvS
      have her_card : (S.erase v).card + 1 = S.card := card_erase_add_one hvS
      obtain ⟨hsub, hdeg, hedge, hemp⟩ := ih (S.erase v).card her_lt (S.erase v) rfl
      have hsub' : peelT G t (S.erase v) ⊆ S := Subset.trans hsub (erase_subset v S)
      have hcard_le : (peelT G t (S.erase v)).card <= (S.erase v).card := card_le_card hsub
      have hstep := bEL G hb S v hvS
      refine ⟨hsub', hdeg, ?_, ?_⟩
      . have hdiff : S.card - (peelT G t (S.erase v)).card = ((S.erase v).card - (peelT G t (S.erase v)).card) + 1 := by omega
        have hdv' : (S.filter (G.Adj v)).card <= t - 1 := by omega
        rw [hdiff, Nat.mul_add, mul_one]; dsimp only [v] at hstep hedge hdv' ⊢; linarith only [hstep, hedge, hdv']
      . intro h0
        by_cases hle : S.card <= 2 * (t - 1)
        . unfold eBC; rw [if_pos hle]; exact bHS G S
        . have h1 := hemp h0
          unfold eBC at h1 ⊢
          rw [if_neg hle]
          by_cases hle' : (S.erase v).card <= 2 * (t - 1)
          . rw [if_pos hle'] at h1
            have heq : (S.erase v).card = 2 * (t - 1) := by omega
            rw [heq] at h1
            have hhalf : (2 * (t - 1)) / 2 * ((2 * (t - 1) + 1) / 2) = (t - 1) * (t - 1) := by
              have a1 : (2 * (t - 1)) / 2 = t - 1 := by omega
              have a2 : (2 * (t - 1) + 1) / 2 = t - 1 := by omega
              rw [a1, a2]
            rw [hhalf] at h1
            have hS_eq : S.card - (t - 1) = (t - 1) + 1 := by omega
            rw [hS_eq, Nat.mul_add, mul_one]; omega
          . rw [if_neg hle'] at h1
            have hS_eq : S.card - (t - 1) = ((S.erase v).card - (t - 1)) + 1 := by omega
            rw [hS_eq, Nat.mul_add, mul_one]; omega
    . rw [← hn]; push_neg at h
      refine ⟨Subset.refl S, h, by simp, fun h0 => ?_⟩
      rw [h0]; simp [bipEL, eBC]
private lemma dCM (f : ℕ -> ℤ)
    (hconv : ∀ k : ℕ, f (k + 1) - f k <= f (k + 2) - f (k + 1)) :
    ∀ lo hi s : ℕ, lo <= s -> s <= hi -> f s <= max (f lo) (f hi) := by
  intro lo hi
  have hdiff_mono : ∀ a b : ℕ, a <= b -> f (a + 1) - f a <= f (b + 1) - f b := by
    intro a b hab
    induction b with
    | zero => have : a = 0 := (by omega); rw [this]
    | succ b ih =>
      by_cases h : a <= b
      . exact le_trans (ih h) (hconv b)
      . have : a = b + 1 := (by omega); rw [this]
  intro s hlo hhi
  by_cases hstep : f s <= f (s + 1)
  . have hup : ∀ m : ℕ, s <= m -> f s <= f m := by
      intro m hm
      induction m with
      | zero => have : s = 0 := (by omega); rw [this]
      | succ m ih =>
        by_cases h : s <= m
        . have hd := hdiff_mono s m h; linarith [ih h]
        . have : s = m + 1 := (by omega); rw [this]
    exact le_trans (hup hi hhi) (le_max_right _ _)
  . have hdn : ∀ k : ℕ, k <= s -> f s <= f (s - k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hd := hdiff_mono (s - (k + 1)) s (by omega)
        have heq : s - (k + 1) + 1 = s - k := by omega
        rw [heq] at hd
        linarith [ih (by omega)]
    have := hdn (s - lo) (by omega)
    have heq : s - (s - lo) = lo := by omega
    rw [heq] at this
    exact le_trans this (le_max_left _ _)
private lemma eBC_3corner (D dT lo hi s : ℕ) (A B : ℤ)
    (hlo : lo <= s) (hhi : s <= hi)
    (hc1 : (D : ℤ) * (eBC lo dT : ℤ) + A * lo + B <= 0)
    (hc2 : (D : ℤ) * (eBC hi dT : ℤ) + A * hi + B <= 0)
    (hc3 : lo <= 2 * dT -> 2 * dT <= hi →
      (D : ℤ) * (eBC (2 * dT) dT : ℤ) + A * (2 * dT : ℕ) + B <= 0) :
    (D : ℤ) * (eBC s dT : ℤ) + A * s + B <= 0 := by
  let fq : ℕ -> ℤ := fun x => (D : ℤ) * (((x / 2) * ((x + 1) / 2) : ℕ) : ℤ) + A * x + B
  have hq_conv : ∀ k : ℕ, fq (k + 1) - fq k <= fq (k + 2) - fq (k + 1) := by
    intro k
    have h1 : fq (k + 1) - fq k = (D : ℤ) * (((k + 1) / 2 : ℕ) : ℤ) + A := by
      dsimp only [fq]
      have hd : ((k + 1) / 2) * ((k + 1 + 1) / 2) = (k / 2) * ((k + 1) / 2) + (k + 1) / 2 := by
        have : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
        rw [this, Nat.mul_add, mul_one, mul_comm]
      have hcast : (((k + 1) / 2 * ((k + 1 + 1) / 2) : ℕ) : ℤ) =
          (((k / 2) * ((k + 1) / 2) : ℕ) : ℤ) + (((k + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hd
      rw [hcast]; push_cast; ring
    have h2 : fq (k + 2) - fq (k + 1) = (D : ℤ) * (((k + 2) / 2 : ℕ) : ℤ) + A := by
      dsimp only [fq]
      have hd : ((k + 2) / 2) * ((k + 2 + 1) / 2) = ((k + 1) / 2) * ((k + 1 + 1) / 2) + (k + 2) / 2 := by
        have : (k + 2 + 1) / 2 = (k + 1) / 2 + 1 := by omega
        have : k + 1 + 1 = k + 2 := rfl
        rw [‹(k + 2 + 1) / 2 = (k + 1) / 2 + 1›, this, Nat.mul_add, mul_one, mul_comm]
      have hcast : (((k + 2) / 2 * ((k + 2 + 1) / 2) : ℕ) : ℤ) =
          ((((k + 1) / 2) * ((k + 1 + 1) / 2) : ℕ) : ℤ) + (((k + 2) / 2 : ℕ) : ℤ) := by exact_mod_cast hd
      rw [hcast]; push_cast; ring
    rw [h1, h2]
    have hle : ((k + 1) / 2 : ℕ) <= (k + 2) / 2 := by omega
    have hleZ : (((k + 1) / 2 : ℕ) : ℤ) <= (((k + 2) / 2 : ℕ) : ℤ) := by exact_mod_cast hle
    nlinarith
  have h2d_eq : eBC (2 * dT) dT = dT * dT := by
    unfold eBC; rw [if_pos (le_refl _)]
    have a1 : (2 * dT) / 2 = dT := by omega
    have a2 : (2 * dT + 1) / 2 = dT := by omega
    rw [a1, a2]
  by_cases hs : s <= 2 * dT
  . have heq_s : (D : ℤ) * (eBC s dT : ℤ) + A * s + B = fq s := by
      unfold eBC; rw [if_pos hs]
    rw [heq_s]
    have heq_lo : fq lo = (D : ℤ) * (eBC lo dT : ℤ) + A * lo + B := by
      unfold eBC; rw [if_pos (le_trans hlo hs)]
    by_cases hhi2 : hi <= 2 * dT
    . have heq_hi : fq hi = (D : ℤ) * (eBC hi dT : ℤ) + A * hi + B := by
        unfold eBC; rw [if_pos hhi2]
      have hm := dCM fq hq_conv lo hi s hlo hhi
      rw [heq_lo, heq_hi] at hm; exact le_trans hm (max_le hc1 hc2)
    . have h2le : 2 * dT <= hi := by omega
      have heq_m : fq (2 * dT) = (D : ℤ) * (eBC (2 * dT) dT : ℤ) + A * (2 * dT : ℕ) + B := by
        unfold eBC; rw [if_pos (le_refl _)]
      have hm := dCM fq hq_conv lo (2 * dT) s hlo hs
      rw [heq_lo, heq_m] at hm; exact le_trans hm (max_le hc1 (hc3 (le_trans hlo hs) h2le))
  . have hs_gt : 2 * dT < s := Nat.lt_of_not_ge hs
    have heq_s : eBC s dT = dT * (s - dT) := by unfold eBC; rw [if_neg hs]
    have heq_hi : eBC hi dT = dT * (hi - dT) := by unfold eBC; rw [if_neg (by omega)]
    rw [heq_s]; rw [heq_hi] at hc2
    by_cases hlo2 : 2 * dT <= lo
    . have heq_lo : eBC lo dT = dT * (lo - dT) := by
        by_cases he : lo = 2 * dT
        . rw [he, h2d_eq]; have : 2 * dT - dT = dT := (by omega); rw [this]
        . unfold eBC; rw [if_neg (by omega)]
      rw [heq_lo] at hc1
      have h1 : ((s - dT : ℕ) : ℤ) = (s : ℤ) - dT := Nat.cast_sub (by omega)
      have h2 : ((lo - dT : ℕ) : ℤ) = (lo : ℤ) - dT := Nat.cast_sub (by omega)
      have h3 : ((hi - dT : ℕ) : ℤ) = (hi : ℤ) - dT := Nat.cast_sub (by omega)
      have hloZ : (lo : ℤ) <= s := by exact_mod_cast hlo
      have hhiZ : (s : ℤ) <= hi := by exact_mod_cast hhi
      push_cast [h1, h2, h3] at hc1 hc2 ⊢
      by_cases hslope : (D : ℤ) * dT + A <= 0 <;> nlinarith
    . have hc_m := hc3 (by omega) (by omega)
      rw [h2d_eq] at hc_m
      have h1 : ((s - dT : ℕ) : ℤ) = (s : ℤ) - dT := Nat.cast_sub (by omega)
      have h3 : ((hi - dT : ℕ) : ℤ) = (hi : ℤ) - dT := Nat.cast_sub (by omega)
      have h2dZ : (2 * dT : ℤ) <= s := by exact_mod_cast (le_of_lt hs_gt)
      have hhiZ : (s : ℤ) <= hi := by exact_mod_cast hhi
      push_cast [h1, h3] at hc_m hc2 ⊢
      by_cases hslope : (D : ℤ) * dT + A <= 0 <;> nlinarith
private lemma tEL {α : Type*} [DecidableEq α]
    (W_tot B : ℕ) (w : α -> ℕ) (r : ℕ) (H : ℕ -> Finset α) (ws : ℕ -> ℕ)
    (hH_sub : ∀ j, j < r -> H (j + 1) ⊆ H j)
    (hw_tot : ∀ v ∈ H 0, w v <= W_tot)
    (hws_le0 : ws 0 <= W_tot)
    (hws_anti : ∀ j, j < r -> ws (j + 1) <= ws j)
    (hexc : ∀ j, j <= r -> ((H j).filter (fun v => ws j < w v)).card <= B) :
    (∑ j ∈ range r, ∑ v ∈ H j \ H (j + 1), (w v - ws j)) +
      ∑ v ∈ H r, (w v - ws r) <= B * (W_tot - ws r) := by
  have hH_le : ∀ i j, i <= j -> j <= r -> H j ⊆ H i := by
    intro i j hij hjr
    induction j with
    | zero => have : i = 0 := (by omega); rw [this]
    | succ j ih =>
      by_cases h : i <= j
      . exact Subset.trans (hH_sub j (by omega)) (ih h (by omega))
      . have : i = j + 1 := (by omega); rw [this]
  have hpt : ∀ j, j <= r -> ∀ v ∈ H j,
      w v - ws j <= (if v ∈ (H 0).filter (fun z => ws 0 < w z) then W_tot - ws 0 else 0) +
        ∑ i ∈ range j,
          (if v ∈ (H (i + 1)).filter (fun z => ws (i + 1) < w z) then ws i - ws (i + 1) else 0) := by
    intro j hjr
    induction j with
    | zero =>
      intro v hv0
      have hw0 := hw_tot v hv0
      simp only [range_zero, Finset.sum_empty, add_zero, mem_filter]
      split_ifs with h
      . omega
      . have : ¬ ws 0 < w v := fun hlt => h ⟨hv0, hlt⟩; omega
    | succ j ih =>
      intro v hv
      have hv_j : v ∈ H j := hH_sub j (by omega) hv
      have hprev := ih (by omega) v hv_j
      rw [sum_range_succ]
      have hws_step := hws_anti j (by omega)
      by_cases hbig : ws (j + 1) < w v
      . have hmem : v ∈ (H (j + 1)).filter (fun z => ws (j + 1) < w z) := mem_filter.mpr ⟨hv, hbig⟩
        rw [if_pos hmem]; omega
      . have hnot : v ∉ (H (j + 1)).filter (fun z => ws (j + 1) < w z) := by
          intro hm; exact hbig (mem_filter.mp hm).2
        rw [if_neg hnot]; omega
  let g : α -> ℕ := fun v =>
    (if v ∈ (H 0).filter (fun z => ws 0 < w z) then W_tot - ws 0 else 0) +
      ∑ i ∈ range r,
        (if v ∈ (H (i + 1)).filter (fun z => ws (i + 1) < w z) then ws i - ws (i + 1) else 0)
  have hpt_g : ∀ j, j <= r -> ∀ v ∈ H j, w v - ws j <= g v := by
    intro j hjr v hv
    refine le_trans (hpt j hjr v hv) (Nat.add_le_add_left ?_ _)
    exact sum_le_sum_of_subset (range_mono hjr)
  have hpart : (∑ j ∈ range r, ∑ v ∈ H j \ H (j + 1), g v) + ∑ v ∈ H r, g v = ∑ v ∈ H 0, g v := by
    have hgen : ∀ k, k <= r -> (∑ j ∈ range k, ∑ v ∈ H j \ H (j + 1), g v) + ∑ v ∈ H k, g v = ∑ v ∈ H 0, g v := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, add_assoc, ← sum_union sdiff_disjoint,
          Finset.sdiff_union_of_subset (hH_sub k (by omega))]
        exact ih (by omega)
    exact hgen r (le_refl r)
  have hsum_le_g : (∑ j ∈ range r, ∑ v ∈ H j \ H (j + 1), (w v - ws j)) + ∑ v ∈ H r, (w v - ws r) ≤
      ∑ v ∈ H 0, g v := by
    rw [← hpart]
    exact Nat.add_le_add
      (sum_le_sum fun j hj => sum_le_sum fun v hv => hpt_g j (by have := mem_range.mp hj; omega) v (mem_sdiff.mp hv).1)
      (sum_le_sum fun v hv => hpt_g r (le_refl r) v hv)
  have hsum_g : ∑ v ∈ H 0, g v <= B * (W_tot - ws r) := by
    dsimp only [g]
    rw [sum_add_distrib, Finset.sum_comm]
    have h0 : ∑ v ∈ H 0, (if v ∈ (H 0).filter (fun z => ws 0 < w z) then W_tot - ws 0 else 0) ≤
        B * (W_tot - ws 0) := by
      rw [← sum_filter]
      have hsub : (H 0).filter (fun v => v ∈ (H 0).filter (fun z => ws 0 < w z)) ⊆ (H 0).filter (fun z => ws 0 < w z) :=
        fun v hv => (mem_filter.mp hv).2
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (le_trans (card_le_card hsub) (hexc 0 (Nat.zero_le _)))
    have hrest : ∑ i ∈ range r, ∑ v ∈ H 0,
        (if v ∈ (H (i + 1)).filter (fun z => ws (i + 1) < w z) then ws i - ws (i + 1) else 0) ≤
        ∑ i ∈ range r, B * (ws i - ws (i + 1)) := by
      refine sum_le_sum fun i hi => ?_
      have hir : i < r := mem_range.mp hi
      rw [← sum_filter]
      have hsub : (H 0).filter (fun v => v ∈ (H (i + 1)).filter (fun z => ws (i + 1) < w z)) ⊆
          (H (i + 1)).filter (fun z => ws (i + 1) < w z) := fun v hv => (mem_filter.mp hv).2
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (le_trans (card_le_card hsub) (hexc (i + 1) (by omega)))
    have htele : B * (W_tot - ws 0) + ∑ i ∈ range r, B * (ws i - ws (i + 1)) = B * (W_tot - ws r) := by
      rw [← mul_sum, ← Nat.mul_add]; congr 1
      have hws_le : ∀ k, k <= r -> ws k <= W_tot := by
        intro k hk; induction k with
        | zero => exact hws_le0
        | succ k ihk => exact le_trans (hws_anti k (by omega)) (ihk (by omega))
      have hgen : ∀ k, k <= r -> (W_tot - ws 0) + ∑ i ∈ range k, (ws i - ws (i + 1)) = W_tot - ws k := by
        intro k hk; induction k with
        | zero => simp
        | succ k ih =>
          rw [sum_range_succ, ← add_assoc, ih (by omega)]
          have h1 := hws_le k (by omega); have h2 := hws_anti k (by omega); omega
      exact hgen r (le_refl r)
    linarith only [h0, hrest, htele]
  exact le_trans hsum_le_g hsum_g
private def chkTL (D lam C_eff W_tot B dK a_lim b_lim : ℕ) (ws : ℕ -> ℕ) (L : ℕ) :
    ℕ -> ℕ -> ℕ -> Bool
  | 0, _, _ => true
  | rem + 1, r, mb =>
    let tr := dK + r
    let dT := if r = L then a_lim else tr
    let n_max := a_lim + b_lim
    let pen := B * lam * (W_tot - ws r)
    let chkS : ℕ -> Bool := fun s =>
      if n_max < s then true
      else
        let base_s := D * eBC s dT + lam * s * ws r + pen
        decide (base_s <= (s - 2) * C_eff) &&
        decide (base_s + (n_max - s) * mb <= (n_max - 2) * C_eff)
    (chkS (2 * tr) && chkS n_max &&
       (if 2 * tr <= 2 * dT /\ 2 * dT <= n_max then chkS (2 * dT) else true)) &&
      chkTL D lam C_eff W_tot B dK a_lim b_lim ws L rem (r + 1) (max mb (D * tr + lam * ws r))
private lemma chkTL_spec (D lam C_eff W_tot B dK a_lim b_lim : ℕ) (ws : ℕ -> ℕ) (L : ℕ) :
    ∀ (rem r0 mb0 : ℕ),
      chkTL D lam C_eff W_tot B dK a_lim b_lim ws L rem r0 mb0 = true →
      ∀ (k : ℕ), k < rem →
        ∃ mb : ℕ,
          (mb0 <= mb /\ ∀ j, r0 <= j -> j < r0 + k -> D * (dK + j) + lam * ws j <= mb) ∧
          let r := r0 + k
          let tr := dK + r
          let dT := if r = L then a_lim else tr
          let n_max := a_lim + b_lim
          let pen := B * lam * (W_tot - ws r)
          let chkS : ℕ -> Bool := fun s =>
            if n_max < s then true
            else
              let base_s := D * eBC s dT + lam * s * ws r + pen
              decide (base_s <= (s - 2) * C_eff) &&
              decide (base_s + (n_max - s) * mb <= (n_max - 2) * C_eff)
          (chkS (2 * tr) && chkS n_max &&
            (if 2 * tr <= 2 * dT /\ 2 * dT <= n_max then chkS (2 * dT) else true)) = true := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hk; omega
  | succ rem ih =>
    intro r0 mb0 hloop k hk
    unfold chkTL at hloop; dsimp only at hloop
    rcases (Bool.and_eq_true _ _).mp hloop with ⟨hnow, hrec⟩
    cases k with
    | zero =>
      refine ⟨mb0, ⟨le_refl _, fun j h1 h2 => by omega⟩, ?_⟩
      simpa using hnow
    | succ k =>
      obtain ⟨mb, ⟨hmb_ge, hmb_j⟩, hchk⟩ := ih (r0 + 1) (max mb0 (D * (dK + r0) + lam * ws r0)) hrec k (by omega)
      refine ⟨mb, ⟨le_trans (le_max_left _ _) hmb_ge, fun j hj1 hj2 => ?_⟩, ?_⟩
      . by_cases heq : j = r0
        . rw [heq]; exact le_trans (le_max_right _ _) hmb_ge
        . exact hmb_j j (by omega) (by omega)
      . have heq : r0 + 1 + k = r0 + (k + 1) := by omega
        simpa [heq] using hchk
private def chkTC (D lam C_eff W_tot B dK a_lim b_lim : ℕ) (ws : ℕ -> ℕ) : Bool :=
  if a_lim < dK then false
  else chkTL D lam C_eff W_tot B dK a_lim b_lim ws (a_lim - dK) (a_lim - dK + 1) 0 0
private lemma clTC {aR bR D lam C_eff W_tot B dK a_lim b_lim : ℕ}
    (ha2 : 2 <= a_lim) (hD : 1 <= D) (hauto : (a_lim + 4) / 2 <= dK) (hda : dK <= a_lim)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (K : Finset (Fin aR ⊕ Fin bR)) (w : Fin aR ⊕ Fin bR -> ℕ) (ws : ℕ -> ℕ)
    (hK_ne : K.Nonempty)
    (hK_side : (K.filter (fun v => v.isLeft)).card <= a_lim \/ (K.filter (fun v => v.isRight)).card <= a_lim)
    (hK_card : K.card <= a_lim + b_lim)
    (hK_deg : ∀ v ∈ K, dK <= (K.filter (R.Adj v)).card)
    (hK_w : ∀ v ∈ K, w v <= W_tot)
    (hC_ge : lam * W_tot <= C_eff)
    (hK_phi : p2L K (fun v => C_eff - lam * w v) < D * bipEL R K)
    (hws0 : ws 0 <= W_tot)
    (hws_anti : ∀ j, j < a_lim - dK -> ws (j + 1) <= ws j)
    (h_exc : ∀ j, j <= a_lim - dK -> ∀ H : Finset (Fin aR ⊕ Fin bR),
      H ⊆ K -> 4 <= H.card →
      (R.induce (H : Set (Fin aR ⊕ Fin bR))).Connected →
      (∀ x : (H : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (H : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ H, dK + j <= (H.filter (R.Adj v)).card) →
      (H.filter (fun v => ws j < w v)).card <= B)
    (hchk : chkTC D lam C_eff W_tot B dK a_lim b_lim ws = true) :
    False := by
  classical
  let L := a_lim - dK
  let n_max := a_lim + b_lim
  let H : ℕ -> Finset (Fin aR ⊕ Fin bR) := fun j =>
    Nat.rec K (fun k S => peelT R (dK + k + 1) S) j
  have hH0 : H 0 = K := rfl
  have hH_step : ∀ k, H (k + 1) = peelT R (dK + k + 1) (H k) := fun _ => rfl
  have hH_sub : ∀ k, H (k + 1) ⊆ H k := fun k => (pTS R hRb (dK + k + 1) (H k)).1
  have hH_subK : ∀ k, H k ⊆ K := by
    intro k; induction k with
    | zero => exact Subset.refl K
    | succ k ih => exact Subset.trans (hH_sub k) ih
  have hH_deg : ∀ k, ∀ v ∈ H k, dK + k <= ((H k).filter (R.Adj v)).card := by
    intro k; cases k with
    | zero => simpa [hH0] using hK_deg
    | succ k => exact (pTS R hRb (dK + k + 1) (H k)).2.1
  have hex_r : ∃ r, r <= L /\ (H r).Nonempty /\ (r < L -> H (r + 1) = ∅) := by
    have hgen : ∀ k, ∃ r, r <= k /\ (H r).Nonempty /\ (r < k -> H (r + 1) = ∅) := by
      intro k; induction k with
      | zero => exact ⟨0, le_refl _, hK_ne, by omega⟩
      | succ k ih =>
        by_cases hne : (H (k + 1)).Nonempty
        . exact ⟨k + 1, le_refl _, hne, by omega⟩
        . obtain ⟨r, hrk, hrne, htop⟩ := ih
          refine ⟨r, by omega, hrne, fun hlt => ?_⟩
          by_cases heq : r = k
          . rw [heq]; exact not_nonempty_iff_eq_empty.mp hne
          . exact htop (by omega)
    exact hgen L
  obtain ⟨r, hrL, hHr_ne, hHr_top⟩ := hex_r
  have hH_mono : ∀ i j, i <= j -> H j ⊆ H i := by
    intro i j hij; induction j with
    | zero => have : i = 0 := (by omega); rw [this]
    | succ m ih =>
      by_cases h : i <= m
      . exact Subset.trans (hH_sub m) (ih h)
      . have : i = m + 1 := (by omega); rw [this]
  have hH_ne : ∀ j, j <= r -> (H j).Nonempty := fun j hjr => hHr_ne.mono (hH_mono j r hjr)
  have hH_exc : ∀ j, j <= r -> ((H j).filter (fun v => ws j < w v)).card <= B := by
    intro j hjr
    have hside_j : ((H j).filter (fun v => v.isLeft)).card <= a_lim \/ ((H j).filter (fun v => v.isRight)).card <= a_lim := by
      rcases hK_side with hL | hR
      . exact Or.inl (le_trans (card_le_card (filter_subset_filter _ (hH_subK j))) hL)
      . exact Or.inr (le_trans (card_le_card (filter_subset_filter _ (hH_subK j))) hR)
    obtain ⟨h4, hc, h2c⟩ := a3M ha2 R hRb (H j) (hH_ne j hjr) hside_j
      (fun v hv => le_trans hauto (le_trans (Nat.le_add_right dK j) (hH_deg j v hv)))
    exact h_exc j (le_trans hjr hrL) (H j) (hH_subK j) h4 hc h2c (hH_deg j)
  have hHr_lo : 2 * (dK + r) <= (H r).card := by
    obtain ⟨v0, hv0⟩ := hHr_ne
    have hd0 := hH_deg r v0 hv0
    have htr_pos : 0 < dK + r := by omega
    obtain ⟨w0, hw0⟩ := card_pos.mp (lt_of_lt_of_le htr_pos hd0)
    have hw0H := (mem_filter.mp hw0).1; have hvw0 := (mem_filter.mp hw0).2
    have hdw := hH_deg r w0 hw0H
    have hdj : Disjoint ((H r).filter (R.Adj v0)) ((H r).filter (R.Adj w0)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have ha1 := (mem_filter.mp hz1).2; have ha2 := (mem_filter.mp hz2).2
      rcases hRb v0 w0 hvw0 with ⟨hvL, hwR⟩ | ⟨hvR, hwL⟩
      . rcases hRb v0 z ha1 with ⟨_, hzR⟩ | ⟨hvR', _⟩
        . rcases hRb w0 z ha2 with ⟨hwL', _⟩ | ⟨_, hzL⟩
          . cases w0 <;> simp at hwR hwL'
          . cases z <;> simp at hzR hzL
        . cases v0 <;> simp at hvL hvR'
      . rcases hRb v0 z ha1 with ⟨hvL', _⟩ | ⟨_, hzL⟩
        . cases v0 <;> simp at hvR hvL'
        . rcases hRb w0 z ha2 with ⟨_, hzR⟩ | ⟨hwR', _⟩
          . cases z <;> simp at hzL hzR
          . cases w0 <;> simp at hwL hwR'
    have hc := card_le_card (union_subset (filter_subset (R.Adj v0) (H r)) (filter_subset (R.Adj w0) (H r)))
    rw [card_union_of_disjoint hdj] at hc; omega
  let tr := dK + r
  let dT := if r = L then a_lim else tr
  have hHr_edges : bipEL R (H r) <= eBC (H r).card dT := by
    by_cases heq : r = L
    . dsimp only [dT]; rw [if_pos heq]
      refine bipEdges_le_eBC_of_side R (H r) ?_
      rcases hK_side with hL | hR
      . left
        refine le_trans (card_le_card_of_injOn (inl : Fin aR -> Fin aR ⊕ Fin bR) ?_ (fun _ _ _ _ h => Sum.inl.inj h))
          (le_trans (card_le_card (filter_subset_filter _ (hH_subK r))) hL)
        intro x hx; simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨hx, rfl⟩
      . right
        refine le_trans (card_le_card_of_injOn (inr : Fin bR -> Fin aR ⊕ Fin bR) ?_ (fun _ _ _ _ h => Sum.inr.inj h))
          (le_trans (card_le_card (filter_subset_filter _ (hH_subK r))) hR)
        intro y hy; simp only [mem_coe, mem_filter, mem_univ, true_and] at hy ⊢; exact ⟨hy, rfl⟩
    . dsimp only [dT]; rw [if_neg heq]
      have h0 : peelT R (tr + 1) (H r) = ∅ := hHr_top (by omega)
      have hpeel := (pTS R hRb (tr + 1) (H r)).2.2.2 h0
      simpa [Nat.add_sub_cancel] using hpeel
  have hchk_loop : chkTL D lam C_eff W_tot B dK a_lim b_lim ws L (L + 1) 0 0 = true := by
    unfold chkTC at hchk; rw [if_neg (by omega)] at hchk; exact hchk
  obtain ⟨max_below, ⟨_, hmb_ge0⟩, hchk_r0⟩ :=
    chkTL_spec D lam C_eff W_tot B dK a_lim b_lim ws L (L + 1) 0 0 hchk_loop r (by omega)
  have hmb_ge : ∀ j, j < r -> D * (dK + j) + lam * ws j <= max_below := fun j hj =>
    hmb_ge0 j (Nat.zero_le j) (by simpa using hj)
  have hedge_chain : bipEL R K <= bipEL R (H r) +
      ∑ j ∈ range r, (dK + j) * (H j \ H (j + 1)).card := by
    have hgen : ∀ k, bipEL R K <= bipEL R (H k) +
        ∑ j ∈ range k, (dK + j) * (H j \ H (j + 1)).card := by
      intro k; induction k with
      | zero => simp [hH0]
      | succ k ih =>
        have hstep := (pTS R hRb (dK + k + 1) (H k)).2.2.1
        have hcard_sd := card_sdiff_add_card_eq_card (hH_sub k)
        have hdiff : (H k).card - (H (k + 1)).card = (H k \ H (k + 1)).card := by omega
        change bipEL R (H k) <= bipEL R (H (k + 1)) + (dK + k + 1 - 1) * ((H k).card - (H (k + 1)).card) at hstep
        rw [hdiff, Nat.add_sub_cancel] at hstep
        rw [sum_range_succ]; omega
    exact hgen r
  have hw_part : ∑ v ∈ K, w v = (∑ j ∈ range r, ∑ v ∈ H j \ H (j + 1), w v) + ∑ v ∈ H r, w v := by
    have hgen : ∀ k, ∑ v ∈ K, w v = (∑ j ∈ range k, ∑ v ∈ H j \ H (j + 1), w v) + ∑ v ∈ H k, w v := by
      intro k; induction k with
      | zero => simp [hH0]
      | succ k ih =>
        rw [sum_range_succ, add_assoc, ← sum_union sdiff_disjoint,
          Finset.sdiff_union_of_subset (hH_sub k)]
        exact ih
    exact hgen r
  have htele := tEL W_tot B w r H ws (fun j _ => hH_sub j) hK_w hws0
    (fun j hj => hws_anti j (by omega)) hH_exc
  have hw_bound : ∑ v ∈ K, w v ≤
      (∑ j ∈ range r, (H j \ H (j + 1)).card * ws j) + (H r).card * ws r + B * (W_tot - ws r) := by
    rw [hw_part]
    have h1 : ∀ j ∈ range r, ∑ v ∈ H j \ H (j + 1), w v ≤
        (H j \ H (j + 1)).card * ws j + ∑ v ∈ H j \ H (j + 1), (w v - ws j) := fun j _ => by
      rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_le_sum fun v _ => by omega
    have h2 : ∑ v ∈ H r, w v <= (H r).card * ws r + ∑ v ∈ H r, (w v - ws r) := by
      rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_le_sum fun v _ => by omega
    have h3 : ∑ j ∈ range r, ∑ v ∈ H j \ H (j + 1), w v ≤
        (∑ j ∈ range r, (H j \ H (j + 1)).card * ws j) +
          ∑ j ∈ range r, ∑ v ∈ H j \ H (j + 1), (w v - ws j) := by
      rw [← sum_add_distrib]; exact sum_le_sum h1
    linarith only [h2, h3, htele]
  have hsum_card : ∑ j ∈ range r, (H j \ H (j + 1)).card = K.card - (H r).card := by
    have hc_le : (H r).card <= K.card := card_le_card (hH_subK r)
    have h1 : (∑ j ∈ range r, (H j \ H (j + 1)).card) + (H r).card = K.card := by
      have hgen : ∀ k, (∑ j ∈ range k, (H j \ H (j + 1)).card) + (H k).card = K.card := by
        intro k; induction k with
        | zero => simp [hH0]
        | succ k ih =>
          rw [sum_range_succ, add_assoc, ← card_union_of_disjoint sdiff_disjoint,
            Finset.sdiff_union_of_subset (hH_sub k)]
          exact ih
      exact hgen r
    omega
  have hcomb : D * bipEL R K + lam * ∑ v ∈ K, w v ≤
      D * eBC (H r).card dT + lam * (H r).card * ws r + B * lam * (W_tot - ws r) +
        (K.card - (H r).card) * max_below := by
    have hD_e := Nat.mul_le_mul_left D hedge_chain
    have hD_top := Nat.mul_le_mul_left D hHr_edges
    have hL_w := Nat.mul_le_mul_left lam hw_bound
    have hlayer : D * (∑ j ∈ range r, (dK + j) * (H j \ H (j + 1)).card) +
        lam * (∑ j ∈ range r, (H j \ H (j + 1)).card * ws j) ≤
        (K.card - (H r).card) * max_below := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← hsum_card, Finset.sum_mul]
      refine sum_le_sum fun j hj => ?_
      have hmb := hmb_ge j (mem_range.mp hj)
      have hmul := Nat.mul_le_mul_left (H j \ H (j + 1)).card hmb
      linarith only [hmul]
    linarith only [hD_e, hD_top, hL_w, hlayer]
  have hK_ge2 : 2 <= K.card := by
    have h1 := card_le_card (hH_subK r); omega
  have hphi_lb : (K.card - 2) * C_eff <= p2L K (fun v => C_eff - lam * w v) + lam * ∑ v ∈ K, w v := by
    unfold p2L
    set M := (K.offDiag.image (fun p => (C_eff - lam * w p.1) + (C_eff - lam * w p.2))).max.getD 0
    have hmax_le : M <= 2 * C_eff := by
      dsimp only [M]
      cases hm : (K.offDiag.image (fun p => (C_eff - lam * w p.1) + (C_eff - lam * w p.2))).max with
      | bot => exact Nat.zero_le _
      | coe m0 =>
        have hmem := Finset.mem_of_max hm
        obtain ⟨p, _, hp⟩ := mem_image.mp hmem
        show m0 <= 2 * C_eff; omega
    have hsum_u : (∑ v ∈ K, (C_eff - lam * w v)) + lam * ∑ v ∈ K, w v = K.card * C_eff := by
      rw [mul_sum, ← sum_add_distrib]
      have hpt : ∀ v ∈ K, (C_eff - lam * w v) + lam * w v = C_eff := fun v hv =>
        Nat.sub_add_cancel (le_trans (Nat.mul_le_mul_left lam (hK_w v hv)) hC_ge)
      rw [Finset.sum_congr rfl hpt, sum_const, smul_eq_mul]
    have hsub : (K.card - 2) * C_eff + 2 * C_eff = K.card * C_eff := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hK_ge2]
    change (K.card - 2) * C_eff <= ((∑ v ∈ K, (C_eff - lam * w v)) - M) + lam * ∑ v ∈ K, w v
    omega
  have hchk_r :
      let chkS : ℕ -> Bool := fun s =>
        if n_max < s then true
        else
          let base_s := D * eBC s dT + lam * s * ws r + B * lam * (W_tot - ws r)
          decide (base_s <= (s - 2) * C_eff) &&
          decide (base_s + (n_max - s) * max_below <= (n_max - 2) * C_eff)
      (chkS (2 * tr) && chkS n_max &&
        (if 2 * tr <= 2 * dT /\ 2 * dT <= n_max then chkS (2 * dT) else true)) = true := by
    simpa [tr, dT, n_max] using hchk_r0
  have h12 := (Bool.and_eq_true _ _).mp hchk_r
  have h11 := (Bool.and_eq_true _ _).mp h12.1
  have h_lo_b := h11.1; have h_hi_b := h11.2; have h_mid_b := h12.2
  have hs_le_n : (H r).card <= K.card := card_le_card (hH_subK r)
  have hn_le_max : K.card <= n_max := hK_card
  have h2tr_le_max : 2 * tr <= n_max := le_trans hHr_lo (le_trans hs_le_n hn_le_max)
  have extract_chk : ∀ x, x <= n_max →
      (if n_max < x then true else
        let base_x := D * eBC x dT + lam * x * ws r + B * lam * (W_tot - ws r)
        decide (base_x <= (x - 2) * C_eff) &&
        decide (base_x + (n_max - x) * max_below <= (n_max - 2) * C_eff)) = true →
      D * eBC x dT + lam * x * ws r + B * lam * (W_tot - ws r) <= (x - 2) * C_eff ∧
      D * eBC x dT + lam * x * ws r + B * lam * (W_tot - ws r) + (n_max - x) * max_below <= (n_max - 2) * C_eff := by
    intro x hxn hx
    rw [if_neg (by omega)] at hx
    have ha := (Bool.and_eq_true _ _).mp hx
    exact ⟨of_decide_eq_true ha.1, of_decide_eq_true ha.2⟩
  obtain ⟨hlo_s, hlo_n⟩ := extract_chk (2 * tr) h2tr_le_max h_lo_b
  obtain ⟨hhi_s, hhi_n⟩ := extract_chk n_max (le_refl _) h_hi_b
  set s := (H r).card
  set n := K.card
  set pen := B * lam * (W_tot - ws r)
  have h2tr_ge2 : 2 <= 2 * tr := by omega
  have hs_ge2 : 2 <= s := by omega
  have hmax_ge2 : 2 <= n_max := by omega
  have h_at_s : D * eBC s dT + lam * s * ws r + pen <= (s - 2) * C_eff := by
    have hZ := eBC_3corner D dT (2 * tr) n_max s ((lam * ws r : ℤ) - C_eff) ((pen : ℤ) + 2 * C_eff)
      hHr_lo (le_trans hs_le_n hn_le_max)
      (by have : ((2 * tr - 2 : ℕ) : ℤ) = (2 * tr : ℕ) - 2 := Nat.cast_sub h2tr_ge2
          have h1 : (D : ℤ) * (eBC (2 * tr) dT : ℤ) + (lam : ℤ) * (2 * tr : ℕ) * ws r + pen <= ((2 * tr - 2 : ℕ) : ℤ) * C_eff := by exact_mod_cast hlo_s
          rw [this] at h1; linarith)
      (by have : ((n_max - 2 : ℕ) : ℤ) = (n_max : ℤ) - 2 := Nat.cast_sub hmax_ge2
          have h1 : (D : ℤ) * (eBC n_max dT : ℤ) + (lam : ℤ) * n_max * ws r + pen <= ((n_max - 2 : ℕ) : ℤ) * C_eff := by exact_mod_cast hhi_s
          rw [this] at h1; linarith)
      (fun h1 h2 => by
        rw [if_pos ⟨h1, h2⟩] at h_mid_b
        obtain ⟨hm_s, _⟩ := extract_chk (2 * dT) h2 h_mid_b
        have h2d2 : 2 <= 2 * dT := by omega
        have : ((2 * dT - 2 : ℕ) : ℤ) = (2 * dT : ℕ) - 2 := Nat.cast_sub h2d2
        have h0 : (D : ℤ) * (eBC (2 * dT) dT : ℤ) + (lam : ℤ) * (2 * dT : ℕ) * ws r + pen <= ((2 * dT - 2 : ℕ) : ℤ) * C_eff := by exact_mod_cast hm_s
        rw [this] at h0; linarith)
    have hcast : ((s - 2 : ℕ) : ℤ) = (s : ℤ) - 2 := Nat.cast_sub hs_ge2
    zify [hs_ge2]; linarith
  have h_at_max : D * eBC s dT + lam * s * ws r + pen + (n_max - s) * max_below <= (n_max - 2) * C_eff := by
    have hZ := eBC_3corner D dT (2 * tr) n_max s ((lam * ws r : ℤ) - max_below) ((pen : ℤ) + (n_max : ℤ) * max_below - ((n_max - 2 : ℕ) : ℤ) * C_eff)
      hHr_lo (le_trans hs_le_n hn_le_max)
      (by have hsub : ((n_max - 2 * tr : ℕ) : ℤ) = (n_max : ℤ) - (2 * tr : ℕ) := Nat.cast_sub h2tr_le_max
          have h1 : (D : ℤ) * (eBC (2 * tr) dT : ℤ) + (lam : ℤ) * (2 * tr : ℕ) * ws r + pen + ((n_max - 2 * tr : ℕ) : ℤ) * max_below <= ((n_max - 2 : ℕ) : ℤ) * C_eff := by exact_mod_cast hlo_n
          rw [hsub] at h1; linarith)
      (by have h1 : (D : ℤ) * (eBC n_max dT : ℤ) + (lam : ℤ) * n_max * ws r + pen + ((n_max - n_max : ℕ) : ℤ) * max_below <= ((n_max - 2 : ℕ) : ℤ) * C_eff := by exact_mod_cast hhi_n
          simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at h1; linarith)
      (fun h1 h2 => by
        rw [if_pos ⟨h1, h2⟩] at h_mid_b
        obtain ⟨_, hm_n⟩ := extract_chk (2 * dT) h2 h_mid_b
        have hsub : ((n_max - 2 * dT : ℕ) : ℤ) = (n_max : ℤ) - (2 * dT : ℕ) := Nat.cast_sub h2
        have h0 : (D : ℤ) * (eBC (2 * dT) dT : ℤ) + (lam : ℤ) * (2 * dT : ℕ) * ws r + pen + ((n_max - 2 * dT : ℕ) : ℤ) * max_below <= ((n_max - 2 : ℕ) : ℤ) * C_eff := by exact_mod_cast hm_n
        rw [hsub] at h0; linarith)
    rw [Nat.cast_sub hmax_ge2] at hZ
    zify [show s <= n_max from le_trans hs_le_n hn_le_max, hmax_ge2]
    ring_nf at hZ ⊢; linarith only [hZ]
  have h_at_n : D * eBC s dT + lam * s * ws r + pen + (n - s) * max_below <= (n - 2) * C_eff := by
    by_cases hslope : max_below <= C_eff
    . have h1 := Nat.mul_le_mul_left (n - s) hslope
      have h2 : (s - 2) * C_eff + (n - s) * C_eff = (n - 2) * C_eff := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    . have h1 := Nat.mul_le_mul_left (n_max - n) (show C_eff <= max_below by omega)
      have h2 : (n - s) * max_below + (n_max - n) * max_below = (n_max - s) * max_below := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (n - 2) * C_eff + (n_max - n) * C_eff = (n_max - 2) * C_eff := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
  linarith only [hK_phi, hphi_lb, hcomb, h_at_n]
private lemma r2a (m d1 d2 w1 w2 eC1 eC2 e12 cr1 cr2 eR : ℕ)
    (hm_lo : 36 <= m) (hm_hi : m <= 139) (hd1_lo : 1 <= d1) (hd1_hi : d1 <= 7) (hd2_lo : 24 <= d2)
    (hle2 : m + d1 + (m + d2) <= 4 * m - 2)
    (hB_sum : (4 * m - 1) * (4 * m - 2) <= 3 * (eC1 + eC2 + e12 + cr1 + cr2 + eR))
    (heC1 : 2 * eC1 <= 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 13 * eC2 <= 26 * (m + d2) + (if m - 2 <= d2 then 0 else (m - 2 - d2) * (m + d2)))
    (he12 : e12 <= (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (hcr1 : cr1 <= (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2)) * w1)
    (hcr2 : cr2 <= (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2)) * w2)
    (heR : eR <= if 2 * m - 2 - d1 - d2 <= m - 1 then
        (2 * m - 1 - d1 - d2) * (2 * m - 2 - d1 - d2)
      else (m - 1) * (2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2) - (m - 1))
    (h2w1 : 2 * w1 <= m + d1 + 4)
    (h27w2 : 27 * w2 <= 2 * (m + d2) + 54) : False := by
  set a := 2 * m - 1 - d1 - d2
  have ha_eq : a + d1 + d2 + 1 = 2 * m := by omega
  have hb_eq : 2 * m - 2 - d1 - d2 = a - 1 := by omega
  rw [hb_eq] at hcr1 hcr2 heR
  have ha1 : 1 <= a := by omega
  have hd1m : d1 <= m - 2 := by omega
  have hm2 : 2 <= m := by omega
  split_ifs at heC2 with hdm <;> split_ifs at heR with hba
  . zify [ha1, hd1m, hm2, show 1 <= 4 * m by omega, show 2 <= 4 * m by omega] at hm_lo hm_hi hd1_lo hd1_hi hd2_lo hdm hba hB_sum heC1 heC2 he12 hcr1 hcr2 heR h2w1 h27w2 ha_eq
    have hsum : 702 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (351 * (4 * (m + d1) + (m - 2 - d1) * (m + d1)) + 54 * (26 * (m + d2)) + 702 * ((m + d2) * w1 + 3 * (m + d1 + (m + d2))) + 702 * ((a + (a - 1)) * w1) + 702 * ((a + (a - 1)) * w2) + 702 * (a * (a - 1))) := by linarith only [hB_sum, heC1, heC2, he12, hcr1, hcr2, heR]
    have hw1_e : 702 * ((m + d2 + a + (a - 1)) * (w1 : ℤ)) <= 351 * ((m + d2 + a + (a - 1)) * (m + d1 + 4)) := by
      have hnn : (0 : ℤ) <= m + d2 + a + (a - 1) := by linarith only [hm_lo, hd2_lo, ha1]
      have hmul := mul_le_mul_of_nonneg_left h2w1 hnn; linarith only [hmul]
    have hw2_e : 702 * ((a + (a - 1)) * (w2 : ℤ)) <= 26 * ((a + (a - 1)) * (2 * (m + d2) + 54)) := by
      have hnn : (0 : ℤ) <= a + (a - 1) := by linarith only [ha1]
      have hmul := mul_le_mul_of_nonneg_left h27w2 hnn; linarith only [hmul]
    have hpoly : 702 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (351 * (4 * (m + d1) + (m - 2 - d1) * (m + d1)) + 54 * (26 * (m + d2)) + 351 * ((m + d2 + a + (a - 1)) * (m + d1 + 4)) + 702 * (3 * (m + d1 + (m + d2))) + 26 * ((a + (a - 1)) * (2 * (m + d2) + 54)) + 702 * (a * (a - 1))) := by linarith only [hsum, hw1_e, hw2_e]
    nlinarith only [hpoly, ha_eq, hm_lo, hm_hi, hd1_lo, hd1_hi, hd2_lo, hdm, hba, ha1]
  . omega
  . have hd2m : d2 <= m - 2 := by omega
    zify [ha1, hd1m, hd2m, hm2, show 1 <= m by omega, show 1 <= 4 * m by omega, show 2 <= 4 * m by omega] at hm_lo hm_hi hd1_lo hd1_hi hd2_lo hd2m hba hB_sum heC1 heC2 he12 hcr1 hcr2 heR h2w1 h27w2 ha_eq
    have hsum : 702 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (351 * (4 * (m + d1) + (m - 2 - d1) * (m + d1)) + 54 * (26 * (m + d2) + (m - 2 - d2) * (m + d2)) + 702 * ((m + d2) * w1 + 3 * (m + d1 + (m + d2))) + 702 * ((a + (a - 1)) * w1) + 702 * ((a + (a - 1)) * w2) + 702 * (a * (a - 1))) := by linarith only [hB_sum, heC1, heC2, he12, hcr1, hcr2, heR]
    have hw1_e : 702 * ((m + d2 + a + (a - 1)) * (w1 : ℤ)) <= 351 * ((m + d2 + a + (a - 1)) * (m + d1 + 4)) := by
      have hnn : (0 : ℤ) <= m + d2 + a + (a - 1) := by linarith only [hm_lo, hd2_lo, ha1]
      have hmul := mul_le_mul_of_nonneg_left h2w1 hnn; linarith only [hmul]
    have hw2_e : 702 * ((a + (a - 1)) * (w2 : ℤ)) <= 26 * ((a + (a - 1)) * (2 * (m + d2) + 54)) := by
      have hnn : (0 : ℤ) <= a + (a - 1) := by linarith only [ha1]
      have hmul := mul_le_mul_of_nonneg_left h27w2 hnn; linarith only [hmul]
    have hpoly : 702 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (351 * (4 * (m + d1) + (m - 2 - d1) * (m + d1)) + 54 * (26 * (m + d2) + (m - 2 - d2) * (m + d2)) + 351 * ((m + d2 + a + (a - 1)) * (m + d1 + 4)) + 702 * (3 * (m + d1 + (m + d2))) + 26 * ((a + (a - 1)) * (2 * (m + d2) + 54)) + 702 * (a * (a - 1))) := by linarith only [hsum, hw1_e, hw2_e]
    nlinarith only [hpoly, ha_eq, hm_lo, hm_hi, hd1_lo, hd1_hi, hd2_lo, hd2m, hba, ha1]
  . have hd2m : d2 <= m - 2 := by omega
    zify [ha1, hd1m, hd2m, hm2, show 1 <= m by omega, show 1 <= 4 * m by omega, show 2 <= 4 * m by omega, show m - 1 <= (m - 1) * a + (a - 1) by nlinarith] at hm_lo hm_hi hd1_lo hd1_hi hd2_lo hd2m hB_sum heC1 heC2 he12 hcr1 hcr2 heR h2w1 h27w2 ha_eq
    have hsum : 702 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (351 * (4 * (m + d1) + (m - 2 - d1) * (m + d1)) + 54 * (26 * (m + d2) + (m - 2 - d2) * (m + d2)) + 702 * ((m + d2) * w1 + 3 * (m + d1 + (m + d2))) + 702 * ((a + (a - 1)) * w1) + 702 * ((a + (a - 1)) * w2) + 702 * ((m - 1) * a + (a - 1) - (m - 1))) := by linarith only [hB_sum, heC1, heC2, he12, hcr1, hcr2, heR]
    have hw1_e : 702 * ((m + d2 + a + (a - 1)) * (w1 : ℤ)) <= 351 * ((m + d2 + a + (a - 1)) * (m + d1 + 4)) := by
      have hnn : (0 : ℤ) <= m + d2 + a + (a - 1) := by linarith only [hm_lo, hd2_lo, ha1]
      have hmul := mul_le_mul_of_nonneg_left h2w1 hnn; linarith only [hmul]
    have hw2_e : 702 * ((a + (a - 1)) * (w2 : ℤ)) <= 26 * ((a + (a - 1)) * (2 * (m + d2) + 54)) := by
      have hnn : (0 : ℤ) <= a + (a - 1) := by linarith only [ha1]
      have hmul := mul_le_mul_of_nonneg_left h27w2 hnn; linarith only [hmul]
    have hpoly : 702 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (351 * (4 * (m + d1) + (m - 2 - d1) * (m + d1)) + 54 * (26 * (m + d2) + (m - 2 - d2) * (m + d2)) + 351 * ((m + d2 + a + (a - 1)) * (m + d1 + 4)) + 702 * (3 * (m + d1 + (m + d2))) + 26 * ((a + (a - 1)) * (2 * (m + d2) + 54)) + 702 * ((m - 1) * a + (a - 1) - (m - 1))) := by linarith only [hsum, hw1_e, hw2_e]
    nlinarith only [hpoly, ha_eq, hm_lo, hm_hi, hd1_lo, hd1_hi, hd2_lo, hd2m, ha1]
private lemma r3a1 (m d1 d2 d3 w1 w2 w3 eC1 eC2 eC3 e12 e13 e23 cr1 cr2 cr3 eR : ℕ)
    (hm_lo : 36 <= m) (hd1_lo : 4 <= d1) (hd1_hi : d1 <= 7) (hd12 : d1 <= d2) (hd23 : d2 <= d3)
    (hle3 : m + d1 + (m + d2) + (m + d3) <= 4 * m - 2)
    (hB_sum : (4 * m - 1) * (4 * m - 2) <= 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + cr1 + cr2 + cr3 + eR))
    (heC1 : 3 * eC1 <= 6 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 3 * eC2 <= 6 * (m + d2) + (m - 2 - d2) * (m + d2))
    (heC3 : 3 * eC3 <= 6 * (m + d3) + (m - 2 - d3) * (m + d3))
    (he12 : e12 <= (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (he13 : e13 <= (m + d3) * w1 + 3 * (m + d1 + (m + d3)))
    (he23 : e23 <= (m + d3) * w2 + 3 * (m + d2 + (m + d3)))
    (hcr1 : cr1 <= (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w1)
    (hcr2 : cr2 <= (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w2)
    (hcr3 : cr3 <= (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w3)
    (heR : eR <= (m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3))
    (h7w1 : 7 * w1 <= 2 * (m + d1) + 12)
    (h7w2 : 7 * w2 <= 2 * (m + d2) + 12)
    (h7w3 : 7 * w3 <= 2 * (m + d3) + 12) : False := by
  set a := m - 1 - d1 - d2 - d3
  have ha_eq : a + d1 + d2 + d3 + 1 = m := by omega
  have hb_eq : m - 2 - d1 - d2 - d3 = a - 1 := by omega
  rw [hb_eq] at hcr1 hcr2 hcr3 heR
  have ha1 : 1 <= a := by omega
  have hd1m : d1 <= m - 2 := by omega
  have hd2m : d2 <= m - 2 := by omega
  have hd3m : d3 <= m - 2 := by omega
  have hm2 : 2 <= m := by omega
  zify [ha1, hd1m, hd2m, hd3m, hm2, show 1 <= 4 * m by omega, show 2 <= 4 * m by omega] at hm_lo hd1_lo hd1_hi hd12 hd23 hB_sum heC1 heC2 heC3 he12 he13 he23 hcr1 hcr2 hcr3 heR h7w1 h7w2 h7w3 ha_eq
  have hsum : 21 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (7 * (6 * (m + d1) + (m - 2 - d1) * (m + d1)) + 7 * (6 * (m + d2) + (m - 2 - d2) * (m + d2)) + 7 * (6 * (m + d3) + (m - 2 - d3) * (m + d3)) + 21 * ((m + d2) * w1 + 3 * (m + d1 + (m + d2))) + 21 * ((m + d3) * w1 + 3 * (m + d1 + (m + d3))) + 21 * ((m + d3) * w2 + 3 * (m + d2 + (m + d3))) + 21 * ((a + (a - 1)) * w1) + 21 * ((a + (a - 1)) * w2) + 21 * ((a + (a - 1)) * w3) + 21 * (a * (a - 1))) := by linarith only [hB_sum, heC1, heC2, heC3, he12, he13, he23, hcr1, hcr2, hcr3, heR]
  have hw1_e : 21 * ((m + d2 + (m + d3) + a + (a - 1)) * (w1 : ℤ)) <= 3 * ((m + d2 + (m + d3) + a + (a - 1)) * (2 * (m + d1) + 12)) := by
    have hmul := mul_le_mul_of_nonneg_left h7w1 (show (0 : ℤ) <= m + d2 + (m + d3) + a + (a - 1) by linarith only [hm_lo, hd1_lo, hd12, hd23, ha1]); linarith only [hmul]
  have hw2_e : 21 * ((m + d3 + a + (a - 1)) * (w2 : ℤ)) <= 3 * ((m + d3 + a + (a - 1)) * (2 * (m + d2) + 12)) := by
    have hmul := mul_le_mul_of_nonneg_left h7w2 (show (0 : ℤ) <= m + d3 + a + (a - 1) by linarith only [hm_lo, hd1_lo, hd12, hd23, ha1]); linarith only [hmul]
  have hw3_e : 21 * ((a + (a - 1)) * (w3 : ℤ)) <= 3 * ((a + (a - 1)) * (2 * (m + d3) + 12)) := by
    have hmul := mul_le_mul_of_nonneg_left h7w3 (show (0 : ℤ) <= a + (a - 1) by linarith only [ha1]); linarith only [hmul]
  have hpoly : 21 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (7 * (6 * (m + d1) + (m - 2 - d1) * (m + d1)) + 7 * (6 * (m + d2) + (m - 2 - d2) * (m + d2)) + 7 * (6 * (m + d3) + (m - 2 - d3) * (m + d3)) + 3 * ((m + d2 + (m + d3) + a + (a - 1)) * (2 * (m + d1) + 12)) + 3 * ((m + d3 + a + (a - 1)) * (2 * (m + d2) + 12)) + 3 * ((a + (a - 1)) * (2 * (m + d3) + 12)) + 21 * (3 * (m + d1 + (m + d2)) + 3 * (m + d1 + (m + d3)) + 3 * (m + d2 + (m + d3))) + 21 * (a * (a - 1))) := by linarith only [hsum, hw1_e, hw2_e, hw3_e]
  nlinarith only [hpoly, ha_eq, hm_lo, hd1_lo, hd1_hi, hd12, hd23, ha1]
private lemma r3a2 (m d1 d2 d3 w1 w2 w3 eC1 eC2 eC3 e12 e13 e23 cr1 cr2 cr3 eR : ℕ)
    (hm_lo : 36 <= m) (hd1_lo : 1 <= d1) (hd1_hi : d1 <= 3) (hd2_lo : 9 <= d2) (hd23 : d2 <= d3)
    (hle3 : m + d1 + (m + d2) + (m + d3) <= 4 * m - 2)
    (hB_sum : (4 * m - 1) * (4 * m - 2) <= 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + cr1 + cr2 + cr3 + eR))
    (heC1 : 2 * eC1 <= 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 6 * eC2 <= 12 * (m + d2) + (m - 2 - d2) * (m + d2))
    (heC3 : 6 * eC3 <= 12 * (m + d3) + (m - 2 - d3) * (m + d3))
    (he12 : e12 <= (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (he13 : e13 <= (m + d3) * w1 + 3 * (m + d1 + (m + d3)))
    (he23 : e23 <= (m + d3) * w2 + 3 * (m + d2 + (m + d3)))
    (hcr1 : cr1 <= (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w1)
    (hcr2 : cr2 <= (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w2)
    (hcr3 : cr3 <= (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w3)
    (heR : eR <= (m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3))
    (h2w1 : 2 * w1 <= m + d1 + 2)
    (h6w2 : 6 * w2 <= m + d2 + 12)
    (h6w3 : 6 * w3 <= m + d3 + 12) : False := by
  set a := m - 1 - d1 - d2 - d3
  have ha_eq : a + d1 + d2 + d3 + 1 = m := by omega
  have hb_eq : m - 2 - d1 - d2 - d3 = a - 1 := by omega
  rw [hb_eq] at hcr1 hcr2 hcr3 heR
  have ha1 : 1 <= a := by omega
  have hd1m : d1 <= m - 2 := by omega
  have hd2m : d2 <= m - 2 := by omega
  have hd3m : d3 <= m - 2 := by omega
  have hm2 : 2 <= m := by omega
  zify [ha1, hd1m, hd2m, hd3m, hm2, show 1 <= 4 * m by omega, show 2 <= 4 * m by omega] at hm_lo hd1_lo hd1_hi hd2_lo hd23 hB_sum heC1 heC2 heC3 he12 he13 he23 hcr1 hcr2 hcr3 heR h2w1 h6w2 h6w3 ha_eq
  have hsum : 6 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (3 * (4 * (m + d1) + (m - 2 - d1) * (m + d1)) + (12 * (m + d2) + (m - 2 - d2) * (m + d2)) + (12 * (m + d3) + (m - 2 - d3) * (m + d3)) + 6 * ((m + d2) * w1 + 3 * (m + d1 + (m + d2))) + 6 * ((m + d3) * w1 + 3 * (m + d1 + (m + d3))) + 6 * ((m + d3) * w2 + 3 * (m + d2 + (m + d3))) + 6 * ((a + (a - 1)) * w1) + 6 * ((a + (a - 1)) * w2) + 6 * ((a + (a - 1)) * w3) + 6 * (a * (a - 1))) := by linarith only [hB_sum, heC1, heC2, heC3, he12, he13, he23, hcr1, hcr2, hcr3, heR]
  have hw1_e : 6 * ((m + d2 + (m + d3) + a + (a - 1)) * (w1 : ℤ)) <= 3 * ((m + d2 + (m + d3) + a + (a - 1)) * (m + d1 + 2)) := by
    have hmul := mul_le_mul_of_nonneg_left h2w1 (show (0 : ℤ) <= m + d2 + (m + d3) + a + (a - 1) by linarith only [hm_lo, hd2_lo, hd23, ha1]); linarith only [hmul]
  have hw2_e : 6 * ((m + d3 + a + (a - 1)) * (w2 : ℤ)) <= (m + d3 + a + (a - 1)) * (m + d2 + 12) := by
    have hmul := mul_le_mul_of_nonneg_left h6w2 (show (0 : ℤ) <= m + d3 + a + (a - 1) by linarith only [hm_lo, hd2_lo, hd23, ha1]); linarith only [hmul]
  have hw3_e : 6 * ((a + (a - 1)) * (w3 : ℤ)) <= (a + (a - 1)) * (m + d3 + 12) := by
    have hmul := mul_le_mul_of_nonneg_left h6w3 (show (0 : ℤ) <= a + (a - 1) by linarith only [ha1]); linarith only [hmul]
  have hpoly : 6 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (3 * (4 * (m + d1) + (m - 2 - d1) * (m + d1)) + (12 * (m + d2) + (m - 2 - d2) * (m + d2)) + (12 * (m + d3) + (m - 2 - d3) * (m + d3)) + 3 * ((m + d2 + (m + d3) + a + (a - 1)) * (m + d1 + 2)) + (m + d3 + a + (a - 1)) * (m + d2 + 12) + (a + (a - 1)) * (m + d3 + 12) + 6 * (3 * (m + d1 + (m + d2)) + 3 * (m + d1 + (m + d3)) + 3 * (m + d2 + (m + d3))) + 6 * (a * (a - 1))) := by linarith only [hsum, hw1_e, hw2_e, hw3_e]
  nlinarith only [hpoly, ha_eq, hm_lo, hd1_lo, hd1_hi, hd2_lo, hd23, ha1]
private lemma r3a3 (m d1 d2 d3 w1 w2 w3 eC1 eC2 eC3 e12 e13 e23 cr1 cr2 cr3 eR : ℕ)
    (hm_lo : 36 <= m) (hm_hi : m <= 139) (hd1_lo : 1 <= d1) (hd1_hi : d1 <= 3)
    (hd12 : d1 <= d2) (hd2_hi : d2 <= 8) (hd3_lo : 22 <= d3)
    (hle3 : m + d1 + (m + d2) + (m + d3) <= 4 * m - 2)
    (hB_sum : (4 * m - 1) * (4 * m - 2) <= 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + cr1 + cr2 + cr3 + eR))
    (heC1 : 2 * eC1 <= 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : if d2 = 1 then 2 * eC2 <= 4 * (m + 1) + (m - 3) * (m + 1)
            else 2 * eC2 <= 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (heC2_t : 3 * eC2 <= 6 * (m + d2) + (m - 2 - d2) * (m + d2) \/ d2 <= 2)
    (heC3 : 12 * eC3 <= 24 * (m + d3) + (m - 2 - d3) * (m + d3))
    (he12 : (m - 1) * e12 <= if d1 = 1 /\ d2 = 1 then (m - 1) * ((m + 1) * (m + 1) / 2)
            else if d1 < d2 then (m + d2) * ((m - 1) * w1 + 2 * (m + d1))
            else (m - 1) * ((m + d2) * (w1 + 2) + 3 * (m + d1 + (m + d2))))
    (he13 : (m - 1) * e13 <= (m + d3) * ((m - 1) * w1 + 2 * (m + d1)))
    (he23 : (m - 1) * e23 <= (m + d3) * ((m - 1) * w2 + 2 * (m + d2)))
    (hcr1 : cr1 <= (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w1)
    (hcr2 : cr2 <= (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w2)
    (hcr3 : cr3 <= (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w3)
    (heR : eR <= (m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3))
    (hw1_b : (d1 + 3) * w1 <= 2 * (m + d1))
    (hw2_b : (d2 + 3) * w2 <= 2 * (m + d2))
    (hw3_b : 25 * w3 <= 2 * (m + d3)) : False := by
  set a := m - 1 - d1 - d2 - d3
  have ha_eq : a + d1 + d2 + d3 + 1 = m := by omega
  have hb_eq : m - 2 - d1 - d2 - d3 = a - 1 := by omega
  rw [hb_eq] at hcr1 hcr2 hcr3 heR
  have ha1 : 1 <= a := by omega
  have hd1m : d1 <= m - 2 := by omega
  have hd2m : d2 <= m - 2 := by omega
  have hd3m : d3 <= m - 2 := by omega
  have hm1 : 1 <= m := by omega
  have hB_H : (m - 1) * ((4 * m - 1) * (4 * m - 2)) ≤
      3 * ((m - 1) * eC1 + (m - 1) * eC2 + (m - 1) * eC3 + (m - 1) * e12 + (m - 1) * e13 + (m - 1) * e23 +
        (m - 1) * cr1 + (m - 1) * cr2 + (m - 1) * cr3 + (m - 1) * eR) := by
    have := Nat.mul_le_mul_left (m - 1) hB_sum; linarith only [this]
  have hm2 : 2 <= m := by omega
  have he13_lin : e13 <= (m + d3) * (w1 + 3) := by
    have h1 : 2 * (m + d1) <= 3 * (m - 1) := by omega
    have h2 : (m - 1) * e13 <= (m - 1) * ((m + d3) * (w1 + 3)) := by
      have hmul := Nat.mul_le_mul_left (m + d3) (Nat.add_le_add_left h1 ((m - 1) * w1))
      linarith only [he13, hmul]
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have he23_lin : e23 <= (m + d3) * (w2 + 3) := by
    have h1 : 2 * (m + d2) <= 3 * (m - 1) := by omega
    have h2 : (m - 1) * e23 <= (m - 1) * ((m + d3) * (w2 + 3)) := by
      have hmul := Nat.mul_le_mul_left (m + d3) (Nat.add_le_add_left h1 ((m - 1) * w2))
      linarith only [he23, hmul]
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  by_cases h11 : d1 = 1 /\ d2 = 1
  . obtain ⟨rfl, rfl⟩ := h11
    rw [if_pos rfl] at heC2; rw [if_pos ⟨rfl, rfl⟩] at he12
    have he12_0 : e12 <= (m + 1) * (m + 1) / 2 := Nat.le_of_mul_le_mul_left he12 (by omega)
    have hsq : 2 * ((m + 1) * (m + 1) / 2) <= (m + 1) * (m + 1) := mul_div_le _ 2
    have he12' : 2 * e12 <= (m + 1) * (m + 1) := by omega
    zify [ha1, hd1m, hd2m, hd3m, hm1, hm2, show 3 <= m by omega, show 1 <= 4 * m by omega, show 2 <= 4 * m by omega] at hm_lo hm_hi hd3_lo hB_sum heC1 heC2 heC3 he12' he13_lin he23_lin hcr1 hcr2 hcr3 heR hw1_b hw2_b hw3_b ha_eq
    have hsum : 300 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (150 * (4 * (m + 1) + (m - 3) * (m + 1)) + 150 * (4 * (m + 1) + (m - 3) * (m + 1)) + 25 * (24 * (m + d3) + (m - 2 - d3) * (m + d3)) + 150 * ((m + 1) * (m + 1)) + 300 * ((m + d3) * (w1 + 3)) + 300 * ((m + d3) * (w2 + 3)) + 300 * ((a + (a - 1)) * w1) + 300 * ((a + (a - 1)) * w2) + 300 * ((a + (a - 1)) * w3) + 300 * (a * (a - 1))) := by linarith only [hB_sum, heC1, heC2, heC3, he12', he13_lin, he23_lin, hcr1, hcr2, hcr3, heR]
    have hw1_e : 300 * ((m + d3 + a + (a - 1)) * (w1 : ℤ)) <= 150 * ((m + d3 + a + (a - 1)) * (m + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hw1_b (show (0 : ℤ) <= m + d3 + a + (a - 1) by linarith only [hm_lo, hd3_lo, ha1]); linarith only [hmul]
    have hw2_e : 300 * ((m + d3 + a + (a - 1)) * (w2 : ℤ)) <= 150 * ((m + d3 + a + (a - 1)) * (m + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hw2_b (show (0 : ℤ) <= m + d3 + a + (a - 1) by linarith only [hm_lo, hd3_lo, ha1]); linarith only [hmul]
    have hw3_e : 300 * ((a + (a - 1)) * (w3 : ℤ)) <= 24 * ((a + (a - 1)) * (m + d3)) := by
      have hmul := mul_le_mul_of_nonneg_left hw3_b (show (0 : ℤ) <= a + (a - 1) by linarith only [ha1]); linarith only [hmul]
    have hpoly : 300 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (150 * (4 * (m + 1) + (m - 3) * (m + 1)) + 150 * (4 * (m + 1) + (m - 3) * (m + 1)) + 25 * (24 * (m + d3) + (m - 2 - d3) * (m + d3)) + 150 * ((m + 1) * (m + 1)) + 300 * ((m + d3) * 3) + 300 * ((m + d3) * 3) + 150 * ((m + d3 + a + (a - 1)) * (m + 1)) + 150 * ((m + d3 + a + (a - 1)) * (m + 1)) + 24 * ((a + (a - 1)) * (m + d3)) + 300 * (a * (a - 1))) := by linarith only [hsum, hw1_e, hw2_e, hw3_e]
    nlinarith only [hpoly, ha_eq, hm_lo, hm_hi, hd3_lo, ha1]
  . rw [if_neg h11] at he12
    have hw2_5 : 5 * w2 <= 2 * (m + d2) := by
      have hd2_2 : 2 <= d2 := by omega
      have : 5 * w2 <= (d2 + 3) * w2 := Nat.mul_le_mul_right w2 (by omega)
      omega
    have hw1_4 : 4 * w1 <= 2 * (m + d1) := by
      have : 4 * w1 <= (d1 + 3) * w1 := Nat.mul_le_mul_right w1 (by omega)
      omega
    have heC2' : 2 * eC2 <= 4 * (m + d2) + (m - 2 - d2) * (m + d2) := by
      split_ifs at heC2 with h21
      . omega
      . exact heC2
    by_cases hlt : d1 < d2
    . rw [if_pos hlt] at he12
      have he12_lin : e12 <= (m + d2) * (w1 + 3) := by
        have h1 : 2 * (m + d1) <= 3 * (m - 1) := by omega
        have h2 : (m - 1) * e12 <= (m - 1) * ((m + d2) * (w1 + 3)) := by
          have hmul := Nat.mul_le_mul_left (m + d2) (Nat.add_le_add_left h1 ((m - 1) * w1))
          linarith only [he12, hmul]
        exact Nat.le_of_mul_le_mul_left h2 (by omega)
      by_cases hd2_2 : d2 = 2
      . subst hd2_2; have hd1_1 : d1 = 1 := (by omega); subst hd1_1
        zify [ha1, hd1m, hd2m, hd3m, hm1, hm2, show 3 <= m by omega, show 4 <= m by omega, show 1 <= 4 * m by omega, show 2 <= 4 * m by omega] at hm_lo hm_hi hd3_lo hB_sum heC1 heC2' heC3 he12_lin he13_lin he23_lin hcr1 hcr2 hcr3 heR hw1_4 hw2_5 hw3_b ha_eq
        have hsum : 300 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (150 * (4 * (m + 1) + (m - 3) * (m + 1)) + 150 * (4 * (m + 2) + (m - 4) * (m + 2)) + 25 * (24 * (m + d3) + (m - 2 - d3) * (m + d3)) + 300 * ((m + 2) * (w1 + 3)) + 300 * ((m + d3) * (w1 + 3)) + 300 * ((m + d3) * (w2 + 3)) + 300 * ((a + (a - 1)) * w1) + 300 * ((a + (a - 1)) * w2) + 300 * ((a + (a - 1)) * w3) + 300 * (a * (a - 1))) := by linarith only [hB_sum, heC1, heC2', heC3, he12_lin, he13_lin, he23_lin, hcr1, hcr2, hcr3, heR]
        have hw1_e : 300 * ((m + 2 + (m + d3) + a + (a - 1)) * (w1 : ℤ)) <= 150 * ((m + 2 + (m + d3) + a + (a - 1)) * (m + 1)) := by
          have hmul := mul_le_mul_of_nonneg_left hw1_4 (show (0 : ℤ) <= m + 2 + (m + d3) + a + (a - 1) by linarith only [hm_lo, hd3_lo, ha1]); linarith only [hmul]
        have hw2_e : 300 * ((m + d3 + a + (a - 1)) * (w2 : ℤ)) <= 120 * ((m + d3 + a + (a - 1)) * (m + 2)) := by
          have hmul := mul_le_mul_of_nonneg_left hw2_5 (show (0 : ℤ) <= m + d3 + a + (a - 1) by linarith only [hm_lo, hd3_lo, ha1]); linarith only [hmul]
        have hw3_e : 300 * ((a + (a - 1)) * (w3 : ℤ)) <= 24 * ((a + (a - 1)) * (m + d3)) := by
          have hmul := mul_le_mul_of_nonneg_left hw3_b (show (0 : ℤ) <= a + (a - 1) by linarith only [ha1]); linarith only [hmul]
        have hpoly : 300 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (150 * (4 * (m + 1) + (m - 3) * (m + 1)) + 150 * (4 * (m + 2) + (m - 4) * (m + 2)) + 25 * (24 * (m + d3) + (m - 2 - d3) * (m + d3)) + 300 * ((m + 2) * 3) + 300 * ((m + d3) * 3) + 300 * ((m + d3) * 3) + 150 * ((m + 2 + (m + d3) + a + (a - 1)) * (m + 1)) + 120 * ((m + d3 + a + (a - 1)) * (m + 2)) + 24 * ((a + (a - 1)) * (m + d3)) + 300 * (a * (a - 1))) := by linarith only [hsum, hw1_e, hw2_e, hw3_e]
        nlinarith only [hpoly, ha_eq, hm_lo, hm_hi, hd3_lo, ha1]
      . have hd2_3 : 3 <= d2 := by omega
        have heC2_3 : 3 * eC2 <= 6 * (m + d2) + (m - 2 - d2) * (m + d2) := by
          rcases heC2_t with h | h
          . exact h
          . omega
        have hw2_6 : 6 * w2 <= 2 * (m + d2) := by
          have : 6 * w2 <= (d2 + 3) * w2 := Nat.mul_le_mul_right w2 (by omega)
          omega
        zify [ha1, hd1m, hd2m, hd3m, hm1, hm2, show 1 <= 4 * m by omega, show 2 <= 4 * m by omega] at hm_lo hm_hi hd1_lo hd1_hi hd2_3 hd2_hi hd3_lo hB_sum heC1 heC2_3 heC3 he12_lin he13_lin he23_lin hcr1 hcr2 hcr3 heR hw1_4 hw2_6 hw3_b ha_eq
        have hsum : 300 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (150 * (4 * (m + d1) + (m - 2 - d1) * (m + d1)) + 100 * (6 * (m + d2) + (m - 2 - d2) * (m + d2)) + 25 * (24 * (m + d3) + (m - 2 - d3) * (m + d3)) + 300 * ((m + d2) * (w1 + 3)) + 300 * ((m + d3) * (w1 + 3)) + 300 * ((m + d3) * (w2 + 3)) + 300 * ((a + (a - 1)) * w1) + 300 * ((a + (a - 1)) * w2) + 300 * ((a + (a - 1)) * w3) + 300 * (a * (a - 1))) := by linarith only [hB_sum, heC1, heC2_3, heC3, he12_lin, he13_lin, he23_lin, hcr1, hcr2, hcr3, heR]
        have hw1_e : 300 * ((m + d2 + (m + d3) + a + (a - 1)) * (w1 : ℤ)) <= 150 * ((m + d2 + (m + d3) + a + (a - 1)) * (m + d1)) := by
          have hmul := mul_le_mul_of_nonneg_left hw1_4 (show (0 : ℤ) <= m + d2 + (m + d3) + a + (a - 1) by linarith only [hm_lo, hd2_3, hd3_lo, ha1]); linarith only [hmul]
        have hw2_e : 300 * ((m + d3 + a + (a - 1)) * (w2 : ℤ)) <= 100 * ((m + d3 + a + (a - 1)) * (m + d2)) := by
          have hmul := mul_le_mul_of_nonneg_left hw2_6 (show (0 : ℤ) <= m + d3 + a + (a - 1) by linarith only [hm_lo, hd3_lo, ha1]); linarith only [hmul]
        have hw3_e : 300 * ((a + (a - 1)) * (w3 : ℤ)) <= 24 * ((a + (a - 1)) * (m + d3)) := by
          have hmul := mul_le_mul_of_nonneg_left hw3_b (show (0 : ℤ) <= a + (a - 1) by linarith only [ha1]); linarith only [hmul]
        have hpoly : 300 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (150 * (4 * (m + d1) + (m - 2 - d1) * (m + d1)) + 100 * (6 * (m + d2) + (m - 2 - d2) * (m + d2)) + 25 * (24 * (m + d3) + (m - 2 - d3) * (m + d3)) + 300 * ((m + d2) * 3) + 300 * ((m + d3) * 3) + 300 * ((m + d3) * 3) + 150 * ((m + d2 + (m + d3) + a + (a - 1)) * (m + d1)) + 100 * ((m + d3 + a + (a - 1)) * (m + d2)) + 24 * ((a + (a - 1)) * (m + d3)) + 300 * (a * (a - 1))) := by linarith only [hsum, hw1_e, hw2_e, hw3_e]
        nlinarith only [hpoly, ha_eq, hm_lo, hm_hi, hd1_lo, hd1_hi, hd2_3, hd2_hi, hd3_lo, ha1]
    . rw [if_neg hlt] at he12
      have hd_eq : d1 = d2 := by omega
      subst hd_eq
      have he12_0 : e12 <= (m + d1) * (w1 + 2) + 3 * (m + d1 + (m + d1)) := Nat.le_of_mul_le_mul_left he12 (by omega)
      have hd1_2 : 2 <= d1 := by omega
      have hw1_5 : 5 * w1 <= 2 * (m + d1) := by
        have : 5 * w1 <= (d1 + 3) * w1 := Nat.mul_le_mul_right w1 (by omega); omega
      zify [ha1, hd1m, hd2m, hd3m, hm1, hm2, show 1 <= 4 * m by omega, show 2 <= 4 * m by omega] at hm_lo hm_hi hd1_2 hd1_hi hd3_lo hB_sum heC1 heC2' heC3 he12_0 he13_lin he23_lin hcr1 hcr2 hcr3 heR hw1_5 hw2_5 hw3_b ha_eq
      have hsum : 300 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (150 * (4 * (m + d1) + (m - 2 - d1) * (m + d1)) + 150 * (4 * (m + d1) + (m - 2 - d1) * (m + d1)) + 25 * (24 * (m + d3) + (m - 2 - d3) * (m + d3)) + 300 * ((m + d1) * (w1 + 2) + 3 * (m + d1 + (m + d1))) + 300 * ((m + d3) * (w1 + 3)) + 300 * ((m + d3) * (w2 + 3)) + 300 * ((a + (a - 1)) * w1) + 300 * ((a + (a - 1)) * w2) + 300 * ((a + (a - 1)) * w3) + 300 * (a * (a - 1))) := by linarith only [hB_sum, heC1, heC2', heC3, he12_0, he13_lin, he23_lin, hcr1, hcr2, hcr3, heR]
      have hw1_e : 300 * ((m + d1 + (m + d3) + a + (a - 1)) * (w1 : ℤ)) <= 120 * ((m + d1 + (m + d3) + a + (a - 1)) * (m + d1)) := by
        have hmul := mul_le_mul_of_nonneg_left hw1_5 (show (0 : ℤ) <= m + d1 + (m + d3) + a + (a - 1) by linarith only [hm_lo, hd1_2, hd3_lo, ha1]); linarith only [hmul]
      have hw2_e : 300 * ((m + d3 + a + (a - 1)) * (w2 : ℤ)) <= 120 * ((m + d3 + a + (a - 1)) * (m + d1)) := by
        have hmul := mul_le_mul_of_nonneg_left hw2_5 (show (0 : ℤ) <= m + d3 + a + (a - 1) by linarith only [hm_lo, hd3_lo, ha1]); linarith only [hmul]
      have hw3_e : 300 * ((a + (a - 1)) * (w3 : ℤ)) <= 24 * ((a + (a - 1)) * (m + d3)) := by
        have hmul := mul_le_mul_of_nonneg_left hw3_b (show (0 : ℤ) <= a + (a - 1) by linarith only [ha1]); linarith only [hmul]
      have hpoly : 300 * ((4 * (m : ℤ) - 1) * (4 * m - 2)) <= 3 * (150 * (4 * (m + d1) + (m - 2 - d1) * (m + d1)) + 150 * (4 * (m + d1) + (m - 2 - d1) * (m + d1)) + 25 * (24 * (m + d3) + (m - 2 - d3) * (m + d3)) + 300 * (2 * (m + d1) + 3 * (m + d1 + (m + d1))) + 300 * ((m + d3) * 3) + 300 * ((m + d3) * 3) + 120 * ((m + d1 + (m + d3) + a + (a - 1)) * (m + d1)) + 120 * ((m + d3 + a + (a - 1)) * (m + d1)) + 24 * ((a + (a - 1)) * (m + d3)) + 300 * (a * (a - 1))) := by linarith only [hsum, hw1_e, hw2_e, hw3_e]
      nlinarith only [hpoly, ha_eq, hm_lo, hm_hi, hd1_2, hd1_hi, hd3_lo, ha1]
private lemma wPA (m d k1 k2 : ℕ) (hm : 10 <= m) (hd : 1 <= d) (h1 : 3 <= k1) (hle : k1 <= k2) :
    wPure m d k2 <= wPure m d k1 := by
  unfold wPure
  rw [if_pos h1, if_pos (le_trans h1 hle)]
  apply min_le_min_left
  unfold wH33
  have hmono_b1 : (m + d - k2 + 2 + (m + d) / (k2 - 1)) / 3 <= (m + d - k1 + 2 + (m + d) / (k1 - 1)) / 3 := by
    have hdiv : (m + d) / (k2 - 1) <= (m + d) / (k1 - 1) := Nat.div_le_div_left (by omega) (by omega)
    omega
  split_ifs with h2L h2a h2b h1L h1a h1b h1L' h1a' h1b' h1L'' h1a'' h1b''
  all_goals try exact hmono_b1
  all_goals try exact le_trans (min_le_left _ _) hmono_b1
  all_goals try (apply min_le_min hmono_b1; apply Nat.div_le_div_right; omega)
  all_goals try (apply min_le_min hmono_b1; apply Nat.div_le_div_left <;> omega)
  all_goals try (
    apply le_min (le_trans (min_le_left _ _) hmono_b1)
    apply le_trans (min_le_right _ _)
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k1 + 3)]
    have h1 : ((m + d + 2 * d + 3 - k2) / (d + 3)) * (k1 + 3) <= ((m + d + 2 * d + 3 - k2) / (d + 3)) * (2 * (d + 3)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 * ((d + 3) * ((m + d + 2 * d + 3 - k2) / (d + 3))) <= 2 * (m + d + 2 * d + 3 - k2) :=
      Nat.mul_le_mul_left 2 (mul_div_le _ _)
    have h3 : m + d + 2 * d + 3 - k2 <= m + d := by omega
    linarith only [h1, h2, h3])
  all_goals try (
    have hdiv1 : (m + d) / (k2 - 1) < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hb2_le1 : (m + d - k2 + 2 + (m + d) / (k2 - 1)) / 3 <= 1 := by omega
    apply le_min hmono_b1
    apply le_trans hb2_le1
    first
    | exact (Nat.le_div_iff_mul_le (by omega : 0 < d + 3)).mpr (by omega)
    | exact (Nat.le_div_iff_mul_le (by omega : 0 < k1 + 3)).mpr (by omega))
  all_goals omega
private lemma sum_w_cap_le_of_exc {aR bR w_cap W_tot N_exc : ℕ}
    (w : Fin aR ⊕ Fin bR -> ℕ) (hw_max : ∀ v, w v <= W_tot)
    (hExc : (univ.filter fun v : Fin aR ⊕ Fin bR => w_cap < w v).card <= N_exc) :
    ∑ v : Fin aR ⊕ Fin bR, w v ≤
      (∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap) + N_exc * (W_tot - w_cap) := by
  have hpt : ∀ v : Fin aR ⊕ Fin bR, w v <= min (w v) w_cap + (if w_cap < w v then W_tot - w_cap else 0) := fun v => by
    have := hw_max v; split_ifs <;> omega
  calc ∑ v, w v <= ∑ v, (min (w v) w_cap + if w_cap < w v then W_tot - w_cap else 0) :=
        sum_le_sum fun v _ => hpt v
    _ = (∑ v, min (w v) w_cap) + ∑ v, (if w_cap < w v then W_tot - w_cap else 0) := sum_add_distrib
    _ = (∑ v, min (w v) w_cap) + (univ.filter fun v : Fin aR ⊕ Fin bR => w_cap < w v).card * (W_tot - w_cap) := by
        congr 1; rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
    _ <= (∑ v, min (w v) w_cap) + N_exc * (W_tot - w_cap) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hExc) _
private lemma p2CD {aR bR D C w_cap eP E_rem : ℕ}
    (hab : 2 <= aR + bR) (hC_ge : D * w_cap <= C)
    (R : SimpleGraph (Fin aR ⊕ Fin bR)) (w : Fin aR ⊕ Fin bR -> ℕ)
    (hsum_w : ∑ v : Fin aR ⊕ Fin bR, w v <= (∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap) + eP)
    (hE_rem : E_rem <= bipEL R univ + ∑ v : Fin aR ⊕ Fin bR, w v)
    (hC_lt : (aR + bR - 2) * C + D * (2 * w_cap + eP) < D * E_rem) :
    p2L (univ : Finset (Fin aR ⊕ Fin bR)) (fun v => C - D * min (w v) w_cap) <
      D * bipEL R univ := by
  let u : Fin aR ⊕ Fin bR -> ℕ := fun v => C - D * min (w v) w_cap
  have hcard : (univ : Finset (Fin aR ⊕ Fin bR)).card = aR + bR := by simp
  have hsum_min : ∑ v : Fin aR ⊕ Fin bR, u v + D * ∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap = (aR + bR) * C := by
    rw [mul_sum, ← sum_add_distrib]
    have hpt : ∀ v : Fin aR ⊕ Fin bR, u v + D * min (w v) w_cap = C := fun v =>
      Nat.sub_add_cancel (le_trans (Nat.mul_le_mul_left D (min_le_right _ _)) hC_ge)
    simp_rw [hpt]; rw [sum_const, hcard, smul_eq_mul]
  have htop2_ge : 2 * (C - D * w_cap) ≤
      (((univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2)).max.getD 0) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [hcard]; omega : 1 < (univ : Finset (Fin aR ⊕ Fin bR)).card)
    have hmem : u x + u y ∈ (univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2) :=
      mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
    obtain ⟨mv, hmv⟩ := max_of_nonempty ⟨_, hmem⟩
    rw [hmv]; dsimp only [Option.getD]
    have hle : u x + u y <= mv := WithBot.coe_le_coe.mp (hmv ▸ Finset.le_max hmem)
    have hux : C - D * w_cap <= u x := by have := Nat.mul_le_mul_left D (min_le_right (w x) w_cap); dsimp only [u]; omega
    have huy : C - D * w_cap <= u y := by have := Nat.mul_le_mul_left D (min_le_right (w y) w_cap); dsimp only [u]; omega
    omega
  unfold p2L
  set top2 := (((univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)
  change (∑ v : Fin aR ⊕ Fin bR, u v) - top2 < D * bipEL R univ
  have hD_rem : D * E_rem <= D * bipEL R univ + D * (∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap) + D * eP := by
    have h1 := Nat.mul_le_mul_left D (le_trans hE_rem (Nat.add_le_add_left hsum_w _))
    linarith only [h1]
  by_cases hle : top2 <= ∑ v : Fin aR ⊕ Fin bR, u v
  . zify [hab, hC_ge, hle] at hsum_min htop2_ge hD_rem hC_lt ⊢
    linarith only [hsum_min, htop2_ge, hD_rem, hC_lt]
  . have hzero : (∑ v : Fin aR ⊕ Fin bR, u v) - top2 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
    rw [hzero]
    by_contra he0
    have he_eq : D * bipEL R univ = 0 := by omega
    rw [he_eq, zero_add] at hD_rem
    have hsm : ∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap <= (aR + bR) * w_cap := by
      calc _ <= ∑ _ : Fin aR ⊕ Fin bR, w_cap := sum_le_sum fun v _ => min_le_right _ _
        _ = (aR + bR) * w_cap := by rw [sum_const, hcard, smul_eq_mul]
    have hDsm := Nat.mul_le_mul_left D hsm
    zify [hab, hC_ge] at hD_rem hC_lt hDsm; nlinarith
private def cCR1 (m d D lam C aR : ℕ) : ℕ -> ℕ -> ℕ -> Bool
  | 0, _, _ => false
  | fuel + 1, wc, off =>
    let u := C - lam * wc - off
    if u < 2 * D then false
    else
      let delta := u / D + 1
      let okVZ := decide ((m + 3) / 2 <= delta) &&
        (decide (D * (m - 1) * aR <= u * (m - 1 + aR - 2)) ||
         chkTC D lam (C - off) wc 2 delta (m - 1) aR (fun j => min wc (wPure m d (delta + j - 2))))
      if okVZ then true
      else
        let q := u / D
        if decide (4 <= q) || (decide (d = 1) && decide (q = 3)) then
          let nw := min wc (wStep m d q)
          if wc <= nw then false
          else cCR1 m d D lam C aR fuel nw (off + D)
        else false
private lemma ic1 {a b aR bR m d D lam C : ℕ}
    (hm : 10 <= m) (hd : 1 <= d) (hD : 1 <= D) (hab : 3 <= aR + bR) (hbR_le : bR <= aR)
    (hCB : CB_T) (hCC : CCE_T)
    (hBG : BG_T) (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T) (hJVZ : JVZ_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycO B m d)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hRf : ∀ k' : ℕ, m <= k' -> ¬ (cycleGraph (2 * k') ⊑ R))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfA : ∀ u v, R.Adj u v -> B.Adj (f u) (f v))
    (hfD : ∀ v, ¬ inC C1 (f v))
    (hNM : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ z = f v}))
    (fuel wc off : ℕ) (S : Finset (Fin aR ⊕ Fin bR)) (hS3 : 3 <= S.card)
    (hw_S : letI : NeZero (m + d) := ⟨by omega⟩; ∀ v ∈ S, (attS C1 (f v)).card <= wc)
    (hphi_S : letI : NeZero (m + d) := ⟨by omega⟩
      p2L S (fun v => C - lam * (attS C1 (f v)).card - off) < D * bipEL R S)
    (hchk : cCR1 m d D lam C aR fuel wc off = true) : False := by
  letI : NeZero (m + d) := ⟨by omega⟩
  induction fuel generalizing wc off S with
  | zero => simp [cCR1] at hchk
  | succ fuel ih =>
    unfold cCR1 at hchk; dsimp only at hchk
    set u := C - lam * wc - off
    by_cases hu2 : u < 2 * D
    . rw [if_pos hu2] at hchk; simp at hchk
    . rw [if_neg hu2] at hchk
      have hu_ge2 : 2 * D <= u := by omega
      have humin_S : ∀ v ∈ S, u <= C - lam * (attS C1 (f v)).card - off := fun v hv => by
        have := Nat.mul_le_mul_left lam (hw_S v hv); dsimp only [u]; omega
      obtain ⟨K, hKS, hK4, hKc, hK2c, hK3c, hKph, hKdg⟩ :=
        reexC hD hu_ge2 hT2 hRb S _ hS3 humin_S hphi_S
      have hw_K : ∀ v ∈ K, (attS C1 (f v)).card <= wc := fun v hv => hw_S v (hKS hv)
      have hK_um : ∀ v ∈ K, u <= C - lam * (attS C1 (f v)).card - off := fun v hv => humin_S v (hKS hv)
      set delta := u / D + 1
      have hdeg_d : ∀ v ∈ K, delta <= (K.filter (R.Adj v)).card := fun v hv => by
        have hlt := Nat.div_lt_of_lt_mul (hKdg v hv); dsimp only [delta]; omega
      by_cases hok : (decide ((m + 3) / 2 <= delta) &&
          (decide (D * (m - 1) * aR <= u * (m - 1 + aR - 2)) ||
           chkTC D lam (C - off) wc 2 delta (m - 1) aR (fun j => min wc (wPure m d (delta + j - 2))))) = true
      . have h1 := (Bool.and_eq_true _ _).mp hok
        have hdvz : (m + 3) / 2 <= delta := of_decide_eq_true h1.1
        have huvz : D * ((m + 3) / 2 - 1) <= u :=
          le_trans (Nat.mul_le_mul_left D (by omega : (m + 3) / 2 - 1 <= u / D)) (mul_div_le u D)
        rcases (Bool.or_eq_true _ _).mp h1.2 with hdir | htc
        . have hdir' := of_decide_eq_true hdir
          have hmax : max aR bR = aR := max_eq_left hbR_le
          refine core_close_by_vz (by omega) hD hJVZ hRb hRf K _ hK4 hKc hK2c hK_um hKph hKdg huvz ?_
          rw [hmax]
          by_cases hma : m - 1 <= aR
          . rw [min_eq_left hma]; exact hdir'
          . rw [min_eq_right (by omega)]
            have ha2 : 2 <= aR := by
              obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < K.card)
              have hd0 := hdeg_d v0 hv0
              have hsub : K.filter (R.Adj v0) ⊆ univ.filter (fun z : Fin aR ⊕ Fin bR => z.isLeft ≠ v0.isLeft) := by
                intro z hz; simp only [mem_filter, mem_univ, true_and] at hz ⊢
                rcases hRb v0 z hz.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases v0 <;> cases z <;> simp at h1 h2 ⊢
              have hc : (univ.filter (fun z : Fin aR ⊕ Fin bR => z.isLeft ≠ v0.isLeft)).card <= aR := by
                cases v0 with
                | inl x0 =>
                  have heq : (univ.filter (fun z : Fin aR ⊕ Fin bR => z.isLeft ≠ (inl x0 : Fin aR ⊕ Fin bR).isLeft)).card = bR := by
                    convert (show (univ.image (inr : Fin bR -> Fin aR ⊕ Fin bR)).card = bR by
                      rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin])
                    ext z; cases z <;> simp
                  omega
                | inr y0 =>
                  have heq : (univ.filter (fun z : Fin aR ⊕ Fin bR => z.isLeft ≠ (inr y0 : Fin aR ⊕ Fin bR).isLeft)).card = aR := by
                    convert (show (univ.image (inl : Fin aR -> Fin aR ⊕ Fin bR)).card = aR by
                      rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin])
                    ext z; cases z <;> simp
                  omega
              have := card_le_card hsub; omega
            have hmul := Nat.mul_le_mul_right aR hdir'
            have h1 : D * aR * aR * (m - 1) <= u * (aR + aR - 2) * (m - 1) := by
              zify [ha2, show 2 <= m - 1 + aR by omega, show 2 <= aR + aR by omega, show 1 <= m by omega] at hmul ⊢
              have hnn : (0 : ℤ) <= (u : ℤ) * ((aR : ℤ) - 2) * ((m : ℤ) - 1 - aR) :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg u) (by omega)) (by omega)
              linarith only [hmul, hnn]
            exact Nat.le_of_mul_le_mul_right h1 (by omega)
        . have hside := vz_min_side_le (by omega) hJVZ hRb hRf K hKc hK2c (fun v hv => le_trans hdvz (hdeg_d v hv))
          have hL_eq : (K.filter (fun v => v.isLeft)).card = (univ.filter fun x : Fin aR => inl x ∈ K).card := by
            symm; refine card_bij (fun x _ => inl x) (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩)
              (fun _ _ _ _ h => Sum.inl.inj h) (fun z hz => by cases z with | inl x => exact ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).1⟩, rfl⟩ | inr _ => simp at hz)
          have hR_eq : (K.filter (fun v => v.isRight)).card = (univ.filter fun y : Fin bR => inr y ∈ K).card := by
            symm; refine card_bij (fun y _ => inr y) (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).2, rfl⟩)
              (fun _ _ _ _ h => Sum.inr.inj h) (fun z hz => by cases z with | inr y => exact ⟨y, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).1⟩, rfl⟩ | inl _ => simp at hz)
          have hside' : (K.filter (fun v => v.isLeft)).card <= m - 1 \/ (K.filter (fun v => v.isRight)).card <= m - 1 := by
            rw [hL_eq, hR_eq]; exact hside
          have hK_card : K.card <= (m - 1) + aR := by
            have hsum := cSS K
            have hL_le : (univ.filter fun x : Fin aR => inl x ∈ K).card <= aR := le_trans (card_filter_le _ _) (by simp)
            have hR_le : (univ.filter fun y : Fin bR => inr y ∈ K).card <= bR := le_trans (card_filter_le _ _) (by simp)
            rcases hside with h1 | h2 <;> omega
          have hda : delta <= m - 1 := by
            unfold chkTC at htc; by_contra hgt; rw [if_pos (by omega)] at htc; simp at htc
          have hC_sub : (fun v => C - lam * (attS C1 (f v)).card - off) =
              (fun v => (C - off) - lam * (attS C1 (f v)).card) := by funext v; rw [Nat.sub_right_comm]
          rw [hC_sub] at hKph
          have hC_ge : lam * wc <= C - off := by dsimp only [u] at hu_ge2; omega
          exact clTC (by omega) hD (by omega) hda hRb K (fun v => (attS C1 (f v)).card)
            (fun j => min wc (wPure m d (delta + j - 2))) (card_pos.mp (by omega))
            hside' hK_card hdeg_d hw_K hC_ge hKph (min_le_left _ _)
            (fun j _ => min_le_min_left wc (wPA m d (delta + j - 2) (delta + (j + 1) - 2) hm hd (by omega) (by omega)))
            (fun j _ H hHK hH4 hHc hH2c hHdeg => by
              have hHside : (H.filter (fun v => v.isLeft)).card <= m - 1 \/ (H.filter (fun v => v.isRight)).card <= m - 1 := by
                rcases hside' with h1 | h2
                . exact Or.inl (le_trans (card_le_card (filter_subset_filter _ hHK)) h1)
                . exact Or.inr (le_trans (card_le_card (filter_subset_filter _ hHK)) h2)
              have hsub : H.filter (fun v => min wc (wPure m d (delta + j - 2)) < (attS C1 (f v)).card) ⊆
                  H.filter (fun v => wPure m d (delta + j - 2) < (attS C1 (f v)).card) := by
                intro v hv; obtain ⟨hvH, hlt⟩ := mem_filter.mp hv
                exact mem_filter.mpr ⟨hvH, by have := hw_K v (hHK hvH); omega⟩
              exact le_trans (card_le_card hsub)
                (a2Exc hm hd (le_refl _) (by omega) (by rw [if_neg (by omega)])
                  hCB hCC hBG hKn hFE hBb hB2m C1
                  hRb hRf f hfS hfA hfD hNM H hH4 hHside hHc hH2c hHdeg))
            htc
      . rw [if_neg hok] at hchk
        set q := u / D
        by_cases hq_b : (decide (4 <= q) || (decide (d = 1) && decide (q = 3))) = true
        . rw [if_pos hq_b] at hchk
          have hq_ok : 4 <= q \/ (d = 1 /\ q = 3) := by
            rcases (Bool.or_eq_true _ _).mp hq_b with h4 | h13
            . exact Or.inl (of_decide_eq_true h4)
            . have ha := (Bool.and_eq_true _ _).mp h13
              exact Or.inr ⟨of_decide_eq_true ha.1, of_decide_eq_true ha.2⟩
          set nw := min wc (wStep m d q)
          by_cases hst : wc <= nw
          . rw [if_pos hst] at hchk; simp at hchk
          . rw [if_neg hst] at hchk
            have hu3 : 3 * D <= u := by
              have hq3 : 3 <= u / D := by rcases hq_ok with h | ⟨_, h⟩ <;> omega
              have h1 := Nat.mul_le_mul_left D hq3; have h2 := mul_div_le u D; linarith only [h1, h2]
            obtain ⟨K', hK'K, hK'3, hK'w, hK'phi⟩ :=
              scSF hm hd hD hu3 hq_ok hCB hCC hBG hKn hFE hT2 hBb hB2m C1
                hRb hRf f hfS hfA hfD hNM K _ hK4 hKc hK2c hK3c hK_um hKph hKdg
            have hfn : (fun v => C - lam * (attS C1 (f v)).card - off - D) =
                (fun v => C - lam * (attS C1 (f v)).card - (off + D)) := by funext v; rw [Nat.sub_sub]
            rw [hfn] at hK'phi
            exact ih nw (off + D) K' hK'3 (fun v hv => le_min (hw_K v (hK'K hv)) (hK'w v hv)) hK'phi hchk
        . rw [if_neg hq_b] at hchk; simp at hchk
private def cCR2 (m d1 d2 D lam C w_cap aR : ℕ) : ℕ -> ℕ -> ℕ -> ℕ -> Bool
  | 0, _, _, _ => false
  | fuel + 1, w1c, w2c, off =>
    let wt := min w_cap (w1c + w2c)
    let u := C - lam * wt - off
    if u < 2 * D then false
    else
      let delta := u / D + 1
      let a_lim := min (m - 1) aR
      let okVZ := decide ((m + 3) / 2 <= delta) &&
        (decide (D * a_lim * aR <= u * (a_lim + aR - 2)) ||
         chkTC D lam (C - off) wt 4 delta a_lim aR
           (fun j => min wt (min w1c (wPure m d1 (delta + j - 2)) + min w2c (wPure m d2 (delta + j - 2)))))
      if okVZ then true
      else
        let q := u / D
        let ok1 := decide (4 <= q) || (decide (d1 = 1) && decide (q = 3))
        let ok2 := decide (4 <= q) || (decide (d2 = 1) && decide (q = 3))
        let nw1 := if ok1 then min w1c (wStep m d1 q) else w1c
        let nw2 := if ok2 then min w2c (wStep m d2 q) else w2c
        if w2c - nw2 <= w1c - nw1 && nw1 < w1c then
          cCR2 m d1 d2 D lam C w_cap aR fuel nw1 w2c (off + D)
        else if nw2 < w2c then
          cCR2 m d1 d2 D lam C w_cap aR fuel w1c nw2 (off + D)
        else false
private lemma ic2 {a b aR bR m d1 d2 D lam C w_cap : ℕ}
    (hm : 10 <= m) (hd1 : 1 <= d1) (hd2 : 1 <= d2) (hD : 1 <= D) (hab : 3 <= aR + bR) (hbR_le : bR <= aR)
    (hCB : CB_T) (hCC : CCE_T)
    (hBG : BG_T) (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T) (hJVZ : JVZ_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycO B m d1) (C2 : CycO B m d2)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hRf : ∀ k' : ℕ, m <= k' -> ¬ (cycleGraph (2 * k') ⊑ R))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfA : ∀ u v, R.Adj u v -> B.Adj (f u) (f v))
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v))
    (hNM1 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ z = f v}))
    (hNM2 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d2 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C2 z \/ z = f v}))
    (fuel w1c w2c off : ℕ) (S : Finset (Fin aR ⊕ Fin bR)) (hS3 : 3 <= S.card)
    (hw1_S : letI : NeZero (m + d1) := ⟨by omega⟩; ∀ v ∈ S, (attS C1 (f v)).card <= w1c)
    (hw2_S : letI : NeZero (m + d2) := ⟨by omega⟩; ∀ v ∈ S, (attS C2 (f v)).card <= w2c)
    (hphi_S : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
      p2L S (fun v => C - lam * min ((attS C1 (f v)).card + (attS C2 (f v)).card) w_cap - off) <
        D * bipEL R S)
    (hchk : cCR2 m d1 d2 D lam C w_cap aR fuel w1c w2c off = true) : False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  induction fuel generalizing w1c w2c off S with
  | zero => simp [cCR2] at hchk
  | succ fuel ih =>
    unfold cCR2 at hchk; dsimp only at hchk
    set wt := min w_cap (w1c + w2c)
    set u := C - lam * wt - off
    by_cases hu2 : u < 2 * D
    . rw [if_pos hu2] at hchk; simp at hchk
    . rw [if_neg hu2] at hchk
      have hu_ge2 : 2 * D <= u := by omega
      let wv : Fin aR ⊕ Fin bR -> ℕ := fun v => min ((attS C1 (f v)).card + (attS C2 (f v)).card) w_cap
      have hwt_S : ∀ v ∈ S, wv v <= wt := fun v hv => by
        have h1 := hw1_S v hv; have h2 := hw2_S v hv; dsimp only [wv, wt]; omega
      have humin_S : ∀ v ∈ S, u <= C - lam * wv v - off := fun v hv => by
        have := Nat.mul_le_mul_left lam (hwt_S v hv); dsimp only [u]; omega
      obtain ⟨K, hKS, hK4, hKc, hK2c, hK3c, hKph, hKdg⟩ :=
        reexC hD hu_ge2 hT2 hRb S _ hS3 humin_S hphi_S
      have hw1_K : ∀ v ∈ K, (attS C1 (f v)).card <= w1c := fun v hv => hw1_S v (hKS hv)
      have hw2_K : ∀ v ∈ K, (attS C2 (f v)).card <= w2c := fun v hv => hw2_S v (hKS hv)
      have hwt_K : ∀ v ∈ K, wv v <= wt := fun v hv => hwt_S v (hKS hv)
      have hK_um : ∀ v ∈ K, u <= C - lam * wv v - off := fun v hv => humin_S v (hKS hv)
      set delta := u / D + 1
      set a_lim := min (m - 1) aR
      have hdeg_d : ∀ v ∈ K, delta <= (K.filter (R.Adj v)).card := fun v hv => by
        have hlt := Nat.div_lt_of_lt_mul (hKdg v hv); dsimp only [delta]; omega
      by_cases hok : (decide ((m + 3) / 2 <= delta) &&
          (decide (D * a_lim * aR <= u * (a_lim + aR - 2)) ||
           chkTC D lam (C - off) wt 4 delta a_lim aR
             (fun j => min wt (min w1c (wPure m d1 (delta + j - 2)) + min w2c (wPure m d2 (delta + j - 2)))))) = true
      . have h1 := (Bool.and_eq_true _ _).mp hok
        have hdvz : (m + 3) / 2 <= delta := of_decide_eq_true h1.1
        have huvz : D * ((m + 3) / 2 - 1) <= u :=
          le_trans (Nat.mul_le_mul_left D (by omega : (m + 3) / 2 - 1 <= u / D)) (mul_div_le u D)
        rcases (Bool.or_eq_true _ _).mp h1.2 with hdir | htc
        . have hmax : max aR bR = aR := max_eq_left hbR_le
          refine core_close_by_vz (by omega) hD hJVZ hRb hRf K _ hK4 hKc hK2c hK_um hKph hKdg huvz ?_
          rw [hmax]; exact of_decide_eq_true hdir
        . have hside := vz_min_side_le (by omega) hJVZ hRb hRf K hKc hK2c (fun v hv => le_trans hdvz (hdeg_d v hv))
          have hL_eq : (K.filter (fun v => v.isLeft)).card = (univ.filter fun x : Fin aR => inl x ∈ K).card := by
            symm; refine card_bij (fun x _ => inl x) (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩)
              (fun _ _ _ _ h => Sum.inl.inj h) (fun z hz => by cases z with | inl x => exact ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).1⟩, rfl⟩ | inr _ => simp at hz)
          have hR_eq : (K.filter (fun v => v.isRight)).card = (univ.filter fun y : Fin bR => inr y ∈ K).card := by
            symm; refine card_bij (fun y _ => inr y) (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).2, rfl⟩)
              (fun _ _ _ _ h => Sum.inr.inj h) (fun z hz => by cases z with | inr y => exact ⟨y, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).1⟩, rfl⟩ | inl _ => simp at hz)
          have hL_le : (univ.filter fun x : Fin aR => inl x ∈ K).card <= aR := le_trans (card_filter_le _ _) (by simp)
          have hR_le : (univ.filter fun y : Fin bR => inr y ∈ K).card <= bR := le_trans (card_filter_le _ _) (by simp)
          have hside' : (K.filter (fun v => v.isLeft)).card <= a_lim \/ (K.filter (fun v => v.isRight)).card <= a_lim := by
            rw [hL_eq, hR_eq]; rcases hside with h | h
            . exact Or.inl (le_min h hL_le)
            . exact Or.inr (le_min h (le_trans hR_le hbR_le))
          have hK_card : K.card <= a_lim + aR := by
            have hsum := cSS K; rcases hside with h | h <;> dsimp only [a_lim] <;> omega
          have hda : delta <= a_lim := by
            unfold chkTC at htc; by_contra hgt; rw [if_pos (by omega)] at htc; simp at htc
          have hC_sub : (fun v => C - lam * wv v - off) = (fun v => (C - off) - lam * wv v) := by
            funext v; rw [Nat.sub_right_comm]
          rw [hC_sub] at hKph
          have hC_ge : lam * wt <= C - off := by dsimp only [u] at hu_ge2; omega
          have ha2 : 2 <= a_lim := by omega
          have hauto : (a_lim + 4) / 2 <= delta := by dsimp only [a_lim]; omega
          exact clTC ha2 hD hauto hda hRb K wv
            (fun j => min wt (min w1c (wPure m d1 (delta + j - 2)) + min w2c (wPure m d2 (delta + j - 2))))
            (card_pos.mp (by omega)) hside' hK_card hdeg_d hwt_K hC_ge hKph (min_le_left _ _)
            (fun j _ => min_le_min_left wt (Nat.add_le_add
              (min_le_min_left w1c (wPA m d1 (delta + j - 2) (delta + (j + 1) - 2) hm hd1 (by omega) (by omega)))
              (min_le_min_left w2c (wPA m d2 (delta + j - 2) (delta + (j + 1) - 2) hm hd2 (by omega) (by omega)))))
            (fun j _ H hHK hH4 hHc hH2c hHdeg => by
              have hHside : (H.filter (fun v => v.isLeft)).card <= a_lim \/ (H.filter (fun v => v.isRight)).card <= a_lim := by
                rcases hside' with h1 | h2
                . exact Or.inl (le_trans (card_le_card (filter_subset_filter _ hHK)) h1)
                . exact Or.inr (le_trans (card_le_card (filter_subset_filter _ hHK)) h2)
              have hsub : H.filter (fun v => min wt (min w1c (wPure m d1 (delta + j - 2)) + min w2c (wPure m d2 (delta + j - 2))) < wv v) ⊆
                  (H.filter (fun v => wPure m d1 (delta + j - 2) < (attS C1 (f v)).card)) ∪
                  (H.filter (fun v => wPure m d2 (delta + j - 2) < (attS C2 (f v)).card)) := by
                intro v hv; obtain ⟨hvH, hlt⟩ := mem_filter.mp hv
                have h1 := hw1_K v (hHK hvH); have h2 := hw2_K v (hHK hvH); have ht := hwt_K v (hHK hvH)
                by_cases hb1 : wPure m d1 (delta + j - 2) < (attS C1 (f v)).card
                . exact mem_union_left _ (mem_filter.mpr ⟨hvH, hb1⟩)
                . exact mem_union_right _ (mem_filter.mpr ⟨hvH, by dsimp only [wv] at hlt; omega⟩)
              have hkt : delta + j - 2 <= if a_lim <= m - 2 then delta + j - 1 else delta + j - 2 := by split_ifs <;> omega
              have he1 := a2Exc hm hd1 (min_le_left _ _) (by omega) hkt
                hCB hCC hBG hKn hFE hBb hB2m C1 hRb hRf f hfS hfA hfD1 hNM1 H hH4 hHside hHc hH2c hHdeg
              have he2 := a2Exc hm hd2 (min_le_left _ _) (by omega) hkt
                hCB hCC hBG hKn hFE hBb hB2m C2 hRb hRf f hfS hfA hfD2 hNM2 H hH4 hHside hHc hH2c hHdeg
              have hc := le_trans (card_le_card hsub) (card_union_le _ _); omega)
            htc
      . rw [if_neg hok] at hchk
        set q := u / D
        set ok1 := decide (4 <= q) || (decide (d1 = 1) && decide (q = 3))
        set ok2 := decide (4 <= q) || (decide (d2 = 1) && decide (q = 3))
        set nw1 := if ok1 then min w1c (wStep m d1 q) else w1c
        set nw2 := if ok2 then min w2c (wStep m d2 q) else w2c
        by_cases hb1 : (decide (w2c - nw2 <= w1c - nw1) && decide (nw1 < w1c)) = true
        . rw [if_pos hb1] at hchk
          have hlt1 : nw1 < w1c := of_decide_eq_true ((Bool.and_eq_true _ _).mp hb1).2
          have hok1_t : ok1 = true := by by_contra h; have hf := Bool.eq_false_iff.mpr h; dsimp only [nw1] at hlt1; rw [hf] at hlt1; exact lt_irrefl _ hlt1
          have hq_ok1 : 4 <= q \/ (d1 = 1 /\ q = 3) := by
            rcases (Bool.or_eq_true _ _).mp hok1_t with h4 | h13
            . exact Or.inl (of_decide_eq_true h4)
            . exact Or.inr ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp h13).1, of_decide_eq_true ((Bool.and_eq_true _ _).mp h13).2⟩
          have hu3 : 3 * D <= u := by
            have h1 := Nat.mul_le_mul_left D (by rcases hq_ok1 with h | ⟨_, h⟩ <;> omega : 3 <= u / D); have h2 := mul_div_le u D; linarith only [h1, h2]
          obtain ⟨K', hK'K, hK'3, hK'w1, hK'phi⟩ :=
            scSF hm hd1 hD hu3 hq_ok1 hCB hCC hBG hKn hFE hT2 hBb hB2m C1
              hRb hRf f hfS hfA hfD1 hNM1 K _ hK4 hKc hK2c hK3c hK_um hKph hKdg
          have hfn : (fun v => C - lam * wv v - off - D) = (fun v => C - lam * wv v - (off + D)) := by funext v; rw [Nat.sub_sub]
          rw [hfn] at hK'phi
          have hnw1_eq : nw1 = min w1c (wStep m d1 q) := by dsimp only [nw1]; rw [hok1_t]; rfl
          exact ih nw1 w2c (off + D) K' hK'3
            (fun v hv => by rw [hnw1_eq]; exact le_min (hw1_K v (hK'K hv)) (hK'w1 v hv))
            (fun v hv => hw2_K v (hK'K hv)) hK'phi hchk
        . rw [if_neg hb1] at hchk
          by_cases hb2 : nw2 < w2c
          . rw [if_pos hb2] at hchk
            have hok2_t : ok2 = true := by by_contra h; have hf := Bool.eq_false_iff.mpr h; dsimp only [nw2] at hb2; rw [hf] at hb2; exact lt_irrefl _ hb2
            have hq_ok2 : 4 <= q \/ (d2 = 1 /\ q = 3) := by
              rcases (Bool.or_eq_true _ _).mp hok2_t with h4 | h13
              . exact Or.inl (of_decide_eq_true h4)
              . exact Or.inr ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp h13).1, of_decide_eq_true ((Bool.and_eq_true _ _).mp h13).2⟩
            have hu3 : 3 * D <= u := by
              have h1 := Nat.mul_le_mul_left D (by rcases hq_ok2 with h | ⟨_, h⟩ <;> omega : 3 <= u / D); have h2 := mul_div_le u D; linarith only [h1, h2]
            obtain ⟨K', hK'K, hK'3, hK'w2, hK'phi⟩ :=
              scSF hm hd2 hD hu3 hq_ok2 hCB hCC hBG hKn hFE hT2 hBb hB2m C2
                hRb hRf f hfS hfA hfD2 hNM2 K _ hK4 hKc hK2c hK3c hK_um hKph hKdg
            have hfn : (fun v => C - lam * wv v - off - D) = (fun v => C - lam * wv v - (off + D)) := by funext v; rw [Nat.sub_sub]
            rw [hfn] at hK'phi
            have hnw2_eq : nw2 = min w2c (wStep m d2 q) := by dsimp only [nw2]; rw [hok2_t]; rfl
            exact ih w1c nw2 (off + D) K' hK'3
              (fun v hv => hw1_K v (hK'K hv))
              (fun v hv => by rw [hnw2_eq]; exact le_min (hw2_K v (hK'K hv)) (hK'w2 v hv)) hK'phi hchk
          . rw [if_neg hb2] at hchk; simp at hchk
private def cCR3 (m d1 d2 d3 D lam C w_cap aR bR : ℕ) : ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> Bool
  | 0, _, _, _, _ => false
  | fuel + 1, w1c, w2c, w3c, off =>
    let wt := min w_cap (w1c + w2c + w3c)
    let u := C - lam * wt - off
    if u < 2 * D then false
    else
      let delta := u / D + 1
      if bR < delta then true
      else if D * aR * bR <= u * (aR + bR - 2) then true
      else if decide ((aR + 4) / 2 <= delta) &&
          chkTC D lam (C - off) wt 6 delta aR bR
            (fun j => min wt (min w1c (wPure m d1 (delta + j - 1)) +
                              min w2c (wPure m d2 (delta + j - 1)) +
                              min w3c (wPure m d3 (delta + j - 1)))) then true
      else
        let q := u / D
        let ok1 := decide (4 <= q) || (decide (d1 = 1) && decide (q = 3))
        let ok2 := decide (4 <= q) || (decide (d2 = 1) && decide (q = 3))
        let ok3 := decide (4 <= q) || (decide (d3 = 1) && decide (q = 3))
        let nw1 := if ok1 then min w1c (wStep m d1 q) else w1c
        let nw2 := if ok2 then min w2c (wStep m d2 q) else w2c
        let nw3 := if ok3 then min w3c (wStep m d3 q) else w3c
        let g1 := w1c - nw1; let g2 := w2c - nw2; let g3 := w3c - nw3
        if g2 <= g1 && g3 <= g1 && nw1 < w1c then
          cCR3 m d1 d2 d3 D lam C w_cap aR bR fuel nw1 w2c w3c (off + D)
        else if g3 <= g2 && nw2 < w2c then
          cCR3 m d1 d2 d3 D lam C w_cap aR bR fuel w1c nw2 w3c (off + D)
        else if nw3 < w3c then
          cCR3 m d1 d2 d3 D lam C w_cap aR bR fuel w1c w2c nw3 (off + D)
        else false
private lemma ic3 {a b aR bR m d1 d2 d3 D lam C w_cap : ℕ}
    (hm : 10 <= m) (hd1 : 1 <= d1) (hd2 : 1 <= d2) (hd3 : 1 <= d3) (hD : 1 <= D)
    (haR_le : aR <= m - 2) (hbR_lt : bR + 1 <= aR) (hab : 3 <= aR + bR)
    (hCB : CB_T) (hCC : CCE_T)
    (hBG : BG_T) (hKn : KB_T) (hFE : FE_T) (hT2 : T2_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycO B m d1) (C2 : CycO B m d2) (C3 : CycO B m d3)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hRf : ∀ k' : ℕ, m <= k' -> ¬ (cycleGraph (2 * k') ⊑ R))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfA : ∀ u v, R.Adj u v -> B.Adj (f u) (f v))
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v)) (hfD3 : ∀ v, ¬ inC C3 (f v))
    (hNM1 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ z = f v}))
    (hNM2 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d2 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C2 z \/ z = f v}))
    (hNM3 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d3 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C3 z \/ z = f v}))
    (fuel w1c w2c w3c off : ℕ) (S : Finset (Fin aR ⊕ Fin bR)) (hS3 : 3 <= S.card)
    (hw1_S : letI : NeZero (m + d1) := ⟨by omega⟩; ∀ v ∈ S, (attS C1 (f v)).card <= w1c)
    (hw2_S : letI : NeZero (m + d2) := ⟨by omega⟩; ∀ v ∈ S, (attS C2 (f v)).card <= w2c)
    (hw3_S : letI : NeZero (m + d3) := ⟨by omega⟩; ∀ v ∈ S, (attS C3 (f v)).card <= w3c)
    (hphi_S : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
      p2L S (fun v => C - lam * min ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap - off) <
        D * bipEL R S)
    (hchk : cCR3 m d1 d2 d3 D lam C w_cap aR bR fuel w1c w2c w3c off = true) : False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
  induction fuel generalizing w1c w2c w3c off S with
  | zero => simp [cCR3] at hchk
  | succ fuel ih =>
    unfold cCR3 at hchk; dsimp only at hchk
    set wt := min w_cap (w1c + w2c + w3c)
    set u := C - lam * wt - off
    by_cases hu2 : u < 2 * D
    . rw [if_pos hu2] at hchk; simp at hchk
    . rw [if_neg hu2] at hchk
      have hu_ge2 : 2 * D <= u := by omega
      let wv : Fin aR ⊕ Fin bR -> ℕ := fun v =>
        min ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap
      have hwt_S : ∀ v ∈ S, wv v <= wt := fun v hv => by
        have h1 := hw1_S v hv; have h2 := hw2_S v hv; have h3 := hw3_S v hv; dsimp only [wv, wt]; omega
      have humin_S : ∀ v ∈ S, u <= C - lam * wv v - off := fun v hv => by
        have := Nat.mul_le_mul_left lam (hwt_S v hv); dsimp only [u]; omega
      obtain ⟨K, hKS, hK4, hKc, hK2c, hK3c, hKph, hKdg⟩ :=
        reexC hD hu_ge2 hT2 hRb S _ hS3 humin_S hphi_S
      have hw1_K : ∀ v ∈ K, (attS C1 (f v)).card <= w1c := fun v hv => hw1_S v (hKS hv)
      have hw2_K : ∀ v ∈ K, (attS C2 (f v)).card <= w2c := fun v hv => hw2_S v (hKS hv)
      have hw3_K : ∀ v ∈ K, (attS C3 (f v)).card <= w3c := fun v hv => hw3_S v (hKS hv)
      have hwt_K : ∀ v ∈ K, wv v <= wt := fun v hv => hwt_S v (hKS hv)
      have hK_um : ∀ v ∈ K, u <= C - lam * wv v - off := fun v hv => humin_S v (hKS hv)
      set delta := u / D + 1
      have hdeg_d : ∀ v ∈ K, delta <= (K.filter (R.Adj v)).card := fun v hv => by
        have hlt := Nat.div_lt_of_lt_mul (hKdg v hv); dsimp only [delta]; omega
      have hdelta3 : 3 <= delta := by
        have : 2 <= u / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega); omega
      have hL_eq : (K.filter (fun v => v.isLeft)).card = (univ.filter fun x : Fin aR => inl x ∈ K).card := by
        symm; refine card_bij (fun x _ => inl x) (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩)
          (fun _ _ _ _ h => Sum.inl.inj h) (fun z hz => by cases z with | inl x => exact ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).1⟩, rfl⟩ | inr _ => simp at hz)
      have hR_eq : (K.filter (fun v => v.isRight)).card = (univ.filter fun y : Fin bR => inr y ∈ K).card := by
        symm; refine card_bij (fun y _ => inr y) (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).2, rfl⟩)
          (fun _ _ _ _ h => Sum.inr.inj h) (fun z hz => by cases z with | inr y => exact ⟨y, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).1⟩, rfl⟩ | inl _ => simp at hz)
      have hsides : delta <= (univ.filter fun x : Fin aR => inl x ∈ K).card ∧
          delta <= (univ.filter fun y : Fin bR => inr y ∈ K).card := by
        obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < K.card)
        have hd0 := hdeg_d v0 hv0
        obtain ⟨w0, hw0⟩ := card_pos.mp (by omega : 0 < (K.filter (R.Adj v0)).card)
        have hw0K := (mem_filter.mp hw0).1; have hvw0 := (mem_filter.mp hw0).2
        have hL_of_R : ∀ z ∈ K, z.isRight -> delta <= (univ.filter fun x : Fin aR => inl x ∈ K).card := by
          intro z hz hzR; rw [← hL_eq]
          refine le_trans (hdeg_d z hz) (card_le_card fun w hw => ?_)
          obtain ⟨hwK, hadj⟩ := mem_filter.mp hw
          refine mem_filter.mpr ⟨hwK, ?_⟩
          rcases hRb z w hadj with ⟨h1, _⟩ | ⟨_, h2⟩
          . cases z <;> simp at hzR h1
          . exact h2
        have hR_of_L : ∀ z ∈ K, z.isLeft -> delta <= (univ.filter fun y : Fin bR => inr y ∈ K).card := by
          intro z hz hzL; rw [← hR_eq]
          refine le_trans (hdeg_d z hz) (card_le_card fun w hw => ?_)
          obtain ⟨hwK, hadj⟩ := mem_filter.mp hw
          refine mem_filter.mpr ⟨hwK, ?_⟩
          rcases hRb z w hadj with ⟨_, h2⟩ | ⟨h1, _⟩
          . exact h2
          . cases z <;> simp at hzL h1
        rcases hRb v0 w0 hvw0 with ⟨hvL, hwR⟩ | ⟨hvR, hwL⟩
        . exact ⟨hL_of_R w0 hw0K hwR, hR_of_L v0 hv0 hvL⟩
        . exact ⟨hL_of_R v0 hv0 hvR, hR_of_L w0 hw0K hwL⟩
      have hL_le : (univ.filter fun x : Fin aR => inl x ∈ K).card <= aR := le_trans (card_filter_le _ _) (by simp)
      have hR_le : (univ.filter fun y : Fin bR => inr y ∈ K).card <= bR := le_trans (card_filter_le _ _) (by simp)
      by_cases hbd : bR < delta
      . omega
      . rw [if_neg hbd] at hchk
        by_cases hdir : D * aR * bR <= u * (aR + bR - 2)
        . have hphi_ge := p2L_ge_of_min K _ u (by omega) hK_um
          have hedge_le := bipEL_le_sides R K
          have hcard_eq := cSS K
          set sL := (univ.filter fun x : Fin aR => inl x ∈ K).card
          set sR := (univ.filter fun y : Fin bR => inr y ∈ K).card
          have h1 : sL * sR * (aR + bR - 2) <= aR * bR * (sL + sR - 2) := by
            have hsL2 : 2 <= sL := by omega
            have hsR2 : 2 <= sR := by omega
            have ha2 : 2 <= aR := by omega
            have hb2 : 2 <= bR := by omega
            zify [hsL2, hsR2, ha2, hb2, show 2 <= aR + bR by omega, show 2 <= sL + sR by omega] at hL_le hR_le ⊢
            have hstep1 : (sL : ℤ) * sR * (aR + sR - 2) <= aR * sR * (sL + sR - 2) := by
              have hnn : (0 : ℤ) <= sR * (sR - 2) * (aR - sL) :=
                mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
              linarith only [hnn]
            have hstep2 : (aR : ℤ) * sR * (aR + bR - 2) <= aR * bR * (aR + sR - 2) := by
              have hnn : (0 : ℤ) <= aR * (aR - 2) * (bR - sR) :=
                mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
              linarith only [hnn]
            have hpos1 : (0 : ℤ) < aR + sR - 2 := by linarith only [ha2, hsR2]
            have hm1 : (sL : ℤ) * sR * (aR + sR - 2) * (aR + bR - 2) <= aR * sR * (sL + sR - 2) * (aR + bR - 2) :=
              mul_le_mul_of_nonneg_right hstep1 (by linarith only [ha2, hb2])
            have hm2 : (aR : ℤ) * sR * (aR + bR - 2) * (sL + sR - 2) <= aR * bR * (aR + sR - 2) * (sL + sR - 2) :=
              mul_le_mul_of_nonneg_right hstep2 (by linarith only [hsL2, hsR2])
            have hcomb : (aR + sR - 2) * ((sL : ℤ) * sR * (aR + bR - 2)) <= (aR + sR - 2) * (aR * bR * (sL + sR - 2)) := by
              linarith only [hm1, hm2]
            exact le_of_mul_le_mul_left hcomb hpos1
          have hD_le : D * (sL * sR) <= u * (sL + sR - 2) := by
            have hmul : (aR + bR - 2) * (D * (sL * sR)) <= (aR + bR - 2) * (u * (sL + sR - 2)) := by
              have hA : (D * (sL * sR)) * (aR + bR - 2) <= D * (aR * bR * (sL + sR - 2)) := by
                have := Nat.mul_le_mul_left D h1; linarith only [this]
              have hB : D * (aR * bR) * (sL + sR - 2) <= u * (aR + bR - 2) * (sL + sR - 2) := by
                have := Nat.mul_le_mul_right (sL + sR - 2) hdir; linarith only [this]
              linarith only [hA, hB]
            exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < aR + bR - 2)
          have hDe := Nat.mul_le_mul_left D hedge_le
          rw [hcard_eq] at hphi_ge
          linarith only [hKph, hphi_ge, hDe, hD_le]
        . rw [if_neg hdir] at hchk
          by_cases htc_b : (decide ((aR + 4) / 2 <= delta) &&
              chkTC D lam (C - off) wt 6 delta aR bR
                (fun j => min wt (min w1c (wPure m d1 (delta + j - 1)) +
                                  min w2c (wPure m d2 (delta + j - 1)) +
                                  min w3c (wPure m d3 (delta + j - 1))))) = true
          . have ha := (Bool.and_eq_true _ _).mp htc_b
            have hauto : (aR + 4) / 2 <= delta := of_decide_eq_true ha.1
            have htc := ha.2
            have hL_eq : (K.filter (fun v => v.isLeft)).card = (univ.filter fun x : Fin aR => inl x ∈ K).card := by
              symm; refine card_bij (fun x _ => inl x) (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩)
                (fun _ _ _ _ h => Sum.inl.inj h) (fun z hz => by cases z with | inl x => exact ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).1⟩, rfl⟩ | inr _ => simp at hz)
            have hside' : (K.filter (fun v => v.isLeft)).card <= aR \/ (K.filter (fun v => v.isRight)).card <= aR :=
              Or.inl (by rw [hL_eq]; exact hL_le)
            have hK_card : K.card <= aR + bR := by have := cSS K; omega
            have hC_sub : (fun v => C - lam * wv v - off) = (fun v => (C - off) - lam * wv v) := by
              funext v; rw [Nat.sub_right_comm]
            rw [hC_sub] at hKph
            have hC_ge : lam * wt <= C - off := by dsimp only [u] at hu_ge2; omega
            have hda : delta <= aR := by omega
            have ha2 : 2 <= aR := by omega
            exact clTC ha2 hD hauto hda hRb K wv
              (fun j => min wt (min w1c (wPure m d1 (delta + j - 1)) + min w2c (wPure m d2 (delta + j - 1)) + min w3c (wPure m d3 (delta + j - 1))))
              (card_pos.mp (by omega)) hside' hK_card hdeg_d hwt_K hC_ge hKph (min_le_left _ _)
              (fun j _ => min_le_min_left wt (Nat.add_le_add (Nat.add_le_add
                (min_le_min_left w1c (wPA m d1 (delta + j - 1) (delta + (j + 1) - 1) hm hd1 (by omega) (by omega)))
                (min_le_min_left w2c (wPA m d2 (delta + j - 1) (delta + (j + 1) - 1) hm hd2 (by omega) (by omega))))
                (min_le_min_left w3c (wPA m d3 (delta + j - 1) (delta + (j + 1) - 1) hm hd3 (by omega) (by omega)))))
              (fun j _ H hHK hH4 hHc hH2c hHdeg => by
                have hHside : (H.filter (fun v => v.isLeft)).card <= aR \/ (H.filter (fun v => v.isRight)).card <= aR :=
                  Or.inl (le_trans (card_le_card (filter_subset_filter _ hHK)) (by rw [hL_eq]; exact hL_le))
                have hsub : H.filter (fun v => min wt (min w1c (wPure m d1 (delta + j - 1)) + min w2c (wPure m d2 (delta + j - 1)) + min w3c (wPure m d3 (delta + j - 1))) < wv v) ⊆
                    (H.filter (fun v => wPure m d1 (delta + j - 1) < (attS C1 (f v)).card)) ∪
                    ((H.filter (fun v => wPure m d2 (delta + j - 1) < (attS C2 (f v)).card)) ∪
                     (H.filter (fun v => wPure m d3 (delta + j - 1) < (attS C3 (f v)).card))) := by
                  intro v hv; obtain ⟨hvH, hlt⟩ := mem_filter.mp hv
                  have h1 := hw1_K v (hHK hvH); have h2 := hw2_K v (hHK hvH); have h3 := hw3_K v (hHK hvH); have ht := hwt_K v (hHK hvH)
                  by_cases hb1 : wPure m d1 (delta + j - 1) < (attS C1 (f v)).card
                  . exact mem_union_left _ (mem_filter.mpr ⟨hvH, hb1⟩)
                  . by_cases hb2 : wPure m d2 (delta + j - 1) < (attS C2 (f v)).card
                    . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hvH, hb2⟩))
                    . exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hvH, by dsimp only [wv] at hlt; omega⟩))
                have hkt : delta + j - 1 <= if aR <= m - 2 then delta + j - 1 else delta + j - 2 := by rw [if_pos haR_le]
                have he1 := a2Exc hm hd1 (by omega) (by omega) hkt
                  hCB hCC hBG hKn hFE hBb hB2m C1 hRb hRf f hfS hfA hfD1 hNM1 H hH4 hHside hHc hH2c hHdeg
                have he2 := a2Exc hm hd2 (by omega) (by omega) hkt
                  hCB hCC hBG hKn hFE hBb hB2m C2 hRb hRf f hfS hfA hfD2 hNM2 H hH4 hHside hHc hH2c hHdeg
                have he3 := a2Exc hm hd3 (by omega) (by omega) hkt
                  hCB hCC hBG hKn hFE hBb hB2m C3 hRb hRf f hfS hfA hfD3 hNM3 H hH4 hHside hHc hH2c hHdeg
                have hc := le_trans (card_le_card hsub) (le_trans (card_union_le _ _) (Nat.add_le_add_left (card_union_le _ _) _))
                omega)
              htc
          . rw [if_neg htc_b] at hchk
            set q := u / D
            set ok1 := decide (4 <= q) || (decide (d1 = 1) && decide (q = 3))
            set ok2 := decide (4 <= q) || (decide (d2 = 1) && decide (q = 3))
            set ok3 := decide (4 <= q) || (decide (d3 = 1) && decide (q = 3))
            set nw1 := if ok1 then min w1c (wStep m d1 q) else w1c
            set nw2 := if ok2 then min w2c (wStep m d2 q) else w2c
            set nw3 := if ok3 then min w3c (wStep m d3 q) else w3c
            set g1 := w1c - nw1; set g2 := w2c - nw2; set g3 := w3c - nw3
            by_cases hb1 : (decide (g2 <= g1) && decide (g3 <= g1) && decide (nw1 < w1c)) = true
            . rw [if_pos hb1] at hchk
              have hlt1 : nw1 < w1c := of_decide_eq_true ((Bool.and_eq_true _ _).mp hb1).2
              have hok1_t : ok1 = true := by by_contra h; have hf := Bool.eq_false_iff.mpr h; dsimp only [nw1] at hlt1; rw [hf] at hlt1; exact lt_irrefl _ hlt1
              have hq_ok1 : 4 <= q \/ (d1 = 1 /\ q = 3) := by
                rcases (Bool.or_eq_true _ _).mp hok1_t with h4 | h13
                . exact Or.inl (of_decide_eq_true h4)
                . exact Or.inr ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp h13).1, of_decide_eq_true ((Bool.and_eq_true _ _).mp h13).2⟩
              have hu3 : 3 * D <= u := by
                have h1 := Nat.mul_le_mul_left D (by rcases hq_ok1 with h | ⟨_, h⟩ <;> omega : 3 <= u / D); have h2 := mul_div_le u D; linarith only [h1, h2]
              obtain ⟨K', hK'K, hK'3, hK'w1, hK'phi⟩ :=
                scSF hm hd1 hD hu3 hq_ok1 hCB hCC hBG hKn hFE hT2 hBb hB2m C1
                  hRb hRf f hfS hfA hfD1 hNM1 K _ hK4 hKc hK2c hK3c hK_um hKph hKdg
              have hfn : (fun v => C - lam * wv v - off - D) = (fun v => C - lam * wv v - (off + D)) := by funext v; rw [Nat.sub_sub]
              rw [hfn] at hK'phi
              have hnw1_eq : nw1 = min w1c (wStep m d1 q) := by dsimp only [nw1]; rw [hok1_t]; rfl
              exact ih nw1 w2c w3c (off + D) K' hK'3
                (fun v hv => by rw [hnw1_eq]; exact le_min (hw1_K v (hK'K hv)) (hK'w1 v hv))
                (fun v hv => hw2_K v (hK'K hv)) (fun v hv => hw3_K v (hK'K hv)) hK'phi hchk
            . rw [if_neg hb1] at hchk
              by_cases hb2 : (decide (g3 <= g2) && decide (nw2 < w2c)) = true
              . rw [if_pos hb2] at hchk
                have hlt2 : nw2 < w2c := of_decide_eq_true ((Bool.and_eq_true _ _).mp hb2).2
                have hok2_t : ok2 = true := by by_contra h; have hf := Bool.eq_false_iff.mpr h; dsimp only [nw2] at hlt2; rw [hf] at hlt2; exact lt_irrefl _ hlt2
                have hq_ok2 : 4 <= q \/ (d2 = 1 /\ q = 3) := by
                  rcases (Bool.or_eq_true _ _).mp hok2_t with h4 | h13
                  . exact Or.inl (of_decide_eq_true h4)
                  . exact Or.inr ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp h13).1, of_decide_eq_true ((Bool.and_eq_true _ _).mp h13).2⟩
                have hu3 : 3 * D <= u := by
                  have h1 := Nat.mul_le_mul_left D (by rcases hq_ok2 with h | ⟨_, h⟩ <;> omega : 3 <= u / D); have h2 := mul_div_le u D; linarith only [h1, h2]
                obtain ⟨K', hK'K, hK'3, hK'w2, hK'phi⟩ :=
                  scSF hm hd2 hD hu3 hq_ok2 hCB hCC hBG hKn hFE hT2 hBb hB2m C2
                    hRb hRf f hfS hfA hfD2 hNM2 K _ hK4 hKc hK2c hK3c hK_um hKph hKdg
                have hfn : (fun v => C - lam * wv v - off - D) = (fun v => C - lam * wv v - (off + D)) := by funext v; rw [Nat.sub_sub]
                rw [hfn] at hK'phi
                have hnw2_eq : nw2 = min w2c (wStep m d2 q) := by dsimp only [nw2]; rw [hok2_t]; rfl
                exact ih w1c nw2 w3c (off + D) K' hK'3
                  (fun v hv => hw1_K v (hK'K hv))
                  (fun v hv => by rw [hnw2_eq]; exact le_min (hw2_K v (hK'K hv)) (hK'w2 v hv))
                  (fun v hv => hw3_K v (hK'K hv)) hK'phi hchk
              . rw [if_neg hb2] at hchk
                by_cases hb3 : nw3 < w3c
                . rw [if_pos hb3] at hchk
                  have hok3_t : ok3 = true := by by_contra h; have hf := Bool.eq_false_iff.mpr h; dsimp only [nw3] at hb3; rw [hf] at hb3; exact lt_irrefl _ hb3
                  have hq_ok3 : 4 <= q \/ (d3 = 1 /\ q = 3) := by
                    rcases (Bool.or_eq_true _ _).mp hok3_t with h4 | h13
                    . exact Or.inl (of_decide_eq_true h4)
                    . exact Or.inr ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp h13).1, of_decide_eq_true ((Bool.and_eq_true _ _).mp h13).2⟩
                  have hu3 : 3 * D <= u := by
                    have h1 := Nat.mul_le_mul_left D (by rcases hq_ok3 with h | ⟨_, h⟩ <;> omega : 3 <= u / D); have h2 := mul_div_le u D; linarith only [h1, h2]
                  obtain ⟨K', hK'K, hK'3, hK'w3, hK'phi⟩ :=
                    scSF hm hd3 hD hu3 hq_ok3 hCB hCC hBG hKn hFE hT2 hBb hB2m C3
                      hRb hRf f hfS hfA hfD3 hNM3 K _ hK4 hKc hK2c hK3c hK_um hKph hKdg
                  have hfn : (fun v => C - lam * wv v - off - D) = (fun v => C - lam * wv v - (off + D)) := by funext v; rw [Nat.sub_sub]
                  rw [hfn] at hK'phi
                  have hnw3_eq : nw3 = min w3c (wStep m d3 q) := by dsimp only [nw3]; rw [hok3_t]; rfl
                  exact ih w1c w2c nw3 (off + D) K' hK'3
                    (fun v hv => hw1_K v (hK'K hv)) (fun v hv => hw2_K v (hK'K hv))
                    (fun v hv => by rw [hnw3_eq]; exact le_min (hw3_K v (hK'K hv)) (hK'w3 v hv)) hK'phi hchk
                . rw [if_neg hb3] at hchk; simp at hchk
private def cR1O (m d W eC_val : ℕ) : Bool :=
  let aR := 3 * m - 1 - d
  let bR := 3 * m - 2 - d
  let N := aR + bR
  let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  if E_tot <= eC_val then false
  else
    let E_rem := E_tot - eC_val
    let J := (m - 1) * (aR + bR - (2 * m - 3))
    if E_rem > J + N * W then true
    else
      let D := 100
      let ok100 :=
        if 2 * W < E_rem then
          let C100 := (D * (E_rem - 2 * W) - 1) / (N - 2)
          decide (D * W <= C100) && cCR1 m d D D C100 aR 12 W 0
        else false
      ok100 || [120, 140, 160, 200, 250, 300, 350].any (fun lam =>
        decide (N * D <= (N - 2) * lam) &&
        let lhs := (N - 2) * lam * E_rem
        let sub := ((N - 2) * lam - N * D) * J
        if sub < lhs then
          let C := (lhs - sub - 1) / ((N - 2) * N)
          decide (lam * W <= C) && cCR1 m d D lam C aR 12 W 0
        else false)
private def cR1 (m d : ℕ) : Bool :=
  let W := wCS m d
  if cR1O m d W (eCS m d) then true
  else if d <= 2 then
    let lo := (m + d) / 4
    allR (fun i => cR1O m d (lo + i) (cBnd m d (lo + i))) (W + 1 - lo)
  else false
set_option maxHeartbeats 1600000 in
private lemma cl1 {m d1 : ℕ} (hm_lo : 36 <= m) (hd1_lo : 1 <= d1) (hd1_hi : d1 <= 7)
    (hCB : CB_T) (hKn : KB_T) (hT2 : T2_T)
    (hFE : FE_T) (hBG : BG_T) (hJVZ : JVZ_T) (hCC : CCE_T)
    (B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hB_edges : (4 * m - 1) * (4 * m - 2) <= 3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      B.Adj (inl p.1) (inr p.2)).card)
    (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycO B m d1)
    (hNM1 : ∀ k : ℕ, m <= k -> k < m + d1 -> ¬ (cycleGraph (2 * k) ⊑ B))
    (hRf_raw : ∀ k : ℕ, m <= k -> ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inC C1 z}))
    (hchk : cR1 m d1 = true) : False := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  set aR := 4 * m - 1 - (m + d1)
  set bR := 4 * m - 2 - (m + d1)
  have haE : aR = 3 * m - 1 - d1 := by omega
  have hbE : bR = 3 * m - 2 - d1 := by omega
  obtain ⟨_, _, R, f, hRb, hfS, hfA_iff, hfL_sub, hfR_sub, hfL_surj, hfR_surj, hR_card⟩ :=
    extC B hBb C1.lS C1.rS C1.lS_card C1.rS_card
  change (univ.filter fun p : Fin aR × Fin bR => R.Adj (inl p.1) (inr p.2)).card = _ at hR_card
  have hfA : ∀ u v, R.Adj u v -> B.Adj (f u) (f v) := fun u v h => (hfA_iff u v).mp h
  have hfD : ∀ v, ¬ inC C1 (f v) := fun v => by
    cases v with
    | inl i => obtain ⟨x0, hfx, hnot⟩ := hfL_sub i; rw [hfx]; exact hnot
    | inr j => obtain ⟨y0, hfy, hnot⟩ := hfR_sub j; rw [hfy]; exact hnot
  have hRf : ∀ k : ℕ, m <= k -> ¬ (cycleGraph (2 * k) ⊑ R) := fun k hk h =>
    hRf_raw k hk (h.trans ⟨⟨⟨fun v => ⟨f v, hfD v⟩, fun huv => hfA _ _ huv⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩⟩)
  have hNM : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d1 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ z = f v}) :=
    fun v k' h1 h2 h => hNM1 k' h1 h2 (h.trans ⟨⟨⟨Subtype.val, fun h => h⟩, Subtype.val_injective⟩⟩)
  have hE_tot : ((4 * m - 1) * (4 * m - 2) + 2) / 3 ≤
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card := by omega
  have hpart := cfP B C1.lS C1.rS
  let AL := univ \ C1.lS; let YR := univ \ C1.rS
  have hsum_cr := sAEC C1 f AL YR sdiff_disjoint sdiff_disjoint
    (fun i => by obtain ⟨x0, h1, h2⟩ := hfL_sub i; exact ⟨x0, h1, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩)
    (fun j => by obtain ⟨y0, h1, h2⟩ := hfR_sub j; exact ⟨y0, h1, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩)
    (fun x0 hx0 => hfL_surj x0 (mem_sdiff.mp hx0).2)
    (fun y0 hy0 => hfR_surj y0 (mem_sdiff.mp hy0).2)
  have hsum_cr' : ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lS /\ p.2 ∉ C1.rS) \/ (p.1 ∉ C1.lS /\ p.2 ∈ C1.rS)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    rw [hsum_cr]; congr 1; ext p; simp [AL, YR]
  have hR_eq : bipEL R univ = (univ.filter fun p : Fin aR × Fin bR => R.Adj (inl p.1) (inr p.2)).card := by
    unfold bipEL; congr 1; ext p; simp
  have hJ_le : bipEL R univ <= (m - 1) * (aR + bR - (2 * m - 3)) := by
    rw [hR_eq]
    have h1 := hJVZ.1 m aR bR (by omega) R hRb hRf
    rw [if_neg (by omega), if_neg (by omega)] at h1; exact h1
  have close_one : ∀ W eC_val, (∀ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card <= W) →
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C1.lS /\ p.2 ∈ C1.rS /\ B.Adj (inl p.1) (inr p.2)).card <= eC_val →
      cR1O m d1 W eC_val = true -> False := by
    intro W eC_val hw_le heC hchk1
    set E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
    unfold cR1O at hchk1; dsimp only at hchk1
    rw [← haE, ← hbE] at hchk1
    by_cases he : E_tot <= eC_val
    . rw [if_pos he] at hchk1; simp at hchk1
    . rw [if_neg he] at hchk1
      set E_rem := E_tot - eC_val
      set J := (m - 1) * (aR + bR - (2 * m - 3))
      set N := aR + bR
      have hE_rem : E_rem <= bipEL R univ + ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card := by
        have htot : E_tot <= eC_val + bipEL R univ + ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card := by
          have h1 := hE_tot; rw [hpart, ← hsum_cr', ← hR_card, ← hR_eq] at h1; dsimp only [E_tot]; omega
        dsimp only [E_rem]; omega
      by_cases htriv : J + N * W < E_rem
      . have hsw : ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card <= N * W := by
          calc _ <= ∑ _ : Fin aR ⊕ Fin bR, W := sum_le_sum fun v _ => hw_le v
            _ = N * W := by rw [sum_const, card_univ, card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
        omega
      . rw [if_neg htriv] at hchk1
        rcases (Bool.or_eq_true _ _).mp hchk1 with h100 | hany
        . by_cases h2w : 2 * W < E_rem
          . rw [if_pos h2w] at h100
            have ha := (Bool.and_eq_true _ _).mp h100
            set C100 := (100 * (E_rem - 2 * W) - 1) / (N - 2)
            have hCge : 100 * W <= C100 := of_decide_eq_true ha.1
            have hC_lt : (N - 2) * C100 + 100 * (2 * W + 0) < 100 * E_rem := by
              have hm := mul_div_le (100 * (E_rem - 2 * W) - 1) (N - 2)
              have hm1 : (N - 2) * C100 < 100 * (E_rem - 2 * W) := by dsimp only [C100] at hm ⊢; omega
              omega
            have hphi0 := p2CD (by omega : 2 <= aR + bR) hCge R
              (fun v => (attS C1 (f v)).card)
              (by rw [add_zero]; exact sum_le_sum fun v _ => by rw [min_eq_left (hw_le v)])
              hE_rem hC_lt
            have hfn : (fun v => C100 - 100 * min (attS C1 (f v)).card W) =
                (fun v => C100 - 100 * (attS C1 (f v)).card - 0) := by
              funext v; rw [min_eq_left (hw_le v), Nat.sub_zero]
            rw [hfn] at hphi0
            exact ic1 (by omega) hd1_lo (by omega) (by omega) (by omega)
              hCB hCC hBG hKn hFE hT2 hJVZ hBb hB2m C1 hRb hRf f hfS hfA hfD hNM
              12 W 0 univ (by simp; omega) (fun v _ => hw_le v) hphi0 ha.2
          . rw [if_neg h2w] at h100; simp at h100
        . rw [List.any_eq_true] at hany
          obtain ⟨lam, _, hlam⟩ := hany
          have ha := (Bool.and_eq_true _ _).mp hlam
          have hlam_ge : N * 100 <= (N - 2) * lam := of_decide_eq_true ha.1
          have hrest := ha.2
          set lhs := (N - 2) * lam * E_rem
          set sub := ((N - 2) * lam - N * 100) * J
          by_cases hsub : sub < lhs
          . rw [if_pos hsub] at hrest
            have hb := (Bool.and_eq_true _ _).mp hrest
            set C := (lhs - sub - 1) / ((N - 2) * N)
            have hCge : lam * W <= C := of_decide_eq_true hb.1
            have hC_lt : (N - 2) * N * C + ((N - 2) * lam - N * 100) * J + (N - 2) * lam * 0 < (N - 2) * lam * E_rem := by
              have hm := mul_div_le (lhs - sub - 1) ((N - 2) * N)
              have hm1 : (N - 2) * N * C < lhs - sub := by dsimp only [C] at hm ⊢; omega
              dsimp only [lhs, sub] at hm1 hsub ⊢; omega
            have hphi0 := p2AC (by omega : 3 <= aR + bR) hlam_ge hCge R
              (fun v => (attS C1 (f v)).card)
              (by rw [add_zero]; exact sum_le_sum fun v _ => by rw [min_eq_left (hw_le v)])
              hE_rem hJ_le hC_lt
            have hfn : (fun v => C - lam * min (attS C1 (f v)).card W) =
                (fun v => C - lam * (attS C1 (f v)).card - 0) := by
              funext v; rw [min_eq_left (hw_le v), Nat.sub_zero]
            rw [hfn] at hphi0
            exact ic1 (by omega) hd1_lo (by omega) (by omega) (by omega)
              hCB hCC hBG hKn hFE hT2 hJVZ hBb hB2m C1 hRb hRf f hfS hfA hfD hNM
              12 W 0 univ (by simp; omega) (fun v _ => hw_le v) hphi0 hb.2
          . rw [if_neg hsub] at hrest; simp at hrest
  unfold cR1 at hchk; dsimp only at hchk
  by_cases hdir : cR1O m d1 (wCS m d1) (eCS m d1) = true
  . exact close_one (wCS m d1) (eCS m d1)
      (fun v => wCSl (by omega) hd1_lo hCB hCC C1 (f v) (hfD v) (hNM v))
      (eCSl (by omega) hd1_lo hCC hBb C1 (fun k h1 h2 h => hNM1 k h1 h2 (h.trans ⟨⟨⟨Subtype.val, fun h => h⟩, Subtype.val_injective⟩⟩)))
      hdir
  . rw [if_neg hdir] at hchk
    by_cases hd2 : d1 <= 2
    . rw [if_pos hd2] at hchk
      obtain ⟨W, hW_lo, hW_hi, hw_le, heC⟩ :=
        exists_W_cBnd (by omega) hd1_lo hd2 (by omega) hCB hCC hBb C1 f hfD hNM
      have hrow := allR_spec _ (wCS m d1 + 1 - (m + d1) / 4) (W - (m + d1) / 4) hchk (by omega)
      have hWeq : (m + d1) / 4 + (W - (m + d1) / 4) = W := by omega
      rw [hWeq] at hrow
      exact close_one W (cBnd m d1 W) hw_le heC hrow
    . rw [if_neg hd2] at hchk; simp at hchk
private def cR2O (m d1 d2 W1 W2 eC1 eC2 : ℕ) (useEq2 : Bool) : Bool :=
  let aR := 2 * m - 1 - d1 - d2
  let bR := 2 * m - 2 - d1 - d2
  let N := aR + bR
  let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let e_sub := eC1 + eC2 + eXCC m d1 d2 useEq2
  if E_tot <= e_sub then false
  else
    let E_rem := E_tot - e_sub
    let J := if bR <= m - 1 then aR * bR else (m - 1) * aR + bR - (m - 1)
    let Wsum := W1 + W2
    let useJ1 := decide (2 * (d1 + d2) + 5 < m)
    let w_j1 := max ((m + d1) / 3 + W2) (W1 + (m + d2) / 3)
    let w_cap := if useJ1 then min Wsum w_j1 else Wsum
    let eP := if useJ1 then 2 * (Wsum - w_cap) else 0
    if J + N * w_cap + eP < E_rem then true
    else
      let D := 100
      let ok100 :=
        if eP + 2 * w_cap < E_rem then
          let C100 := (D * (E_rem - eP - 2 * w_cap) - 1) / (N - 2)
          decide (D * w_cap <= C100) && cCR2 m d1 d2 D D C100 w_cap aR 12 W1 W2 0
        else false
      ok100 || [105, 115, 130, 160, 200].any (fun lam =>
        decide (N * D <= (N - 2) * lam) &&
        let lhs := (N - 2) * lam * E_rem
        let sub := ((N - 2) * lam - N * D) * J + (N - 2) * lam * eP
        if sub < lhs then
          let C := (lhs - sub - 1) / ((N - 2) * N)
          decide (lam * w_cap <= C) && cCR2 m d1 d2 D lam C w_cap aR 12 W1 W2 0
        else false)
private def cR2 (m d1 d2 : ℕ) (useEq2 : Bool) : Bool :=
  let W1 := wCS m d1; let W2 := wCS m d2
  if cR2O m d1 d2 W1 W2 (eCS m d1) (eCS m d2) useEq2 then true
  else
    let lo1 := if d1 <= 2 then (m + d1) / 4 else W1
    let lo2 := if d2 <= 2 then (m + d2) / 4 else W2
    allR (fun i1 =>
      let w1 := lo1 + i1
      let e1 := if d1 <= 2 then cBnd m d1 w1 else eCS m d1
      allR (fun i2 =>
        let w2 := lo2 + i2
        let e2 := if d2 <= 2 then cBnd m d2 w2 else eCS m d2
        cR2O m d1 d2 w1 w2 e1 e2 useEq2
      ) (W2 + 1 - lo2)
    ) (W1 + 1 - lo1)
set_option maxHeartbeats 1600000 in
private lemma cl2W {a b aR bR m d1 d2 W1 W2 e1 e2 : ℕ} (useEq2 : Bool)
    (hm_lo : 36 <= m) (hd1 : 1 <= d1) (hd12 : d1 <= d2) (hd2_hi : d2 <= 23)
    (haE : aR = 2 * m - 1 - d1 - d2) (hbE : bR = 2 * m - 2 - d1 - d2)
    (hCB : CB_T) (hKn : KB_T) (hT2 : T2_T)
    (hFE : FE_T) (hBG : BG_T) (hJVZ : JVZ_T) (hCC : CCE_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycO B m d1) (C2 : CycO B m d2)
    (hdjC : ∀ z, ¬ (inC C1 z /\ inC C2 z))
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hRf : ∀ k' : ℕ, m <= k' -> ¬ (cycleGraph (2 * k') ⊑ R))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfA : ∀ u v, R.Adj u v -> B.Adj (f u) (f v))
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v))
    (hNM1 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ z = f v}))
    (hNM2 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d2 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C2 z \/ z = f v}))
    (hw1_le : letI : NeZero (m + d1) := ⟨by omega⟩; ∀ v, (attS C1 (f v)).card <= W1)
    (hw2_le : letI : NeZero (m + d2) := ⟨by omega⟩; ∀ v, (attS C2 (f v)).card <= W2)
    (hE_tot_sum : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
      ((4 * m - 1) * (4 * m - 2) + 2) / 3 <= e1 + e2 + eXCC m d1 d2 useEq2 +
        bipEL R univ + ∑ v : Fin aR ⊕ Fin bR, ((attS C1 (f v)).card + (attS C2 (f v)).card))
    (hchk : cR2O m d1 d2 W1 W2 e1 e2 useEq2 = true) : False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  set N := aR + bR
  set E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  set e_sub := e1 + e2 + eXCC m d1 d2 useEq2
  unfold cR2O at hchk; dsimp only at hchk
  rw [← haE, ← hbE] at hchk
  by_cases he : E_tot <= e_sub
  . rw [if_pos he] at hchk; simp at hchk
  . rw [if_neg he] at hchk
    set E_rem := E_tot - e_sub
    set J := if bR <= m - 1 then aR * bR else (m - 1) * aR + bR - (m - 1)
    set Wsum := W1 + W2
    set useJ1 := decide (2 * (d1 + d2) + 5 < m)
    set w_j1 := max ((m + d1) / 3 + W2) (W1 + (m + d2) / 3)
    set w_cap := if useJ1 then min Wsum w_j1 else Wsum
    set eP := if useJ1 then 2 * (Wsum - w_cap) else 0
    let w : Fin aR ⊕ Fin bR -> ℕ := fun v => (attS C1 (f v)).card + (attS C2 (f v)).card
    have hE_rem : E_rem <= bipEL R univ + ∑ v : Fin aR ⊕ Fin bR, w v := by
      change E_tot <= e_sub + bipEL R univ + ∑ v : Fin aR ⊕ Fin bR, w v at hE_tot_sum
      dsimp only [E_rem]; omega
    have hJ_le : bipEL R univ <= J := by
      dsimp only [J]; split_ifs with hbm
      . have h1 := bipEL_le_sides R univ; dsimp only at h1
        have hL : (univ.filter fun x : Fin aR => inl x ∈ (univ : Finset (Fin aR ⊕ Fin bR))).card = aR := by simp
        have hR : (univ.filter fun y : Fin bR => inr y ∈ (univ : Finset (Fin aR ⊕ Fin bR))).card = bR := by simp
        rw [hL, hR] at h1; exact h1
      . have h1 := hJVZ.1 m aR bR (by omega) R hRb hRf
        rw [if_neg (by omega), if_pos (by omega), max_eq_left (by omega), min_eq_right (by omega)] at h1
        have hEq : bipEL R univ = (univ.filter fun p : Fin aR × Fin bR => R.Adj (inl p.1) (inr p.2)).card := by
          unfold bipEL; congr 1; ext p; simp
        rw [hEq]; exact h1
    have hsum_w : ∑ v : Fin aR ⊕ Fin bR, w v <= (∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap) + eP := by
      by_cases hj1 : 2 * (d1 + d2) + 5 < m
      . have hj1t : useJ1 = true := decide_eq_true hj1
        have hwcap_eq : w_cap = min Wsum w_j1 := by dsimp only [w_cap]; rw [hj1t]; rfl
        have hex_eq : eP = 2 * (Wsum - w_cap) := by dsimp only [eP]; rw [hj1t]; rfl
        rw [hex_eq]
        refine sum_w_cap_le_of_exc w (fun v => Nat.add_le_add (hw1_le v) (hw2_le v)) ?_
        have hsub : (univ.filter fun v : Fin aR ⊕ Fin bR => w_cap < w v) ⊆
            univ.filter fun v : Fin aR ⊕ Fin bR =>
              m + d1 < 3 * (attS C1 (f v)).card /\ m + d2 < 3 * (attS C2 (f v)).card := by
          intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢
          have h1 := hw1_le v; have h2 := hw2_le v; dsimp only [w, w_j1, Wsum] at hv hwcap_eq ⊢; omega
        exact le_trans (card_le_card hsub)
          (j1Exc (by omega) hd1 (by omega) hj1 hKn hB2m C1 C2 hdjC f hfS hfD1 hfD2 hNM1 hNM2)
      . have hj1f : useJ1 = false := decide_eq_false hj1
        have hwcap_eq : w_cap = Wsum := by dsimp only [w_cap]; rw [hj1f]; rfl
        have hex_eq : eP = 0 := by dsimp only [eP]; rw [hj1f]; rfl
        rw [hex_eq, add_zero]
        exact sum_le_sum fun v _ => by rw [hwcap_eq, min_eq_left (Nat.add_le_add (hw1_le v) (hw2_le v))]
    by_cases htriv : J + N * w_cap + eP < E_rem
    . have hsm : ∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap <= N * w_cap := by
        calc _ <= ∑ _ : Fin aR ⊕ Fin bR, w_cap := sum_le_sum fun v _ => min_le_right _ _
          _ = N * w_cap := by rw [sum_const, card_univ, card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
      omega
    . rw [if_neg htriv] at hchk
      rcases (Bool.or_eq_true _ _).mp hchk with h100 | hany
      . by_cases h2w : eP + 2 * w_cap < E_rem
        . rw [if_pos h2w] at h100
          have ha := (Bool.and_eq_true _ _).mp h100
          set C100 := (100 * (E_rem - eP - 2 * w_cap) - 1) / (N - 2)
          have hCge : 100 * w_cap <= C100 := of_decide_eq_true ha.1
          have hC_lt : (N - 2) * C100 + 100 * (2 * w_cap + eP) < 100 * E_rem := by
            have hm := mul_div_le (100 * (E_rem - eP - 2 * w_cap) - 1) (N - 2)
            have hm1 : (N - 2) * C100 < 100 * (E_rem - eP - 2 * w_cap) := by dsimp only [C100] at hm ⊢; omega
            omega
          have hphi0 := p2CD (by omega : 2 <= aR + bR) hCge R w hsum_w hE_rem hC_lt
          have hfn : (fun v => C100 - 100 * min (w v) w_cap) = (fun v => C100 - 100 * min (w v) w_cap - 0) := by
            funext v; rw [Nat.sub_zero]
          rw [hfn] at hphi0
          exact ic2 (by omega) hd1 (by omega) (by omega) (by omega) (by omega)
            hCB hCC hBG hKn hFE hT2 hJVZ hBb hB2m C1 C2 hRb hRf f hfS hfA hfD1 hfD2 hNM1 hNM2
            12 W1 W2 0 univ (by simp; omega) (fun v _ => hw1_le v) (fun v _ => hw2_le v) hphi0 ha.2
        . rw [if_neg h2w] at h100; simp at h100
      . rw [List.any_eq_true] at hany
        obtain ⟨lam, _, hlam⟩ := hany
        have ha := (Bool.and_eq_true _ _).mp hlam
        have hlam_ge : N * 100 <= (N - 2) * lam := of_decide_eq_true ha.1
        have hrest := ha.2
        set lhs := (N - 2) * lam * E_rem
        set sub := ((N - 2) * lam - N * 100) * J + (N - 2) * lam * eP
        by_cases hsub : sub < lhs
        . rw [if_pos hsub] at hrest
          have hb := (Bool.and_eq_true _ _).mp hrest
          set C := (lhs - sub - 1) / ((N - 2) * N)
          have hCge : lam * w_cap <= C := of_decide_eq_true hb.1
          have hC_lt : (N - 2) * N * C + ((N - 2) * lam - N * 100) * J + (N - 2) * lam * eP < (N - 2) * lam * E_rem := by
            have hm := mul_div_le (lhs - sub - 1) ((N - 2) * N)
            have hm1 : (N - 2) * N * C < lhs - sub := by dsimp only [C] at hm ⊢; omega
            dsimp only [lhs, sub] at hm1 hsub ⊢; omega
          have hphi0 := p2AC (by omega : 3 <= aR + bR) hlam_ge hCge R w hsum_w hE_rem hJ_le hC_lt
          have hfn : (fun v => C - lam * min (w v) w_cap) = (fun v => C - lam * min (w v) w_cap - 0) := by
            funext v; rw [Nat.sub_zero]
          rw [hfn] at hphi0
          exact ic2 (by omega) hd1 (by omega) (by omega) (by omega) (by omega)
            hCB hCC hBG hKn hFE hT2 hJVZ hBb hB2m C1 C2 hRb hRf f hfS hfA hfD1 hfD2 hNM1 hNM2
            12 W1 W2 0 univ (by simp; omega) (fun v _ => hw1_le v) (fun v _ => hw2_le v) hphi0 hb.2
        . rw [if_neg hsub] at hrest; simp at hrest
set_option maxHeartbeats 1600000 in
private lemma cl2 {m d1 d2 : ℕ} (useEq2 : Bool)
    (hm_lo : 36 <= m) (hm_hi : m <= 139) (hd1_lo : 1 <= d1) (hd1_hi : d1 <= 7) (hd12 : d1 <= d2)
    (hle2 : m + d1 + (m + d2) <= 4 * m - 2)
    (hCB : CB_T) (hKn : KB_T) (hT2 : T2_T)
    (hFE : FE_T) (hBG : BG_T) (hJVZ : JVZ_T) (hCC : CCE_T)
    (B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hB_edges : (4 * m - 1) * (4 * m - 2) <= 3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      B.Adj (inl p.1) (inr p.2)).card)
    (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycO B m d1) (C2 : CycO B m d2)
    (hdjL : Disjoint C1.lS C2.lS) (hdjR : Disjoint C1.rS C2.rS)
    (hNM1 : ∀ k : ℕ, m <= k -> k < m + d1 -> ¬ (cycleGraph (2 * k) ⊑ B))
    (hNM2 : ∀ k : ℕ, m <= k -> k < m + d2 -> ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inC C1 z}))
    (hRf_raw : ∀ k : ℕ, m <= k -> ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inC C1 z /\ ¬ inC C2 z}))
    (hchk : d2 <= 23 -> cR2 m d1 d2 useEq2 = true) : False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  have hdjC : ∀ z, ¬ (inC C1 z /\ inC C2 z) := by
    intro z ⟨h1, h2⟩; cases z with
    | inl x => exact Finset.disjoint_left.mp hdjL h1 h2
    | inr y => exact Finset.disjoint_left.mp hdjR h1 h2
  set aR := 4 * m - 1 - ((m + d1) + (m + d2))
  set bR := 4 * m - 2 - ((m + d1) + (m + d2))
  have haE : aR = 2 * m - 1 - d1 - d2 := by omega
  have hbE : bR = 2 * m - 2 - d1 - d2 := by omega
  obtain ⟨_, _, R, f, hRb, hfS, hfA_iff, hfL_sub, hfR_sub, hfL_surj, hfR_surj, hR_card⟩ :=
    extC B hBb (C1.lS ∪ C2.lS) (C1.rS ∪ C2.rS)
      (by rw [card_union_of_disjoint hdjL, C1.lS_card, C2.lS_card])
      (by rw [card_union_of_disjoint hdjR, C1.rS_card, C2.rS_card])
  change (univ.filter fun p : Fin aR × Fin bR => R.Adj (inl p.1) (inr p.2)).card = _ at hR_card
  have hE_tot : ((4 * m - 1) * (4 * m - 2) + 2) / 3 ≤
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card := by omega
  have hfA : ∀ u v, R.Adj u v -> B.Adj (f u) (f v) := fun u v h => (hfA_iff u v).mp h
  have hfD1 : ∀ v, ¬ inC C1 (f v) := fun v h => by
    cases v with
    | inl i => obtain ⟨x0, hfx, hnot⟩ := hfL_sub i; rw [hfx] at h; exact hnot (mem_union_left _ h)
    | inr j => obtain ⟨y0, hfy, hnot⟩ := hfR_sub j; rw [hfy] at h; exact hnot (mem_union_left _ h)
  have hfD2 : ∀ v, ¬ inC C2 (f v) := fun v h => by
    cases v with
    | inl i => obtain ⟨x0, hfx, hnot⟩ := hfL_sub i; rw [hfx] at h; exact hnot (mem_union_right _ h)
    | inr j => obtain ⟨y0, hfy, hnot⟩ := hfR_sub j; rw [hfy] at h; exact hnot (mem_union_right _ h)
  have hRf : ∀ k : ℕ, m <= k -> ¬ (cycleGraph (2 * k) ⊑ R) := fun k hk h =>
    hRf_raw k hk (h.trans ⟨⟨⟨fun v => ⟨f v, hfD1 v, hfD2 v⟩, fun huv => hfA _ _ huv⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩⟩)
  have hNM1_v : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d1 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ z = f v}) :=
    fun v k' h1 h2 h => hNM1 k' h1 h2 (h.trans ⟨⟨⟨Subtype.val, fun h => h⟩, Subtype.val_injective⟩⟩)
  have hNM2_v : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d2 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C2 z \/ z = f v}) :=
    fun v k' h1 h2 h => hNM2 k' h1 h2 (h.trans (indSub fun z hz =>
      hz.elim (fun h2' h1' => hdjC z ⟨h1', h2'⟩) (fun hzv => hzv ▸ hfD1 v)))
  have hNM1_C : ∀ k' : ℕ, m <= k' -> k' < m + d1 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z}) :=
    fun k' h1 h2 h => hNM1 k' h1 h2 (h.trans ⟨⟨⟨Subtype.val, fun h => h⟩, Subtype.val_injective⟩⟩)
  have hNM2_C : ∀ k' : ℕ, m <= k' -> k' < m + d2 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C2 z}) :=
    fun k' h1 h2 h => hNM2 k' h1 h2 (h.trans (indSub fun z hz h1' => hdjC z ⟨h1', hz⟩))
  have hNM12 : ∀ k' : ℕ, m <= k' -> k' < m + d1 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ inC C2 z}) :=
    fun k' h1 h2 h => hNM1 k' h1 h2 (h.trans ⟨⟨⟨Subtype.val, fun h => h⟩, Subtype.val_injective⟩⟩)
  have hed := edR2 B C1.lS C2.lS C1.rS C2.rS hdjL hdjR
  let AL := univ \ (C1.lS ∪ C2.lS); let YR := univ \ (C1.rS ∪ C2.rS)
  have hsum1 : ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lS /\ p.2 ∉ C1.rS ∪ C2.rS) \/ (p.1 ∉ C1.lS ∪ C2.lS /\ p.2 ∈ C1.rS)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h0 := sAEC C1 f AL YR
      (Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp hx1).2 (mem_union_left _ hx2))
      (Finset.disjoint_left.mpr fun y hy1 hy2 => (mem_sdiff.mp hy1).2 (mem_union_left _ hy2))
      (fun i => by obtain ⟨x0, h1, h2⟩ := hfL_sub i; exact ⟨x0, h1, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩)
      (fun j => by obtain ⟨y0, h1, h2⟩ := hfR_sub j; exact ⟨y0, h1, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩)
      (fun x0 hx0 => hfL_surj x0 (mem_sdiff.mp hx0).2)
      (fun y0 hy0 => hfR_surj y0 (mem_sdiff.mp hy0).2)
    rw [h0]; congr 1; ext p; simp [AL, YR]
  have hsum2 : ∑ v : Fin aR ⊕ Fin bR, (attS C2 (f v)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.lS /\ p.2 ∉ C1.rS ∪ C2.rS) \/ (p.1 ∉ C1.lS ∪ C2.lS /\ p.2 ∈ C2.rS)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h0 := sAEC C2 f AL YR
      (Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp hx1).2 (mem_union_right _ hx2))
      (Finset.disjoint_left.mpr fun y hy1 hy2 => (mem_sdiff.mp hy1).2 (mem_union_right _ hy2))
      (fun i => by obtain ⟨x0, h1, h2⟩ := hfL_sub i; exact ⟨x0, h1, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩)
      (fun j => by obtain ⟨y0, h1, h2⟩ := hfR_sub j; exact ⟨y0, h1, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩)
      (fun x0 hx0 => hfL_surj x0 (mem_sdiff.mp hx0).2)
      (fun y0 hy0 => hfR_surj y0 (mem_sdiff.mp hy0).2)
    rw [h0]; congr 1; ext p; simp [AL, YR]
  have hR_eq : bipEL R univ = (univ.filter fun p : Fin aR × Fin bR => R.Adj (inl p.1) (inr p.2)).card := by
    unfold bipEL; congr 1; ext p; simp
  by_cases hd2_big : 24 <= d2
  ·
    have heC1_0 := eCSl (by omega) hd1_lo hCC hBb C1 hNM1_C
    have heC2_0 := eCSl (by omega) (by omega) hCC hBb C2 hNM2_C
    have heC1 : 2 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∈ C1.lS /\ p.2 ∈ C1.rS /\ B.Adj (inl p.1) (inr p.2)).card ≤
        4 * (m + d1) + (m - 2 - d1) * (m + d1) := by
      unfold eCS at heC1_0; dsimp only at heC1_0; rw [if_neg (by omega)] at heC1_0
      have hd : (m + d1) / ((d1 + 3) / 2) <= (m + d1) / 2 := Nat.div_le_div_left (by omega) (by omega)
      have h2 := mul_div_le (m + d1) 2
      have h3 := Nat.mul_le_mul_left (m - 2 - d1) hd
      have h4 := Nat.mul_le_mul_left 2 h3; have h5 := Nat.mul_le_mul_left (m - 2 - d1) h2
      linarith only [Nat.mul_le_mul_left 2 heC1_0, h4, h5]
    have heC2 : 13 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∈ C2.lS /\ p.2 ∈ C2.rS /\ B.Adj (inl p.1) (inr p.2)).card ≤
        26 * (m + d2) + (if m - 2 <= d2 then 0 else (m - 2 - d2) * (m + d2)) := by
      unfold eCS at heC2_0; dsimp only at heC2_0; split_ifs at heC2_0 ⊢ with hdm
      . omega
      . have hd : (m + d2) / ((d2 + 3) / 2) <= (m + d2) / 13 := Nat.div_le_div_left (by omega) (by omega)
        have h13 := mul_div_le (m + d2) 13
        have h3 := Nat.mul_le_mul_left (m - 2 - d2) hd
        have h4 := Nat.mul_le_mul_left 13 h3; have h5 := Nat.mul_le_mul_left (m - 2 - d2) h13
        linarith only [Nat.mul_le_mul_left 13 heC2_0, h4, h5]
    set w1 := 2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3))
    set w2 := 2 * ((m + d2) / (d2 + 3)) + min 2 ((m + d2) % (d2 + 3))
    have he12_0 := eXCl (by omega) hd1_lo hd12 false hCB hFE hCC hBb C1 C2 hdjL hdjR hNM12
    have he12 : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lS /\ p.2 ∈ C2.rS) \/ (p.1 ∈ C2.lS /\ p.2 ∈ C1.rS)) /\ B.Adj (inl p.1) (inr p.2)).card ≤
        (m + d2) * w1 + 3 * (m + d1 + (m + d2)) := by
      refine le_trans he12_0 ?_; unfold eXCC; split_ifs <;> simp [min_le_left, w1]
    have hw1_v : ∀ v, (attS C1 (f v)).card <= w1 := fun v => le_trans (wCSl (by omega) hd1_lo hCB hCC C1 (f v) (hfD1 v) (hNM1_v v)) (min_le_right _ _)
    have hw2_v : ∀ v, (attS C2 (f v)).card <= w2 := fun v => le_trans (wCSl (by omega) (by omega) hCB hCC C2 (f v) (hfD2 v) (hNM2_v v)) (min_le_right _ _)
    have hcr1 : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lS /\ p.2 ∉ C1.rS ∪ C2.rS) \/ (p.1 ∉ C1.lS ∪ C2.lS /\ p.2 ∈ C1.rS)) /\ B.Adj (inl p.1) (inr p.2)).card <= (aR + bR) * w1 := by
      have hle : ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card <= (aR + bR) * w1 := by
        calc _ <= ∑ _ : Fin aR ⊕ Fin bR, w1 := sum_le_sum fun v _ => hw1_v v
          _ = (aR + bR) * w1 := by rw [sum_const, card_univ, card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
      omega
    have hcr2 : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.lS /\ p.2 ∉ C1.rS ∪ C2.rS) \/ (p.1 ∉ C1.lS ∪ C2.lS /\ p.2 ∈ C2.rS)) /\ B.Adj (inl p.1) (inr p.2)).card <= (aR + bR) * w2 := by
      have hle : ∑ v : Fin aR ⊕ Fin bR, (attS C2 (f v)).card <= (aR + bR) * w2 := by
        calc _ <= ∑ _ : Fin aR ⊕ Fin bR, w2 := sum_le_sum fun v _ => hw2_v v
          _ = (aR + bR) * w2 := by rw [sum_const, card_univ, card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
      omega
    have heR : (univ.filter fun p : Fin aR × Fin bR => R.Adj (inl p.1) (inr p.2)).card ≤
        if bR <= m - 1 then aR * bR else (m - 1) * aR + bR - (m - 1) := by
      split_ifs with hbm
      . rw [← hR_eq]; have h1 := bipEL_le_sides R univ; dsimp only at h1
        have hL : (univ.filter fun x : Fin aR => inl x ∈ (univ : Finset (Fin aR ⊕ Fin bR))).card = aR := by simp
        have hR : (univ.filter fun y : Fin bR => inr y ∈ (univ : Finset (Fin aR ⊕ Fin bR))).card = bR := by simp
        rw [hL, hR] at h1; exact h1
      . have h1 := hJVZ.1 m aR bR (by omega) R hRb hRf
        rw [if_neg (by omega), if_pos (by omega), max_eq_left (by omega), min_eq_right (by omega)] at h1; exact h1
    have h2w1 : 2 * w1 <= m + d1 + 4 := by
      have h1 : (m + d1) / (d1 + 3) <= (m + d1) / 4 := Nat.div_le_div_left (by omega) (by omega)
      have h2 := mul_div_le (m + d1) 4; have h3 : min 2 ((m + d1) % (d1 + 3)) <= 2 := min_le_left _ _
      dsimp only [w1]; omega
    have h27w2 : 27 * w2 <= 2 * (m + d2) + 54 := by
      have h1 : (m + d2) / (d2 + 3) <= (m + d2) / 27 := Nat.div_le_div_left (by omega) (by omega)
      have h2 := mul_div_le (m + d2) 27; have h3 : min 2 ((m + d2) % (d2 + 3)) <= 2 := min_le_left _ _
      dsimp only [w2]; omega
    have hB_sum := hB_edges; rw [hed] at hB_sum
    exact r2a m d1 d2 w1 w2 _ _ _ _ _ _ hm_lo hm_hi hd1_lo hd1_hi hd2_big hle2
      hB_sum heC1 heC2 he12 (by rw [← haE, ← hbE]; exact hcr1) (by rw [← haE, ← hbE]; exact hcr2)
      (by rw [← haE, ← hbE, ← hR_card]; exact heR) h2w1 h27w2
  ·
    have hd2_le23 : d2 <= 23 := by omega
    have hchk2 := hchk hd2_le23
    have he12 := eXCl (by omega) hd1_lo hd12 useEq2 hCB hFE hCC hBb C1 C2 hdjL hdjR hNM12
    have hsum_add : ∑ v : Fin aR ⊕ Fin bR, ((attS C1 (f v)).card + (attS C2 (f v)).card) =
        (∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card) + ∑ v : Fin aR ⊕ Fin bR, (attS C2 (f v)).card :=
      sum_add_distrib
    unfold cR2 at hchk2; dsimp only at hchk2
    by_cases hdir : cR2O m d1 d2 (wCS m d1) (wCS m d2) (eCS m d1) (eCS m d2) useEq2 = true
    . have heC1 := eCSl (by omega) hd1_lo hCC hBb C1 hNM1_C
      have heC2 := eCSl (by omega) (by omega) hCC hBb C2 hNM2_C
      exact cl2W useEq2 hm_lo hd1_lo hd12 hd2_le23 haE hbE hCB hKn hT2 hFE hBG hJVZ hCC
        hBb hB2m C1 C2 hdjC hRb hRf f hfS hfA hfD1 hfD2 hNM1_v hNM2_v
        (fun v => wCSl (by omega) hd1_lo hCB hCC C1 (f v) (hfD1 v) (hNM1_v v))
        (fun v => wCSl (by omega) (by omega) hCB hCC C2 (f v) (hfD2 v) (hNM2_v v))
        (by linarith only [hE_tot, hed, heC1, heC2, he12, hsum1, hsum2, hsum_add, hR_card, hR_eq]) hdir
    . rw [if_neg hdir] at hchk2
      have hEx1 : ∃ w1, (if d1 <= 2 then (m + d1) / 4 else wCS m d1) <= w1 /\ w1 <= wCS m d1 ∧
          (∀ v, (attS C1 (f v)).card <= w1) ∧
          (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
            p.1 ∈ C1.lS /\ p.2 ∈ C1.rS /\ B.Adj (inl p.1) (inr p.2)).card ≤
            (if d1 <= 2 then cBnd m d1 w1 else eCS m d1) := by
        by_cases h1 : d1 <= 2
        . simp only [if_pos h1]
          exact exists_W_cBnd (by omega) hd1_lo h1 (by omega) hCB hCC hBb C1 f hfD1 hNM1_v
        . simp only [if_neg h1]
          exact ⟨wCS m d1, le_refl _, le_refl _,
            fun v => wCSl (by omega) hd1_lo hCB hCC C1 (f v) (hfD1 v) (hNM1_v v),
            eCSl (by omega) hd1_lo hCC hBb C1 hNM1_C⟩
      have hEx2 : ∃ w2, (if d2 <= 2 then (m + d2) / 4 else wCS m d2) <= w2 /\ w2 <= wCS m d2 ∧
          (∀ v, (attS C2 (f v)).card <= w2) ∧
          (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
            p.1 ∈ C2.lS /\ p.2 ∈ C2.rS /\ B.Adj (inl p.1) (inr p.2)).card ≤
            (if d2 <= 2 then cBnd m d2 w2 else eCS m d2) := by
        by_cases h2 : d2 <= 2
        . simp only [if_pos h2]
          exact exists_W_cBnd (by omega) (by omega) h2 (by omega) hCB hCC hBb C2 f hfD2 hNM2_v
        . simp only [if_neg h2]
          exact ⟨wCS m d2, le_refl _, le_refl _,
            fun v => wCSl (by omega) (by omega) hCB hCC C2 (f v) (hfD2 v) (hNM2_v v),
            eCSl (by omega) (by omega) hCC hBb C2 hNM2_C⟩
      obtain ⟨w1, hw1_lo, hw1_hi, hw1_v, heC1⟩ := hEx1
      obtain ⟨w2, hw2_lo, hw2_hi, hw2_v, heC2⟩ := hEx2
      set lo1 := if d1 <= 2 then (m + d1) / 4 else wCS m d1
      set lo2 := if d2 <= 2 then (m + d2) / 4 else wCS m d2
      have hrow1 := allR_spec _ (wCS m d1 + 1 - lo1) (w1 - lo1) hchk2 (by omega)
      have hrow2 := allR_spec _ (wCS m d2 + 1 - lo2) (w2 - lo2) hrow1 (by omega)
      have hw1_eq : lo1 + (w1 - lo1) = w1 := by omega
      have hw2_eq : lo2 + (w2 - lo2) = w2 := by omega
      rw [hw1_eq, hw2_eq] at hrow2
      exact cl2W useEq2 hm_lo hd1_lo hd12 hd2_le23 haE hbE hCB hKn hT2 hFE hBG hJVZ hCC
        hBb hB2m C1 C2 hdjC hRb hRf f hfS hfA hfD1 hfD2 hNM1_v hNM2_v
        hw1_v hw2_v (by linarith only [hE_tot, hed, heC1, heC2, he12, hsum1, hsum2, hsum_add, hR_card, hR_eq]) hrow2
private def cR3C (m d1 d2 d3 w1 w2 w3 E_rem w_cap eP : ℕ) : Bool :=
  let aR := m - 1 - d1 - d2 - d3
  let bR := m - 2 - d1 - d2 - d3
  let N := aR + bR
  let J := aR * bR
  if J + N * w_cap + eP < E_rem then true
  else
    let D := 100
    let ok100 :=
      if eP + 2 * w_cap < E_rem then
        let C100 := (D * (E_rem - eP - 2 * w_cap) - 1) / (N - 2)
        decide (D * w_cap <= C100) && cCR3 m d1 d2 d3 D D C100 w_cap aR bR 12 w1 w2 w3 0
      else false
    ok100 || [105, 115, 130].any (fun lam =>
      decide (N * D <= (N - 2) * lam) &&
      let lhs := (N - 2) * lam * E_rem
      let sub := ((N - 2) * lam - N * D) * J + (N - 2) * lam * eP
      if sub < lhs then
        let C := (lhs - sub - 1) / ((N - 2) * N)
        decide (lam * w_cap <= C) && cCR3 m d1 d2 d3 D lam C w_cap aR bR 12 w1 w2 w3 0
      else false)
private def r3MC (m d1 d2 d3 w1 w2 w3 : ℕ) (b1 b2 b3 : Bool) : ℕ :=
  let L1 := m + d1; let L2 := m + d2; let L3 := m + d3
  let j3 := fun da db =>
    let La := m + da
    if 3 * La < 4 * (m + da + db + 2) then (4 * (m + da + db + 2) - 3 * La - 1) / 4 else 0
  let c1 := if b1 then w1 + min w2 (j3 d1 d2) + min w3 (j3 d1 d3) else w1 + min w2 (L2 / 3) + min w3 (L3 / 3)
  let c2 := if b2 then min w1 (j3 d2 d1) + w2 + min w3 (j3 d2 d3) else min w1 (L1 / 3) + w2 + min w3 (L3 / 3)
  let c3 := if b3 then min w1 (j3 d3 d1) + min w2 (j3 d3 d2) + w3 else min w1 (L1 / 3) + min w2 (L2 / 3) + w3
  let m1 := min w1 (if b1 then 3 * L1 / 7 else w1) + min w2 (L2 / 3) + min w3 (L3 / 3)
  let m2 := min w1 (L1 / 3) + min w2 (if b2 then 3 * L2 / 7 else w2) + min w3 (L3 / 3)
  let m3 := min w1 (L1 / 3) + min w2 (L2 / 3) + min w3 (if b3 then 3 * L3 / 7 else w3)
  min (w1 + w2 + w3) (max (max c1 c2) (max c3 (max m1 (max m2 m3))))
private def r3MaskExc (b1 b2 b3 : Bool) : ℕ :=
  6 + (if b1 then 4 else 0) + (if b2 then 4 else 0) + (if b3 then 4 else 0)
private def cR3O (m d1 d2 d3 w1 w2 w3 e1 e2 e3 : ℕ) (useEq2 : Bool) : Bool :=
  let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let e_sub := e1 + e2 + e3 + eXCC m d1 d2 useEq2 + eXCC m d1 d3 useEq2 + eXCC m d2 d3 useEq2
  if E_tot <= e_sub then false
  else
    let E_rem := E_tot - e_sub
    let L1 := m + d1; let L2 := m + d2; let L3 := m + d3
    let Wsum := w1 + w2 + w3
    let c0 := cR3C m d1 d2 d3 w1 w2 w3 E_rem Wsum 0
    if c0 then true
    else
      let c12 :=
        if 2 * (d1 + d2) + 5 < m then
          let w12 := min Wsum (max (L1 / 3 + w2) (w1 + L2 / 3) + w3)
          cR3C m d1 d2 d3 w1 w2 w3 E_rem w12 (2 * (Wsum - w12))
        else false
      if c12 then true
      else if 2 * (d2 + d3) + 5 < m then
        let masks : List (Bool × Bool × Bool) :=
          [(false, false, false), (true, false, false), (false, true, false), (false, false, true),
           (false, true, true), (true, false, true), (true, true, false), (true, true, true)]
        if masks.any (fun p =>
            let wc := r3MC m d1 d2 d3 w1 w2 w3 p.1 p.2.1 p.2.2
            cR3C m d1 d2 d3 w1 w2 w3 E_rem wc (r3MaskExc p.1 p.2.1 p.2.2 * (Wsum - wc))) then true
        else
          let j3_21 := if 3 * L2 < 4 * (m + d2 + d1 + 2) then (4 * (m + d2 + d1 + 2) - 3 * L2 - 1) / 4 else 0
          let j3_23 := if 3 * L2 < 4 * (m + d2 + d3 + 2) then (4 * (m + d2 + d3 + 2) - 3 * L2 - 1) / 4 else 0
          let j3_12 := if 3 * L1 < 4 * (m + d1 + d2 + 2) then (4 * (m + d1 + d2 + 2) - 3 * L1 - 1) / 4 else 0
          let j3_13 := if 3 * L1 < 4 * (m + d1 + d3 + 2) then (4 * (m + d1 + d3 + 2) - 3 * L1 - 1) / 4 else 0
          let w_23 := min Wsum (w1 + max (w2 + min w3 j3_23) (max (min w2 (3 * L2 / 7) + min w3 (L3 / 3)) (min w2 (L2 / 3) + w3)))
          if cR3C m d1 d2 d3 w1 w2 w3 E_rem w_23 (4 * (Wsum - w_23)) then true
          else
            let w_13 := min Wsum (w2 + max (w1 + min w3 j3_13) (max (min w1 (3 * L1 / 7) + min w3 (L3 / 3)) (min w1 (L1 / 3) + w3)))
            if cR3C m d1 d2 d3 w1 w2 w3 E_rem w_13 (4 * (Wsum - w_13)) then true
            else
              let w_f2_8 := min Wsum (max (min w1 j3_21 + w2 + min w3 j3_23) (max (min w1 (L1 / 3) + min w2 (3 * L2 / 7) + min w3 (L3 / 3)) (w1 + min w2 (L2 / 3) + w3)))
              if cR3C m d1 d2 d3 w1 w2 w3 E_rem w_f2_8 (8 * (Wsum - w_f2_8)) then true
              else
                let w_f1_8 := min Wsum (max (w1 + min w2 j3_12 + min w3 j3_13) (max (min w1 (3 * L1 / 7) + min w2 (L2 / 3) + min w3 (L3 / 3)) (min w1 (L1 / 3) + w2 + w3)))
                cR3C m d1 d2 d3 w1 w2 w3 E_rem w_f1_8 (8 * (Wsum - w_f1_8))
      else false
private def mCR (m d lo : ℕ) : ℕ -> ℕ
  | 0 => 0
  | k + 1 => max (cBnd m d (lo + k)) (mCR m d lo k)
private lemma cBm (m d lo : ℕ) :
    ∀ cnt w, lo <= w -> w < lo + cnt -> cBnd m d w <= mCR m d lo cnt := by
  intro cnt; induction cnt with
  | zero => intro w h1 h2; omega
  | succ k ih =>
    intro w h1 h2; unfold mCR
    by_cases heq : w = lo + k
    . rw [heq]; exact le_max_left _ _
    . exact le_trans (ih w h1 (by omega)) (le_max_right _ _)
private def b4B (m d lo W idx : ℕ) : ℕ × ℕ :=
  let p1 := lo + (W - lo) / 4
  let p2 := lo + (2 * (W - lo)) / 4
  let p3 := lo + (3 * (W - lo)) / 4
  match idx with
  | 0 => (p1, eCS m d)
  | 1 => (p2, if d <= 2 then mCR m d (p1 + 1) (p2 - p1) else eCS m d)
  | 2 => (p3, if d <= 2 then mCR m d (p2 + 1) (p3 - p2) else eCS m d)
  | _ => (W,  if d <= 2 then mCR m d (p3 + 1) (W - p3) else eCS m d)
private def cR3 (m d1 d2 d3 : ℕ) (useEq2 : Bool) : Bool :=
  let W1 := wCS m d1; let W2 := wCS m d2; let W3 := wCS m d3
  if cR3O m d1 d2 d3 W1 W2 W3 (eCS m d1) (eCS m d2) (eCS m d3) useEq2 then true
  else
    let lo1 := if d1 <= 2 then (m + d1) / 4 else W1
    let lo2 := if d2 <= 2 then (m + d2) / 4 else W2
    let lo3 := if d3 <= 2 then (m + d3) / 4 else W3
    let mid1 := (lo1 + W1) / 2
    let mid2 := (lo2 + W2) / 2
    let mid3 := (lo3 + W3) / 2
    let e1hi := if d1 <= 2 then mCR m d1 (mid1 + 1) (W1 - mid1) else eCS m d1
    let e2hi := if d2 <= 2 then mCR m d2 (mid2 + 1) (W2 - mid2) else eCS m d2
    let e3hi := if d3 <= 2 then mCR m d3 (mid3 + 1) (W3 - mid3) else eCS m d3
    let b2ok :=
      [false, true].all fun b1 =>
        [false, true].all fun b2 =>
          [false, true].all fun b3 =>
            cR3O m d1 d2 d3
              (if b1 then W1 else mid1) (if b2 then W2 else mid2) (if b3 then W3 else mid3)
              (if b1 then e1hi else eCS m d1) (if b2 then e2hi else eCS m d2) (if b3 then e3hi else eCS m d3) useEq2
    if b2ok then true
    else
      let b4ok :=
        [0, 1, 2, 3].all fun i1 =>
          let p1 := b4B m d1 lo1 W1 i1
          [0, 1, 2, 3].all fun i2 =>
            let p2 := b4B m d2 lo2 W2 i2
            [0, 1, 2, 3].all fun i3 =>
              let p3 := b4B m d3 lo3 W3 i3
              cR3O m d1 d2 d3 p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 useEq2
      if b4ok then true
      else
        allR (fun i1 =>
          let w1 := lo1 + i1; let e1 := if d1 <= 2 then cBnd m d1 w1 else eCS m d1
          allR (fun i2 =>
            let w2 := lo2 + i2; let e2 := if d2 <= 2 then cBnd m d2 w2 else eCS m d2
            allR (fun i3 =>
              let w3 := lo3 + i3; let e3 := if d3 <= 2 then cBnd m d3 w3 else eCS m d3
              cR3O m d1 d2 d3 w1 w2 w3 e1 e2 e3 useEq2
            ) (W3 + 1 - lo3)
          ) (W2 + 1 - lo2)
        ) (W1 + 1 - lo1)
private lemma cl3C {a b aR bR m d1 d2 d3 w1 w2 w3 E_rem w_cap eP : ℕ}
    (hm_lo : 36 <= m) (hd1 : 1 <= d1) (hd2 : 1 <= d2) (hd3 : 1 <= d3)
    (haE : aR = m - 1 - d1 - d2 - d3) (hbE : bR = m - 2 - d1 - d2 - d3)
    (hhab : 3 <= aR + bR)
    (hCB : CB_T) (hKn : KB_T) (hT2 : T2_T)
    (hFE : FE_T) (hBG : BG_T) (hCC : CCE_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycO B m d1) (C2 : CycO B m d2) (C3 : CycO B m d3)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hRf : ∀ k' : ℕ, m <= k' -> ¬ (cycleGraph (2 * k') ⊑ R))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfA : ∀ u v, R.Adj u v -> B.Adj (f u) (f v))
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v)) (hfD3 : ∀ v, ¬ inC C3 (f v))
    (hNM1 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ z = f v}))
    (hNM2 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d2 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C2 z \/ z = f v}))
    (hNM3 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d3 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C3 z \/ z = f v}))
    (hw1_le : letI : NeZero (m + d1) := ⟨by omega⟩; ∀ v, (attS C1 (f v)).card <= w1)
    (hw2_le : letI : NeZero (m + d2) := ⟨by omega⟩; ∀ v, (attS C2 (f v)).card <= w2)
    (hw3_le : letI : NeZero (m + d3) := ⟨by omega⟩; ∀ v, (attS C3 (f v)).card <= w3)
    (hE_rem : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
      E_rem <= bipEL R univ +
        ∑ v : Fin aR ⊕ Fin bR, ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card))
    (hsum_w : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
      ∑ v : Fin aR ⊕ Fin bR, ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) ≤
        (∑ v : Fin aR ⊕ Fin bR, min ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) w_cap) + eP)
    (hchk : cR3C m d1 d2 d3 w1 w2 w3 E_rem w_cap eP = true) : False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
  set N := aR + bR; set J := aR * bR
  let w : Fin aR ⊕ Fin bR -> ℕ := fun v => (attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card
  have hJ_le : bipEL R univ <= J := by
    have h1 := bipEL_le_sides R univ; dsimp only at h1
    have hL : (univ.filter fun x : Fin aR => inl x ∈ (univ : Finset (Fin aR ⊕ Fin bR))).card = aR := by simp
    have hR : (univ.filter fun y : Fin bR => inr y ∈ (univ : Finset (Fin aR ⊕ Fin bR))).card = bR := by simp
    rw [hL, hR] at h1; exact h1
  unfold cR3C at hchk; dsimp only at hchk
  rw [← haE, ← hbE] at hchk
  by_cases htriv : J + N * w_cap + eP < E_rem
  . have hsm : ∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap <= N * w_cap := by
      calc _ <= ∑ _ : Fin aR ⊕ Fin bR, w_cap := sum_le_sum fun v _ => min_le_right _ _
        _ = N * w_cap := by rw [sum_const, card_univ, card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
    change E_rem <= bipEL R univ + ∑ v : Fin aR ⊕ Fin bR, w v at hE_rem
    change ∑ v : Fin aR ⊕ Fin bR, w v <= (∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap) + eP at hsum_w
    omega
  . rw [if_neg htriv] at hchk
    rcases (Bool.or_eq_true _ _).mp hchk with h100 | hany
    . by_cases h2w : eP + 2 * w_cap < E_rem
      . rw [if_pos h2w] at h100
        have ha := (Bool.and_eq_true _ _).mp h100
        set C100 := (100 * (E_rem - eP - 2 * w_cap) - 1) / (N - 2)
        have hCge : 100 * w_cap <= C100 := of_decide_eq_true ha.1
        have hC_lt : (N - 2) * C100 + 100 * (2 * w_cap + eP) < 100 * E_rem := by
          have hm := mul_div_le (100 * (E_rem - eP - 2 * w_cap) - 1) (N - 2)
          have hm1 : (N - 2) * C100 < 100 * (E_rem - eP - 2 * w_cap) := by dsimp only [C100] at hm ⊢; omega
          omega
        have hphi0 := p2CD (by omega : 2 <= aR + bR) hCge R w hsum_w hE_rem hC_lt
        have hfn : (fun v => C100 - 100 * min (w v) w_cap) = (fun v => C100 - 100 * min (w v) w_cap - 0) := by
          funext v; rw [Nat.sub_zero]
        rw [hfn] at hphi0
        exact ic3 (by omega) hd1 hd2 hd3 (by omega) (by omega) (by omega) hhab
          hCB hCC hBG hKn hFE hT2 hBb hB2m C1 C2 C3 hRb hRf f hfS hfA hfD1 hfD2 hfD3 hNM1 hNM2 hNM3
          12 w1 w2 w3 0 univ (by simp; omega) (fun v _ => hw1_le v) (fun v _ => hw2_le v) (fun v _ => hw3_le v) hphi0 ha.2
      . rw [if_neg h2w] at h100; simp at h100
    . rw [List.any_eq_true] at hany
      obtain ⟨lam, _, hlam⟩ := hany
      have ha := (Bool.and_eq_true _ _).mp hlam
      have hlam_ge : N * 100 <= (N - 2) * lam := of_decide_eq_true ha.1
      have hrest := ha.2
      set lhs := (N - 2) * lam * E_rem
      set sub := ((N - 2) * lam - N * 100) * J + (N - 2) * lam * eP
      by_cases hsub : sub < lhs
      . rw [if_pos hsub] at hrest
        have hb := (Bool.and_eq_true _ _).mp hrest
        set C := (lhs - sub - 1) / ((N - 2) * N)
        have hCge : lam * w_cap <= C := of_decide_eq_true hb.1
        have hC_lt : (N - 2) * N * C + ((N - 2) * lam - N * 100) * J + (N - 2) * lam * eP < (N - 2) * lam * E_rem := by
          have hm := mul_div_le (lhs - sub - 1) ((N - 2) * N)
          have hm1 : (N - 2) * N * C < lhs - sub := by dsimp only [C] at hm ⊢; omega
          dsimp only [lhs, sub] at hm1 hsub ⊢; omega
        have hphi0 := p2AC hhab hlam_ge hCge R w hsum_w hE_rem hJ_le hC_lt
        have hfn : (fun v => C - lam * min (w v) w_cap) = (fun v => C - lam * min (w v) w_cap - 0) := by
          funext v; rw [Nat.sub_zero]
        rw [hfn] at hphi0
        exact ic3 (by omega) hd1 hd2 hd3 (by omega) (by omega) (by omega) hhab
          hCB hCC hBG hKn hFE hT2 hBb hB2m C1 C2 C3 hRb hRf f hfS hfA hfD1 hfD2 hfD3 hNM1 hNM2 hNM3
          12 w1 w2 w3 0 univ (by simp; omega) (fun v _ => hw1_le v) (fun v _ => hw2_le v) (fun v _ => hw3_le v) hphi0 hb.2
      . rw [if_neg hsub] at hrest; simp at hrest
set_option maxHeartbeats 1600000 in
private lemma cl3W {a b aR bR m d1 d2 d3 w1 w2 w3 e1 e2 e3 : ℕ} (useEq2 : Bool)
    (hm_lo : 36 <= m) (hd1 : 1 <= d1) (hd1_hi : d1 <= 3) (hd12 : d1 <= d2) (hd2_hi : d2 <= 8) (hd23 : d2 <= d3) (hd3_hi : d3 <= 21)
    (haE : aR = m - 1 - d1 - d2 - d3) (hbE : bR = m - 2 - d1 - d2 - d3)
    (hhab : 3 <= aR + bR)
    (hCB : CB_T) (hKn : KB_T) (hT2 : T2_T)
    (hFE : FE_T) (hBG : BG_T) (hCC : CCE_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycO B m d1) (C2 : CycO B m d2) (C3 : CycO B m d3)
    (hdj12 : ∀ z, ¬ (inC C1 z /\ inC C2 z))
    (hdj13 : ∀ z, ¬ (inC C1 z /\ inC C3 z))
    (hdj23 : ∀ z, ¬ (inC C2 z /\ inC C3 z))
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hRf : ∀ k' : ℕ, m <= k' -> ¬ (cycleGraph (2 * k') ⊑ R))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfA : ∀ u v, R.Adj u v -> B.Adj (f u) (f v))
    (hfD1 : ∀ v, ¬ inC C1 (f v)) (hfD2 : ∀ v, ¬ inC C2 (f v)) (hfD3 : ∀ v, ¬ inC C3 (f v))
    (hNM1 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ z = f v}))
    (hNM2 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d2 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C2 z \/ z = f v}))
    (hNM3 : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d3 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C3 z \/ z = f v}))
    (hw1_le : letI : NeZero (m + d1) := ⟨by omega⟩; ∀ v, (attS C1 (f v)).card <= w1)
    (hw2_le : letI : NeZero (m + d2) := ⟨by omega⟩; ∀ v, (attS C2 (f v)).card <= w2)
    (hw3_le : letI : NeZero (m + d3) := ⟨by omega⟩; ∀ v, (attS C3 (f v)).card <= w3)
    (hE_tot_sum : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
      ((4 * m - 1) * (4 * m - 2) + 2) / 3 <= e1 + e2 + e3 +
        eXCC m d1 d2 useEq2 + eXCC m d1 d3 useEq2 + eXCC m d2 d3 useEq2 +
        bipEL R univ +
        ∑ v : Fin aR ⊕ Fin bR, ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card))
    (hchk : cR3O m d1 d2 d3 w1 w2 w3 e1 e2 e3 useEq2 = true) : False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
  set E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  set e_sub := e1 + e2 + e3 + eXCC m d1 d2 useEq2 + eXCC m d1 d3 useEq2 + eXCC m d2 d3 useEq2
  unfold cR3O at hchk; dsimp only at hchk
  by_cases he : E_tot <= e_sub
  . rw [if_pos he] at hchk; simp at hchk
  . rw [if_neg he] at hchk
    set E_rem := E_tot - e_sub
    set L1 := m + d1; set L2 := m + d2; set L3 := m + d3
    set Wsum := w1 + w2 + w3
    let w : Fin aR ⊕ Fin bR -> ℕ := fun v => (attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card
    have hE_rem : E_rem <= bipEL R univ + ∑ v : Fin aR ⊕ Fin bR, w v := by
      change E_tot <= e_sub + bipEL R univ + ∑ v : Fin aR ⊕ Fin bR, w v at hE_tot_sum
      dsimp only [E_rem]; omega
    have hw_max : ∀ v, w v <= Wsum := fun v => Nat.add_le_add (Nat.add_le_add (hw1_le v) (hw2_le v)) (hw3_le v)
    have call_one : ∀ w_cap eP,
        ∑ v : Fin aR ⊕ Fin bR, w v <= (∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap) + eP →
        cR3C m d1 d2 d3 w1 w2 w3 E_rem w_cap eP = true -> False := fun w_cap eP hs hc =>
      cl3C hm_lo hd1 (by omega) (by omega) haE hbE hhab hCB hKn hT2 hFE hBG hCC
        hBb hB2m C1 C2 C3 hRb hRf f hfS hfA hfD1 hfD2 hfD3 hNM1 hNM2 hNM3
        hw1_le hw2_le hw3_le hE_rem hs hc
    by_cases hc0 : cR3C m d1 d2 d3 w1 w2 w3 E_rem Wsum 0 = true
    . exact call_one Wsum 0 (by rw [add_zero]; exact sum_le_sum fun v _ => by rw [min_eq_left (hw_max v)]) hc0
    . rw [if_neg hc0] at hchk
      by_cases hc12 : (if 2 * (d1 + d2) + 5 < m then
          let w12 := min Wsum (max (L1 / 3 + w2) (w1 + L2 / 3) + w3)
          cR3C m d1 d2 d3 w1 w2 w3 E_rem w12 (2 * (Wsum - w12)) else false) = true
      . by_cases hgap12 : 2 * (d1 + d2) + 5 < m
        . rw [if_pos hgap12] at hc12
          set w12 := min Wsum (max (L1 / 3 + w2) (w1 + L2 / 3) + w3)
          refine call_one w12 (2 * (Wsum - w12)) (sum_w_cap_le_of_exc w hw_max ?_) hc12
          have hsub : (univ.filter fun v : Fin aR ⊕ Fin bR => w12 < w v) ⊆
              univ.filter fun v : Fin aR ⊕ Fin bR => m + d1 < 3 * (attS C1 (f v)).card /\ m + d2 < 3 * (attS C2 (f v)).card := by
            intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢
            have h1 := hw1_le v; have h2 := hw2_le v; have h3 := hw3_le v; dsimp only [w, w12, Wsum, L1, L2] at hv ⊢; omega
          exact le_trans (card_le_card hsub)
            (j1Exc (by omega) hd1 (by omega) hgap12 hKn hB2m C1 C2 hdj12 f hfS hfD1 hfD2 hNM1 hNM2)
        . rw [if_neg hgap12] at hc12; simp at hc12
      . rw [if_neg hc12] at hchk
        by_cases hgap23 : 2 * (d2 + d3) + 5 < m
        . rw [if_pos hgap23] at hchk
          have hgap12 : 2 * (d1 + d2) + 5 < m := by omega
          have hgap13 : 2 * (d1 + d3) + 5 < m := by omega
          have hJ1_12 := j1Exc (by omega) hd1 (by omega) hgap12 hKn hB2m C1 C2 hdj12 f hfS hfD1 hfD2 hNM1 hNM2
          have hJ1_13 := j1Exc (by omega) hd1 (by omega) hgap13 hKn hB2m C1 C3 hdj13 f hfS hfD1 hfD3 hNM1 hNM3
          have hJ1_23 := j1Exc (by omega) (by omega) (by omega) hgap23 hKn hB2m C2 C3 hdj23 f hfS hfD2 hfD3 hNM2 hNM3
          have hJ3_21 := j3Exc (by omega) (by omega) hd1 hKn hB2m C2 C1 (fun z ⟨h2, h1⟩ => hdj12 z ⟨h1, h2⟩) f hfS hfD2 hfD1 hNM2
          have hJ3_23 := j3Exc (by omega) (by omega) (by omega) hKn hB2m C2 C3 hdj23 f hfS hfD2 hfD3 hNM2
          have hJ3_12 := j3Exc (by omega) hd1 (by omega) hKn hB2m C1 C2 hdj12 f hfS hfD1 hfD2 hNM1
          have hJ3_13 := j3Exc (by omega) hd1 (by omega) hKn hB2m C1 C3 hdj13 f hfS hfD1 hfD3 hNM1
          have hJ3_31 := j3Exc (by omega) (by omega) hd1 hKn hB2m C3 C1 (fun z ⟨h3, h1⟩ => hdj13 z ⟨h1, h3⟩) f hfS hfD3 hfD1 hNM3
          have hJ3_32 := j3Exc (by omega) (by omega) (by omega) hKn hB2m C3 C2 (fun z ⟨h3, h2⟩ => hdj23 z ⟨h2, h3⟩) f hfS hfD3 hfD2 hNM3
          let E12 := univ.filter fun v : Fin aR ⊕ Fin bR => m + d1 < 3 * (attS C1 (f v)).card /\ m + d2 < 3 * (attS C2 (f v)).card
          let E13 := univ.filter fun v : Fin aR ⊕ Fin bR => m + d1 < 3 * (attS C1 (f v)).card /\ m + d3 < 3 * (attS C3 (f v)).card
          let E23 := univ.filter fun v : Fin aR ⊕ Fin bR => m + d2 < 3 * (attS C2 (f v)).card /\ m + d3 < 3 * (attS C3 (f v)).card
          let J21 := univ.filter fun v : Fin aR ⊕ Fin bR => 3 * (m + d2) < 7 * (attS C2 (f v)).card /\ 4 * (m + d2 + d1 + 2) <= 3 * (m + d2) + 4 * (attS C1 (f v)).card
          let J23 := univ.filter fun v : Fin aR ⊕ Fin bR => 3 * (m + d2) < 7 * (attS C2 (f v)).card /\ 4 * (m + d2 + d3 + 2) <= 3 * (m + d2) + 4 * (attS C3 (f v)).card
          let J12 := univ.filter fun v : Fin aR ⊕ Fin bR => 3 * (m + d1) < 7 * (attS C1 (f v)).card /\ 4 * (m + d1 + d2 + 2) <= 3 * (m + d1) + 4 * (attS C2 (f v)).card
          let J13 := univ.filter fun v : Fin aR ⊕ Fin bR => 3 * (m + d1) < 7 * (attS C1 (f v)).card /\ 4 * (m + d1 + d3 + 2) <= 3 * (m + d1) + 4 * (attS C3 (f v)).card
          let J31 := univ.filter fun v : Fin aR ⊕ Fin bR => 3 * (m + d3) < 7 * (attS C3 (f v)).card /\ 4 * (m + d3 + d1 + 2) <= 3 * (m + d3) + 4 * (attS C1 (f v)).card
          let J32 := univ.filter fun v : Fin aR ⊕ Fin bR => 3 * (m + d3) < 7 * (attS C3 (f v)).card /\ 4 * (m + d3 + d2 + 2) <= 3 * (m + d3) + 4 * (attS C2 (f v)).card
          change E12.card <= 2 at hJ1_12; change E13.card <= 2 at hJ1_13; change E23.card <= 2 at hJ1_23
          change J21.card <= 2 at hJ3_21; change J23.card <= 2 at hJ3_23; change J12.card <= 2 at hJ3_12
          change J13.card <= 2 at hJ3_13; change J31.card <= 2 at hJ3_31; change J32.card <= 2 at hJ3_32
          have hj3_imp : ∀ (A B_val k1 k2 : ℕ), 3 * k1 < 7 * A →
              ¬ (3 * k1 < 7 * A /\ 4 * k2 <= 3 * k1 + 4 * B_val) →
              B_val <= if 3 * k1 < 4 * k2 then (4 * k2 - 3 * k1 - 1) / 4 else 0 := by
            intro A B_val k1 k2 hA hnot; split_ifs with hlt <;> omega
          let masks : List (Bool × Bool × Bool) :=
            [(false, false, false), (true, false, false), (false, true, false), (false, false, true),
             (false, true, true), (true, false, true), (true, true, false), (true, true, true)]
          by_cases hmask : masks.any (fun p =>
              let wc := r3MC m d1 d2 d3 w1 w2 w3 p.1 p.2.1 p.2.2
              cR3C m d1 d2 d3 w1 w2 w3 E_rem wc (r3MaskExc p.1 p.2.1 p.2.2 * (Wsum - wc))) = true
          . rw [List.any_eq_true] at hmask
            obtain ⟨⟨b1, b2, b3⟩, _, hmb⟩ := hmask
            set wc := r3MC m d1 d2 d3 w1 w2 w3 b1 b2 b3
            refine call_one wc (r3MaskExc b1 b2 b3 * (Wsum - wc)) (sum_w_cap_le_of_exc w hw_max ?_) hmb
            let E_all := ((E12 ∪ E13) ∪ E23) ∪
              ((if b1 then J12 ∪ J13 else ∅) ∪ ((if b2 then J21 ∪ J23 else ∅) ∪ (if b3 then J31 ∪ J32 else ∅)))
            have hEall_card : E_all.card <= r3MaskExc b1 b2 b3 := by
              have h0 : ((E12 ∪ E13) ∪ E23).card <= 6 :=
                le_trans (card_union_le _ _) (by have := card_union_le E12 E13; omega)
              have h1 : (if b1 then J12 ∪ J13 else (∅ : Finset (Fin aR ⊕ Fin bR))).card <= if b1 then 4 else 0 := by
                cases b1 <;> simp; exact le_trans (card_union_le _ _) (by omega)
              have h2 : (if b2 then J21 ∪ J23 else (∅ : Finset (Fin aR ⊕ Fin bR))).card <= if b2 then 4 else 0 := by
                cases b2 <;> simp; exact le_trans (card_union_le _ _) (by omega)
              have h3 : (if b3 then J31 ∪ J32 else (∅ : Finset (Fin aR ⊕ Fin bR))).card <= if b3 then 4 else 0 := by
                cases b3 <;> simp; exact le_trans (card_union_le _ _) (by omega)
              have ht := le_trans (card_union_le _ _)
                (Nat.add_le_add h0 (le_trans (card_union_le _ _) (Nat.add_le_add h1 (le_trans (card_union_le _ _) (Nat.add_le_add h2 h3)))))
              exact le_trans ht (by unfold r3MaskExc; omega)
            refine le_trans (card_le_card ?_) hEall_card
            intro v hv; by_contra hnot
            have hvlt : wc < w v := (mem_filter.mp hv).2
            have hn12 : ¬ (m + d1 < 3 * (attS C1 (f v)).card /\ m + d2 < 3 * (attS C2 (f v)).card) :=
              fun h => hnot (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))))
            have hn13 : ¬ (m + d1 < 3 * (attS C1 (f v)).card /\ m + d3 < 3 * (attS C3 (f v)).card) :=
              fun h => hnot (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))))
            have hn23 : ¬ (m + d2 < 3 * (attS C2 (f v)).card /\ m + d3 < 3 * (attS C3 (f v)).card) :=
              fun h => hnot (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
            have h1 := hw1_le v; have h2 := hw2_le v; have h3 := hw3_le v
            set a1 := (attS C1 (f v)).card; set a2 := (attS C2 (f v)).card; set a3 := (attS C3 (f v)).card
            have hle_wc : a1 + a2 + a3 <= wc := by
              dsimp only [wc]; unfold r3MC; dsimp only
              refine le_min (by omega) ?_
              by_cases hb1_big : b1 = true /\ 3 * (m + d1) < 7 * a1
              . have hnJ12 : ¬ (3 * (m + d1) < 7 * a1 /\ 4 * (m + d1 + d2 + 2) <= 3 * (m + d1) + 4 * a2) :=
                  fun h => hnot (mem_union_right _ (mem_union_left _ (by rw [if_pos hb1_big.1]; exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))))
                have hnJ13 : ¬ (3 * (m + d1) < 7 * a1 /\ 4 * (m + d1 + d3 + 2) <= 3 * (m + d1) + 4 * a3) :=
                  fun h => hnot (mem_union_right _ (mem_union_left _ (by rw [if_pos hb1_big.1]; exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))))
                have ha2 := hj3_imp a1 a2 (m + d1) (m + d1 + d2 + 2) hb1_big.2 hnJ12
                have ha3 := hj3_imp a1 a3 (m + d1) (m + d1 + d3 + 2) hb1_big.2 hnJ13
                rw [if_pos hb1_big.1]
                exact le_trans (Nat.add_le_add (Nat.add_le_add h1 (le_min h2 ha2)) (le_min h3 ha3)) (le_trans (le_max_left _ _) (le_max_left _ _))
              . by_cases hb2_big : b2 = true /\ 3 * (m + d2) < 7 * a2
                . have hnJ21 : ¬ (3 * (m + d2) < 7 * a2 /\ 4 * (m + d2 + d1 + 2) <= 3 * (m + d2) + 4 * a1) :=
                    fun h => hnot (mem_union_right _ (mem_union_right _ (mem_union_left _ (by rw [if_pos hb2_big.1]; exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)))))
                  have hnJ23 : ¬ (3 * (m + d2) < 7 * a2 /\ 4 * (m + d2 + d3 + 2) <= 3 * (m + d2) + 4 * a3) :=
                    fun h => hnot (mem_union_right _ (mem_union_right _ (mem_union_left _ (by rw [if_pos hb2_big.1]; exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)))))
                  have ha1 := hj3_imp a2 a1 (m + d2) (m + d2 + d1 + 2) hb2_big.2 hnJ21
                  have ha3 := hj3_imp a2 a3 (m + d2) (m + d2 + d3 + 2) hb2_big.2 hnJ23
                  rw [if_pos hb2_big.1]
                  have : a1 + a2 + a3 <= min w1 (if 3 * (m + d2) < 4 * (m + d2 + d1 + 2) then (4 * (m + d2 + d1 + 2) - 3 * (m + d2) - 1) / 4 else 0) + w2 + min w3 (if 3 * (m + d2) < 4 * (m + d2 + d3 + 2) then (4 * (m + d2 + d3 + 2) - 3 * (m + d2) - 1) / 4 else 0) := by
                    have := le_min h1 ha1; have := le_min h3 ha3; omega
                  exact le_trans this (le_trans (le_max_right _ _) (le_max_left _ _))
                . by_cases hb3_big : b3 = true /\ 3 * (m + d3) < 7 * a3
                  . have hnJ31 : ¬ (3 * (m + d3) < 7 * a3 /\ 4 * (m + d3 + d1 + 2) <= 3 * (m + d3) + 4 * a1) :=
                      fun h => hnot (mem_union_right _ (mem_union_right _ (mem_union_right _ (by rw [if_pos hb3_big.1]; exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)))))
                    have hnJ32 : ¬ (3 * (m + d3) < 7 * a3 /\ 4 * (m + d3 + d2 + 2) <= 3 * (m + d3) + 4 * a2) :=
                      fun h => hnot (mem_union_right _ (mem_union_right _ (mem_union_right _ (by rw [if_pos hb3_big.1]; exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)))))
                    have ha1 := hj3_imp a3 a1 (m + d3) (m + d3 + d1 + 2) hb3_big.2 hnJ31
                    have ha2 := hj3_imp a3 a2 (m + d3) (m + d3 + d2 + 2) hb3_big.2 hnJ32
                    rw [if_pos hb3_big.1]
                    have : a1 + a2 + a3 <= min w1 (if 3 * (m + d3) < 4 * (m + d3 + d1 + 2) then (4 * (m + d3 + d1 + 2) - 3 * (m + d3) - 1) / 4 else 0) + min w2 (if 3 * (m + d3) < 4 * (m + d3 + d2 + 2) then (4 * (m + d3 + d2 + 2) - 3 * (m + d3) - 1) / 4 else 0) + w3 := by
                      have := le_min h1 ha1; have := le_min h2 ha2; omega
                    exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
                  ·
                    have h1_cap : a1 <= min w1 (if b1 then 3 * (m + d1) / 7 else w1) := by
                      cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte, true_and, not_and] at hb1_big ⊢ <;> omega
                    have h2_cap : a2 <= min w2 (if b2 then 3 * (m + d2) / 7 else w2) := by
                      cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte, true_and, not_and] at hb2_big ⊢ <;> omega
                    have h3_cap : a3 <= min w3 (if b3 then 3 * (m + d3) / 7 else w3) := by
                      cases b3 <;> simp only [Bool.false_eq_true, ↓reduceIte, true_and, not_and] at hb3_big ⊢ <;> omega
                    by_cases ha1_gt : m + d1 < 3 * a1
                    . have ha2_le : a2 <= (m + d2) / 3 := by have : ¬ m + d2 < 3 * a2 := fun h => hn12 ⟨ha1_gt, h⟩; omega
                      have ha3_le : a3 <= (m + d3) / 3 := by have : ¬ m + d3 < 3 * a3 := fun h => hn13 ⟨ha1_gt, h⟩; omega
                      have : a1 + a2 + a3 <= min w1 (if b1 then 3 * (m + d1) / 7 else w1) + min w2 ((m + d2) / 3) + min w3 ((m + d3) / 3) := by
                        have := le_min h2 ha2_le; have := le_min h3 ha3_le; omega
                      exact le_trans this (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
                    . by_cases ha2_gt : m + d2 < 3 * a2
                      . have ha1_le : a1 <= (m + d1) / 3 := by omega
                        have ha3_le : a3 <= (m + d3) / 3 := by have : ¬ m + d3 < 3 * a3 := fun h => hn23 ⟨ha2_gt, h⟩; omega
                        have : a1 + a2 + a3 <= min w1 ((m + d1) / 3) + min w2 (if b2 then 3 * (m + d2) / 7 else w2) + min w3 ((m + d3) / 3) := by
                          have := le_min h1 ha1_le; have := le_min h3 ha3_le; omega
                        exact le_trans this (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
                      . have ha1_le : a1 <= (m + d1) / 3 := by omega
                        have ha2_le : a2 <= (m + d2) / 3 := by omega
                        have : a1 + a2 + a3 <= min w1 ((m + d1) / 3) + min w2 ((m + d2) / 3) + min w3 (if b3 then 3 * (m + d3) / 7 else w3) := by
                          have := le_min h1 ha1_le; have := le_min h2 ha2_le; omega
                        exact le_trans this (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
            dsimp only [w] at hvlt; omega
          . rw [if_neg hmask] at hchk
            set j3_21 := if 3 * L2 < 4 * (m + d2 + d1 + 2) then (4 * (m + d2 + d1 + 2) - 3 * L2 - 1) / 4 else 0
            set j3_23 := if 3 * L2 < 4 * (m + d2 + d3 + 2) then (4 * (m + d2 + d3 + 2) - 3 * L2 - 1) / 4 else 0
            set j3_12 := if 3 * L1 < 4 * (m + d1 + d2 + 2) then (4 * (m + d1 + d2 + 2) - 3 * L1 - 1) / 4 else 0
            set j3_13 := if 3 * L1 < 4 * (m + d1 + d3 + 2) then (4 * (m + d1 + d3 + 2) - 3 * L1 - 1) / 4 else 0
            set w_23 := min Wsum (w1 + max (w2 + min w3 j3_23) (max (min w2 (3 * L2 / 7) + min w3 (L3 / 3)) (min w2 (L2 / 3) + w3)))
            by_cases hc23 : cR3C m d1 d2 d3 w1 w2 w3 E_rem w_23 (4 * (Wsum - w_23)) = true
            . refine call_one w_23 (4 * (Wsum - w_23)) (sum_w_cap_le_of_exc w hw_max ?_) hc23
              have hsub : (univ.filter fun v : Fin aR ⊕ Fin bR => w_23 < w v) ⊆ E23 ∪ J23 := by
                intro v hv; by_contra hnot
                have hvlt := (mem_filter.mp hv).2
                have hnE : ¬ (m + d2 < 3 * (attS C2 (f v)).card /\ m + d3 < 3 * (attS C3 (f v)).card) :=
                  fun h => hnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
                have hnJ : ¬ (3 * (m + d2) < 7 * (attS C2 (f v)).card /\ 4 * (m + d2 + d3 + 2) <= 3 * (m + d2) + 4 * (attS C3 (f v)).card) :=
                  fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
                have h1 := hw1_le v; have h2 := hw2_le v; have h3 := hw3_le v
                set a1 := (attS C1 (f v)).card; set a2 := (attS C2 (f v)).card; set a3 := (attS C3 (f v)).card
                have hle : a1 + a2 + a3 <= w_23 := by
                  dsimp only [w_23, Wsum]; refine le_min (by omega) ?_
                  by_cases hbig : 3 * (m + d2) < 7 * a2
                  . have h3le : a3 <= j3_23 := hj3_imp _ _ _ _ hbig hnJ
                    have : a1 + a2 + a3 <= w1 + (w2 + min w3 j3_23) := by have := le_min h3 h3le; omega
                    exact le_trans this (Nat.add_le_add_left (le_max_left _ _) _)
                  . by_cases h2gt : m + d2 < 3 * a2
                    . have h3le : a3 <= L3 / 3 := by have : ¬ m + d3 < 3 * a3 := fun h => hnE ⟨h2gt, h⟩; dsimp only [L3]; omega
                      have h2le : a2 <= 3 * L2 / 7 := by dsimp only [L2]; omega
                      have : a1 + a2 + a3 <= w1 + (min w2 (3 * L2 / 7) + min w3 (L3 / 3)) := by have := le_min h2 h2le; have := le_min h3 h3le; omega
                      exact le_trans this (Nat.add_le_add_left (le_trans (le_max_left _ _) (le_max_right _ _)) _)
                    . have h2le : a2 <= L2 / 3 := by dsimp only [L2]; omega
                      have : a1 + a2 + a3 <= w1 + (min w2 (L2 / 3) + w3) := by have := le_min h2 h2le; omega
                      exact le_trans this (Nat.add_le_add_left (le_trans (le_max_right _ _) (le_max_right _ _)) _)
                dsimp only [w] at hvlt; omega
              have hc := le_trans (card_le_card hsub) (card_union_le _ _); omega
            . rw [if_neg hc23] at hchk
              set w_13 := min Wsum (w2 + max (w1 + min w3 j3_13) (max (min w1 (3 * L1 / 7) + min w3 (L3 / 3)) (min w1 (L1 / 3) + w3)))
              by_cases hc13 : cR3C m d1 d2 d3 w1 w2 w3 E_rem w_13 (4 * (Wsum - w_13)) = true
              . refine call_one w_13 (4 * (Wsum - w_13)) (sum_w_cap_le_of_exc w hw_max ?_) hc13
                have hsub : (univ.filter fun v : Fin aR ⊕ Fin bR => w_13 < w v) ⊆ E13 ∪ J13 := by
                  intro v hv; by_contra hnot
                  have hvlt := (mem_filter.mp hv).2
                  have hnE : ¬ (m + d1 < 3 * (attS C1 (f v)).card /\ m + d3 < 3 * (attS C3 (f v)).card) :=
                    fun h => hnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
                  have hnJ : ¬ (3 * (m + d1) < 7 * (attS C1 (f v)).card /\ 4 * (m + d1 + d3 + 2) <= 3 * (m + d1) + 4 * (attS C3 (f v)).card) :=
                    fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
                  have h1 := hw1_le v; have h2 := hw2_le v; have h3 := hw3_le v
                  set a1 := (attS C1 (f v)).card; set a2 := (attS C2 (f v)).card; set a3 := (attS C3 (f v)).card
                  have hle : a1 + a2 + a3 <= w_13 := by
                    dsimp only [w_13, Wsum]; refine le_min (by omega) ?_
                    by_cases hbig : 3 * (m + d1) < 7 * a1
                    . have h3le : a3 <= j3_13 := hj3_imp _ _ _ _ hbig hnJ
                      have : a1 + a2 + a3 <= w2 + (w1 + min w3 j3_13) := by have := le_min h3 h3le; omega
                      exact le_trans this (Nat.add_le_add_left (le_max_left _ _) _)
                    . by_cases h1gt : m + d1 < 3 * a1
                      . have h3le : a3 <= L3 / 3 := by have : ¬ m + d3 < 3 * a3 := fun h => hnE ⟨h1gt, h⟩; dsimp only [L3]; omega
                        have h1le : a1 <= 3 * L1 / 7 := by dsimp only [L1]; omega
                        have : a1 + a2 + a3 <= w2 + (min w1 (3 * L1 / 7) + min w3 (L3 / 3)) := by have := le_min h1 h1le; have := le_min h3 h3le; omega
                        exact le_trans this (Nat.add_le_add_left (le_trans (le_max_left _ _) (le_max_right _ _)) _)
                      . have h1le : a1 <= L1 / 3 := by dsimp only [L1]; omega
                        have : a1 + a2 + a3 <= w2 + (min w1 (L1 / 3) + w3) := by have := le_min h1 h1le; omega
                        exact le_trans this (Nat.add_le_add_left (le_trans (le_max_right _ _) (le_max_right _ _)) _)
                  dsimp only [w] at hvlt; omega
                have hc := le_trans (card_le_card hsub) (card_union_le _ _); omega
              . rw [if_neg hc13] at hchk
                set w_f2_8 := min Wsum (max (min w1 j3_21 + w2 + min w3 j3_23) (max (min w1 (L1 / 3) + min w2 (3 * L2 / 7) + min w3 (L3 / 3)) (w1 + min w2 (L2 / 3) + w3)))
                by_cases hcf28 : cR3C m d1 d2 d3 w1 w2 w3 E_rem w_f2_8 (8 * (Wsum - w_f2_8)) = true
                . refine call_one w_f2_8 (8 * (Wsum - w_f2_8)) (sum_w_cap_le_of_exc w hw_max ?_) hcf28
                  have hsub : (univ.filter fun v : Fin aR ⊕ Fin bR => w_f2_8 < w v) ⊆ (E12 ∪ E23) ∪ (J21 ∪ J23) := by
                    intro v hv; by_contra hnot
                    have hvlt := (mem_filter.mp hv).2
                    have hn12 : ¬ (m + d1 < 3 * (attS C1 (f v)).card /\ m + d2 < 3 * (attS C2 (f v)).card) :=
                      fun h => hnot (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
                    have hn23 : ¬ (m + d2 < 3 * (attS C2 (f v)).card /\ m + d3 < 3 * (attS C3 (f v)).card) :=
                      fun h => hnot (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
                    have hnJ21 : ¬ (3 * (m + d2) < 7 * (attS C2 (f v)).card /\ 4 * (m + d2 + d1 + 2) <= 3 * (m + d2) + 4 * (attS C1 (f v)).card) :=
                      fun h => hnot (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
                    have hnJ23 : ¬ (3 * (m + d2) < 7 * (attS C2 (f v)).card /\ 4 * (m + d2 + d3 + 2) <= 3 * (m + d2) + 4 * (attS C3 (f v)).card) :=
                      fun h => hnot (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
                    have h1 := hw1_le v; have h2 := hw2_le v; have h3 := hw3_le v
                    set a1 := (attS C1 (f v)).card; set a2 := (attS C2 (f v)).card; set a3 := (attS C3 (f v)).card
                    have hle : a1 + a2 + a3 <= w_f2_8 := by
                      dsimp only [w_f2_8, Wsum]; refine le_min (by omega) ?_
                      by_cases hbig : 3 * (m + d2) < 7 * a2
                      . have h1le : a1 <= j3_21 := hj3_imp _ _ _ _ hbig hnJ21
                        have h3le : a3 <= j3_23 := hj3_imp _ _ _ _ hbig hnJ23
                        have : a1 + a2 + a3 <= min w1 j3_21 + w2 + min w3 j3_23 := by have := le_min h1 h1le; have := le_min h3 h3le; omega
                        exact le_trans this (le_max_left _ _)
                      . by_cases h2gt : m + d2 < 3 * a2
                        . have h1le : a1 <= L1 / 3 := by have : ¬ m + d1 < 3 * a1 := fun h => hn12 ⟨h, h2gt⟩; dsimp only [L1]; omega
                          have h2le : a2 <= 3 * L2 / 7 := by dsimp only [L2]; omega
                          have h3le : a3 <= L3 / 3 := by have : ¬ m + d3 < 3 * a3 := fun h => hn23 ⟨h2gt, h⟩; dsimp only [L3]; omega
                          have : a1 + a2 + a3 <= min w1 (L1 / 3) + min w2 (3 * L2 / 7) + min w3 (L3 / 3) := by
                            have := le_min h1 h1le; have := le_min h2 h2le; have := le_min h3 h3le; omega
                          exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
                        . have h2le : a2 <= L2 / 3 := by dsimp only [L2]; omega
                          have : a1 + a2 + a3 <= w1 + min w2 (L2 / 3) + w3 := by have := le_min h2 h2le; omega
                          exact le_trans this (le_trans (le_max_right _ _) (le_max_right _ _))
                    dsimp only [w] at hvlt; omega
                  have hc := le_trans (card_le_card hsub) (le_trans (card_union_le _ _) (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
                  omega
                . rw [if_neg hcf28] at hchk
                  set w_f1_8 := min Wsum (max (w1 + min w2 j3_12 + min w3 j3_13) (max (min w1 (3 * L1 / 7) + min w2 (L2 / 3) + min w3 (L3 / 3)) (min w1 (L1 / 3) + w2 + w3)))
                  refine call_one w_f1_8 (8 * (Wsum - w_f1_8)) (sum_w_cap_le_of_exc w hw_max ?_) hchk
                  have hsub : (univ.filter fun v : Fin aR ⊕ Fin bR => w_f1_8 < w v) ⊆ (E12 ∪ E13) ∪ (J12 ∪ J13) := by
                    intro v hv; by_contra hnot
                    have hvlt := (mem_filter.mp hv).2
                    have hn12 : ¬ (m + d1 < 3 * (attS C1 (f v)).card /\ m + d2 < 3 * (attS C2 (f v)).card) :=
                      fun h => hnot (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
                    have hn13 : ¬ (m + d1 < 3 * (attS C1 (f v)).card /\ m + d3 < 3 * (attS C3 (f v)).card) :=
                      fun h => hnot (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
                    have hnJ12 : ¬ (3 * (m + d1) < 7 * (attS C1 (f v)).card /\ 4 * (m + d1 + d2 + 2) <= 3 * (m + d1) + 4 * (attS C2 (f v)).card) :=
                      fun h => hnot (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
                    have hnJ13 : ¬ (3 * (m + d1) < 7 * (attS C1 (f v)).card /\ 4 * (m + d1 + d3 + 2) <= 3 * (m + d1) + 4 * (attS C3 (f v)).card) :=
                      fun h => hnot (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
                    have h1 := hw1_le v; have h2 := hw2_le v; have h3 := hw3_le v
                    set a1 := (attS C1 (f v)).card; set a2 := (attS C2 (f v)).card; set a3 := (attS C3 (f v)).card
                    have hle : a1 + a2 + a3 <= w_f1_8 := by
                      dsimp only [w_f1_8, Wsum]; refine le_min (by omega) ?_
                      by_cases hbig : 3 * (m + d1) < 7 * a1
                      . have h2le : a2 <= j3_12 := hj3_imp _ _ _ _ hbig hnJ12
                        have h3le : a3 <= j3_13 := hj3_imp _ _ _ _ hbig hnJ13
                        have : a1 + a2 + a3 <= w1 + min w2 j3_12 + min w3 j3_13 := by have := le_min h2 h2le; have := le_min h3 h3le; omega
                        exact le_trans this (le_max_left _ _)
                      . by_cases h1gt : m + d1 < 3 * a1
                        . have h1le : a1 <= 3 * L1 / 7 := by dsimp only [L1]; omega
                          have h2le : a2 <= L2 / 3 := by have : ¬ m + d2 < 3 * a2 := fun h => hn12 ⟨h1gt, h⟩; dsimp only [L2]; omega
                          have h3le : a3 <= L3 / 3 := by have : ¬ m + d3 < 3 * a3 := fun h => hn13 ⟨h1gt, h⟩; dsimp only [L3]; omega
                          have : a1 + a2 + a3 <= min w1 (3 * L1 / 7) + min w2 (L2 / 3) + min w3 (L3 / 3) := by
                            have := le_min h1 h1le; have := le_min h2 h2le; have := le_min h3 h3le; omega
                          exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
                        . have h1le : a1 <= L1 / 3 := by dsimp only [L1]; omega
                          have : a1 + a2 + a3 <= min w1 (L1 / 3) + w2 + w3 := by have := le_min h1 h1le; omega
                          exact le_trans this (le_trans (le_max_right _ _) (le_max_right _ _))
                    dsimp only [w] at hvlt; omega
                  have hc := le_trans (card_le_card hsub) (le_trans (card_union_le _ _) (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
                  omega
        . rw [if_neg hgap23] at hchk; simp at hchk
set_option maxHeartbeats 1600000 in
private lemma cl3 {m d1 d2 d3 : ℕ} (useEq2 : Bool)
    (hm_lo : 36 <= m) (hm_hi : m <= 139) (hd1_lo : 1 <= d1) (hd1_hi : d1 <= 7) (hd12 : d1 <= d2) (hd23 : d2 <= d3)
    (hle3 : m + d1 + (m + d2) + (m + d3) <= 4 * m - 2)
    (hCB : CB_T) (hKn : KB_T) (hT2 : T2_T)
    (hFE : FE_T) (hBG : BG_T) (hCC : CCE_T)
    (B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hBb : ∀ u v, B.Adj u v -> (u.isLeft /\ v.isRight) \/ (u.isRight /\ v.isLeft))
    (hB_edges : (4 * m - 1) * (4 * m - 2) <= 3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      B.Adj (inl p.1) (inr p.2)).card)
    (hB2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycO B m d1) (C2 : CycO B m d2) (C3 : CycO B m d3)
    (hdj12L : Disjoint C1.lS C2.lS) (hdj12R : Disjoint C1.rS C2.rS)
    (hdj13L : Disjoint C1.lS C3.lS) (hdj13R : Disjoint C1.rS C3.rS)
    (hdj23L : Disjoint C2.lS C3.lS) (hdj23R : Disjoint C2.rS C3.rS)
    (hNM1 : ∀ k : ℕ, m <= k -> k < m + d1 -> ¬ (cycleGraph (2 * k) ⊑ B))
    (hNM2 : ∀ k : ℕ, m <= k -> k < m + d2 -> ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inC C1 z}))
    (hNM3 : ∀ k : ℕ, m <= k -> k < m + d3 -> ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inC C1 z /\ ¬ inC C2 z}))
    (hchk : d1 <= 3 -> d2 <= 8 -> d3 <= 21 -> cR3 m d1 d2 d3 useEq2 = true) : False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
  have hdj12 : ∀ z, ¬ (inC C1 z /\ inC C2 z) := by
    intro z ⟨h1, h2⟩; cases z with | inl x => exact Finset.disjoint_left.mp hdj12L h1 h2 | inr y => exact Finset.disjoint_left.mp hdj12R h1 h2
  have hdj13 : ∀ z, ¬ (inC C1 z /\ inC C3 z) := by
    intro z ⟨h1, h2⟩; cases z with | inl x => exact Finset.disjoint_left.mp hdj13L h1 h2 | inr y => exact Finset.disjoint_left.mp hdj13R h1 h2
  have hdj23 : ∀ z, ¬ (inC C2 z /\ inC C3 z) := by
    intro z ⟨h1, h2⟩; cases z with | inl x => exact Finset.disjoint_left.mp hdj23L h1 h2 | inr y => exact Finset.disjoint_left.mp hdj23R h1 h2
  have hdj12_3L : Disjoint (C1.lS ∪ C2.lS) C3.lS := disjoint_union_left.mpr ⟨hdj13L, hdj23L⟩
  have hdj12_3R : Disjoint (C1.rS ∪ C2.rS) C3.rS := disjoint_union_left.mpr ⟨hdj13R, hdj23R⟩
  set aR := 4 * m - 1 - ((m + d1) + (m + d2) + (m + d3))
  set bR := 4 * m - 2 - ((m + d1) + (m + d2) + (m + d3))
  have haE : aR = m - 1 - d1 - d2 - d3 := by omega
  have hbE : bR = m - 2 - d1 - d2 - d3 := by omega
  obtain ⟨_, _, R, f, hRb, hfS, hfA_iff, hfL_sub, hfR_sub, hfL_surj, hfR_surj, hR_card⟩ :=
    extC B hBb (C1.lS ∪ C2.lS ∪ C3.lS) (C1.rS ∪ C2.rS ∪ C3.rS)
      (by rw [card_union_of_disjoint hdj12_3L, card_union_of_disjoint hdj12L, C1.lS_card, C2.lS_card, C3.lS_card])
      (by rw [card_union_of_disjoint hdj12_3R, card_union_of_disjoint hdj12R, C1.rS_card, C2.rS_card, C3.rS_card])
  change (univ.filter fun p : Fin aR × Fin bR => R.Adj (inl p.1) (inr p.2)).card = _ at hR_card
  have hE_tot : ((4 * m - 1) * (4 * m - 2) + 2) / 3 ≤
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card := by omega
  have hfA : ∀ u v, R.Adj u v -> B.Adj (f u) (f v) := fun u v h => (hfA_iff u v).mp h
  have hfD1 : ∀ v, ¬ inC C1 (f v) := fun v h => by
    cases v with
    | inl i => obtain ⟨x0, hfx, hnot⟩ := hfL_sub i; rw [hfx] at h; exact hnot (mem_union_left _ (mem_union_left _ h))
    | inr j => obtain ⟨y0, hfy, hnot⟩ := hfR_sub j; rw [hfy] at h; exact hnot (mem_union_left _ (mem_union_left _ h))
  have hfD2 : ∀ v, ¬ inC C2 (f v) := fun v h => by
    cases v with
    | inl i => obtain ⟨x0, hfx, hnot⟩ := hfL_sub i; rw [hfx] at h; exact hnot (mem_union_left _ (mem_union_right _ h))
    | inr j => obtain ⟨y0, hfy, hnot⟩ := hfR_sub j; rw [hfy] at h; exact hnot (mem_union_left _ (mem_union_right _ h))
  have hfD3 : ∀ v, ¬ inC C3 (f v) := fun v h => by
    cases v with
    | inl i => obtain ⟨x0, hfx, hnot⟩ := hfL_sub i; rw [hfx] at h; exact hnot (mem_union_right _ h)
    | inr j => obtain ⟨y0, hfy, hnot⟩ := hfR_sub j; rw [hfy] at h; exact hnot (mem_union_right _ h)
  have hRf : ∀ k : ℕ, m <= k -> ¬ (cycleGraph (2 * k) ⊑ R) := fun k hk ⟨emb⟩ => by
    have hcard : 2 * k <= aR + bR := by
      have h1 := Fintype.card_le_of_injective emb emb.injective
      simp [card_sum, Fintype.card_fin] at h1; exact h1
    omega
  have hNM1_v : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d1 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ z = f v}) :=
    fun v k' h1 h2 h => hNM1 k' h1 h2 (h.trans ⟨⟨⟨Subtype.val, fun h => h⟩, Subtype.val_injective⟩⟩)
  have hNM2_v : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d2 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C2 z \/ z = f v}) :=
    fun v k' h1 h2 h => hNM2 k' h1 h2 (h.trans (indSub fun z hz =>
      hz.elim (fun h2' h1' => hdj12 z ⟨h1', h2'⟩) (fun hzv => hzv ▸ hfD1 v)))
  have hNM3_v : ∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d3 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C3 z \/ z = f v}) :=
    fun v k' h1 h2 h => hNM3 k' h1 h2 (h.trans (indSub fun z hz =>
      hz.elim (fun h3' => ⟨fun h1' => hdj13 z ⟨h1', h3'⟩, fun h2' => hdj23 z ⟨h2', h3'⟩⟩)
        (fun hzv => hzv ▸ ⟨hfD1 v, hfD2 v⟩)))
  have hNM1_C : ∀ k' : ℕ, m <= k' -> k' < m + d1 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z}) :=
    fun k' h1 h2 h => hNM1 k' h1 h2 (h.trans ⟨⟨⟨Subtype.val, fun h => h⟩, Subtype.val_injective⟩⟩)
  have hNM2_C : ∀ k' : ℕ, m <= k' -> k' < m + d2 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C2 z}) :=
    fun k' h1 h2 h => hNM2 k' h1 h2 (h.trans (indSub fun z hz h1' => hdj12 z ⟨h1', hz⟩))
  have hNM3_C : ∀ k' : ℕ, m <= k' -> k' < m + d3 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C3 z}) :=
    fun k' h1 h2 h => hNM3 k' h1 h2 (h.trans (indSub fun z hz => ⟨fun h1' => hdj13 z ⟨h1', hz⟩, fun h2' => hdj23 z ⟨h2', hz⟩⟩))
  have hNM12 : ∀ k' : ℕ, m <= k' -> k' < m + d1 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ inC C2 z}) :=
    fun k' h1 h2 h => hNM1 k' h1 h2 (h.trans ⟨⟨⟨Subtype.val, fun h => h⟩, Subtype.val_injective⟩⟩)
  have hNM13 : ∀ k' : ℕ, m <= k' -> k' < m + d1 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C1 z \/ inC C3 z}) :=
    fun k' h1 h2 h => hNM1 k' h1 h2 (h.trans ⟨⟨⟨Subtype.val, fun h => h⟩, Subtype.val_injective⟩⟩)
  have hNM23 : ∀ k' : ℕ, m <= k' -> k' < m + d2 -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C2 z \/ inC C3 z}) :=
    fun k' h1 h2 h => hNM2 k' h1 h2 (h.trans (indSub fun z hz h1' =>
      hz.elim (fun h2' => hdj12 z ⟨h1', h2'⟩) (fun h3' => hdj13 z ⟨h1', h3'⟩)))
  have hed := edR3 B C1.lS C2.lS C3.lS C1.rS C2.rS C3.rS
    hdj12L hdj13L hdj23L hdj12R hdj13R hdj23R
  let AL := univ \ (C1.lS ∪ C2.lS ∪ C3.lS)
  let YR := univ \ (C1.rS ∪ C2.rS ∪ C3.rS)
  have hsum1 : ∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lS /\ p.2 ∉ C1.rS ∪ C2.rS ∪ C3.rS) ∨
         (p.1 ∉ C1.lS ∪ C2.lS ∪ C3.lS /\ p.2 ∈ C1.rS)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h0 := sAEC C1 f AL YR
      (Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp hx1).2 (mem_union_left _ (mem_union_left _ hx2)))
      (Finset.disjoint_left.mpr fun y hy1 hy2 => (mem_sdiff.mp hy1).2 (mem_union_left _ (mem_union_left _ hy2)))
      (fun i => by obtain ⟨x0, h1, h2⟩ := hfL_sub i; exact ⟨x0, h1, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩)
      (fun j => by obtain ⟨y0, h1, h2⟩ := hfR_sub j; exact ⟨y0, h1, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩)
      (fun x0 hx0 => hfL_surj x0 (mem_sdiff.mp hx0).2)
      (fun y0 hy0 => hfR_surj y0 (mem_sdiff.mp hy0).2)
    rw [h0]; congr 1; ext p; simp [AL, YR]
  have hsum2 : ∑ v : Fin aR ⊕ Fin bR, (attS C2 (f v)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.lS /\ p.2 ∉ C1.rS ∪ C2.rS ∪ C3.rS) ∨
         (p.1 ∉ C1.lS ∪ C2.lS ∪ C3.lS /\ p.2 ∈ C2.rS)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h0 := sAEC C2 f AL YR
      (Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp hx1).2 (mem_union_left _ (mem_union_right _ hx2)))
      (Finset.disjoint_left.mpr fun y hy1 hy2 => (mem_sdiff.mp hy1).2 (mem_union_left _ (mem_union_right _ hy2)))
      (fun i => by obtain ⟨x0, h1, h2⟩ := hfL_sub i; exact ⟨x0, h1, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩)
      (fun j => by obtain ⟨y0, h1, h2⟩ := hfR_sub j; exact ⟨y0, h1, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩)
      (fun x0 hx0 => hfL_surj x0 (mem_sdiff.mp hx0).2)
      (fun y0 hy0 => hfR_surj y0 (mem_sdiff.mp hy0).2)
    rw [h0]; congr 1; ext p; simp [AL, YR]
  have hsum3 : ∑ v : Fin aR ⊕ Fin bR, (attS C3 (f v)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C3.lS /\ p.2 ∉ C1.rS ∪ C2.rS ∪ C3.rS) ∨
         (p.1 ∉ C1.lS ∪ C2.lS ∪ C3.lS /\ p.2 ∈ C3.rS)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h0 := sAEC C3 f AL YR
      (Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp hx1).2 (mem_union_right _ hx2))
      (Finset.disjoint_left.mpr fun y hy1 hy2 => (mem_sdiff.mp hy1).2 (mem_union_right _ hy2))
      (fun i => by obtain ⟨x0, h1, h2⟩ := hfL_sub i; exact ⟨x0, h1, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩)
      (fun j => by obtain ⟨y0, h1, h2⟩ := hfR_sub j; exact ⟨y0, h1, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩)
      (fun x0 hx0 => hfL_surj x0 (mem_sdiff.mp hx0).2)
      (fun y0 hy0 => hfR_surj y0 (mem_sdiff.mp hy0).2)
    rw [h0]; congr 1; ext p; simp [AL, YR]
  have hR_eq : bipEL R univ = (univ.filter fun p : Fin aR × Fin bR => R.Adj (inl p.1) (inr p.2)).card := by
    unfold bipEL; congr 1; ext p; simp
  have heR_le : (univ.filter fun p : Fin aR × Fin bR => R.Adj (inl p.1) (inr p.2)).card <= aR * bR := by
    rw [← hR_eq]; have h1 := bipEL_le_sides R univ; dsimp only at h1
    have hL : (univ.filter fun x : Fin aR => inl x ∈ (univ : Finset (Fin aR ⊕ Fin bR))).card = aR := by simp
    have hR : (univ.filter fun y : Fin bR => inr y ∈ (univ : Finset (Fin aR ⊕ Fin bR))).card = bR := by simp
    rw [hL, hR] at h1; exact h1
  have heC_div : ∀ (d' q' : ℕ) (C' : CycO B m d'), 1 <= d' -> d' <= m - 2 -> 1 <= q' -> q' <= (d' + 3) / 2 →
      (∀ k' : ℕ, m <= k' -> k' < m + d' -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C' z})) →
      q' * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C'.lS /\ p.2 ∈ C'.rS /\ B.Adj (inl p.1) (inr p.2)).card ≤
        2 * q' * (m + d') + (m - 2 - d') * (m + d') := by
    intro d' q' C' hd' hdm hq1 hq2 hno
    have h0 := eCSl (by omega) hd' hCC hBb C' hno
    unfold eCS at h0; dsimp only at h0; split_ifs at h0 with hdm'
    . have hm0 : q' * (2 * (m + d')) = 2 * q' * (m + d') := by ring
      exact le_trans (Nat.mul_le_mul_left q' h0) (by rw [hm0]; exact Nat.le_add_right _ _)
    . have hd : (m + d') / ((d' + 3) / 2) <= (m + d') / q' := Nat.div_le_div_left hq2 (by omega)
      have hq := mul_div_le (m + d') q'
      have h3 := Nat.mul_le_mul_left (m - 2 - d') hd
      have h4 := Nat.mul_le_mul_left q' h3; have h5 := Nat.mul_le_mul_left (m - 2 - d') hq
      have hm0 : q' * (2 * (m + d')) = 2 * q' * (m + d') := by ring
      have hm1 : q' * ((m - 2 - d') * ((m + d') / q')) = (m - 2 - d') * (q' * ((m + d') / q')) := by ring
      linarith only [Nat.mul_le_mul_left q' h0, h4, h5, hm0, hm1]
  have hB_sum3 := hB_edges; rw [hed] at hB_sum3
  by_cases hd1_4 : 4 <= d1
  . set w1 := 2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3))
    set w2 := 2 * ((m + d2) / (d2 + 3)) + min 2 ((m + d2) % (d2 + 3))
    set w3 := 2 * ((m + d3) / (d3 + 3)) + min 2 ((m + d3) % (d3 + 3))
    have heC1 := heC_div d1 3 C1 hd1_lo (by omega) (by omega) (by omega) hNM1_C
    have heC2 := heC_div d2 3 C2 (by omega) (by omega) (by omega) (by omega) hNM2_C
    have heC3 := heC_div d3 3 C3 (by omega) (by omega) (by omega) (by omega) hNM3_C
    have he12 : _ <= (m + d2) * w1 + 3 * (m + d1 + (m + d2)) :=
      le_trans (eXCl (by omega) hd1_lo hd12 false hCB hFE hCC hBb C1 C2 hdj12L hdj12R hNM12)
        (eXLT m d1 d2 false)
    have he13 : _ <= (m + d3) * w1 + 3 * (m + d1 + (m + d3)) :=
      le_trans (eXCl (by omega) hd1_lo (by omega) false hCB hFE hCC hBb C1 C3 hdj13L hdj13R hNM13)
        (eXLT m d1 d3 false)
    have he23 : _ <= (m + d3) * w2 + 3 * (m + d2 + (m + d3)) :=
      le_trans (eXCl (by omega) (by omega) hd23 false hCB hFE hCC hBb C2 C3 hdj23L hdj23R hNM23)
        (eXLT m d2 d3 false)
    have hcr1 := le_trans (le_of_eq hsum1.symm)
      (calc _ <= ∑ _ : Fin aR ⊕ Fin bR, w1 := sum_le_sum fun v _ => le_trans (wCSl (by omega) hd1_lo hCB hCC C1 (f v) (hfD1 v) (hNM1_v v)) (min_le_right _ _)
        _ = (aR + bR) * w1 := by rw [sum_const, card_univ, card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul])
    have hcr2 := le_trans (le_of_eq hsum2.symm)
      (calc _ <= ∑ _ : Fin aR ⊕ Fin bR, w2 := sum_le_sum fun v _ => le_trans (wCSl (by omega) (by omega) hCB hCC C2 (f v) (hfD2 v) (hNM2_v v)) (min_le_right _ _)
        _ = (aR + bR) * w2 := by rw [sum_const, card_univ, card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul])
    have hcr3 := le_trans (le_of_eq hsum3.symm)
      (calc _ <= ∑ _ : Fin aR ⊕ Fin bR, w3 := sum_le_sum fun v _ => le_trans (wCSl (by omega) (by omega) hCB hCC C3 (f v) (hfD3 v) (hNM3_v v)) (min_le_right _ _)
        _ = (aR + bR) * w3 := by rw [sum_const, card_univ, card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul])
    have h7w : ∀ d', 4 <= d' -> 7 * (2 * ((m + d') / (d' + 3)) + min 2 ((m + d') % (d' + 3))) <= 2 * (m + d') + 12 := by
      intro d' hd'; have h1 : (m + d') / (d' + 3) <= (m + d') / 7 := Nat.div_le_div_left (by omega) (by omega)
      have h2 := mul_div_le (m + d') 7; have h3 : min 2 ((m + d') % (d' + 3)) <= 2 := min_le_left _ _
      have h4 := Nat.div_add_mod (m + d') (d' + 3)
      have h5 : 7 * ((m + d') / (d' + 3)) + (m + d') % (d' + 3) <= m + d' := by
        have := Nat.mul_le_mul_right ((m + d') / (d' + 3)) (show 7 <= d' + 3 by omega); omega
      omega
    exact r3a1 m d1 d2 d3 w1 w2 w3 _ _ _ _ _ _ _ _ _ _ hm_lo hd1_4 hd1_hi hd12 hd23 hle3
      hB_sum3 heC1 heC2 heC3 he12 he13 he23
      (by rw [← haE, ← hbE]; exact hcr1) (by rw [← haE, ← hbE]; exact hcr2)
      (by rw [← haE, ← hbE]; exact hcr3) (by rw [← haE, ← hbE, ← hR_card]; exact heR_le)
      (h7w d1 hd1_4) (h7w d2 (by omega)) (h7w d3 (by omega))
  . have hd1_3 : d1 <= 3 := by omega
    by_cases hd2_9 : 9 <= d2
    . set w1 := 2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3))
      set w2 := 2 * ((m + d2) / (d2 + 3)) + min 2 ((m + d2) % (d2 + 3))
      set w3 := 2 * ((m + d3) / (d3 + 3)) + min 2 ((m + d3) % (d3 + 3))
      have heC1 := heC_div d1 2 C1 hd1_lo (by omega) (by omega) (by omega) hNM1_C
      have heC2 := heC_div d2 6 C2 (by omega) (by omega) (by omega) (by omega) hNM2_C
      have heC3 := heC_div d3 6 C3 (by omega) (by omega) (by omega) (by omega) hNM3_C
      have he12 : _ <= (m + d2) * w1 + 3 * (m + d1 + (m + d2)) :=
        le_trans (eXCl (by omega) hd1_lo hd12 false hCB hFE hCC hBb C1 C2 hdj12L hdj12R hNM12)
          (eXLT m d1 d2 false)
      have he13 : _ <= (m + d3) * w1 + 3 * (m + d1 + (m + d3)) :=
        le_trans (eXCl (by omega) hd1_lo (by omega) false hCB hFE hCC hBb C1 C3 hdj13L hdj13R hNM13)
          (eXLT m d1 d3 false)
      have he23 : _ <= (m + d3) * w2 + 3 * (m + d2 + (m + d3)) :=
        le_trans (eXCl (by omega) (by omega) hd23 false hCB hFE hCC hBb C2 C3 hdj23L hdj23R hNM23)
          (eXLT m d2 d3 false)
      have hcr1 := le_trans (le_of_eq hsum1.symm)
        (calc _ <= ∑ _ : Fin aR ⊕ Fin bR, w1 := sum_le_sum fun v _ => le_trans (wCSl (by omega) hd1_lo hCB hCC C1 (f v) (hfD1 v) (hNM1_v v)) (min_le_right _ _)
          _ = (aR + bR) * w1 := by rw [sum_const, card_univ, card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul])
      have hcr2 := le_trans (le_of_eq hsum2.symm)
        (calc _ <= ∑ _ : Fin aR ⊕ Fin bR, w2 := sum_le_sum fun v _ => le_trans (wCSl (by omega) (by omega) hCB hCC C2 (f v) (hfD2 v) (hNM2_v v)) (min_le_right _ _)
          _ = (aR + bR) * w2 := by rw [sum_const, card_univ, card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul])
      have hcr3 := le_trans (le_of_eq hsum3.symm)
        (calc _ <= ∑ _ : Fin aR ⊕ Fin bR, w3 := sum_le_sum fun v _ => le_trans (wCSl (by omega) (by omega) hCB hCC C3 (f v) (hfD3 v) (hNM3_v v)) (min_le_right _ _)
          _ = (aR + bR) * w3 := by rw [sum_const, card_univ, card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul])
      have h2w1 : 2 * w1 <= m + d1 + 2 := by
        have h4 := Nat.div_add_mod (m + d1) (d1 + 3)
        have h5 : 4 * ((m + d1) / (d1 + 3)) + (m + d1) % (d1 + 3) <= m + d1 := by
          have := Nat.mul_le_mul_right ((m + d1) / (d1 + 3)) (show 4 <= d1 + 3 by omega); omega
        dsimp only [w1]; omega
      have h6w : ∀ d', 9 <= d' -> 6 * (2 * ((m + d') / (d' + 3)) + min 2 ((m + d') % (d' + 3))) <= m + d' + 12 := by
        intro d' hd'; have h1 : (m + d') / (d' + 3) <= (m + d') / 12 := Nat.div_le_div_left (by omega) (by omega)
        have h2 := mul_div_le (m + d') 12; have h3 : min 2 ((m + d') % (d' + 3)) <= 2 := min_le_left _ _; omega
      exact r3a2 m d1 d2 d3 w1 w2 w3 _ _ _ _ _ _ _ _ _ _ hm_lo hd1_lo hd1_3 hd2_9 hd23 hle3
        hB_sum3 heC1 heC2 heC3 he12 he13 he23
        (by rw [← haE, ← hbE]; exact hcr1) (by rw [← haE, ← hbE]; exact hcr2)
        (by rw [← haE, ← hbE]; exact hcr3) (by rw [← haE, ← hbE, ← hR_card]; exact heR_le)
        h2w1 (h6w d2 hd2_9) (h6w d3 (by omega))
    . have hd2_8 : d2 <= 8 := by omega
      by_cases hd3_22 : 22 <= d3
      ·
        set w1 := dCS m d1; set w2 := dCS m d2; set w3 := dCS m d3
        have heC1 := heC_div d1 2 C1 hd1_lo (by omega) (by omega) (by omega) hNM1_C
        have heC2_2 := heC_div d2 2 C2 (by omega) (by omega) (by omega) (by omega) hNM2_C
        have heC2 : if d2 = 1 then 2 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∈ C2.lS /\ p.2 ∈ C2.rS /\ B.Adj (inl p.1) (inr p.2)).card <= 4 * (m + 1) + (m - 3) * (m + 1)
            else 2 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∈ C2.lS /\ p.2 ∈ C2.rS /\ B.Adj (inl p.1) (inr p.2)).card <= 4 * (m + d2) + (m - 2 - d2) * (m + d2) := by
          split_ifs with h21
          . subst h21
            have h1 : m - 2 - 1 = m - 3 := by omega
            have h2 : 2 * 2 * (m + 1) = 4 * (m + 1) := by ring
            rw [h1, h2] at heC2_2; exact heC2_2
          . exact heC2_2
        have heC2_t : 3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∈ C2.lS /\ p.2 ∈ C2.rS /\ B.Adj (inl p.1) (inr p.2)).card <= 6 * (m + d2) + (m - 2 - d2) * (m + d2) \/ d2 <= 2 := by
          by_cases h22 : d2 <= 2
          . exact Or.inr h22
          . exact Or.inl (heC_div d2 3 C2 (by omega) (by omega) (by omega) (by omega) hNM2_C)
        have heC3 := heC_div d3 12 C3 (by omega) (by omega) (by omega) (by omega) hNM3_C
        have hlt_b0 : ∀ (da db : ℕ) (Ca : CycO B m da) (Cb : CycO B m db),
            1 <= da -> da < db -> Disjoint Ca.lS Cb.lS -> Disjoint Ca.rS Cb.rS →
            (∀ k' : ℕ, m <= k' -> k' < m + da -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC Ca z \/ inC Cb z})) →
            (m - 1) * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
              ((p.1 ∈ Ca.lS /\ p.2 ∈ Cb.rS) \/ (p.1 ∈ Cb.lS /\ p.2 ∈ Ca.rS)) /\ B.Adj (inl p.1) (inr p.2)).card ≤
              (m + db) * ((m - 1) * dCS m da + 2 * (m + da)) := by
          intro da db Ca Cb hda hab hdL hdR hno
          have h0 := eXCl (by omega) hda (le_of_lt hab) false hCB hFE hCC hBb Ca Cb hdL hdR hno
          have h1 := le_trans h0 (eXLB m da db (ne_of_lt hab) false)
          set X := (m + db) * (((m - 1) * dCS m da + 2 * (m + da) - 3 * (if (m + da) % 2 = 0 then 2 else 1)) / 2)
          have h2 : (m - 1) * (2 * (X / (m - 1))) <= 2 * X := by
            have := mul_div_le X (m - 1); linarith only [this]
          have h3 : 2 * X <= (m + db) * ((m - 1) * dCS m da + 2 * (m + da)) := by
            have hd2 := mul_div_le ((m - 1) * dCS m da + 2 * (m + da) - 3 * (if (m + da) % 2 = 0 then 2 else 1)) 2
            have hsub : (m - 1) * dCS m da + 2 * (m + da) - 3 * (if (m + da) % 2 = 0 then 2 else 1) <= (m - 1) * dCS m da + 2 * (m + da) := Nat.sub_le _ _
            have hmul := Nat.mul_le_mul_left (m + db) (le_trans hd2 hsub)
            have hmul' : 2 * X = (m + db) * (2 * (((m - 1) * dCS m da + 2 * (m + da) - 3 * (if (m + da) % 2 = 0 then 2 else 1)) / 2)) := by
              dsimp only [X]; ring
            linarith only [hmul, hmul']
          exact le_trans (Nat.mul_le_mul_left (m - 1) h1) (le_trans h2 h3)
        have he13 := hlt_b0 d1 d3 C1 C3 hd1_lo (by omega) hdj13L hdj13R hNM13
        have he23 := hlt_b0 d2 d3 C2 C3 (by omega) (by omega) hdj23L hdj23R hNM23
        have he12 : (m - 1) * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
            ((p.1 ∈ C1.lS /\ p.2 ∈ C2.rS) \/ (p.1 ∈ C2.lS /\ p.2 ∈ C1.rS)) /\ B.Adj (inl p.1) (inr p.2)).card ≤
            if d1 = 1 /\ d2 = 1 then (m - 1) * ((m + 1) * (m + 1) / 2)
            else if d1 < d2 then (m + d2) * ((m - 1) * w1 + 2 * (m + d1))
            else (m - 1) * ((m + d2) * (w1 + 2) + 3 * (m + d1 + (m + d2))) := by
          by_cases h11 : d1 = 1 /\ d2 = 1
          . rw [if_pos h11]
            have h0 := eXCl (by omega) hd1_lo hd12 false hCB hFE hCC hBb C1 C2 hdj12L hdj12R hNM12
            apply Nat.mul_le_mul_left
            refine le_trans h0 ?_
            obtain ⟨rfl, rfl⟩ := h11; unfold eXCC; rw [if_pos rfl, if_pos rfl]
            refine le_trans (min_le_right _ _) ?_; unfold eEqD1; dsimp only
            split_ifs <;> exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
          . rw [if_neg h11]
            by_cases hlt : d1 < d2
            . rw [if_pos hlt]; exact hlt_b0 d1 d2 C1 C2 hd1_lo hlt hdj12L hdj12R hNM12
            . rw [if_neg hlt]
              have h0 := eXCl (by omega) hd1_lo hd12 false hCB hFE hCC hBb C1 C2 hdj12L hdj12R hNM12
              apply Nat.mul_le_mul_left; refine le_trans h0 ?_
              have heq : d1 = d2 := by omega
              subst heq
              unfold eXCC; rw [if_pos rfl, if_neg (by omega : d1 ≠ 1)]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hd_ge2 : 2 <= d1 := by omega
              have hle : 2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3)) <= w1 + 2 := by
                have hw1_eq : w1 = 2 * (m + d1) / (d1 + 3) := by dsimp only [w1]; unfold dCS; dsimp only; rw [if_neg (by omega), if_neg (by omega)]
                have hdiv : 2 * ((m + d1) / (d1 + 3)) <= 2 * (m + d1) / (d1 + 3) := by
                  rw [Nat.le_div_iff_mul_le (by omega)]; have := mul_div_le (m + d1) (d1 + 3); linarith
                have hmin : min 2 ((m + d1) % (d1 + 3)) <= 2 := min_le_left _ _; omega
              have hmul := Nat.mul_le_mul_left (m + d1) hle; linarith only [hmul]
        have hcr1 := le_trans (le_of_eq hsum1.symm)
          (calc _ <= ∑ _ : Fin aR ⊕ Fin bR, w1 := sum_le_sum fun v _ => le_trans (wCSl (by omega) hd1_lo hCB hCC C1 (f v) (hfD1 v) (hNM1_v v)) (min_le_left _ _)
            _ = (aR + bR) * w1 := by rw [sum_const, card_univ, card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul])
        have hcr2 := le_trans (le_of_eq hsum2.symm)
          (calc _ <= ∑ _ : Fin aR ⊕ Fin bR, w2 := sum_le_sum fun v _ => le_trans (wCSl (by omega) (by omega) hCB hCC C2 (f v) (hfD2 v) (hNM2_v v)) (min_le_left _ _)
            _ = (aR + bR) * w2 := by rw [sum_const, card_univ, card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul])
        have hcr3 := le_trans (le_of_eq hsum3.symm)
          (calc _ <= ∑ _ : Fin aR ⊕ Fin bR, w3 := sum_le_sum fun v _ => le_trans (wCSl (by omega) (by omega) hCB hCC C3 (f v) (hfD3 v) (hNM3_v v)) (min_le_left _ _)
            _ = (aR + bR) * w3 := by rw [sum_const, card_univ, card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul])
        have hw_b : ∀ d', 1 <= d' -> (d' + 3) * dCS m d' <= 2 * (m + d') := by
          intro d' hd'; unfold dCS; dsimp only; split_ifs with h1 h2 h3 h4
          . subst h1; omega
          . subst h1; omega
          . subst h1; omega
          . omega
          . exact mul_div_le (2 * (m + d')) (d' + 3)
        have hw3_b : 25 * w3 <= 2 * (m + d3) := by
          have h1 := hw_b d3 (by omega)
          have h2 : 25 * w3 <= (d3 + 3) * w3 := Nat.mul_le_mul_right w3 (by omega)
          exact le_trans h2 h1
        exact r3a3 m d1 d2 d3 w1 w2 w3 _ _ _ _ _ _ _ _ _ _ hm_lo hm_hi hd1_lo hd1_3 hd12 hd2_8 hd3_22 hle3
          hB_sum3 heC1 heC2 heC2_t heC3 he12 he13 he23
          (by rw [← haE, ← hbE]; exact hcr1) (by rw [← haE, ← hbE]; exact hcr2)
          (by rw [← haE, ← hbE]; exact hcr3) (by rw [← haE, ← hbE, ← hR_card]; exact heR_le)
          (hw_b d1 hd1_lo) (hw_b d2 (by omega)) hw3_b
      ·
        have hd3_21 : d3 <= 21 := by omega
        have hchk3 := hchk hd1_3 hd2_8 hd3_21
        have he12 := eXCl (by omega) hd1_lo hd12 useEq2 hCB hFE hCC hBb C1 C2 hdj12L hdj12R hNM12
        have he13 := eXCl (by omega) hd1_lo (by omega) useEq2 hCB hFE hCC hBb C1 C3 hdj13L hdj13R hNM13
        have he23 := eXCl (by omega) (by omega) hd23 useEq2 hCB hFE hCC hBb C2 C3 hdj23L hdj23R hNM23
        have hsum_add : ∑ v : Fin aR ⊕ Fin bR, ((attS C1 (f v)).card + (attS C2 (f v)).card + (attS C3 (f v)).card) =
            (∑ v : Fin aR ⊕ Fin bR, (attS C1 (f v)).card) + (∑ v : Fin aR ⊕ Fin bR, (attS C2 (f v)).card) +
            ∑ v : Fin aR ⊕ Fin bR, (attS C3 (f v)).card := by
          rw [sum_add_distrib, sum_add_distrib]
        unfold cR3 at hchk3; dsimp only at hchk3
        by_cases hdir : cR3O m d1 d2 d3 (wCS m d1) (wCS m d2) (wCS m d3)
            (eCS m d1) (eCS m d2) (eCS m d3) useEq2 = true
        . have heC1 := eCSl (by omega) hd1_lo hCC hBb C1 hNM1_C
          have heC2 := eCSl (by omega) (by omega) hCC hBb C2 hNM2_C
          have heC3 := eCSl (by omega) (by omega) hCC hBb C3 hNM3_C
          exact cl3W useEq2 hm_lo hd1_lo hd1_3 hd12 hd2_8 hd23 hd3_21 haE hbE (by omega)
            hCB hKn hT2 hFE hBG hCC hBb hB2m C1 C2 C3 hdj12 hdj13 hdj23
            hRb hRf f hfS hfA hfD1 hfD2 hfD3 hNM1_v hNM2_v hNM3_v
            (fun v => wCSl (by omega) hd1_lo hCB hCC C1 (f v) (hfD1 v) (hNM1_v v))
            (fun v => wCSl (by omega) (by omega) hCB hCC C2 (f v) (hfD2 v) (hNM2_v v))
            (fun v => wCSl (by omega) (by omega) hCB hCC C3 (f v) (hfD3 v) (hNM3_v v))
            (by linarith only [hE_tot, hed, heC1, heC2, heC3, he12, he13, he23, hsum1, hsum2, hsum3, hsum_add, hR_card, hR_eq]) hdir
        . rw [if_neg hdir] at hchk3
          have hEx : ∀ (d' : ℕ) (C' : CycO B m d'), 1 <= d' →
              (∀ v, ¬ inC C' (f v)) →
              (∀ k' : ℕ, m <= k' -> k' < m + d' -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C' z})) →
              (∀ v, ∀ k' : ℕ, m <= k' -> k' < m + d' -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C' z \/ z = f v})) →
              letI : NeZero (m + d') := ⟨by omega⟩
              ∃ w', (if d' <= 2 then (m + d') / 4 else wCS m d') <= w' /\ w' <= wCS m d' ∧
                (∀ v, (attS C' (f v)).card <= w') ∧
                (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
                  p.1 ∈ C'.lS /\ p.2 ∈ C'.rS /\ B.Adj (inl p.1) (inr p.2)).card ≤
                  (if d' <= 2 then cBnd m d' w' else eCS m d') := by
            intro d' C' hd' hfD hnoC hnoV
            letI : NeZero (m + d') := ⟨by omega⟩
            by_cases h2 : d' <= 2
            . simp only [if_pos h2]
              exact exists_W_cBnd (by omega) hd' h2 (by omega) hCB hCC hBb C' f hfD hnoV
            . simp only [if_neg h2]
              exact ⟨wCS m d', le_refl _, le_refl _,
                fun v => wCSl (by omega) hd' hCB hCC C' (f v) (hfD v) (hnoV v),
                eCSl (by omega) hd' hCC hBb C' hnoC⟩
          obtain ⟨w1, hw1_lo, hw1_hi, hw1_v, heC1⟩ := hEx d1 C1 hd1_lo hfD1 hNM1_C hNM1_v
          obtain ⟨w2, hw2_lo, hw2_hi, hw2_v, heC2⟩ := hEx d2 C2 (by omega) hfD2 hNM2_C hNM2_v
          obtain ⟨w3, hw3_lo, hw3_hi, hw3_v, heC3⟩ := hEx d3 C3 (by omega) hfD3 hNM3_C hNM3_v
          set lo1 := if d1 <= 2 then (m + d1) / 4 else wCS m d1
          set lo2 := if d2 <= 2 then (m + d2) / 4 else wCS m d2
          set lo3 := if d3 <= 2 then (m + d3) / 4 else wCS m d3
          set W1 := wCS m d1; set W2 := wCS m d2; set W3 := wCS m d3
          set mid1 := (lo1 + W1) / 2; set mid2 := (lo2 + W2) / 2; set mid3 := (lo3 + W3) / 2
          set e1hi := if d1 <= 2 then mCR m d1 (mid1 + 1) (W1 - mid1) else eCS m d1
          set e2hi := if d2 <= 2 then mCR m d2 (mid2 + 1) (W2 - mid2) else eCS m d2
          set e3hi := if d3 <= 2 then mCR m d3 (mid3 + 1) (W3 - mid3) else eCS m d3
          by_cases hb2 : ([false, true].all fun b1 => [false, true].all fun b2 => [false, true].all fun b3 =>
              cR3O m d1 d2 d3 (if b1 then W1 else mid1) (if b2 then W2 else mid2) (if b3 then W3 else mid3)
                (if b1 then e1hi else eCS m d1) (if b2 then e2hi else eCS m d2) (if b3 then e3hi else eCS m d3) useEq2) = true
          ·
            have hmem : ∀ b : Bool, b ∈ ([false, true] : List Bool) := fun b => by cases b <;> simp
            have h1 := List.all_eq_true.mp hb2 (decide (mid1 < w1)) (hmem _)
            have h2 := List.all_eq_true.mp h1 (decide (mid2 < w2)) (hmem _)
            have h3 := List.all_eq_true.mp h2 (decide (mid3 < w3)) (hmem _)
            have hbe : ∀ (d' w' lo' mid' W' ehi' : ℕ) (C' : CycO B m d'),
                1 <= d' →
                lo' = (if d' <= 2 then (m + d') / 4 else wCS m d') →
                W' = wCS m d' -> mid' = (lo' + W') / 2 →
                ehi' = (if d' <= 2 then mCR m d' (mid' + 1) (W' - mid') else eCS m d') →
                lo' <= w' -> w' <= W' →
                (∀ k' : ℕ, m <= k' -> k' < m + d' -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C' z})) →
                (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
                  p.1 ∈ C'.lS /\ p.2 ∈ C'.rS /\ B.Adj (inl p.1) (inr p.2)).card ≤
                  (if d' <= 2 then cBnd m d' w' else eCS m d') →
                (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
                  p.1 ∈ C'.lS /\ p.2 ∈ C'.rS /\ B.Adj (inl p.1) (inr p.2)).card ≤
                  (if decide (mid' < w') then ehi' else eCS m d') := by
              intro d' w' lo' mid' W' ehi' C' hd' hlo hW hmid hehi hwl hwh hnoC heC'
              by_cases hgt : mid' < w'
              . rw [if_pos (decide_eq_true hgt), hehi]
                by_cases h2' : d' <= 2
                . rw [if_pos h2'] at heC' ⊢
                  exact le_trans heC' (cBm m d' (mid' + 1) (W' - mid') w' (by omega) (by omega))
                . rw [if_neg h2'] at heC' ⊢; exact heC'
              . rw [if_neg (by simp [hgt])]; exact eCSl (by omega) hd' hCC hBb C' hnoC
            have heC1' := hbe d1 w1 lo1 mid1 W1 e1hi C1 hd1_lo rfl rfl rfl rfl hw1_lo hw1_hi hNM1_C heC1
            have heC2' := hbe d2 w2 lo2 mid2 W2 e2hi C2 (by omega) rfl rfl rfl rfl hw2_lo hw2_hi hNM2_C heC2
            have heC3' := hbe d3 w3 lo3 mid3 W3 e3hi C3 (by omega) rfl rfl rfl rfl hw3_lo hw3_hi hNM3_C heC3
            have hw1' : ∀ v, (attS C1 (f v)).card <= if decide (mid1 < w1) then W1 else mid1 := fun v => by
              by_cases h : mid1 < w1; · rw [if_pos (decide_eq_true h)]; exact le_trans (hw1_v v) hw1_hi
              . rw [if_neg (by simp [h])]; exact le_trans (hw1_v v) (by omega)
            have hw2' : ∀ v, (attS C2 (f v)).card <= if decide (mid2 < w2) then W2 else mid2 := fun v => by
              by_cases h : mid2 < w2; · rw [if_pos (decide_eq_true h)]; exact le_trans (hw2_v v) hw2_hi
              . rw [if_neg (by simp [h])]; exact le_trans (hw2_v v) (by omega)
            have hw3' : ∀ v, (attS C3 (f v)).card <= if decide (mid3 < w3) then W3 else mid3 := fun v => by
              by_cases h : mid3 < w3; · rw [if_pos (decide_eq_true h)]; exact le_trans (hw3_v v) hw3_hi
              . rw [if_neg (by simp [h])]; exact le_trans (hw3_v v) (by omega)
            exact cl3W useEq2 hm_lo hd1_lo hd1_3 hd12 hd2_8 hd23 hd3_21 haE hbE (by omega)
              hCB hKn hT2 hFE hBG hCC hBb hB2m C1 C2 C3 hdj12 hdj13 hdj23
              hRb hRf f hfS hfA hfD1 hfD2 hfD3 hNM1_v hNM2_v hNM3_v
              hw1' hw2' hw3' (by linarith only [hE_tot, hed, heC1', heC2', heC3', he12, he13, he23, hsum1, hsum2, hsum3, hsum_add, hR_card, hR_eq]) h3
          . rw [if_neg hb2] at hchk3
            by_cases hb4 : ([0, 1, 2, 3].all fun i1 =>
                let p1 := b4B m d1 lo1 W1 i1
                [0, 1, 2, 3].all fun i2 =>
                  let p2 := b4B m d2 lo2 W2 i2
                  [0, 1, 2, 3].all fun i3 =>
                    let p3 := b4B m d3 lo3 W3 i3
                    cR3O m d1 d2 d3 p1.1 p2.1 p3.1 p1.2 p2.2 p3.2 useEq2) = true
            . have hb4_ex : ∀ (d' w' lo' W' : ℕ) (C' : CycO B m d'), 1 <= d' -> lo' <= w' -> w' <= W' →
                  (∀ k' : ℕ, m <= k' -> k' < m + d' -> ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inC C' z})) →
                  (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
                    p.1 ∈ C'.lS /\ p.2 ∈ C'.rS /\ B.Adj (inl p.1) (inr p.2)).card ≤
                    (if d' <= 2 then cBnd m d' w' else eCS m d') →
                  ∃ idx ∈ ([0, 1, 2, 3] : List ℕ), w' <= (b4B m d' lo' W' idx).1 ∧
                    (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
                      p.1 ∈ C'.lS /\ p.2 ∈ C'.rS /\ B.Adj (inl p.1) (inr p.2)).card ≤
                      (b4B m d' lo' W' idx).2 := by
                intro d' w' lo' W' C' hd' hwl hwh hnoC heC'
                set p1 := lo' + (W' - lo') / 4
                set p2 := lo' + (2 * (W' - lo')) / 4
                set p3 := lo' + (3 * (W' - lo')) / 4
                by_cases h1 : w' <= p1
                . exact ⟨0, by simp, h1, eCSl (by omega) hd' hCC hBb C' hnoC⟩
                . by_cases h2 : w' <= p2
                  . refine ⟨1, by simp, h2, ?_⟩
                    change _ <= if d' <= 2 then mCR m d' (p1 + 1) (p2 - p1) else eCS m d'
                    by_cases hd2 : d' <= 2
                    . rw [if_pos hd2] at heC' ⊢; exact le_trans heC' (cBm m d' (p1 + 1) (p2 - p1) w' (by omega) (by omega))
                    . rw [if_neg hd2] at heC' ⊢; exact heC'
                  . by_cases h3 : w' <= p3
                    . refine ⟨2, by simp, h3, ?_⟩
                      change _ <= if d' <= 2 then mCR m d' (p2 + 1) (p3 - p2) else eCS m d'
                      by_cases hd2 : d' <= 2
                      . rw [if_pos hd2] at heC' ⊢; exact le_trans heC' (cBm m d' (p2 + 1) (p3 - p2) w' (by omega) (by omega))
                      . rw [if_neg hd2] at heC' ⊢; exact heC'
                    . refine ⟨3, by simp, hwh, ?_⟩
                      change _ <= if d' <= 2 then mCR m d' (p3 + 1) (W' - p3) else eCS m d'
                      by_cases hd2 : d' <= 2
                      . rw [if_pos hd2] at heC' ⊢; exact le_trans heC' (cBm m d' (p3 + 1) (W' - p3) w' (by omega) (by omega))
                      . rw [if_neg hd2] at heC' ⊢; exact heC'
              obtain ⟨i1, hi1, hw1b, he1b⟩ := hb4_ex d1 w1 lo1 W1 C1 hd1_lo hw1_lo hw1_hi hNM1_C heC1
              obtain ⟨i2, hi2, hw2b, he2b⟩ := hb4_ex d2 w2 lo2 W2 C2 (by omega) hw2_lo hw2_hi hNM2_C heC2
              obtain ⟨i3, hi3, hw3b, he3b⟩ := hb4_ex d3 w3 lo3 W3 C3 (by omega) hw3_lo hw3_hi hNM3_C heC3
              have h1 := List.all_eq_true.mp hb4 i1 hi1
              have h2 := List.all_eq_true.mp h1 i2 hi2
              have h3 := List.all_eq_true.mp h2 i3 hi3
              exact cl3W useEq2 hm_lo hd1_lo hd1_3 hd12 hd2_8 hd23 hd3_21 haE hbE (by omega)
                hCB hKn hT2 hFE hBG hCC hBb hB2m C1 C2 C3 hdj12 hdj13 hdj23
                hRb hRf f hfS hfA hfD1 hfD2 hfD3 hNM1_v hNM2_v hNM3_v
                (fun v => le_trans (hw1_v v) hw1b) (fun v => le_trans (hw2_v v) hw2b) (fun v => le_trans (hw3_v v) hw3b)
                (by linarith only [hE_tot, hed, he1b, he2b, he3b, he12, he13, he23, hsum1, hsum2, hsum3, hsum_add, hR_card, hR_eq]) h3
            . rw [if_neg hb4] at hchk3
              have hrow1 := allR_spec _ (W1 + 1 - lo1) (w1 - lo1) hchk3 (by omega)
              have hrow2 := allR_spec _ (W2 + 1 - lo2) (w2 - lo2) hrow1 (by omega)
              have hrow3 := allR_spec _ (W3 + 1 - lo3) (w3 - lo3) hrow2 (by omega)
              have hw1_eq : lo1 + (w1 - lo1) = w1 := by omega
              have hw2_eq : lo2 + (w2 - lo2) = w2 := by omega
              have hw3_eq : lo3 + (w3 - lo3) = w3 := by omega
              rw [hw1_eq, hw2_eq, hw3_eq] at hrow3
              exact cl3W useEq2 hm_lo hd1_lo hd1_3 hd12 hd2_8 hd23 hd3_21 haE hbE (by omega)
                hCB hKn hT2 hFE hBG hCC hBb hB2m C1 C2 C3 hdj12 hdj13 hdj23
                hRb hRf f hfS hfA hfD1 hfD2 hfD3 hNM1_v hNM2_v hNM3_v
                hw1_v hw2_v hw3_v (by linarith only [hE_tot, hed, heC1, heC2, heC3, he12, he13, he23, hsum1, hsum2, hsum3, hsum_add, hR_card, hR_eq]) hrow3
private def chkR1M (m : ℕ) : Bool :=
  allR (fun i => cR1 m (i + 1)) 7
private def chkR2M (m : ℕ) : Bool :=
  allR (fun i1 =>
    let d1 := i1 + 1
    allR (fun i2 => cR2 m d1 (d1 + i2) false) (24 - d1)) 7
private def chkR3M (m : ℕ) : Bool :=
  allR (fun i1 =>
    let d1 := i1 + 1
    allR (fun i2 =>
      let d2 := d1 + i2
      allR (fun i3 =>
        let d3 := d2 + i3
        if 3 * m + d1 + d2 + d3 <= 4 * m - 2 then cR3 m d1 d2 d3 false else true) (22 - d2)) (9 - d1)) 3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma band_r1_ok : allR (fun i => chkR1M (50 + i)) 30 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma band_r2_c0 : allR (fun i => chkR2M (50 + i)) 5 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma band_r2_c1 : allR (fun i => chkR2M (55 + i)) 5 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma band_r2_c2 : allR (fun i => chkR2M (60 + i)) 5 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma band_r2_c3 : allR (fun i => chkR2M (65 + i)) 5 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma band_r2_c4 : allR (fun i => chkR2M (70 + i)) 5 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma band_r2_c5 : allR (fun i => chkR2M (75 + i)) 5 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma band_r3_c0 : allR (fun i => chkR3M (50 + i)) 5 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma band_r3_c1 : allR (fun i => chkR3M (55 + i)) 5 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma band_r3_c2 : allR (fun i => chkR3M (60 + i)) 5 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma band_r3_c3 : allR (fun i => chkR3M (65 + i)) 5 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma band_r3_c4 : allR (fun i => chkR3M (70 + i)) 5 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma band_r3_c5 : allR (fun i => chkR3M (75 + i)) 5 = true := rfl
private lemma band_at_of_chunk (f : ℕ -> Bool) (lo cnt m : ℕ)
    (h : allR (fun i => f (lo + i)) cnt = true) (h1 : lo <= m) (h2 : m < lo + cnt) :
    f m = true := by
  have hm : f (lo + (m - lo)) = true := allR_spec (fun i => f (lo + i)) cnt (m - lo) h (by omega)
  have heq : lo + (m - lo) = m := by omega
  rw [heq] at hm; exact hm
private lemma band_r1_at (m d1 : ℕ) (hlo : 50 <= m) (hhi : m <= 79) (hd1 : 1 <= d1) (hd7 : d1 <= 7) :
    cR1 m d1 = true := by
  have hm := band_at_of_chunk chkR1M 50 30 m band_r1_ok hlo (by omega)
  have hd : cR1 m (d1 - 1 + 1) = true := allR_spec (fun i => cR1 m (i + 1)) 7 (d1 - 1) hm (by omega)
  have hde : d1 - 1 + 1 = d1 := by omega
  rw [hde] at hd; exact hd
private lemma band_r2_m (m : ℕ) (hlo : 50 <= m) (hhi : m <= 79) : chkR2M m = true :=
  if hc0 : m <= 54 then band_at_of_chunk chkR2M 50 5 m band_r2_c0 (by omega) (by omega)
  else
    if hc1 : m <= 59 then band_at_of_chunk chkR2M 55 5 m band_r2_c1 (by omega) (by omega)
    else
      if hc2 : m <= 64 then band_at_of_chunk chkR2M 60 5 m band_r2_c2 (by omega) (by omega)
      else
        if hc3 : m <= 69 then band_at_of_chunk chkR2M 65 5 m band_r2_c3 (by omega) (by omega)
        else
          if hc4 : m <= 74 then band_at_of_chunk chkR2M 70 5 m band_r2_c4 (by omega) (by omega)
          else
            band_at_of_chunk chkR2M 75 5 m band_r2_c5 (by omega) (by omega)
private lemma band_r2_at (m d1 d2 : ℕ) (hlo : 50 <= m) (hhi : m <= 79)
    (hd1 : 1 <= d1) (hd7 : d1 <= 7) (hd12 : d1 <= d2) (hd23 : d2 <= 23) :
    cR2 m d1 d2 false = true := by
  have hm := band_r2_m m hlo hhi
  have h1 := allR_spec _ 7 (d1 - 1) hm (by omega)
  have hd1e : d1 - 1 + 1 = d1 := by omega
  try dsimp only at h1
  rw [hd1e] at h1
  have h2 := allR_spec _ (24 - d1) (d2 - d1) h1 (by omega)
  have hd2e : d1 + (d2 - d1) = d2 := by omega
  rwa [hd2e] at h2
private lemma band_r3_m (m : ℕ) (hlo : 50 <= m) (hhi : m <= 79) : chkR3M m = true :=
  if hc0 : m <= 54 then band_at_of_chunk chkR3M 50 5 m band_r3_c0 (by omega) (by omega)
  else
    if hc1 : m <= 59 then band_at_of_chunk chkR3M 55 5 m band_r3_c1 (by omega) (by omega)
    else
      if hc2 : m <= 64 then band_at_of_chunk chkR3M 60 5 m band_r3_c2 (by omega) (by omega)
      else
        if hc3 : m <= 69 then band_at_of_chunk chkR3M 65 5 m band_r3_c3 (by omega) (by omega)
        else
          if hc4 : m <= 74 then band_at_of_chunk chkR3M 70 5 m band_r3_c4 (by omega) (by omega)
          else
            band_at_of_chunk chkR3M 75 5 m band_r3_c5 (by omega) (by omega)
private lemma band_r3_at (m d1 d2 d3 : ℕ) (hlo : 50 <= m) (hhi : m <= 79)
    (hd1 : 1 <= d1) (hd3 : d1 <= 3) (hd12 : d1 <= d2) (hd2_8 : d2 <= 8) (hd23 : d2 <= d3) (hd3_21 : d3 <= 21)
    (hle3 : m + d1 + (m + d2) + (m + d3) <= 4 * m - 2) :
    cR3 m d1 d2 d3 false = true := by
  have hm := band_r3_m m hlo hhi
  have h1 := allR_spec _ 3 (d1 - 1) hm (by omega)
  have hd1e : d1 - 1 + 1 = d1 := by omega
  try dsimp only at h1
  rw [hd1e] at h1
  have h2 := allR_spec _ (9 - d1) (d2 - d1) h1 (by omega)
  have hd2e : d1 + (d2 - d1) = d2 := by omega
  try dsimp only at h2
  rw [hd2e] at h2
  have h3 := allR_spec _ (22 - d2) (d3 - d2) h2 (by omega)
  have hd3e : d2 + (d3 - d2) = d3 := by omega
  try dsimp only at h3
  rw [hd3e, if_pos (by omega)] at h3; exact h3
private noncomputable def lCO {a b a' b' m d : ℕ}
    {R : SimpleGraph (Fin a' ⊕ Fin b')} {B : SimpleGraph (Fin a ⊕ Fin b)}
    (f : (Fin a' ⊕ Fin b') ↪ (Fin a ⊕ Fin b))
    (hfA : ∀ u v, R.Adj u v -> B.Adj (f u) (f v))
    (hfL : ∀ x : Fin a', ∃ x0 : Fin a, f (inl x) = inl x0)
    (hfR : ∀ y : Fin b', ∃ y0 : Fin b, f (inr y) = inr y0)
    (C : CycO R m d) : CycO B m d where
  x i := choose (hfL (C.x i))
  y j := choose (hfR (C.y j))
  hx := fun i j h => by
    dsimp only at h
    exact C.hx (Sum.inl.inj (f.injective ((choose_spec (hfL (C.x i))).trans (by rw [h]; exact (choose_spec (hfL (C.x j))).symm))))
  hy := fun i j h => by
    dsimp only at h
    exact C.hy (Sum.inr.inj (f.injective ((choose_spec (hfR (C.y i))).trans (by rw [h]; exact (choose_spec (hfR (C.y j))).symm))))
  hxy i := by
    have h1 := choose_spec (hfL (C.x i))
    have h2 := choose_spec (hfR (C.y i))
    rw [← h1, ← h2]; exact hfA _ _ (C.hxy i)
  hyx i := by
    have h1 := choose_spec (hfR (C.y i))
    have h2 := choose_spec (hfL (C.x ⟨(i.val + 1) % (m + d), mod_lt _ (by have := i.isLt; omega)⟩))
    rw [← h1, ← h2]; exact hfA _ _ (C.hyx i)
end E556H2H3
end
open scoped Classical in
open SimpleGraph Finset E556H2H3 in
open Sum (inl inr) in
open Classical (choose choose_spec) in
open Fintype (card_sum) in
open Nat (mod_lt mod_eq_of_lt mul_div_le) in
theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro hCB hKneser hTop2 hFinEng hBipGHLM hJVZ hCC m hm_lo hm_hi B hBb _hnoEmpty hB2m hB_hasMid
  by_contra hge
  push Not at hge
  have hex1 : ∃ k : ℕ, m <= k /\ cycleGraph (2 * k) ⊑ B := by
    obtain ⟨d, hd1, _, hcyc⟩ := hB_hasMid; exact ⟨m + d, by omega, hcyc⟩
  obtain ⟨k1, hk1_spec, hk1_min⟩ : ∃ k1 : ℕ, (m <= k1 /\ cycleGraph (2 * k1) ⊑ B) ∧
      (∀ k : ℕ, m <= k -> k < k1 -> ¬ (cycleGraph (2 * k) ⊑ B)) :=
    ⟨Nat.find hex1, Nat.find_spec hex1, fun k hkm hlt hck => Nat.find_min hex1 hlt ⟨hkm, hck⟩⟩
  have hk1_gt : m < k1 := by
    by_contra hle; have heq : k1 = m := by omega
    rw [heq] at hk1_spec; exact hB2m hk1_spec.2
  have hk1_le7 : k1 <= m + 7 := by
    obtain ⟨d, _, hd7, hcyc⟩ := hB_hasMid
    by_contra hgt; exact hk1_min (m + d) (by omega) (by omega) hcyc
  let d1 := k1 - m
  have hd1_lo : 1 <= d1 := by omega
  have hd1_hi : d1 <= 7 := by omega
  have hmd1 : m + d1 = k1 := by omega
  letI : NeZero (m + d1) := ⟨by omega⟩
  obtain ⟨x1, y1, hx1, hy1, hxy1, hyx1⟩ := upBC (by omega : 2 <= m + d1) B hBb (by rw [hmd1]; exact hk1_spec.2)
  let C1 : CycO B m d1 :=
    { x := x1, y := y1, hx := hx1, hy := hy1, hxy := hxy1,
      hyx := fun i => by
        have h := hyx1 i
        have heq : i + 1 = ⟨(i.val + 1) % (m + d1), mod_lt _ (by omega)⟩ := by
          apply Fin.ext; rw [fv1 (by omega : 2 <= m + d1)]
          have hi := i.isLt; split_ifs with hlt
          . exact (mod_eq_of_lt hlt).symm
          . change 0 = (i.val + 1) % (m + d1); have : i.val + 1 = m + d1 := (by omega); rw [this, Nat.mod_self]
        rwa [heq] at h }
  obtain ⟨hka1, hkb1, R1, f1, hR1_bip, hf1_side, hf1_adj, hf1L_sub, hf1R_sub, hf1L_surj, hf1R_surj, hR1_card⟩ :=
    extC B hBb C1.lS C1.rS C1.lS_card C1.rS_card
  by_cases hex2 : ∃ k : ℕ, m <= k /\ cycleGraph (2 * k) ⊑ R1
  . obtain ⟨k2, hk2_spec, hk2_min⟩ : ∃ k2 : ℕ, (m <= k2 /\ cycleGraph (2 * k2) ⊑ R1) ∧
        (∀ k : ℕ, m <= k -> k < k2 -> ¬ (cycleGraph (2 * k) ⊑ R1)) :=
      ⟨Nat.find hex2, Nat.find_spec hex2, fun k hkm hlt hck => Nat.find_min hex2 hlt ⟨hkm, hck⟩⟩
    have hR1_copy : R1 ⊑ B := ⟨⟨⟨f1, fun h => (hf1_adj _ _).mp h⟩, f1.injective⟩⟩
    have hk2_ge1 : k1 <= k2 := by
      by_contra hlt; exact hk1_min k2 hk2_spec.1 (by omega) (hk2_spec.2.trans hR1_copy)
    let d2 := k2 - m
    have hd12 : d1 <= d2 := by omega
    have hmd2 : m + d2 = k2 := by omega
    letI : NeZero (m + d2) := ⟨by omega⟩
    obtain ⟨x2, y2, hx2, hy2, hxy2, hyx2⟩ := upBC (by omega : 2 <= m + d2) R1 hR1_bip (by rw [hmd2]; exact hk2_spec.2)
    let C2_R1 : CycO R1 m d2 :=
      { x := x2, y := y2, hx := hx2, hy := hy2, hxy := hxy2,
        hyx := fun i => by
          have h := hyx2 i
          have heq : i + 1 = ⟨(i.val + 1) % (m + d2), mod_lt _ (by omega)⟩ := by
            apply Fin.ext; rw [fv1 (by omega : 2 <= m + d2)]
            have hi := i.isLt; split_ifs with hlt
            . exact (mod_eq_of_lt hlt).symm
            . change 0 = (i.val + 1) % (m + d2); have : i.val + 1 = m + d2 := (by omega); rw [this, Nat.mod_self]
          rwa [heq] at h }
    let C2 : CycO B m d2 := lCO f1 (fun u v h => (hf1_adj u v).mp h)
      (fun x => by obtain ⟨x0, hx0, _⟩ := hf1L_sub x; exact ⟨x0, hx0⟩)
      (fun y => by obtain ⟨y0, hy0, _⟩ := hf1R_sub y; exact ⟨y0, hy0⟩) C2_R1
    have hdj12L : Disjoint C1.lS C2.lS := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx2
      obtain ⟨x0, hfx, hx0⟩ := hf1L_sub (C2_R1.x i)
      have hspec := choose_spec (show ∃ x0, f1 (inl (C2_R1.x i)) = inl x0 from ⟨x0, hfx⟩)
      have heq : choose (show ∃ x0, f1 (inl (C2_R1.x i)) = inl x0 from ⟨x0, hfx⟩) = x0 :=
        Sum.inl.inj (hspec.symm.trans hfx)
      exact hx0 (heq ▸ hx1)
    have hdj12R : Disjoint C1.rS C2.rS := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy2
      obtain ⟨y0, hfy, hy0⟩ := hf1R_sub (C2_R1.y j)
      have hspec := choose_spec (show ∃ y0, f1 (inr (C2_R1.y j)) = inr y0 from ⟨y0, hfy⟩)
      have heq : choose (show ∃ y0, f1 (inr (C2_R1.y j)) = inr y0 from ⟨y0, hfy⟩) = y0 :=
        Sum.inr.inj (hspec.symm.trans hfy)
      exact hy0 (heq ▸ hy1)
    have hNM2 : ∀ k : ℕ, m <= k -> k < m + d2 -> ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inC C1 z}) := by
      intro k hk1 hk2 hcyc
      have hcopy : B.induce {z | ¬ inC C1 z} ⊑ R1 := by
        let g : {z : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) // ¬ inC C1 z} -> _ := fun ⟨z, hz⟩ =>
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
    have hcard_uL2 : (C1.lS ∪ C2.lS).card = (m + d1) + (m + d2) := by
      rw [card_union_of_disjoint hdj12L, C1.lS_card, C2.lS_card]
    have hcard_uR2 : (C1.rS ∪ C2.rS).card = (m + d1) + (m + d2) := by
      rw [card_union_of_disjoint hdj12R, C1.rS_card, C2.rS_card]
    obtain ⟨hka2, hkb2, R2, f2, hR2_bip, hf2_side, hf2_adj, hf2L_sub, hf2R_sub, hf2L_surj, hf2R_surj, hR2_card⟩ :=
      extC B hBb (C1.lS ∪ C2.lS) (C1.rS ∪ C2.rS) hcard_uL2 hcard_uR2
    by_cases hex3 : ∃ k : ℕ, m <= k /\ cycleGraph (2 * k) ⊑ R2
    . obtain ⟨k3, hk3_spec, hk3_min⟩ : ∃ k3 : ℕ, (m <= k3 /\ cycleGraph (2 * k3) ⊑ R2) ∧
          (∀ k : ℕ, m <= k -> k < k3 -> ¬ (cycleGraph (2 * k) ⊑ R2)) :=
        ⟨Nat.find hex3, Nat.find_spec hex3, fun k hkm hlt hck => Nat.find_min hex3 hlt ⟨hkm, hck⟩⟩
      have hR2_to_R1 : R2 ⊑ B.induce {z | ¬ inC C1 z} := by
        refine ⟨⟨⟨fun v => ⟨f2 v, by
          cases v with
          | inl x => obtain ⟨x0, hx0, hnot⟩ := hf2L_sub x; rw [hx0]; exact fun h => hnot (mem_union_left _ h)
          | inr y => obtain ⟨y0, hy0, hnot⟩ := hf2R_sub y; rw [hy0]; exact fun h => hnot (mem_union_left _ h)⟩,
          fun h => (hf2_adj _ _).mp h⟩, fun u v h => f2.injective (congrArg Subtype.val h)⟩⟩
      have hk3_ge2 : k2 <= k3 := by
        by_contra hlt; exact hNM2 k3 hk3_spec.1 (by omega) (hk3_spec.2.trans hR2_to_R1)
      let d3 := k3 - m
      have hd23 : d2 <= d3 := by omega
      have hmd3 : m + d3 = k3 := by omega
      letI : NeZero (m + d3) := ⟨by omega⟩
      obtain ⟨x3, y3, hx3, hy3, hxy3, hyx3⟩ := upBC (by omega : 2 <= m + d3) R2 hR2_bip (by rw [hmd3]; exact hk3_spec.2)
      let C3_R2 : CycO R2 m d3 :=
        { x := x3, y := y3, hx := hx3, hy := hy3, hxy := hxy3,
          hyx := fun i => by
            have h := hyx3 i
            have heq : i + 1 = ⟨(i.val + 1) % (m + d3), mod_lt _ (by omega)⟩ := by
              apply Fin.ext; rw [fv1 (by omega : 2 <= m + d3)]
              have hi := i.isLt; split_ifs with hlt
              . exact (mod_eq_of_lt hlt).symm
              . change 0 = (i.val + 1) % (m + d3); have : i.val + 1 = m + d3 := (by omega); rw [this, Nat.mod_self]
            rwa [heq] at h }
      let C3 : CycO B m d3 := lCO f2 (fun u v h => (hf2_adj u v).mp h)
        (fun x => by obtain ⟨x0, hx0, _⟩ := hf2L_sub x; exact ⟨x0, hx0⟩)
        (fun y => by obtain ⟨y0, hy0, _⟩ := hf2R_sub y; exact ⟨y0, hy0⟩) C3_R2
      have hdj13L : Disjoint C1.lS C3.lS := by
        rw [Finset.disjoint_left]; intro x hx1 hx3
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx3
        obtain ⟨x0, hfx, hx0⟩ := hf2L_sub (C3_R2.x i)
        have hspec := choose_spec (show ∃ x0, f2 (inl (C3_R2.x i)) = inl x0 from ⟨x0, hfx⟩)
        have heq : choose (show ∃ x0, f2 (inl (C3_R2.x i)) = inl x0 from ⟨x0, hfx⟩) = x0 :=
          Sum.inl.inj (hspec.symm.trans hfx)
        exact hx0 (mem_union_left _ (heq ▸ hx1))
      have hdj13R : Disjoint C1.rS C3.rS := by
        rw [Finset.disjoint_left]; intro y hy1 hy3
        obtain ⟨j, _, rfl⟩ := mem_image.mp hy3
        obtain ⟨y0, hfy, hy0⟩ := hf2R_sub (C3_R2.y j)
        have hspec := choose_spec (show ∃ y0, f2 (inr (C3_R2.y j)) = inr y0 from ⟨y0, hfy⟩)
        have heq : choose (show ∃ y0, f2 (inr (C3_R2.y j)) = inr y0 from ⟨y0, hfy⟩) = y0 :=
          Sum.inr.inj (hspec.symm.trans hfy)
        exact hy0 (mem_union_left _ (heq ▸ hy1))
      have hdj23L : Disjoint C2.lS C3.lS := by
        rw [Finset.disjoint_left]; intro x hx2 hx3
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx3
        obtain ⟨x0, hfx, hx0⟩ := hf2L_sub (C3_R2.x i)
        have hspec := choose_spec (show ∃ x0, f2 (inl (C3_R2.x i)) = inl x0 from ⟨x0, hfx⟩)
        have heq : choose (show ∃ x0, f2 (inl (C3_R2.x i)) = inl x0 from ⟨x0, hfx⟩) = x0 :=
          Sum.inl.inj (hspec.symm.trans hfx)
        exact hx0 (mem_union_right _ (heq ▸ hx2))
      have hdj23R : Disjoint C2.rS C3.rS := by
        rw [Finset.disjoint_left]; intro y hy2 hy3
        obtain ⟨j, _, rfl⟩ := mem_image.mp hy3
        obtain ⟨y0, hfy, hy0⟩ := hf2R_sub (C3_R2.y j)
        have hspec := choose_spec (show ∃ y0, f2 (inr (C3_R2.y j)) = inr y0 from ⟨y0, hfy⟩)
        have heq : choose (show ∃ y0, f2 (inr (C3_R2.y j)) = inr y0 from ⟨y0, hfy⟩) = y0 :=
          Sum.inr.inj (hspec.symm.trans hfy)
        exact hy0 (mem_union_right _ (heq ▸ hy2))
      have hle3 : m + d1 + (m + d2) + (m + d3) <= 4 * m - 2 := by
        have h1 : (C1.rS ∪ C2.rS ∪ C3.rS).card <= 4 * m - 2 :=
          le_trans (card_le_univ _) (by simp)
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj13R, hdj23R⟩),
          card_union_of_disjoint hdj12R, C1.rS_card, C2.rS_card, C3.rS_card] at h1
        exact h1
      have hNM3 : ∀ k : ℕ, m <= k -> k < m + d3 -> ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inC C1 z /\ ¬ inC C2 z}) := by
        intro k hk1 hk2 hcyc
        have hcopy : B.induce {z | ¬ inC C1 z /\ ¬ inC C2 z} ⊑ R2 := by
          let g : {z : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) // ¬ inC C1 z /\ ¬ inC C2 z} -> _ := fun ⟨z, hz⟩ =>
            match z, hz with
            | inl x0, hz => inl (choose (hf2L_surj x0 (fun h => (mem_union.mp h).elim hz.1 hz.2)))
            | inr y0, hz => inr (choose (hf2R_surj y0 (fun h => (mem_union.mp h).elim hz.1 hz.2)))
          have hfg : ∀ z : {z // ¬ inC C1 z /\ ¬ inC C2 z}, f2 (g z) = z.val := by
            rintro ⟨z, hz⟩; cases z with
            | inl x0 => exact choose_spec (hf2L_surj x0 (fun h => (mem_union.mp h).elim hz.1 hz.2))
            | inr y0 => exact choose_spec (hf2R_surj y0 (fun h => (mem_union.mp h).elim hz.1 hz.2))
          refine ⟨⟨⟨g, fun {u v} h => (hf2_adj _ _).mpr (by rw [hfg u, hfg v]; exact h)⟩,
            fun u v h => Subtype.ext (by change g u = g v at h; rw [← hfg u, ← hfg v, h])⟩⟩
        exact hk3_min k hk1 (by omega) (hcyc.trans hcopy)
      exact cl3 false (by omega) (by omega) hd1_lo hd1_hi hd12 hd23 hle3
        hCB hKneser hTop2 hFinEng hBipGHLM hCC B hBb hge hB2m C1 C2 C3
        hdj12L hdj12R hdj13L hdj13R hdj23L hdj23R
        (fun k h1 h2 => hk1_min k h1 (by omega)) hNM2 hNM3
        (fun hd13 hd28 hd321 => band_r3_at m d1 d2 d3 hm_lo hm_hi hd1_lo hd13 hd12 hd28 hd23 hd321 hle3)
    . have hR2_free : ∀ k : ℕ, m <= k -> ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inC C1 z /\ ¬ inC C2 z}) := by
        intro k hk hcyc
        have hcopy : B.induce {z | ¬ inC C1 z /\ ¬ inC C2 z} ⊑ R2 := by
          let g : {z : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) // ¬ inC C1 z /\ ¬ inC C2 z} -> _ := fun ⟨z, hz⟩ =>
            match z, hz with
            | inl x0, hz => inl (choose (hf2L_surj x0 (fun h => (mem_union.mp h).elim hz.1 hz.2)))
            | inr y0, hz => inr (choose (hf2R_surj y0 (fun h => (mem_union.mp h).elim hz.1 hz.2)))
          have hfg : ∀ z : {z // ¬ inC C1 z /\ ¬ inC C2 z}, f2 (g z) = z.val := by
            rintro ⟨z, hz⟩; cases z with
            | inl x0 => exact choose_spec (hf2L_surj x0 (fun h => (mem_union.mp h).elim hz.1 hz.2))
            | inr y0 => exact choose_spec (hf2R_surj y0 (fun h => (mem_union.mp h).elim hz.1 hz.2))
          refine ⟨⟨⟨g, fun {u v} h => (hf2_adj _ _).mpr (by rw [hfg u, hfg v]; exact h)⟩,
            fun u v h => Subtype.ext (by change g u = g v at h; rw [← hfg u, ← hfg v, h])⟩⟩
        exact hex3 ⟨k, hk, hcyc.trans hcopy⟩
      exact cl2 false (by omega) (by omega) hd1_lo hd1_hi hd12 hkb2
        hCB hKneser hTop2 hFinEng hBipGHLM hJVZ hCC B hBb hge hB2m C1 C2
        hdj12L hdj12R (fun k h1 h2 => hk1_min k h1 (by omega)) hNM2 hR2_free
        (fun hd23 => band_r2_at m d1 d2 hm_lo hm_hi hd1_lo hd1_hi hd12 hd23)
  . have hR1_free : ∀ k : ℕ, m <= k -> ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inC C1 z}) := by
      intro k hk hcyc
      have hcopy : B.induce {z | ¬ inC C1 z} ⊑ R1 := by
        let g : {z : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) // ¬ inC C1 z} -> _ := fun ⟨z, hz⟩ =>
          match z, hz with
          | inl x0, hx0 => inl (choose (hf1L_surj x0 hx0))
          | inr y0, hy0 => inr (choose (hf1R_surj y0 hy0))
        have hfg : ∀ z : {z // ¬ inC C1 z}, f1 (g z) = z.val := by
          rintro ⟨z, hz⟩; cases z with
          | inl x0 => exact choose_spec (hf1L_surj x0 hz)
          | inr y0 => exact choose_spec (hf1R_surj y0 hz)
        refine ⟨⟨⟨g, fun {u v} h => (hf1_adj _ _).mpr (by rw [hfg u, hfg v]; exact h)⟩,
          fun u v h => Subtype.ext (by change g u = g v at h; rw [← hfg u, ← hfg v, h])⟩⟩
      exact hex2 ⟨k, hk, hcyc.trans hcopy⟩
    exact cl1 (by omega) hd1_lo hd1_hi hCB hKneser hTop2 hFinEng hBipGHLM hJVZ hCC
      B hBb hge hB2m C1 (fun k h1 h2 => hk1_min k h1 (by omega)) hR1_free
      (band_r1_at m d1 hm_lo hm_hi hd1_lo hd1_hi)
