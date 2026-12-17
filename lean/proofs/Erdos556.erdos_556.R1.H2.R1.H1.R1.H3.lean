import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1_H1_R1
import Mathlib

namespace Erdos556N5
open SimpleGraph Finset

theorem five_cycle_of_fun {V : Type*} {G : SimpleGraph V} (f : Fin 5 → V)
    (hinj : Function.Injective f) (hadj : ∀ i : Fin 5, G.Adj (f i) (f (i + 1))) :
    cycleGraph 5 ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro i j hij
  rcases (cycleGraph_adj (n := 3)).mp hij with h | h
  · have hi : i = j + 1 := by rw [← h, add_sub_cancel]
    rw [hi]; exact (hadj j).symm
  · have hj : j = i + 1 := by rw [← h, add_sub_cancel]
    rw [hj]; exact hadj i

namespace L1F
theorem nd5 {V : Type*} {a b c d e : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e)
    (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    [a, b, c, d, e].Nodup := by
  simp [List.nodup_cons, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
end L1F

namespace S8
variable {c : Fin 3 → SimpleGraph (Fin 17)} [∀ q, DecidableRel (c q).Adj]
def nb (c : Fin 3 → SimpleGraph (Fin 17)) [∀ q, DecidableRel (c q).Adj] (q : Fin 3) (x : Fin 17)
    (T : Finset (Fin 17)) : Finset (Fin 17) :=
  T.filter (fun t => (c q).Adj x t)
theorem mem_nb {q : Fin 3} {x t : Fin 17} {T : Finset (Fin 17)} :
    t ∈ nb c q x T ↔ t ∈ T ∧ (c q).Adj x t := mem_filter
theorem nb_sub (c : Fin 3 → SimpleGraph (Fin 17)) [∀ q, DecidableRel (c q).Adj] (q : Fin 3)
    (x : Fin 17) (T : Finset (Fin 17)) : nb c q x T ⊆ T := filter_subset _ _
theorem inter2 {T U W : Finset (Fin 17)} (hU : U ⊆ T) (hW : W ⊆ T) :
    U.card + W.card ≤ T.card + (U ∩ W).card := by
  have := card_union_add_card_inter U W
  have := card_le_card (union_subset hU hW)
  omega
theorem erase2 (T : Finset (Fin 17)) (a b : Fin 17) : T.card - 2 ≤ ((T.erase a).erase b).card := by
  have := pred_card_le_card_erase (s := T.erase a) (a := b)
  have := pred_card_le_card_erase (s := T) (a := a)
  omega
end S8
end Erdos556N5

namespace Erdos556N5
namespace C16
open SimpleGraph Finset S8
structure Hyp (c : Fin 3 → SimpleGraph (Fin 17)) where
  R : Fin 3
  Bl : Fin 3
  G : Fin 3
  A : Finset (Fin 17)
  B : Finset (Fin 17)
  cA : A.card = 3
  cB : B.card = 3
  dAB : Disjoint A B
  rA : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → (c R).Adj a a'
  rB : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (c R).Adj b b'
  bAB : ∀ a ∈ A, ∀ b ∈ B, (c Bl).Adj a b
  gS : ∀ s ∈ A ∪ B, ∀ s' ∈ A ∪ B, ¬ (c G).Adj s s'
  free : ∀ q, ¬ cycleGraph 5 ⊑ c q
  cov : ∀ x y : Fin 17, x ≠ y → (c R).Adj x y ∨ (c Bl).Adj x y ∨ (c G).Adj x y
  dRB : ∀ x y, ¬ ((c R).Adj x y ∧ (c Bl).Adj x y)
  dRG : ∀ x y, ¬ ((c R).Adj x y ∧ (c G).Adj x y)
  dBG : ∀ x y, ¬ ((c Bl).Adj x y ∧ (c G).Adj x y)
  k8 : ∀ q (T : Finset (Fin 17)), 8 ≤ T.card → (∀ x ∈ T, ∀ y ∈ T, ¬ (c q).Adj x y) → False
namespace Hyp
section Pure
variable {c : Fin 3 → SimpleGraph (Fin 17)} (H : Hyp c)
include H
def swap : Hyp c where
  R := H.R
  Bl := H.Bl
  G := H.G
  A := H.B
  B := H.A
  cA := H.cB
  cB := H.cA
  dAB := H.dAB.symm
  rA := H.rB
  rB := H.rA
  bAB := fun b hb a ha => (H.bAB a ha b hb).symm
  gS := fun s hs s' hs' => H.gS s (by rw [union_comm]; exact hs) s' (by rw [union_comm]; exact hs')
  free := H.free
  cov := H.cov
  dRB := H.dRB
  dRG := H.dRG
  dBG := H.dBG
  k8 := H.k8
def S : Finset (Fin 17) := H.A ∪ H.B
def O : Finset (Fin 17) := H.Sᶜ
theorem swap_S : H.swap.S = H.S := by simp [S, swap, union_comm]
theorem swap_O : H.swap.O = H.O := by simp [O, swap_S]
theorem mem_O {x : Fin 17} : x ∈ H.O ↔ x ∉ H.A ∧ x ∉ H.B := by simp [O, S]
theorem card_S : H.S.card = 6 := by
  rw [S, card_union_of_disjoint H.dAB, H.cA, H.cB]
theorem card_O : H.O.card = 11 := by
  rw [O, card_compl, H.card_S]; rfl
theorem neAB {a b : Fin 17} (ha : a ∈ H.A) (hb : b ∈ H.B) : a ≠ b :=
  fun h => (Finset.disjoint_left.1 H.dAB ha) (h ▸ hb)
theorem neOA {x a : Fin 17} (hx : x ∈ H.O) (ha : a ∈ H.A) : x ≠ a :=
  fun h => ((H.mem_O).1 hx).1 (h ▸ ha)
theorem neOB {x b : Fin 17} (hx : x ∈ H.O) (hb : b ∈ H.B) : x ≠ b :=
  fun h => ((H.mem_O).1 hx).2 (h ▸ hb)
theorem neOS {x s : Fin 17} (hx : x ∈ H.O) (hs : s ∈ H.S) : x ≠ s := by
  rcases mem_union.1 hs with h | h
  exacts [H.neOA hx h, H.neOB hx h]
theorem cyc (q : Fin 3) {x0 x1 x2 x3 x4 : Fin 17} (hnd : [x0, x1, x2, x3, x4].Nodup)
    (h01 : (c q).Adj x0 x1) (h12 : (c q).Adj x1 x2) (h23 : (c q).Adj x2 x3)
    (h34 : (c q).Adj x3 x4) (h40 : (c q).Adj x4 x0) : False := by
  apply H.free q
  refine five_cycle_of_fun (fun i => [x0, x1, x2, x3, x4][i.val]'(by simp)) ?_ ?_
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  · intro i
    fin_cases i <;> simp <;> assumption
theorem isR {x y : Fin 17} (hxy : x ≠ y) (hB : ¬ (c H.Bl).Adj x y) (hG : ¬ (c H.G).Adj x y) :
    (c H.R).Adj x y := by
  rcases H.cov x y hxy with h | h | h
  exacts [h, absurd h hB, absurd h hG]
theorem isBl {x y : Fin 17} (hxy : x ≠ y) (hR : ¬ (c H.R).Adj x y) (hG : ¬ (c H.G).Adj x y) :
    (c H.Bl).Adj x y := by
  rcases H.cov x y hxy with h | h | h
  exacts [absurd h hR, h, absurd h hG]
theorem isG {x y : Fin 17} (hxy : x ≠ y) (hR : ¬ (c H.R).Adj x y) (hB : ¬ (c H.Bl).Adj x y) :
    (c H.G).Adj x y := by
  rcases H.cov x y hxy with h | h | h
  exacts [absurd h hR, absurd h hB, h]
theorem clique_le4 (q : Fin 3) {T : Finset (Fin 17)}
    (hcl : ∀ a ∈ T, ∀ a' ∈ T, a ≠ a' → (c q).Adj a a') : T.card ≤ 4 := by
  by_contra h
  obtain ⟨x0, h0⟩ := card_pos.1 (show 0 < T.card by omega)
  have c1 := pred_card_le_card_erase (s := T) (a := x0)
  obtain ⟨x1, h1⟩ := card_pos.1 (show 0 < (T.erase x0).card by omega)
  have c2 := pred_card_le_card_erase (s := T.erase x0) (a := x1)
  obtain ⟨x2, h2⟩ := card_pos.1 (show 0 < ((T.erase x0).erase x1).card by omega)
  have c3 := pred_card_le_card_erase (s := (T.erase x0).erase x1) (a := x2)
  obtain ⟨x3, h3⟩ := card_pos.1 (show 0 < (((T.erase x0).erase x1).erase x2).card by omega)
  have c4 := pred_card_le_card_erase (s := ((T.erase x0).erase x1).erase x2) (a := x3)
  obtain ⟨x4, h4⟩ :=
    card_pos.1 (show 0 < ((((T.erase x0).erase x1).erase x2).erase x3).card by omega)
  simp only [mem_erase] at h1 h2 h3 h4
  exact H.cyc q (L1F.nd5 (Ne.symm h1.1) (Ne.symm h2.2.1) (Ne.symm h3.2.2.1) (Ne.symm h4.2.2.2.1)
    (Ne.symm h2.1) (Ne.symm h3.2.1) (Ne.symm h4.2.2.1) (Ne.symm h3.1) (Ne.symm h4.2.1)
    (Ne.symm h4.1)) (hcl x0 h0 x1 h1.2 (Ne.symm h1.1))
    (hcl x1 h1.2 x2 h2.2.2 (Ne.symm h2.1)) (hcl x2 h2.2.2 x3 h3.2.2.2 (Ne.symm h3.1))
    (hcl x3 h3.2.2.2 x4 h4.2.2.2.2 (Ne.symm h4.1)) (hcl x4 h4.2.2.2.2 x0 h0 h4.2.2.2.1)
theorem ind_le7 (q : Fin 3) {I : Finset (Fin 17)}
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ (c q).Adj x y) : I.card ≤ 7 := by
  by_contra h; exact H.k8 q I (by omega) hind
omit H in
theorem third3 {T : Finset (Fin 17)} (hT : T.card = 3) {a a' : Fin 17} :
    ∃ a'' ∈ T, a'' ≠ a ∧ a'' ≠ a' := by
  have h1 : 0 < ((T.erase a).erase a').card := by have := erase2 T a a'; omega
  obtain ⟨t, ht⟩ := card_pos.1 h1
  simp only [mem_erase] at ht
  exact ⟨t, ht.2.2, ht.2.1, ht.1⟩
omit H in
theorem other3 {T : Finset (Fin 17)} (hT : T.card = 3) {a : Fin 17} :
    ∃ a' ∈ T, a' ≠ a := by
  have h1 : 0 < (T.erase a).card := by
    have := pred_card_le_card_erase (s := T) (a := a); omega
  obtain ⟨t, ht⟩ := card_pos.1 h1
  exact ⟨t, (mem_erase.1 ht).2, (mem_erase.1 ht).1⟩
end Pure
section Dec
variable {c : Fin 3 → SimpleGraph (Fin 17)} [∀ q, DecidableRel (c q).Adj] (H : Hyp c)
include H
theorem count3 {x : Fin 17} {T : Finset (Fin 17)} (hx : x ∉ T) :
    (nb c H.R x T).card + (nb c H.Bl x T).card + (nb c H.G x T).card = T.card := by
  simp only [nb, card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib, card_eq_sum_ones]
  refine sum_congr rfl fun t ht => ?_
  have hxt : x ≠ t := fun h => hx (h ▸ ht)
  rcases H.cov x t hxt with h | h | h
  · have h1 : ¬ (c H.Bl).Adj x t := fun h' => H.dRB x t ⟨h, h'⟩
    have h2 : ¬ (c H.G).Adj x t := fun h' => H.dRG x t ⟨h, h'⟩
    simp [h, h1, h2]
  · have h1 : ¬ (c H.R).Adj x t := fun h' => H.dRB x t ⟨h', h⟩
    have h2 : ¬ (c H.G).Adj x t := fun h' => H.dBG x t ⟨h, h'⟩
    simp [h, h1, h2]
  · have h1 : ¬ (c H.R).Adj x t := fun h' => H.dRG x t ⟨h', h⟩
    have h2 : ¬ (c H.Bl).Adj x t := fun h' => H.dBG x t ⟨h', h⟩
    simp [h, h1, h2]
def RA (x : Fin 17) : Finset (Fin 17) := nb c H.R x H.A
def RB (x : Fin 17) : Finset (Fin 17) := nb c H.R x H.B
def BA (x : Fin 17) : Finset (Fin 17) := nb c H.Bl x H.A
def BB (x : Fin 17) : Finset (Fin 17) := nb c H.Bl x H.B
def GA (x : Fin 17) : Finset (Fin 17) := nb c H.G x H.A
def GB (x : Fin 17) : Finset (Fin 17) := nb c H.G x H.B
def GS (x : Fin 17) : Finset (Fin 17) := nb c H.G x H.S
theorem sumA {x : Fin 17} (hx : x ∈ H.O) :
    (H.RA x).card + (H.BA x).card + (H.GA x).card = 3 := by
  simpa [RA, BA, GA, H.cA] using H.count3 (H.mem_O.1 hx).1
theorem sumB {x : Fin 17} (hx : x ∈ H.O) :
    (H.RB x).card + (H.BB x).card + (H.GB x).card = 3 := by
  simpa [RB, BB, GB, H.cB] using H.count3 (H.mem_O.1 hx).2
theorem GS_eq_union (x : Fin 17) : H.GS x = H.GA x ∪ H.GB x := by
  ext s; simp only [GS, GA, GB, S, mem_nb, mem_union]; tauto
theorem swap_RA (x : Fin 17) : H.swap.RA x = H.RB x := rfl
theorem swap_RB (x : Fin 17) : H.swap.RB x = H.RA x := rfl
theorem swap_BA (x : Fin 17) : H.swap.BA x = H.BB x := rfl
theorem swap_BB (x : Fin 17) : H.swap.BB x = H.BA x := rfl
theorem swap_GA (x : Fin 17) : H.swap.GA x = H.GB x := rfl
theorem swap_GB (x : Fin 17) : H.swap.GB x = H.GA x := rfl
theorem swap_GS (x : Fin 17) : H.swap.GS x = H.GS x := by unfold GS; rw [swap_S]; rfl
theorem F1 {x a b : Fin 17} (hx : x ∈ H.O) (ha : a ∈ H.BA x) (hb : b ∈ H.BB x) : False := by
  rw [BA, mem_nb] at ha; rw [BB, mem_nb] at hb
  obtain ⟨a', ha', haa'⟩ := other3 H.cA (a := a)
  obtain ⟨b', hb', hbb'⟩ := other3 H.cB (a := b)
  exact H.cyc H.Bl (L1F.nd5 (H.neOA hx ha.1) (H.neOB hx hb') (H.neOA hx ha') (H.neOB hx hb.1)
    (H.neAB ha.1 hb') (Ne.symm haa') (H.neAB ha.1 hb.1) (Ne.symm (H.neAB ha' hb'))
    hbb' (H.neAB ha' hb.1)) ha.2 (H.bAB a ha.1 b' hb') (H.bAB a' ha' b' hb').symm
    (H.bAB a' ha' b hb.1) hb.2.symm
theorem F2A {x y a a' : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O) (hxy : x ≠ y)
    (e : (c H.Bl).Adj x y) (ha : a ∈ H.BA x) (ha' : a' ∈ H.BA y) : a = a' := by
  by_contra hne
  rw [BA, mem_nb] at ha ha'
  have hcB := H.cB
  obtain ⟨b, hb⟩ := card_pos.1 (show 0 < H.B.card by omega)
  exact H.cyc H.Bl (L1F.nd5 (H.neOA hx ha.1) (H.neOB hx hb) (H.neOA hx ha'.1) hxy
    (H.neAB ha.1 hb) hne (Ne.symm (H.neOA hy ha.1)) (Ne.symm (H.neAB ha'.1 hb))
    (Ne.symm (H.neOB hy hb)) (Ne.symm (H.neOA hy ha'.1))) ha.2 (H.bAB a ha.1 b hb)
    (H.bAB a' ha'.1 b hb).symm ha'.2.symm e.symm
theorem F2B {x y b b' : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O) (hxy : x ≠ y)
    (e : (c H.Bl).Adj x y) (hb : b ∈ H.BB x) (hb' : b' ∈ H.BB y) : b = b' :=
  H.swap.F2A (H.swap_O.symm ▸ hx) (H.swap_O.symm ▸ hy) hxy e hb hb'
theorem F3 {x z y a b : Fin 17} (hx : x ∈ H.O) (hz : z ∈ H.O) (hy : y ∈ H.O)
    (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y)
    (e1 : (c H.Bl).Adj x z) (e2 : (c H.Bl).Adj z y)
    (ha : a ∈ H.BA x) (hb : b ∈ H.BB y) : False := by
  rw [BA, mem_nb] at ha; rw [BB, mem_nb] at hb
  exact H.cyc H.Bl (L1F.nd5 (H.neOA hx ha.1) (H.neOB hx hb.1) hxy hxz
    (H.neAB ha.1 hb.1) (Ne.symm (H.neOA hy ha.1)) (Ne.symm (H.neOA hz ha.1))
    (Ne.symm (H.neOB hy hb.1)) (Ne.symm (H.neOB hz hb.1)) (Ne.symm hzy))
    ha.2 (H.bAB a ha.1 b hb.1) hb.2.symm e2.symm e1.symm
theorem R1A {x y a a' : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O) (hxy : x ≠ y)
    (e : (c H.R).Adj x y) (ha : a ∈ H.RA x) (ha' : a' ∈ H.RA y) : a = a' := by
  by_contra hne
  rw [RA, mem_nb] at ha ha'
  obtain ⟨a'', ha'', h1, h2⟩ := third3 H.cA (a := a) (a' := a')
  exact H.cyc H.R (L1F.nd5 (H.neOA hx ha.1) (H.neOA hx ha'') (H.neOA hx ha'.1) hxy
    (Ne.symm h1) hne (Ne.symm (H.neOA hy ha.1)) h2 (Ne.symm (H.neOA hy ha''))
    (Ne.symm (H.neOA hy ha'.1))) ha.2 (H.rA a ha.1 a'' ha'' (Ne.symm h1))
    (H.rA a'' ha'' a' ha'.1 h2) ha'.2.symm e.symm
theorem R1B {x y b b' : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O) (hxy : x ≠ y)
    (e : (c H.R).Adj x y) (hb : b ∈ H.RB x) (hb' : b' ∈ H.RB y) : b = b' :=
  H.swap.R1A (H.swap_O.symm ▸ hx) (H.swap_O.symm ▸ hy) hxy e hb hb'
theorem R2A {x y : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O) (hxy : x ≠ y)
    (hrx : 2 ≤ (H.RA x).card) (hry : 2 ≤ (H.RA y).card) :
    H.RA x = H.RA y ∧ (H.RA x).card = 2 := by
  have hint : 0 < (H.RA x ∩ H.RA y).card := by
    have := inter2 (nb_sub c H.R x H.A) (nb_sub c H.R y H.A)
    change (H.RA x).card + (H.RA y).card ≤ H.A.card + (H.RA x ∩ H.RA y).card at this
    rw [H.cA] at this; omega
  obtain ⟨a, ha⟩ := card_pos.1 hint
  rw [mem_inter] at ha
  have no_diff : ∀ a1 ∈ H.RA x, ∀ a2 ∈ H.RA y, a1 ≠ a → a2 ≠ a → a1 = a2 := by
    intro a1 h1 a2 h2 n1 n2
    by_contra h12
    have haA := (mem_nb.1 ha.1).1
    have h1A := (mem_nb.1 h1).1
    have h2A := (mem_nb.1 h2).1
    exact H.cyc H.R (L1F.nd5 (H.neOA hx h1A) (H.neOA hx h2A) hxy (H.neOA hx haA)
      h12 (Ne.symm (H.neOA hy h1A)) n1 (Ne.symm (H.neOA hy h2A)) n2
      (H.neOA hy haA)) (mem_nb.1 h1).2 (H.rA a1 h1A a2 h2A h12)
      (mem_nb.1 h2).2.symm (mem_nb.1 ha.2).2 (mem_nb.1 ha.1).2.symm
  have hx1 : 0 < ((H.RA x).erase a).card := by
    have := pred_card_le_card_erase (s := H.RA x) (a := a); omega
  have hy1 : 0 < ((H.RA y).erase a).card := by
    have := pred_card_le_card_erase (s := H.RA y) (a := a); omega
  obtain ⟨b1, hb1⟩ := card_pos.1 hx1
  obtain ⟨b2, hb2⟩ := card_pos.1 hy1
  rw [mem_erase] at hb1 hb2
  have hbe : b1 = b2 := no_diff b1 hb1.2 b2 hb2.2 hb1.1 hb2.1
  subst hbe
  have hxeq : H.RA x = {a, b1} := by
    ext t; simp only [mem_insert, mem_singleton]
    constructor
    · intro ht
      by_cases hta : t = a
      · exact Or.inl hta
      · exact Or.inr (no_diff t ht b1 hb2.2 hta hb1.1)
    · rintro (rfl | rfl); exacts [ha.1, hb1.2]
  have hyeq : H.RA y = {a, b1} := by
    ext t; simp only [mem_insert, mem_singleton]
    constructor
    · intro ht
      by_cases hta : t = a
      · exact Or.inl hta
      · exact Or.inr (no_diff b1 hb1.2 t ht hb1.1 hta).symm
    · rintro (rfl | rfl); exacts [ha.2, hb2.2]
  exact ⟨by rw [hxeq, hyeq], by rw [hxeq, card_pair (Ne.symm hb1.1)]⟩
theorem R2B {x y : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O) (hxy : x ≠ y)
    (hrx : 2 ≤ (H.RB x).card) (hry : 2 ≤ (H.RB y).card) :
    H.RB x = H.RB y ∧ (H.RB x).card = 2 :=
  H.swap.R2A (H.swap_O.symm ▸ hx) (H.swap_O.symm ▸ hy) hxy hrx hry
theorem R2_cross {x y a a' b : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O) (hxy : x ≠ y)
    (ha : a ∈ H.RA x) (ha' : a' ∈ H.RA y) (hb1 : b ∈ H.RB x) (hb2 : b ∈ H.RB y) :
    a = a' := by
  by_contra hne
  rw [RA, mem_nb] at ha ha'; rw [RB, mem_nb] at hb1 hb2
  exact H.cyc H.R (L1F.nd5 (H.neOA hx ha.1) (H.neOA hx ha'.1) hxy (H.neOB hx hb1.1)
    hne (Ne.symm (H.neOA hy ha.1)) (H.neAB ha.1 hb1.1) (Ne.symm (H.neOA hy ha'.1))
    (H.neAB ha'.1 hb1.1) (H.neOB hy hb1.1)) ha.2 (H.rA a ha.1 a' ha'.1 hne)
    ha'.2.symm hb2.2 hb1.2.symm
theorem R2_cross_B {x y b b' a : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O) (hxy : x ≠ y)
    (hb : b ∈ H.RB x) (hb' : b' ∈ H.RB y) (ha1 : a ∈ H.RA x) (ha2 : a ∈ H.RA y) :
    b = b' :=
  H.swap.R2_cross (H.swap_O.symm ▸ hx) (H.swap_O.symm ▸ hy) hxy hb hb' ha1 ha2
theorem REA {x z y a a' : Fin 17} (hx : x ∈ H.O) (hz : z ∈ H.O) (hy : y ∈ H.O)
    (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y)
    (e1 : (c H.R).Adj x z) (e2 : (c H.R).Adj z y)
    (ha : a ∈ H.RA x) (ha' : a' ∈ H.RA y) : a = a' := by
  by_contra hne
  rw [RA, mem_nb] at ha ha'
  exact H.cyc H.R (L1F.nd5 (H.neOA hx ha.1) (H.neOA hx ha'.1) hxy hxz
    hne (Ne.symm (H.neOA hy ha.1)) (Ne.symm (H.neOA hz ha.1))
    (Ne.symm (H.neOA hy ha'.1)) (Ne.symm (H.neOA hz ha'.1)) (Ne.symm hzy))
    ha.2 (H.rA a ha.1 a' ha'.1 hne) ha'.2.symm e2.symm e1.symm
theorem REB {x z y b b' : Fin 17} (hx : x ∈ H.O) (hz : z ∈ H.O) (hy : y ∈ H.O)
    (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y)
    (e1 : (c H.R).Adj x z) (e2 : (c H.R).Adj z y)
    (hb : b ∈ H.RB x) (hb' : b' ∈ H.RB y) : b = b' :=
  H.swap.REA (H.swap_O.symm ▸ hx) (H.swap_O.symm ▸ hz) (H.swap_O.symm ▸ hy)
    hxz hzy hxy e1 e2 hb hb'
theorem GR_G {x y z s1 s2 : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O) (hz : z ∈ H.O)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (e : (c H.G).Adj x y)
    (h1x : s1 ∈ H.GS x) (h1z : s1 ∈ H.GS z) (h2z : s2 ∈ H.GS z) (h2y : s2 ∈ H.GS y) :
    s1 = s2 := by
  by_contra hne
  rw [GS, mem_nb] at h1x h1z h2z h2y
  exact H.cyc H.G (L1F.nd5 (H.neOS hx h1x.1) hxz (H.neOS hx h2y.1) hxy
    (Ne.symm (H.neOS hz h1x.1)) hne (Ne.symm (H.neOS hy h1x.1)) (H.neOS hz h2y.1)
    (Ne.symm hyz) (Ne.symm (H.neOS hy h2y.1))) h1x.2 h1z.2.symm h2z.2 h2y.2.symm e.symm
theorem P4_G {x y z w s : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O) (hz : z ∈ H.O) (hw : w ∈ H.O)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (e1 : (c H.G).Adj x y) (e2 : (c H.G).Adj y z) (e3 : (c H.G).Adj z w)
    (hsx : s ∈ H.GS x) (hsw : s ∈ H.GS w) : False := by
  rw [GS, mem_nb] at hsx hsw
  exact H.cyc H.G (L1F.nd5 (Ne.symm (H.neOS hx hsx.1)) (Ne.symm (H.neOS hy hsx.1))
    (Ne.symm (H.neOS hz hsx.1)) (Ne.symm (H.neOS hw hsx.1)) hxy hxz hxw hyz hyw hzw)
    hsx.2.symm e1 e2 e3 hsw.2
theorem hallG {I : Finset (Fin 17)} (hI : I ⊆ H.O)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ (c H.G).Adj x y) :
    I.card ≤ (I.biUnion H.GS).card + 1 := by
  set U := H.S \ I.biUnion H.GS
  have hd : Disjoint I U := by
    rw [Finset.disjoint_left]
    intro x hx hU
    exact H.neOS (hI hx) (mem_sdiff.1 hU).1 rfl
  have hind' : ∀ x ∈ I ∪ U, ∀ y ∈ I ∪ U, ¬ (c H.G).Adj x y := by
    intro x hx y hy e
    rcases mem_union.1 hx with hxI | hxU <;> rcases mem_union.1 hy with hyI | hyU
    · exact hind x hxI y hyI e
    · have h1 := mem_sdiff.1 hyU
      exact h1.2 (mem_biUnion.2 ⟨x, hxI, mem_nb.2 ⟨h1.1, e⟩⟩)
    · have h1 := mem_sdiff.1 hxU
      exact h1.2 (mem_biUnion.2 ⟨y, hyI, mem_nb.2 ⟨h1.1, e.symm⟩⟩)
    · exact H.gS x (mem_sdiff.1 hxU).1 y (mem_sdiff.1 hyU).1 e
  have hle := H.ind_le7 H.G hind'
  rw [card_union_of_disjoint hd] at hle
  have hsub : I.biUnion H.GS ⊆ H.S := biUnion_subset.2 fun x _ => nb_sub c H.G x H.S
  have hU : U.card = H.S.card - (I.biUnion H.GS).card := card_sdiff_of_subset hsub
  have hcard : (I.biUnion H.GS).card ≤ H.S.card := card_le_card hsub
  rw [H.card_S] at hU hcard
  omega
theorem alphaB_TA {I : Finset (Fin 17)} (hI : I ⊆ H.O)
    (hno : ∀ x ∈ I, H.BA x = ∅)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ (c H.Bl).Adj x y) : I.card ≤ 4 := by
  have hd : Disjoint I H.A := by
    rw [Finset.disjoint_left]; intro x hx ha; exact H.neOA (hI hx) ha rfl
  have hind' : ∀ x ∈ I ∪ H.A, ∀ y ∈ I ∪ H.A, ¬ (c H.Bl).Adj x y := by
    intro x hx y hy e
    rcases mem_union.1 hx with hxI | hxA <;> rcases mem_union.1 hy with hyI | hyA
    · exact hind x hxI y hyI e
    · have : y ∈ H.BA x := mem_nb.2 ⟨hyA, e⟩
      rw [hno x hxI] at this; exact notMem_empty y this
    · have : x ∈ H.BA y := mem_nb.2 ⟨hxA, e.symm⟩
      rw [hno y hyI] at this; exact notMem_empty x this
    · exact H.dRB x y ⟨H.rA x hxA y hyA e.ne, e⟩
  have hle := H.ind_le7 H.Bl hind'
  rw [card_union_of_disjoint hd, H.cA] at hle
  omega
theorem alphaB_TB {I : Finset (Fin 17)} (hI : I ⊆ H.O)
    (hno : ∀ x ∈ I, H.BB x = ∅)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ (c H.Bl).Adj x y) : I.card ≤ 4 :=
  H.swap.alphaB_TA (H.swap_O.symm ▸ hI) hno hind
def GA2 : Finset (Fin 17) := H.O.filter (fun x => 2 ≤ (H.GA x).card)
def GB2 : Finset (Fin 17) := H.O.filter (fun x => 2 ≤ (H.GB x).card)
def G2 : Finset (Fin 17) := H.GA2 ∩ H.GB2
def GA' : Finset (Fin 17) := H.GA2 \ H.GB2
def GB' : Finset (Fin 17) := H.GB2 \ H.GA2
def W : Finset (Fin 17) := H.O \ (H.GA2 ∪ H.GB2)
def HA : Finset (Fin 17) := H.O.filter (fun x => 2 ≤ (H.RA x).card)
def HB : Finset (Fin 17) := H.O.filter (fun x => 2 ≤ (H.RB x).card)
def UA : Finset (Fin 17) := H.O.filter (fun x => (H.BA x).Nonempty)
def UB : Finset (Fin 17) := H.O.filter (fun x => (H.BB x).Nonempty)
def U0 : Finset (Fin 17) := H.O \ (H.UA ∪ H.UB)
def WA : Finset (Fin 17) := H.W ∩ H.UB
def WB : Finset (Fin 17) := H.W ∩ H.UA
def W0 : Finset (Fin 17) := H.W ∩ H.U0
theorem swap_GA2 : H.swap.GA2 = H.GB2 := by unfold GA2 GB2; rw [swap_O]; rfl
theorem swap_GB2 : H.swap.GB2 = H.GA2 := by unfold GA2 GB2; rw [swap_O]; rfl
theorem swap_G2 : H.swap.G2 = H.G2 := by unfold G2; rw [swap_GA2, swap_GB2, inter_comm]
theorem swap_GA' : H.swap.GA' = H.GB' := by unfold GA' GB'; rw [swap_GA2, swap_GB2]
theorem swap_GB' : H.swap.GB' = H.GA' := by unfold GA' GB'; rw [swap_GA2, swap_GB2]
theorem swap_W : H.swap.W = H.W := by unfold W; rw [swap_O, swap_GA2, swap_GB2, union_comm]
theorem swap_HA : H.swap.HA = H.HB := by unfold HA HB; rw [swap_O]; rfl
theorem swap_HB : H.swap.HB = H.HA := by unfold HA HB; rw [swap_O]; rfl
theorem swap_UA : H.swap.UA = H.UB := by unfold UA UB; rw [swap_O]; rfl
theorem swap_UB : H.swap.UB = H.UA := by unfold UA UB; rw [swap_O]; rfl
theorem swap_U0 : H.swap.U0 = H.U0 := by unfold U0; rw [swap_O, swap_UA, swap_UB, union_comm]
theorem swap_WA : H.swap.WA = H.WB := by unfold WA WB; rw [swap_W, swap_UB]
theorem swap_WB : H.swap.WB = H.WA := by unfold WA WB; rw [swap_W, swap_UA]
theorem swap_W0 : H.swap.W0 = H.W0 := by unfold W0; rw [swap_W, swap_U0]
theorem GA2_O {x : Fin 17} (h : x ∈ H.GA2) : x ∈ H.O := (mem_filter.1 h).1
theorem GB2_O {x : Fin 17} (h : x ∈ H.GB2) : x ∈ H.O := (mem_filter.1 h).1
theorem GA2_card {x : Fin 17} (h : x ∈ H.GA2) : 2 ≤ (H.GA x).card := (mem_filter.1 h).2
theorem GB2_card {x : Fin 17} (h : x ∈ H.GB2) : 2 ≤ (H.GB x).card := (mem_filter.1 h).2
theorem W_O {x : Fin 17} (h : x ∈ H.W) : x ∈ H.O := (mem_sdiff.1 h).1
theorem HA_O {x : Fin 17} (h : x ∈ H.HA) : x ∈ H.O := (mem_filter.1 h).1
theorem HB_O {x : Fin 17} (h : x ∈ H.HB) : x ∈ H.O := (mem_filter.1 h).1
theorem HA_card {x : Fin 17} (h : x ∈ H.HA) : 2 ≤ (H.RA x).card := (mem_filter.1 h).2
theorem HB_card {x : Fin 17} (h : x ∈ H.HB) : 2 ≤ (H.RB x).card := (mem_filter.1 h).2
theorem W_gA_le1 {x : Fin 17} (h : x ∈ H.W) : (H.GA x).card ≤ 1 := by
  have hx := H.W_O h
  by_contra h2
  exact (mem_sdiff.1 h).2 (mem_union.2 (Or.inl (mem_filter.2 ⟨hx, by omega⟩)))
theorem W_gB_le1 {x : Fin 17} (h : x ∈ H.W) : (H.GB x).card ≤ 1 := by
  have hx := H.W_O h
  by_contra h2
  exact (mem_sdiff.1 h).2 (mem_union.2 (Or.inr (mem_filter.2 ⟨hx, by omega⟩)))
theorem disj_UA_UB : Disjoint H.UA H.UB := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  obtain ⟨a, ha⟩ := (mem_filter.1 hxA).2
  obtain ⟨b, hb⟩ := (mem_filter.1 hxB).2
  exact H.F1 (mem_filter.1 hxA).1 ha hb
theorem GA_inter_nonempty {x y : Fin 17} (hx : x ∈ H.GA2) (hy : y ∈ H.GA2) :
    (H.GA x ∩ H.GA y).Nonempty := by
  apply card_pos.1
  have := inter2 (nb_sub c H.G x H.A) (nb_sub c H.G y H.A)
  change (H.GA x).card + (H.GA y).card ≤ H.A.card + (H.GA x ∩ H.GA y).card at this
  have h1 := H.GA2_card hx; have h2 := H.GA2_card hy; rw [H.cA] at this; omega
theorem GB_inter_nonempty {x y : Fin 17} (hx : x ∈ H.GB2) (hy : y ∈ H.GB2) :
    (H.GB x ∩ H.GB y).Nonempty :=
  H.swap.GA_inter_nonempty (H.swap_GA2.symm ▸ hx) (H.swap_GA2.symm ▸ hy)
theorem gEdge_GA {x y z : Fin 17} (hx : x ∈ H.GA2) (hy : y ∈ H.GA2) (hz : z ∈ H.GA2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (e : (c H.G).Adj x y) :
    (H.GA x).card = 2 ∧ H.GA x = H.GA y ∧ (H.GA z).card = 2 ∧ H.GA z ≠ H.GA x := by
  have h1 := H.GA_inter_nonempty hx hz
  have h2 := H.GA_inter_nonempty hz hy
  obtain ⟨s1, hs1⟩ := h1; obtain ⟨s2, hs2⟩ := h2
  rw [mem_inter] at hs1 hs2
  have heq : ∀ u ∈ H.GA x ∩ H.GA z, ∀ w ∈ H.GA z ∩ H.GA y, u = w := by
    intro u hu w hw
    rw [mem_inter] at hu hw
    exact H.GR_G (H.GA2_O hx) (H.GA2_O hy) (H.GA2_O hz) hxy hxz hyz e
      (by rw [GS_eq_union]; exact mem_union.2 (Or.inl hu.1))
      (by rw [GS_eq_union]; exact mem_union.2 (Or.inl hu.2))
      (by rw [GS_eq_union]; exact mem_union.2 (Or.inl hw.1))
      (by rw [GS_eq_union]; exact mem_union.2 (Or.inl hw.2))
  have hsub : H.GA z ∩ (H.GA x ∪ H.GA y) ⊆ {s1} := by
    intro t ht
    rw [mem_inter, mem_union] at ht
    rw [mem_singleton]
    rcases ht.2 with htx | hty
    · have h12 : s1 = s2 := heq s1 (mem_inter.2 hs1) s2 (mem_inter.2 hs2)
      rw [h12]; exact heq t (mem_inter.2 ⟨htx, ht.1⟩) s2 (mem_inter.2 hs2)
    · exact (heq s1 (mem_inter.2 hs1) t (mem_inter.2 ⟨ht.1, hty⟩)).symm
  have hcard1 : (H.GA z ∩ (H.GA x ∪ H.GA y)).card ≤ 1 := by
    simpa using card_le_card hsub
  have hu : H.GA x ∪ H.GA y ⊆ H.A := union_subset (nb_sub c H.G x H.A) (nb_sub c H.G y H.A)
  have hint := inter2 (nb_sub c H.G z H.A) hu
  change (H.GA z).card + (H.GA x ∪ H.GA y).card ≤ H.A.card + (H.GA z ∩ (H.GA x ∪ H.GA y)).card at hint
  rw [H.cA] at hint
  have hcz := H.GA2_card hz
  have hcx := H.GA2_card hx
  have hcy := H.GA2_card hy
  have hux : (H.GA x).card ≤ (H.GA x ∪ H.GA y).card := card_le_card subset_union_left
  have huy : (H.GA y).card ≤ (H.GA x ∪ H.GA y).card := card_le_card subset_union_right
  have hu2 : (H.GA x ∪ H.GA y).card = 2 := by omega
  have hcx2 : (H.GA x).card = 2 := by omega
  have hcy2 : (H.GA y).card = 2 := by omega
  have hcz2 : (H.GA z).card = 2 := by omega
  have hxy_eq : H.GA x = H.GA y := by
    have h1 : H.GA x = H.GA x ∪ H.GA y := eq_of_subset_of_card_le subset_union_left (by omega)
    have h2 : H.GA y = H.GA x ∪ H.GA y := eq_of_subset_of_card_le subset_union_right (by omega)
    exact h1.trans h2.symm
  have hzx_ne : H.GA z ≠ H.GA x := by
    intro hzx
    have : H.GA z ∩ (H.GA x ∪ H.GA y) = H.GA z := by
      rw [← hxy_eq, union_idempotent, ← hzx, inter_self]
    rw [this] at hcard1; omega
  exact ⟨hcx2, hxy_eq, hcz2, hzx_ne⟩
theorem nuclear_GA {x y z : Fin 17} (hx : x ∈ H.GA2) (hy : y ∈ H.GA2) (hz : z ∈ H.GA2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (e : (c H.G).Adj x y) :
    Disjoint (H.GB x) (H.GB z) ∧ Disjoint (H.GB y) (H.GB z) := by
  constructor
  · rw [Finset.disjoint_left]
    intro b hbx hbz
    obtain ⟨a, ha⟩ := H.GA_inter_nonempty hz hy
    rw [mem_inter] at ha
    have hab : b = a := H.GR_G (H.GA2_O hx) (H.GA2_O hy) (H.GA2_O hz) hxy hxz hyz e
      (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hbx))
      (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hbz))
      (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.1))
      (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.2))
    exact H.neAB (mem_nb.1 ha.1).1 (mem_nb.1 hbx).1 hab.symm
  · rw [Finset.disjoint_left]
    intro b hby hbz
    obtain ⟨a, ha⟩ := H.GA_inter_nonempty hx hz
    rw [mem_inter] at ha
    have hab : a = b := H.GR_G (H.GA2_O hx) (H.GA2_O hy) (H.GA2_O hz) hxy hxz hyz e
      (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.1))
      (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.2))
      (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hbz))
      (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hby))
    exact H.neAB (mem_nb.1 ha.1).1 (mem_nb.1 hby).1 hab
theorem gEdge_GB {x y z : Fin 17} (hx : x ∈ H.GB2) (hy : y ∈ H.GB2) (hz : z ∈ H.GB2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (e : (c H.G).Adj x y) :
    (H.GB x).card = 2 ∧ H.GB x = H.GB y ∧ (H.GB z).card = 2 ∧ H.GB z ≠ H.GB x :=
  H.swap.gEdge_GA (H.swap_GA2.symm ▸ hx) (H.swap_GA2.symm ▸ hy) (H.swap_GA2.symm ▸ hz)
    hxy hxz hyz e
theorem nuclear_GB {x y z : Fin 17} (hx : x ∈ H.GB2) (hy : y ∈ H.GB2) (hz : z ∈ H.GB2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (e : (c H.G).Adj x y) :
    Disjoint (H.GA x) (H.GA z) ∧ Disjoint (H.GA y) (H.GA z) :=
  H.swap.nuclear_GA (H.swap_GA2.symm ▸ hx) (H.swap_GA2.symm ▸ hy) (H.swap_GA2.symm ▸ hz)
    hxy hxz hyz e
theorem GA2_deg_le1 {x y z : Fin 17} (hx : x ∈ H.GA2) (hy : y ∈ H.GA2) (hz : z ∈ H.GA2)
    (e1 : (c H.G).Adj x y) (e2 : (c H.G).Adj x z) : y = z := by
  by_contra hyz
  have h1 := H.gEdge_GA hx hy hz e1.ne e2.ne hyz e1
  have h2 := H.gEdge_GA hx hz hy e2.ne e1.ne (Ne.symm hyz) e2
  exact h1.2.2.2 h2.2.1.symm
theorem no_cross_of_G2 {z u v : Fin 17} (hz : z ∈ H.G2) (hu : u ∈ H.GA') (hv : v ∈ H.GB') :
    ¬ (c H.G).Adj u v := by
  intro e
  have hzA := (mem_inter.1 hz).1; have hzB := (mem_inter.1 hz).2
  have huA := (mem_sdiff.1 hu).1; have hvB := (mem_sdiff.1 hv).1
  have huz : u ≠ z := fun h => (mem_sdiff.1 hu).2 (h ▸ hzB)
  have hvz : v ≠ z := fun h => (mem_sdiff.1 hv).2 (h ▸ hzA)
  obtain ⟨a, ha⟩ := H.GA_inter_nonempty huA hzA
  obtain ⟨b, hb⟩ := H.GB_inter_nonempty hzB hvB
  rw [mem_inter] at ha hb
  have hab : a = b := H.GR_G (H.GA2_O huA) (H.GB2_O hvB) (H.GA2_O hzA) e.ne huz hvz e
    (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.1))
    (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.2))
    (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb.1))
    (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb.2))
  exact H.neAB (mem_nb.1 ha.1).1 (mem_nb.1 hb.1).1 hab
theorem no_edge_G2_helper {z u v : Fin 17} (hz : z ∈ H.G2) (hu : u ∈ H.GA2) (hv : v ∈ H.GB2)
    (huz : u ≠ z) (hvz : v ≠ z) : ¬ (c H.G).Adj u v := by
  intro e
  have hzA := (mem_inter.1 hz).1; have hzB := (mem_inter.1 hz).2
  obtain ⟨a, ha⟩ := H.GA_inter_nonempty hu hzA
  obtain ⟨b, hb⟩ := H.GB_inter_nonempty hzB hv
  rw [mem_inter] at ha hb
  have hab : a = b := H.GR_G (H.GA2_O hu) (H.GB2_O hv) (H.GA2_O hzA) e.ne huz hvz e
    (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.1))
    (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.2))
    (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb.1))
    (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb.2))
  exact H.neAB (mem_nb.1 ha.1).1 (mem_nb.1 hb.1).1 hab
theorem no_G2_GA' {u v : Fin 17} (h2 : 2 ≤ H.G2.card) (hu : u ∈ H.G2) (hv : v ∈ H.GA') :
    ¬ (c H.G).Adj u v := by
  have h1 : 0 < (H.G2.erase u).card := by
    have := pred_card_le_card_erase (s := H.G2) (a := u); omega
  obtain ⟨z, hz⟩ := card_pos.1 h1
  rw [mem_erase] at hz
  have hvz : v ≠ z := fun h => (mem_sdiff.1 hv).2 (h ▸ (mem_inter.1 hz.2).2)
  exact fun e => H.no_edge_G2_helper hz.2 (mem_sdiff.1 hv).1 (mem_inter.1 hu).2 hvz (Ne.symm hz.1) e.symm
theorem no_G2_GB' {u v : Fin 17} (h2 : 2 ≤ H.G2.card) (hu : u ∈ H.G2) (hv : v ∈ H.GB') :
    ¬ (c H.G).Adj u v :=
  H.swap.no_G2_GA' (by rwa [swap_G2]) (H.swap_G2.symm ▸ hu) (H.swap_GA'.symm ▸ hv)
theorem ind_G2 (h3 : 3 ≤ H.G2.card) : ∀ u ∈ H.G2, ∀ v ∈ H.G2, ¬ (c H.G).Adj u v := by
  intro u hu v hv e
  have h1 : 0 < ((H.G2.erase u).erase v).card := by have := erase2 H.G2 u v; omega
  obtain ⟨z, hz⟩ := card_pos.1 h1
  simp only [mem_erase] at hz
  exact H.no_edge_G2_helper hz.2.2 (mem_inter.1 hu).1 (mem_inter.1 hv).2
    (Ne.symm hz.2.1) (Ne.symm hz.1) e
theorem HA_disj_RB {x y : Fin 17} (hx : x ∈ H.HA) (hy : y ∈ H.HA) (hxy : x ≠ y) :
    Disjoint (H.RB x) (H.RB y) := by
  rw [Finset.disjoint_left]
  intro b hbx hby
  have hrx := H.HA_card hx; have hry := H.HA_card hy
  obtain ⟨a1, ha1⟩ := card_pos.1 (show 0 < (H.RA x).card by omega)
  have h2 : 0 < ((H.RA y).erase a1).card := by
    have := pred_card_le_card_erase (s := H.RA y) (a := a1); omega
  obtain ⟨a2, ha2⟩ := card_pos.1 h2
  rw [mem_erase] at ha2
  exact ha2.1 (H.R2_cross (H.HA_O hx) (H.HA_O hy) hxy ha1 ha2.2 hbx hby).symm
theorem card_HA_HB_le1 : (H.HA ∩ H.HB).card ≤ 1 := by
  by_contra h
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < (H.HA ∩ H.HB).card by omega)
  rw [mem_inter] at hx hy
  have hd := H.HA_disj_RB hx.1 hy.1 hxy
  have hint : 0 < (H.RB x ∩ H.RB y).card := by
    have := inter2 (nb_sub c H.R x H.B) (nb_sub c H.R y H.B)
    change (H.RB x).card + (H.RB y).card ≤ H.B.card + (H.RB x ∩ H.RB y).card at this
    have h1 := H.HB_card hx.2; have h2 := H.HB_card hy.2; rw [H.cB] at this; omega
  obtain ⟨b, hb⟩ := card_pos.1 hint
  rw [mem_inter] at hb
  exact (Finset.disjoint_left.1 hd hb.1) hb.2
theorem W0_sub_HA_HB : H.W0 ⊆ H.HA ∩ H.HB := by
  intro x hx
  rw [W0, mem_inter] at hx
  have hxO := H.W_O hx.1
  have hnoU : x ∉ H.UA ∧ x ∉ H.UB := by
    have := (mem_sdiff.1 hx.2).2; rw [mem_union] at this; tauto
  have hbA : (H.BA x).card = 0 := by
    by_contra h
    exact hnoU.1 (mem_filter.2 ⟨hxO, card_pos.1 (by omega)⟩)
  have hbB : (H.BB x).card = 0 := by
    by_contra h
    exact hnoU.2 (mem_filter.2 ⟨hxO, card_pos.1 (by omega)⟩)
  have h1 := H.sumA hxO; have h2 := H.sumB hxO
  have hg1 := H.W_gA_le1 hx.1; have hg2 := H.W_gB_le1 hx.1
  exact mem_inter.2 ⟨mem_filter.2 ⟨hxO, by omega⟩, mem_filter.2 ⟨hxO, by omega⟩⟩
theorem card_W0_le1 : H.W0.card ≤ 1 :=
  le_trans (card_le_card H.W0_sub_HA_HB) H.card_HA_HB_le1
theorem WA_sub_HA : H.WA ⊆ H.HA := by
  intro x hx
  rw [WA, mem_inter] at hx
  have hxO := H.W_O hx.1
  have hbA : (H.BA x).card = 0 := by
    by_contra h
    exact (Finset.disjoint_left.1 H.disj_UA_UB (mem_filter.2 ⟨hxO, card_pos.1 (by omega)⟩)) hx.2
  have h1 := H.sumA hxO; have hg1 := H.W_gA_le1 hx.1
  exact mem_filter.2 ⟨hxO, by omega⟩
theorem WB_sub_HB : H.WB ⊆ H.HB := by
  have := H.swap.WA_sub_HA; rwa [swap_WA, swap_HA] at this
theorem W_eq_union : H.W = H.WA ∪ H.WB ∪ H.W0 := by
  ext x; simp only [WA, WB, W0, U0, mem_union, mem_inter, mem_sdiff]
  constructor
  · intro hx
    have hxO := H.W_O hx
    by_cases h1 : x ∈ H.UB
    · exact Or.inl (Or.inl ⟨hx, h1⟩)
    · by_cases h2 : x ∈ H.UA
      · exact Or.inl (Or.inr ⟨hx, h2⟩)
      · exact Or.inr ⟨hx, hxO, fun h => by rcases h with h | h; exacts [h2 h, h1 h]⟩
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
theorem indR_HA : ∀ x ∈ H.HA, ∀ y ∈ H.HA, ¬ (c H.R).Adj x y := by
  intro x hx y hy e
  have hrx := H.HA_card hx; have hry := H.HA_card hy
  obtain ⟨a1, ha1⟩ := card_pos.1 (show 0 < (H.RA x).card by omega)
  have h2 : 0 < ((H.RA y).erase a1).card := by
    have := pred_card_le_card_erase (s := H.RA y) (a := a1); omega
  obtain ⟨a2, ha2⟩ := card_pos.1 h2
  rw [mem_erase] at ha2
  exact ha2.1 (H.R1A (H.HA_O hx) (H.HA_O hy) e.ne e ha1 ha2.2).symm
theorem WA_blue_RB_nonempty {x y : Fin 17} (hx : x ∈ H.WA) (hy : y ∈ H.WA)
    (e : (c H.Bl).Adj x y) : (H.RB x).Nonempty ∧ (H.RB y).Nonempty := by
  have hbx : (H.BB x).Nonempty := (mem_filter.1 (mem_inter.1 hx).2).2
  have hby : (H.BB y).Nonempty := (mem_filter.1 (mem_inter.1 hy).2).2
  obtain ⟨b0, hb0⟩ := hbx
  have hb_eq : ∀ b ∈ H.BB x, b = b0 := by
    intro b hb
    obtain ⟨b1, hb1⟩ := hby
    have h1 := H.F2B (H.W_O (mem_inter.1 hx).1) (H.W_O (mem_inter.1 hy).1) e.ne e hb hb1
    have h2 := H.F2B (H.W_O (mem_inter.1 hx).1) (H.W_O (mem_inter.1 hy).1) e.ne e hb0 hb1
    exact h1.trans h2.symm
  have hbx1 : (H.BB x).card = 1 := by
    have : H.BB x = {b0} := by
      ext b; simp only [mem_singleton]
      exact ⟨hb_eq b, fun h => h ▸ hb0⟩
    rw [this, card_singleton]
  have hby1 : (H.BB y).card = 1 := by
    have : H.BB y = {b0} := by
      ext b; simp only [mem_singleton]
      constructor
      · intro hb
        exact (H.F2B (H.W_O (mem_inter.1 hx).1) (H.W_O (mem_inter.1 hy).1) e.ne e hb0 hb).symm
      · intro h; subst h
        obtain ⟨b1, hb1⟩ := hby
        have h1 := H.F2B (H.W_O (mem_inter.1 hx).1) (H.W_O (mem_inter.1 hy).1) e.ne e hb0 hb1
        exact h1 ▸ hb1
    rw [this, card_singleton]
  have sx := H.sumB (H.W_O (mem_inter.1 hx).1); have gx := H.W_gB_le1 (mem_inter.1 hx).1
  have sy := H.sumB (H.W_O (mem_inter.1 hy).1); have gy := H.W_gB_le1 (mem_inter.1 hy).1
  exact ⟨card_pos.1 (by omega), card_pos.1 (by omega)⟩
theorem WA_blue_unique {x1 y1 x2 y2 : Fin 17}
    (hx1 : x1 ∈ H.WA) (hy1 : y1 ∈ H.WA) (hx2 : x2 ∈ H.WA) (hy2 : y2 ∈ H.WA)
    (e1 : (c H.Bl).Adj x1 y1) (e2 : (c H.Bl).Adj x2 y2) :
    (x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ y1 = x2) := by
  by_contra hne
  have h1 := H.WA_blue_RB_nonempty hx1 hy1 e1
  have h2 := H.WA_blue_RB_nonempty hx2 hy2 e2
  have disj_sum : ∀ (S : Finset (Fin 17)), S ⊆ H.WA → (∀ u ∈ S, (H.RB u).Nonempty) →
      S.card ≤ 3 := by
    intro S hS hneS
    have hcard : S.card ≤ (S.biUnion H.RB).card := by
      rw [card_biUnion]
      · calc S.card = ∑ _u ∈ S, 1 := by simp
          _ ≤ ∑ u ∈ S, (H.RB u).card := sum_le_sum fun u hu => card_pos.2 (hneS u hu)
      · intro u hu v hv huv
        exact H.HA_disj_RB (H.WA_sub_HA (hS hu)) (H.WA_sub_HA (hS hv)) huv
    have hsub : S.biUnion H.RB ⊆ H.B := biUnion_subset.2 fun u _ => nb_sub c H.R u H.B
    have := card_le_card hsub; rw [H.cB] at this; omega
  by_cases h4 : x1 ≠ x2 ∧ x1 ≠ y2 ∧ y1 ≠ x2 ∧ y1 ≠ y2
  · have hc4 : ({x1, y1, x2, y2} : Finset (Fin 17)).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair e2.ne]
      · simp [h4.2.2.1, h4.2.2.2]
      · simp [e1.ne, h4.1, h4.2.1]
    have hle := disj_sum {x1, y1, x2, y2} (by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption) (by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl; exacts [h1.1, h1.2, h2.1, h2.2])
    omega
  · have h3 : ∃ u v w, u ∈ H.WA ∧ v ∈ H.WA ∧ w ∈ H.WA ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        (c H.Bl).Adj u v ∧ (c H.Bl).Adj u w := by
      by_cases h11 : x1 = x2
      · subst h11
        have : y1 ≠ y2 := fun h => hne (Or.inl ⟨rfl, h⟩)
        exact ⟨x1, y1, y2, hx1, hy1, hy2, e1.ne, e2.ne, this, e1, e2⟩
      · by_cases h12 : x1 = y2
        · subst h12
          have : y1 ≠ x2 := fun h => hne (Or.inr ⟨rfl, h⟩)
          exact ⟨x1, y1, x2, hx1, hy1, hx2, e1.ne, e2.ne.symm, this, e1, e2.symm⟩
        · by_cases h21 : y1 = x2
          · subst h21
            have : x1 ≠ y2 := fun h => hne (Or.inr ⟨h, rfl⟩)
            exact ⟨y1, x1, y2, hy1, hx1, hy2, e1.ne.symm, e2.ne, this, e1.symm, e2⟩
          · have h22 : y1 = y2 := by tauto
            subst h22
            have : x1 ≠ x2 := fun h => hne (Or.inl ⟨h, rfl⟩)
            exact ⟨y1, x1, x2, hy1, hx1, hx2, e1.ne.symm, e2.ne.symm, this, e1.symm, e2.symm⟩
    obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw, euv, euw⟩ := h3
    obtain ⟨b0, hb0⟩ := (mem_filter.1 (mem_inter.1 hu).2).2
    have hb0v : b0 ∈ H.BB v := by
      obtain ⟨b1, hb1⟩ := (mem_filter.1 (mem_inter.1 hv).2).2
      exact (H.F2B (H.W_O (mem_inter.1 hu).1) (H.W_O (mem_inter.1 hv).1) huv euv hb0 hb1) ▸ hb1
    have hb0w : b0 ∈ H.BB w := by
      obtain ⟨b1, hb1⟩ := (mem_filter.1 (mem_inter.1 hw).2).2
      exact (H.F2B (H.W_O (mem_inter.1 hu).1) (H.W_O (mem_inter.1 hw).1) huw euw hb0 hb1) ▸ hb1
    have hru := (H.WA_blue_RB_nonempty hu hv euv).1
    have hrv := (H.WA_blue_RB_nonempty hu hv euv).2
    have hrw := (H.WA_blue_RB_nonempty hu hw euw).2
    have hnot : ∀ t ∈ ({u, v, w} : Finset (Fin 17)), b0 ∉ H.RB t := by
      intro t ht hbt
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with htu | htv | htw
      · rw [htu] at hbt; exact H.dRB u b0 ⟨(mem_nb.1 hbt).2, (mem_nb.1 hb0).2⟩
      · rw [htv] at hbt; exact H.dRB v b0 ⟨(mem_nb.1 hbt).2, (mem_nb.1 hb0v).2⟩
      · rw [htw] at hbt; exact H.dRB w b0 ⟨(mem_nb.1 hbt).2, (mem_nb.1 hb0w).2⟩
    have hsub : ({u, v, w} : Finset (Fin 17)).biUnion H.RB ⊆ H.B.erase b0 := by
      rw [biUnion_subset]
      intro t ht b hb
      exact mem_erase.2 ⟨fun h => hnot t ht (h ▸ hb), (mem_nb.1 hb).1⟩
    have hcard : ({u, v, w} : Finset (Fin 17)).card ≤ (({u, v, w} : Finset (Fin 17)).biUnion H.RB).card := by
      rw [card_biUnion]
      · calc ({u, v, w} : Finset (Fin 17)).card = ∑ _t ∈ ({u, v, w} : Finset (Fin 17)), 1 := by simp
          _ ≤ ∑ t ∈ ({u, v, w} : Finset (Fin 17)), (H.RB t).card := sum_le_sum fun t ht => by
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with htu | htv | htw
            · rw [htu]; exact card_pos.2 hru
            · rw [htv]; exact card_pos.2 hrv
            · rw [htw]; exact card_pos.2 hrw
      · intro s hs t ht hst
        have hsW : s ∈ H.WA := by
          simp only [mem_coe, mem_insert, mem_singleton] at hs
          rcases hs with rfl | rfl | rfl <;> assumption
        have htW : t ∈ H.WA := by
          simp only [mem_coe, mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption
        exact H.HA_disj_RB (H.WA_sub_HA hsW) (H.WA_sub_HA htW) hst
    have h3c : ({u, v, w} : Finset (Fin 17)).card = 3 := by
      rw [card_insert_of_notMem, card_pair hvw]; simp [huv, huw]
    have h2c : (H.B.erase b0).card = 2 := by
      rw [card_erase_of_mem (mem_nb.1 hb0).1, H.cB]
    have := card_le_card hsub
    omega
theorem WA_shared_GA {x y : Fin 17} (hx : x ∈ H.WA) (hy : y ∈ H.WA) (hxy : x ≠ y) :
    ∃ a3 ∈ H.A, a3 ∈ H.GA x ∧ a3 ∈ H.GA y := by
  have hxH := H.WA_sub_HA hx; have hyH := H.WA_sub_HA hy
  have ⟨heq, hc2⟩ := H.R2A (H.HA_O hxH) (H.HA_O hyH) hxy (H.HA_card hxH) (H.HA_card hyH)
  have hsub : H.RA x ⊆ H.A := nb_sub c H.R x H.A
  have hpos : 0 < (H.A \ H.RA x).card := by rw [card_sdiff_of_subset hsub, H.cA, hc2]; omega
  obtain ⟨a3, ha3⟩ := card_pos.1 hpos
  rw [mem_sdiff] at ha3
  have hxO := H.HA_O hxH; have hyO := H.HA_O hyH
  have hnoBA : ∀ u ∈ H.WA, ¬ (c H.Bl).Adj u a3 := fun u hu e =>
    (Finset.disjoint_left.1 H.disj_UA_UB (mem_filter.2 ⟨H.W_O (mem_inter.1 hu).1, ⟨a3, mem_nb.2 ⟨ha3.1, e⟩⟩⟩))
      (mem_inter.1 hu).2
  have hgx : (c H.G).Adj x a3 :=
    H.isG (H.neOA hxO ha3.1) (fun e => ha3.2 (mem_nb.2 ⟨ha3.1, e⟩)) (hnoBA x hx)
  have hgy : (c H.G).Adj y a3 :=
    H.isG (H.neOA hyO ha3.1) (fun e => ha3.2 (heq ▸ mem_nb.2 ⟨ha3.1, e⟩)) (hnoBA y hy)
  exact ⟨a3, ha3.1, mem_nb.2 ⟨ha3.1, hgx⟩, mem_nb.2 ⟨ha3.1, hgy⟩⟩
theorem card_WA_le3 : H.WA.card ≤ 3 := by
  by_contra h
  obtain ⟨x0, h0⟩ := card_pos.1 (show 0 < H.WA.card by omega)
  have c1 := pred_card_le_card_erase (s := H.WA) (a := x0)
  obtain ⟨x1, h1⟩ := card_pos.1 (show 0 < (H.WA.erase x0).card by omega)
  have c2 := pred_card_le_card_erase (s := H.WA.erase x0) (a := x1)
  obtain ⟨x2, h2⟩ := card_pos.1 (show 0 < ((H.WA.erase x0).erase x1).card by omega)
  have c3 := pred_card_le_card_erase (s := (H.WA.erase x0).erase x1) (a := x2)
  obtain ⟨x3, h3⟩ := card_pos.1 (show 0 < (((H.WA.erase x0).erase x1).erase x2).card by omega)
  simp only [mem_erase] at h1 h2 h3
  have m0 := h0; have m1 := h1.2; have m2 := h2.2.2; have m3 := h3.2.2.2
  have n01 : x0 ≠ x1 := Ne.symm h1.1
  have n02 : x0 ≠ x2 := Ne.symm h2.2.1
  have n03 : x0 ≠ x3 := Ne.symm h3.2.2.1
  have n12 : x1 ≠ x2 := Ne.symm h2.1
  have n13 : x1 ≠ x3 := Ne.symm h3.2.1
  have n23 : x2 ≠ x3 := Ne.symm h3.1
  have kill : ∀ u v w t, u ∈ H.WA → v ∈ H.WA → w ∈ H.WA → t ∈ H.WA →
      u ≠ v → u ≠ w → u ≠ t → v ≠ w → v ≠ t → w ≠ t →
      ¬ (c H.Bl).Adj u v → ¬ (c H.Bl).Adj v w → ¬ (c H.Bl).Adj w t → False := by
    intro u v w t hu hv hw ht huv huw hut hvw hvt hwt b1 b2 b3
    obtain ⟨a3, _, hau, hat⟩ := H.WA_shared_GA hu ht hut
    exact H.P4_G (H.W_O (mem_inter.1 hu).1) (H.W_O (mem_inter.1 hv).1)
      (H.W_O (mem_inter.1 hw).1) (H.W_O (mem_inter.1 ht).1) huv huw hut hvw hvt hwt
      (H.isG huv (H.indR_HA u (H.WA_sub_HA hu) v (H.WA_sub_HA hv)) b1)
      (H.isG hvw (H.indR_HA v (H.WA_sub_HA hv) w (H.WA_sub_HA hw)) b2)
      (H.isG hwt (H.indR_HA w (H.WA_sub_HA hw) t (H.WA_sub_HA ht)) b3)
      (by rw [GS_eq_union]; exact mem_union.2 (Or.inl hau))
      (by rw [GS_eq_union]; exact mem_union.2 (Or.inl hat))
  by_cases b01 : (c H.Bl).Adj x0 x1
  · exact kill x0 x2 x3 x1 m0 m2 m3 m1 n02 n03 n01 n23 (Ne.symm n12) (Ne.symm n13)
      (fun e => by rcases H.WA_blue_unique m0 m1 m0 m2 b01 e with ⟨_, h⟩ | ⟨h, _⟩; exacts [n12 h, n02 h])
      (fun e => by rcases H.WA_blue_unique m0 m1 m2 m3 b01 e with ⟨h, _⟩ | ⟨h, _⟩; exacts [n02 h, n03 h])
      (fun e => by rcases H.WA_blue_unique m0 m1 m3 m1 b01 e with ⟨h, _⟩ | ⟨h, _⟩; exacts [n03 h, n01 h])
  · by_cases b12 : (c H.Bl).Adj x1 x2
    · exact kill x1 x0 x3 x2 m1 m0 m3 m2 (Ne.symm n01) n13 n12 n03 n02 (Ne.symm n23)
        (fun e => b01 e.symm)
        (fun e => by rcases H.WA_blue_unique m1 m2 m0 m3 b12 e with ⟨h, _⟩ | ⟨h, _⟩; exacts [n01 h.symm, n13 h])
        (fun e => by rcases H.WA_blue_unique m1 m2 m3 m2 b12 e with ⟨h, _⟩ | ⟨h, _⟩; exacts [n13 h, n12 h])
    · by_cases b23 : (c H.Bl).Adj x2 x3
      · exact kill x2 x1 x0 x3 m2 m1 m0 m3 (Ne.symm n12) (Ne.symm n02) n23 (Ne.symm n01) n13 n03
          (fun e => b12 e.symm) (fun e => b01 e.symm)
          (fun e => by rcases H.WA_blue_unique m2 m3 m0 m3 b23 e with ⟨h, _⟩ | ⟨h, _⟩; exacts [n02 h.symm, n23 h])
      · exact kill x0 x1 x2 x3 m0 m1 m2 m3 n01 n02 n03 n12 n13 n23 b01 b12 b23
theorem card_WB_le3 : H.WB.card ≤ 3 := by
  have := H.swap.card_WA_le3; rwa [swap_WA] at this
theorem GB_empty_le4 {X : Finset (Fin 17)} (hX : X ⊆ H.GA2) (hem : ∀ x ∈ X, H.GB x = ∅) :
    X.card ≤ 4 := by
  by_contra h
  by_cases hind : ∀ u ∈ X, ∀ v ∈ X, ¬ (c H.G).Adj u v
  · have hU : X.biUnion H.GS ⊆ H.A := by
      rw [biUnion_subset]
      intro x hx s hs
      rw [GS_eq_union, mem_union] at hs
      rcases hs with hA | hB
      · exact (mem_nb.1 hA).1
      · rw [hem x hx] at hB; exact absurd hB (notMem_empty s)
    have hle := H.hallG (fun x hx => H.GA2_O (hX hx)) hind
    have hc := card_le_card hU; rw [H.cA] at hc; omega
  · push Not at hind
    obtain ⟨x1, hx1, y1, hy1, e1⟩ := hind
    have hdiff_UB : ∀ u ∈ X, ∀ v ∈ X, H.GA u ≠ H.GA v → u ∈ H.UB → v ∈ H.UB → False := by
      intro u hu v hv hne huB hvB
      have huv : u ≠ v := fun h => hne (h ▸ rfl)
      have hng : ¬ (c H.G).Adj u v := by
        intro e
        have h3 : 0 < ((X.erase u).erase v).card := by have := erase2 X u v; omega
        obtain ⟨w, hw⟩ := card_pos.1 h3
        simp only [mem_erase] at hw
        exact hne (H.gEdge_GA (hX hu) (hX hv) (hX hw.2.2) huv (Ne.symm hw.2.1) (Ne.symm hw.1) e).2.1
      have hgu2 : (H.GA u).card = 2 := by
        by_cases hux1 : u = x1
        · subst hux1
          have h3 : 0 < ((X.erase u).erase y1).card := by have := erase2 X u y1; omega
          obtain ⟨w, hw⟩ := card_pos.1 h3; simp only [mem_erase] at hw
          exact (H.gEdge_GA (hX hu) (hX hy1) (hX hw.2.2) e1.ne (Ne.symm hw.2.1) (Ne.symm hw.1) e1).1
        · by_cases huy1 : u = y1
          · subst huy1
            have h3 : 0 < ((X.erase x1).erase u).card := by have := erase2 X x1 u; omega
            obtain ⟨w, hw⟩ := card_pos.1 h3; simp only [mem_erase] at hw
            have := H.gEdge_GA (hX hx1) (hX hu) (hX hw.2.2) e1.ne (Ne.symm hw.2.1) (Ne.symm hw.1) e1
            rw [← this.2.1]; exact this.1
          · exact (H.gEdge_GA (hX hx1) (hX hy1) (hX hu) e1.ne (Ne.symm hux1) (Ne.symm huy1) e1).2.2.1
      have hgv2 : (H.GA v).card = 2 := by
        by_cases hvx1 : v = x1
        · subst hvx1
          have h3 : 0 < ((X.erase v).erase y1).card := by have := erase2 X v y1; omega
          obtain ⟨w, hw⟩ := card_pos.1 h3; simp only [mem_erase] at hw
          exact (H.gEdge_GA (hX hv) (hX hy1) (hX hw.2.2) e1.ne (Ne.symm hw.2.1) (Ne.symm hw.1) e1).1
        · by_cases hvy1 : v = y1
          · subst hvy1
            have h3 : 0 < ((X.erase x1).erase v).card := by have := erase2 X x1 v; omega
            obtain ⟨w, hw⟩ := card_pos.1 h3; simp only [mem_erase] at hw
            have := H.gEdge_GA (hX hx1) (hX hv) (hX hw.2.2) e1.ne (Ne.symm hw.2.1) (Ne.symm hw.1) e1
            rw [← this.2.1]; exact this.1
          · exact (H.gEdge_GA (hX hx1) (hX hy1) (hX hv) e1.ne (Ne.symm hvx1) (Ne.symm hvy1) e1).2.2.1
      have huO := H.GA2_O (hX hu); have hvO := H.GA2_O (hX hv)
      have get_r : ∀ w ∈ X, w ∈ H.UB → (H.GA w).card = 2 →
          ∃ a ∈ H.RA w, H.GA w = H.A.erase a := by
        intro w hw hwB hgw
        have hsub : H.GA w ⊆ H.A := nb_sub c H.G w H.A
        have hpos : 0 < (H.A \ H.GA w).card := by rw [card_sdiff_of_subset hsub, H.cA, hgw]; omega
        obtain ⟨a, ha⟩ := card_pos.1 hpos
        rw [mem_sdiff] at ha
        have hnoB : ¬ (c H.Bl).Adj w a := fun e =>
          (Finset.disjoint_left.1 H.disj_UA_UB (mem_filter.2 ⟨H.GA2_O (hX hw), ⟨a, mem_nb.2 ⟨ha.1, e⟩⟩⟩)) hwB
        have hr : (c H.R).Adj w a :=
          H.isR (H.neOA (H.GA2_O (hX hw)) ha.1) hnoB (fun e => ha.2 (mem_nb.2 ⟨ha.1, e⟩))
        have heq : H.GA w = H.A.erase a := by
          apply eq_of_subset_of_card_le
          · intro t ht; exact mem_erase.2 ⟨fun h => ha.2 (h ▸ ht), (mem_nb.1 ht).1⟩
          · rw [card_erase_of_mem ha.1, H.cA, hgw]
        exact ⟨a, mem_nb.2 ⟨ha.1, hr⟩, heq⟩
      obtain ⟨au, hau, hequ⟩ := get_r u hu huB hgu2
      obtain ⟨av, hav, heqv⟩ := get_r v hv hvB hgv2
      have hauv : au ≠ av := fun h => hne (by rw [hequ, heqv, h])
      have hnr : ¬ (c H.R).Adj u v := fun e => hauv (H.R1A huO hvO huv e hau hav)
      have hb : (c H.Bl).Adj u v := H.isBl huv hnr hng
      obtain ⟨b0, hb0⟩ := (mem_filter.1 huB).2
      have hbu1 : (H.BB u).card = 1 := by
        have : H.BB u = {b0} := by
          ext b; simp only [mem_singleton]
          constructor
          · intro hbu
            obtain ⟨b1, hb1⟩ := (mem_filter.1 hvB).2
            exact (H.F2B huO hvO huv hb hbu hb1).trans (H.F2B huO hvO huv hb hb0 hb1).symm
          · intro h; exact h ▸ hb0
        rw [this, card_singleton]
      have hbv1 : (H.BB v).card = 1 := by
        have : H.BB v = {b0} := by
          ext b; simp only [mem_singleton]
          constructor
          · intro hbv; exact (H.F2B huO hvO huv hb hb0 hbv).symm
          · intro h; subst h
            obtain ⟨b1, hb1⟩ := (mem_filter.1 hvB).2
            exact (H.F2B huO hvO huv hb hb0 hb1) ▸ hb1
        rw [this, card_singleton]
      have hru : (H.RB u).card = 2 := by
        have := H.sumB huO; rw [hem u hu, card_empty, hbu1] at this; omega
      have hrv : (H.RB v).card = 2 := by
        have := H.sumB hvO; rw [hem v hv, card_empty, hbv1] at this; omega
      have hint : 0 < (H.RB u ∩ H.RB v).card := by
        have := inter2 (nb_sub c H.R u H.B) (nb_sub c H.R v H.B)
        change (H.RB u).card + (H.RB v).card ≤ H.B.card + (H.RB u ∩ H.RB v).card at this
        rw [H.cB] at this; omega
      obtain ⟨b, hb'⟩ := card_pos.1 hint
      rw [mem_inter] at hb'
      exact hauv (H.R2_cross huO hvO huv hau hav hb'.1 hb'.2)
    have hnotUB : (X \ H.UB).card ≤ 1 := by
      by_contra h2
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < (X \ H.UB).card by omega)
      rw [mem_sdiff] at hu hv
      have huO := H.GA2_O (hX hu.1); have hvO := H.GA2_O (hX hv.1)
      have hbu : (H.BB u).card = 0 := by
        by_contra h0; exact hu.2 (mem_filter.2 ⟨huO, card_pos.1 (by omega)⟩)
      have hbv : (H.BB v).card = 0 := by
        by_contra h0; exact hv.2 (mem_filter.2 ⟨hvO, card_pos.1 (by omega)⟩)
      have hru : (H.RB u).card = 3 := by
        have := H.sumB huO; rw [hem u hu.1, card_empty, hbu] at this; omega
      have hrv : (H.RB v).card = 3 := by
        have := H.sumB hvO; rw [hem v hv.1, card_empty, hbv] at this; omega
      have := (H.R2B huO hvO huv (by omega) (by omega)).2
      omega
    have hx1y1 : x1 ∈ H.UB ∨ y1 ∈ H.UB := by
      by_contra hno; push Not at hno
      have hsub : ({x1, y1} : Finset (Fin 17)) ⊆ X \ H.UB := by
        intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl; exacts [mem_sdiff.2 ⟨hx1, hno.1⟩, mem_sdiff.2 ⟨hy1, hno.2⟩]
      have := card_le_card hsub; rw [card_pair e1.ne] at this; omega
    have hrest : 0 < (((X.erase x1).erase y1) ∩ H.UB).card := by
      have h1 : 3 ≤ ((X.erase x1).erase y1).card := by have := erase2 X x1 y1; omega
      have h2 : ((X.erase x1).erase y1) \ H.UB ⊆ X \ H.UB := by
        intro t ht; rw [mem_sdiff] at ht ⊢
        exact ⟨(mem_erase.1 (mem_erase.1 ht.1).2).2, ht.2⟩
      have h3 := card_le_card h2
      have h4 := card_sdiff_add_card_inter ((X.erase x1).erase y1) H.UB
      omega
    obtain ⟨w, hw⟩ := card_pos.1 hrest
    rw [mem_inter, mem_erase, mem_erase] at hw
    have hwX := hw.1.2.2; have hwB := hw.2
    have hne_w : H.GA w ≠ H.GA x1 :=
      (H.gEdge_GA (hX hx1) (hX hy1) (hX hwX) e1.ne (Ne.symm hw.1.2.1) (Ne.symm hw.1.1) e1).2.2.2
    have heq12 : H.GA x1 = H.GA y1 :=
      (H.gEdge_GA (hX hx1) (hX hy1) (hX hwX) e1.ne (Ne.symm hw.1.2.1) (Ne.symm hw.1.1) e1).2.1
    rcases hx1y1 with hxB | hyB
    · exact hdiff_UB w hwX x1 hx1 hne_w hwB hxB
    · exact hdiff_UB w hwX y1 hy1 (by rwa [← heq12]) hwB hyB
end Dec
end Hyp
end C16
end Erdos556N5

namespace Erdos556N5
namespace C16
open SimpleGraph Finset S8
namespace Hyp
variable {c : Fin 3 → SimpleGraph (Fin 17)} [∀ q, DecidableRel (c q).Adj] (H : Hyp c)
include H

theorem mem_RA_of_not_UA {x a : Fin 17} (hx : x ∈ H.O) (ha : a ∈ H.A)
    (hng : a ∉ H.GA x) (hnb : x ∉ H.UA) : a ∈ H.RA x := by
  have h1 : ¬ (c H.G).Adj x a := fun e => hng (mem_nb.2 ⟨ha, e⟩)
  have h2 : ¬ (c H.Bl).Adj x a := fun e => hnb (mem_filter.2 ⟨hx, ⟨a, mem_nb.2 ⟨ha, e⟩⟩⟩)
  exact mem_nb.2 ⟨ha, H.isR (H.neOA hx ha) h2 h1⟩

theorem GA_eq_erase {x : Fin 17} (h2 : (H.GA x).card = 2) :
    ∃ a ∈ H.A, a ∉ H.GA x ∧ H.GA x = H.A.erase a := by
  have hsub : H.GA x ⊆ H.A := nb_sub c H.G x H.A
  have hpos : 0 < (H.A \ H.GA x).card := by rw [card_sdiff_of_subset hsub, H.cA, h2]; omega
  obtain ⟨a, ha⟩ := card_pos.1 hpos
  rw [mem_sdiff] at ha
  refine ⟨a, ha.1, ha.2, ?_⟩
  apply eq_of_subset_of_card_le
  · intro t ht; exact mem_erase.2 ⟨fun h => ha.2 (h ▸ ht), (mem_nb.1 ht).1⟩
  · rw [card_erase_of_mem ha.1, H.cA, h2]

theorem indR_HB : ∀ x ∈ H.HB, ∀ y ∈ H.HB, ¬ (c H.R).Adj x y :=
  fun x hx y hy => H.swap.indR_HA x (H.swap_HA.symm ▸ hx) y (H.swap_HA.symm ▸ hy)

theorem GA'_not_UB_sub_HB {x : Fin 17} (hx : x ∈ H.GA' \ H.UB) : x ∈ H.HB := by
  have hx' := mem_sdiff.1 hx
  have hxA := (mem_sdiff.1 hx'.1).1
  have hxB := (mem_sdiff.1 hx'.1).2
  have hxO := H.GA2_O hxA
  have hgb : (H.GB x).card ≤ 1 := by
    by_contra h; exact hxB (mem_filter.2 ⟨hxO, by omega⟩)
  have hbb : (H.BB x).card = 0 := by
    by_contra h
    exact hx'.2 (mem_filter.2 ⟨hxO, card_pos.1 (by omega)⟩)
  have := H.sumB hxO
  exact mem_filter.2 ⟨hxO, by omega⟩

theorem XR_same_GB {x y : Fin 17} (hx : x ∈ H.GA' \ H.UB) (hy : y ∈ H.GA' \ H.UB)
    (hxy : x ≠ y) : H.GB x = H.GB y ∧ (H.GB x).card = 1 := by
  have hxH := H.GA'_not_UB_sub_HB hx; have hyH := H.GA'_not_UB_sub_HB hy
  have hxO := (mem_filter.1 hxH).1; have hyO := (mem_filter.1 hyH).1
  have hR := H.R2B hxO hyO hxy (mem_filter.1 hxH).2 (mem_filter.1 hyH).2
  have hbx : H.BB x = ∅ := by
    by_contra h; exact (mem_sdiff.1 hx).2 (mem_filter.2 ⟨hxO, nonempty_iff_ne_empty.2 h⟩)
  have hby : H.BB y = ∅ := by
    by_contra h; exact (mem_sdiff.1 hy).2 (mem_filter.2 ⟨hyO, nonempty_iff_ne_empty.2 h⟩)
  have hgx : H.GB x = H.B \ H.RB x := by
    ext b; simp only [mem_sdiff]
    constructor
    · intro hb
      refine ⟨(mem_nb.1 hb).1, fun hr => H.dRG x b ⟨(mem_nb.1 hr).2, (mem_nb.1 hb).2⟩⟩
    · rintro ⟨hbB, hnr⟩
      refine mem_nb.2 ⟨hbB, H.isG (H.neOB hxO hbB) (fun e => hnr (mem_nb.2 ⟨hbB, e⟩))
        (fun e => by have : b ∈ H.BB x := mem_nb.2 ⟨hbB, e⟩; rw [hbx] at this; exact notMem_empty _ this)⟩
  have hgy : H.GB y = H.B \ H.RB y := by
    ext b; simp only [mem_sdiff]
    constructor
    · intro hb
      refine ⟨(mem_nb.1 hb).1, fun hr => H.dRG y b ⟨(mem_nb.1 hr).2, (mem_nb.1 hb).2⟩⟩
    · rintro ⟨hbB, hnr⟩
      refine mem_nb.2 ⟨hbB, H.isG (H.neOB hyO hbB) (fun e => hnr (mem_nb.2 ⟨hbB, e⟩))
        (fun e => by have : b ∈ H.BB y := mem_nb.2 ⟨hbB, e⟩; rw [hby] at this; exact notMem_empty _ this)⟩
  have hsub : H.RB x ⊆ H.B := nb_sub _ _ _ _
  have hc := card_sdiff_of_subset hsub
  rw [H.cB, hR.2] at hc
  refine ⟨by rw [hgx, hgy, hR.1], by rw [hgx]; omega⟩

theorem XR_no_green_of_ge3 {x y z : Fin 17}
    (hx : x ∈ H.GA' \ H.UB) (hy : y ∈ H.GA' \ H.UB) (hz : z ∈ H.GA' \ H.UB)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (e : (c H.G).Adj x y) : False := by
  have hxA := (mem_sdiff.1 (mem_sdiff.1 hx).1).1
  have hyA := (mem_sdiff.1 (mem_sdiff.1 hy).1).1
  have hzA := (mem_sdiff.1 (mem_sdiff.1 hz).1).1
  have hdisj := (H.nuclear_GA hxA hyA hzA hxy hxz hyz e).1
  have hsame := H.XR_same_GB hx hz hxz
  obtain ⟨b, hb⟩ := card_pos.1 (by omega : 0 < (H.GB x).card)
  exact (Finset.disjoint_left.1 hdisj hb) (hsame.1 ▸ hb)

theorem XR_blue_clique {x y : Fin 17} (h3 : 3 ≤ (H.GA' \ H.UB).card)
    (hx : x ∈ H.GA' \ H.UB) (hy : y ∈ H.GA' \ H.UB) (hxy : x ≠ y) :
    (c H.Bl).Adj x y := by
  have hnr : ¬ (c H.R).Adj x y := H.indR_HB _ (H.GA'_not_UB_sub_HB hx) _ (H.GA'_not_UB_sub_HB hy)
  have hng : ¬ (c H.G).Adj x y := by
    intro e
    have h1 := pred_card_le_card_erase (s := H.GA' \ H.UB) (a := x)
    have h2 := pred_card_le_card_erase (s := (H.GA' \ H.UB).erase x) (a := y)
    obtain ⟨z, hz⟩ := card_pos.1 (show 0 < (((H.GA' \ H.UB).erase x).erase y).card by omega)
    simp only [mem_erase] at hz
    exact H.XR_no_green_of_ge3 hx hy hz.2.2 hxy hz.2.1.symm hz.1.symm e
  exact H.isBl hxy hnr hng

theorem card_GA'_not_UB_le4 : (H.GA' \ H.UB).card ≤ 4 := by
  by_contra h
  have h3 : 3 ≤ (H.GA' \ H.UB).card := by omega
  have := H.clique_le4 H.Bl (fun x hx y hy hxy => H.XR_blue_clique h3 hx hy hxy)
  omega

theorem XB_green_no_red {x y z : Fin 17}
    (hx : x ∈ H.GA2 ∩ H.UB) (hy : y ∈ H.GA2 ∩ H.UB) (hz : z ∈ H.GA2 ∩ H.UB)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (eg : (c H.G).Adj y z)
    (er : (c H.R).Adj x y) : False := by
  have hxA := (mem_inter.1 hx).1; have hxB := (mem_inter.1 hx).2
  have hyA := (mem_inter.1 hy).1; have hyB := (mem_inter.1 hy).2
  have hzA := (mem_inter.1 hz).1
  have hge := H.gEdge_GA hyA hzA hxA hyz hxy.symm hxz.symm eg
  obtain ⟨ay, hayA, hayG, hGAy⟩ := H.GA_eq_erase hge.1
  obtain ⟨ax, haxA, haxG, hGAx⟩ := H.GA_eq_erase hge.2.2.1
  have hne_a : ax ≠ ay := by
    intro h; subst h; exact hge.2.2.2 (by rw [hGAx, hGAy])
  have hray : ay ∈ H.RA y := H.mem_RA_of_not_UA (H.GA2_O hyA) hayA hayG
    (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hyB)
  have hrax : ax ∈ H.RA x := H.mem_RA_of_not_UA (H.GA2_O hxA) haxA haxG
    (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hxB)
  exact hne_a (H.R1A (H.GA2_O hxA) (H.GA2_O hyA) hxy er hrax hray)

theorem XB_blue_RB_nonempty {x y : Fin 17}
    (hx : x ∈ H.GA' ∩ H.UB) (hy : y ∈ H.GA' ∩ H.UB) (hxy : x ≠ y)
    (eb : (c H.Bl).Adj x y) :
    ∃ b : Fin 17, H.BB x = {b} ∧ H.BB y = {b} ∧ (H.RB x).Nonempty ∧ (H.RB y).Nonempty := by
  have hxO := H.GA2_O (mem_sdiff.1 (mem_inter.1 hx).1).1
  have hyO := H.GA2_O (mem_sdiff.1 (mem_inter.1 hy).1).1
  obtain ⟨b, hb⟩ := (mem_filter.1 (mem_inter.1 hx).2).2
  obtain ⟨b', hb'⟩ := (mem_filter.1 (mem_inter.1 hy).2).2
  have hbb' := H.F2B hxO hyO hxy eb hb hb'
  subst hbb'
  have hBBx : H.BB x = {b} := by
    ext u; simp only [mem_singleton]
    exact ⟨fun hu => H.F2B hxO hyO hxy eb hu hb', fun hu => hu ▸ hb⟩
  have hBBy : H.BB y = {b} := by
    ext u; simp only [mem_singleton]
    exact ⟨fun hu => (H.F2B hxO hyO hxy eb hb hu).symm, fun hu => hu ▸ hb'⟩
  have hgx : (H.GB x).card ≤ 1 := by
    by_contra h; exact (mem_sdiff.1 (mem_inter.1 hx).1).2 (mem_filter.2 ⟨hxO, by omega⟩)
  have hgy : (H.GB y).card ≤ 1 := by
    by_contra h; exact (mem_sdiff.1 (mem_inter.1 hy).1).2 (mem_filter.2 ⟨hyO, by omega⟩)
  have sx := H.sumB hxO; have sy := H.sumB hyO
  rw [hBBx, card_singleton] at sx; rw [hBBy, card_singleton] at sy
  exact ⟨b, hBBx, hBBy, card_pos.1 (by omega), card_pos.1 (by omega)⟩

theorem XB_no_green_of_ge4 {y z : Fin 17} (h4 : 4 ≤ (H.GA' ∩ H.UB).card)
    (hy : y ∈ H.GA' ∩ H.UB) (hz : z ∈ H.GA' ∩ H.UB) (eg : (c H.G).Adj y z) : False := by
  have hyz := eg.ne
  have h1 := pred_card_le_card_erase (s := H.GA' ∩ H.UB) (a := y)
  have h2 := pred_card_le_card_erase (s := (H.GA' ∩ H.UB).erase y) (a := z)
  obtain ⟨x1, hx1⟩ := card_pos.1 (show 0 < (((H.GA' ∩ H.UB).erase y).erase z).card by omega)
  have h3 := pred_card_le_card_erase (s := ((H.GA' ∩ H.UB).erase y).erase z) (a := x1)
  obtain ⟨x2, hx2⟩ := card_pos.1 (show 0 < ((((H.GA' ∩ H.UB).erase y).erase z).erase x1).card by omega)
  simp only [mem_erase] at hx1 hx2
  have m1 := hx1.2.2; have m2 := hx2.2.2.2
  have to2 : ∀ w ∈ H.GA' ∩ H.UB, w ∈ H.GA2 ∩ H.UB := fun w hw =>
    mem_inter.2 ⟨(mem_sdiff.1 (mem_inter.1 hw).1).1, (mem_inter.1 hw).2⟩
  have hyA := (mem_sdiff.1 (mem_inter.1 hy).1).1
  have hzA := (mem_sdiff.1 (mem_inter.1 hz).1).1
  have hx1A := (mem_sdiff.1 (mem_inter.1 m1).1).1
  have hx2A := (mem_sdiff.1 (mem_inter.1 m2).1).1
  have b_1y : (c H.Bl).Adj x1 y := H.isBl hx1.2.1
    (fun er => H.XB_green_no_red (to2 x1 m1) (to2 y hy) (to2 z hz) hx1.2.1 hx1.1 hyz eg er)
    (fun e => hx1.1 (H.GA2_deg_le1 hyA hzA hx1A eg e.symm).symm)
  have b_2y : (c H.Bl).Adj x2 y := H.isBl hx2.2.2.1
    (fun er => H.XB_green_no_red (to2 x2 m2) (to2 y hy) (to2 z hz) hx2.2.2.1 hx2.2.1 hyz eg er)
    (fun e => hx2.2.1 (H.GA2_deg_le1 hyA hzA hx2A eg e.symm).symm)
  have b_2z : (c H.Bl).Adj x2 z := H.isBl hx2.2.1
    (fun er => H.XB_green_no_red (to2 x2 m2) (to2 z hz) (to2 y hy) hx2.2.1 hx2.2.2.1 hyz.symm eg.symm er)
    (fun e => hx2.2.2.1 (H.GA2_deg_le1 hzA hyA hx2A eg.symm e.symm).symm)
  obtain ⟨b, hBB1, hBBy, _, _⟩ := H.XB_blue_RB_nonempty m1 hy hx1.2.1 b_1y
  obtain ⟨b', hBB2, hBBy', _, _⟩ := H.XB_blue_RB_nonempty m2 hy hx2.2.2.1 b_2y
  have hbb' : b = b' := singleton_injective (hBBy.symm.trans hBBy')
  subst hbb'
  obtain ⟨b'', hBB2', hBBz, _, _⟩ := H.XB_blue_RB_nonempty m2 hz hx2.2.1 b_2z
  have hbb'' : b = b'' := singleton_injective (hBB2.symm.trans hBB2')
  subst hbb''
  have hb1 : b ∈ H.BB x1 := by rw [hBB1]; exact mem_singleton_self _
  have hbz : b ∈ H.BB z := by rw [hBBz]; exact mem_singleton_self _
  have hbB : b ∈ H.B := (mem_nb.1 hb1).1
  exact H.cyc H.Bl
    (L1F.nd5 (H.neOB (H.GA2_O hx1A) hbB).symm (H.neOB (H.GA2_O hyA) hbB).symm
      (H.neOB (H.GA2_O hx2A) hbB).symm (H.neOB (H.GA2_O hzA) hbB).symm
      hx1.2.1 hx2.1.symm hx1.1 hx2.2.2.1.symm hyz hx2.2.1)
    ((mem_nb.1 hb1).2.symm) b_1y b_2y.symm b_2z (mem_nb.1 hbz).2

theorem XB_no_blue_P4 {v1 v2 v3 v4 : Fin 17}
    (h1 : v1 ∈ H.GA' ∩ H.UB) (h2 : v2 ∈ H.GA' ∩ H.UB)
    (h3 : v3 ∈ H.GA' ∩ H.UB) (h4 : v4 ∈ H.GA' ∩ H.UB)
    (n13 : v1 ≠ v3) (n14 : v1 ≠ v4) (n24 : v2 ≠ v4)
    (e12 : (c H.Bl).Adj v1 v2) (e23 : (c H.Bl).Adj v2 v3) (e34 : (c H.Bl).Adj v3 v4) : False := by
  obtain ⟨b, hb1, hb2, _, _⟩ := H.XB_blue_RB_nonempty h1 h2 e12.ne e12
  obtain ⟨b', hb2', hb3, _, _⟩ := H.XB_blue_RB_nonempty h2 h3 e23.ne e23
  obtain ⟨b'', hb3', hb4, _, _⟩ := H.XB_blue_RB_nonempty h3 h4 e34.ne e34
  have h1' : b = b' := singleton_injective (hb2.symm.trans hb2'); subst h1'
  have h2' : b = b'' := singleton_injective (hb3.symm.trans hb3'); subst h2'
  have m1 : b ∈ H.BB v1 := by rw [hb1]; exact mem_singleton_self _
  have m4 : b ∈ H.BB v4 := by rw [hb4]; exact mem_singleton_self _
  have hbB := (mem_nb.1 m1).1
  have o1 := H.GA2_O (mem_sdiff.1 (mem_inter.1 h1).1).1
  have o2 := H.GA2_O (mem_sdiff.1 (mem_inter.1 h2).1).1
  have o3 := H.GA2_O (mem_sdiff.1 (mem_inter.1 h3).1).1
  have o4 := H.GA2_O (mem_sdiff.1 (mem_inter.1 h4).1).1
  exact H.cyc H.Bl
    (L1F.nd5 (H.neOB o1 hbB).symm (H.neOB o2 hbB).symm (H.neOB o3 hbB).symm (H.neOB o4 hbB).symm
      e12.ne n13 n14 e23.ne n24 e34.ne)
    ((mem_nb.1 m1).2.symm) e12 e23 e34 (mem_nb.1 m4).2

theorem no_red_P4_shared_RB {v1 v2 v3 v4 b : Fin 17}
    (o1 : v1 ∈ H.O) (o2 : v2 ∈ H.O) (o3 : v3 ∈ H.O) (o4 : v4 ∈ H.O)
    (n13 : v1 ≠ v3) (n14 : v1 ≠ v4) (n24 : v2 ≠ v4)
    (e12 : (c H.R).Adj v1 v2) (e23 : (c H.R).Adj v2 v3) (e34 : (c H.R).Adj v3 v4)
    (hb1 : b ∈ H.RB v1) (hb4 : b ∈ H.RB v4) : False := by
  have hbB := (mem_nb.1 hb1).1
  exact H.cyc H.R
    (L1F.nd5 (H.neOB o1 hbB).symm (H.neOB o2 hbB).symm (H.neOB o3 hbB).symm (H.neOB o4 hbB).symm
      e12.ne n13 n14 e23.ne n24 e34.ne)
    ((mem_nb.1 hb1).2.symm) e12 e23 e34 (mem_nb.1 hb4).2

theorem no_disj_blue_XB {u v w z : Fin 17}
    (hu : u ∈ H.GA' ∩ H.UB) (hv : v ∈ H.GA' ∩ H.UB)
    (hw : w ∈ H.GA' ∩ H.UB) (hz : z ∈ H.GA' ∩ H.UB)
    (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    (euv : (c H.Bl).Adj u v) (ewz : (c H.Bl).Adj w z) : False := by
  have h4 : 4 ≤ (H.GA' ∩ H.UB).card := by
    have hsub : ({u, v, w, z} : Finset (Fin 17)) ⊆ H.GA' ∩ H.UB := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [huv, huw, huz]),
        card_insert_of_notMem (by simp [hvw, hvz]),
        card_insert_of_notMem (by simp [hwz]), card_singleton] at hc
    exact hc
  have hruw : (c H.R).Adj u w := H.isR huw
    (fun e => H.XB_no_blue_P4 hv hu hw hz hvw hvz huz euv.symm e ewz)
    (fun e => H.XB_no_green_of_ge4 h4 hu hw e)
  have hruz : (c H.R).Adj u z := H.isR huz
    (fun e => H.XB_no_blue_P4 hv hu hz hw hvz hvw huw euv.symm e ewz.symm)
    (fun e => H.XB_no_green_of_ge4 h4 hu hz e)
  have hrvw : (c H.R).Adj v w := H.isR hvw
    (fun e => H.XB_no_blue_P4 hu hv hw hz huw huz hvz euv e ewz)
    (fun e => H.XB_no_green_of_ge4 h4 hv hw e)
  obtain ⟨_, _, _, ⟨ru, hru⟩, ⟨rv, hrv⟩⟩ := H.XB_blue_RB_nonempty hu hv huv euv
  obtain ⟨_, _, _, ⟨rw', hrw⟩, ⟨rz, hrz⟩⟩ := H.XB_blue_RB_nonempty hw hz hwz ewz
  have ou := H.GA2_O (mem_sdiff.1 (mem_inter.1 hu).1).1
  have ov := H.GA2_O (mem_sdiff.1 (mem_inter.1 hv).1).1
  have ow := H.GA2_O (mem_sdiff.1 (mem_inter.1 hw).1).1
  have oz := H.GA2_O (mem_sdiff.1 (mem_inter.1 hz).1).1
  have h1 := H.R1B ou ow huw hruw hru hrw
  have h2 := H.R1B ov ow hvw hrvw hrv hrw
  have h3 := H.R1B ou oz huz hruz hru hrz
  subst h1; subst h2; subst h3
  exact H.no_red_P4_shared_RB oz ou ow ov hwz.symm hvz.symm huv hruz.symm hruw hrvw.symm hrz hrv

theorem card_GA'_UB_le4 : (H.GA' ∩ H.UB).card ≤ 4 := by
  by_contra h
  have h5 : 5 ≤ (H.GA' ∩ H.UB).card := by omega
  have h4 : 4 ≤ (H.GA' ∩ H.UB).card := by omega
  have hsubO : H.GA' ∩ H.UB ⊆ H.O := fun x hx => H.GA2_O (mem_sdiff.1 (mem_inter.1 hx).1).1
  have hnoBA : ∀ x ∈ H.GA' ∩ H.UB, H.BA x = ∅ := by
    intro x hx; by_contra hne
    exact (Finset.disjoint_left.1 H.disj_UA_UB
      (mem_filter.2 ⟨hsubO hx, nonempty_iff_ne_empty.2 hne⟩)) (mem_inter.1 hx).2
  have hexB : ∃ u ∈ H.GA' ∩ H.UB, ∃ v ∈ H.GA' ∩ H.UB, (c H.Bl).Adj u v := by
    by_contra hno; push Not at hno
    have := H.alphaB_TA hsubO hnoBA hno; omega
  obtain ⟨u, hu, v, hv, euv⟩ := hexB
  have huv := euv.ne
  have c1 := pred_card_le_card_erase (s := H.GA' ∩ H.UB) (a := u)
  have c2 := pred_card_le_card_erase (s := (H.GA' ∩ H.UB).erase u) (a := v)
  obtain ⟨w1, hw1⟩ := card_pos.1 (show 0 < (((H.GA' ∩ H.UB).erase u).erase v).card by omega)
  have c3 := pred_card_le_card_erase (s := ((H.GA' ∩ H.UB).erase u).erase v) (a := w1)
  obtain ⟨w2, hw2⟩ := card_pos.1 (show 0 < ((((H.GA' ∩ H.UB).erase u).erase v).erase w1).card by omega)
  have c4 := pred_card_le_card_erase (s := (((H.GA' ∩ H.UB).erase u).erase v).erase w1) (a := w2)
  obtain ⟨w3, hw3⟩ := card_pos.1 (show 0 < (((((H.GA' ∩ H.UB).erase u).erase v).erase w1).erase w2).card by omega)
  simp only [mem_erase] at hw1 hw2 hw3
  have m1 := hw1.2.2; have m2 := hw2.2.2.2; have m3 := hw3.2.2.2.2
  have nu1 := hw1.2.1.symm; have nv1 := hw1.1.symm
  have nu2 := hw2.2.2.1.symm; have nv2 := hw2.2.1.symm; have n12 := hw2.1.symm
  have nu3 := hw3.2.2.2.1.symm; have nv3 := hw3.2.2.1.symm; have n13 := hw3.2.1.symm; have n23 := hw3.1.symm
  have ng : ∀ x ∈ H.GA' ∩ H.UB, ∀ y ∈ H.GA' ∩ H.UB, ¬ (c H.G).Adj x y :=
    fun x hx y hy e => H.XB_no_green_of_ge4 h4 hx hy e
  have r12 : (c H.R).Adj w1 w2 := H.isR n12
    (fun e => H.no_disj_blue_XB hu hv m1 m2 huv nu1 nu2 nv1 nv2 n12 euv e) (ng w1 m1 w2 m2)
  have r13 : (c H.R).Adj w1 w3 := H.isR n13
    (fun e => H.no_disj_blue_XB hu hv m1 m3 huv nu1 nu3 nv1 nv3 n13 euv e) (ng w1 m1 w3 m3)
  have r23 : (c H.R).Adj w2 w3 := H.isR n23
    (fun e => H.no_disj_blue_XB hu hv m2 m3 huv nu2 nu3 nv2 nv3 n23 euv e) (ng w2 m2 w3 m3)
  obtain ⟨_, _, _, ⟨ru, hru⟩, ⟨rv, hrv⟩⟩ := H.XB_blue_RB_nonempty hu hv huv euv
  have star_kill : ∀ u0 v0 a1 a2 a3 : Fin 17,
      u0 ∈ H.GA' ∩ H.UB → v0 ∈ H.GA' ∩ H.UB →
      a1 ∈ H.GA' ∩ H.UB → a2 ∈ H.GA' ∩ H.UB → a3 ∈ H.GA' ∩ H.UB →
      u0 ≠ v0 → u0 ≠ a1 → u0 ≠ a2 → u0 ≠ a3 → v0 ≠ a1 → v0 ≠ a2 → v0 ≠ a3 →
      a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
      (c H.Bl).Adj u0 v0 →
      (c H.R).Adj v0 a1 → (c H.R).Adj v0 a2 → (c H.R).Adj v0 a3 →
      (c H.R).Adj a1 a2 → (c H.R).Adj a1 a3 → (c H.R).Adj a2 a3 → False := by
    intro u0 v0 a1 a2 a3 hu0 hv0 ha1 ha2 ha3 h0 h01 h02 h03 h11 h12 h13 h21 h22 h23
      eb0 rv1 rv2 rv3 ra12 ra13 ra23
    obtain ⟨_, _, _, ⟨ru0, hru0⟩, ⟨rv0, hrv0⟩⟩ := H.XB_blue_RB_nonempty hu0 hv0 h0 eb0
    by_cases eb1 : (c H.Bl).Adj u0 a1
    · obtain ⟨_, _, _, _, ⟨ra1, hra1⟩⟩ := H.XB_blue_RB_nonempty hu0 ha1 h01 eb1
      have hrv1 := H.R1B (hsubO hv0) (hsubO ha1) h11 rv1 hrv0 hra1
      subst hrv1
      exact H.no_red_P4_shared_RB (hsubO hv0) (hsubO ha2) (hsubO ha3) (hsubO ha1)
        h13 h11 h21.symm rv2 ra23 ra13.symm hrv0 hra1
    · have ru1 : (c H.R).Adj u0 a1 := H.isR h01 eb1 (ng u0 hu0 a1 ha1)
      by_cases eb2 : (c H.Bl).Adj u0 a2
      · obtain ⟨_, _, _, _, ⟨ra2, hra2⟩⟩ := H.XB_blue_RB_nonempty hu0 ha2 h02 eb2
        have hrv2 := H.R1B (hsubO hv0) (hsubO ha2) h12 rv2 hrv0 hra2
        subst hrv2
        exact H.no_red_P4_shared_RB (hsubO hv0) (hsubO ha1) (hsubO ha3) (hsubO ha2)
          h13 h12 h21 rv1 ra13 ra23.symm hrv0 hra2
      · have ru2 : (c H.R).Adj u0 a2 := H.isR h02 eb2 (ng u0 hu0 a2 ha2)
        have hruv := H.REB (hsubO hu0) (hsubO ha1) (hsubO hv0) h01 h11.symm h0 ru1 rv1.symm hru0 hrv0
        subst hruv
        exact H.no_red_P4_shared_RB (hsubO hu0) (hsubO ha1) (hsubO ha2) (hsubO hv0)
          h02 h0 h11.symm ru1 ra12 rv2.symm hru0 hrv0
  by_cases bv1 : (c H.Bl).Adj v w1
  ·
    have hnu2 : ¬ (c H.Bl).Adj u w2 := fun e => H.no_disj_blue_XB hu m2 hv m1 nu2 huv nu1 nv2.symm n12.symm nv1 e bv1
    have hnu3 : ¬ (c H.Bl).Adj u w3 := fun e => H.no_disj_blue_XB hu m3 hv m1 nu3 huv nu1 nv3.symm n13.symm nv1 e bv1
    by_cases bu1 : (c H.Bl).Adj u w1
    ·
      have rv2 : (c H.R).Adj v w2 := H.isR nv2
        (fun e => H.no_disj_blue_XB hu m1 hv m2 nu1 huv nu2 nv1.symm n12 nv2 bu1 e) (ng v hv w2 m2)
      have ru3 : (c H.R).Adj u w3 := H.isR nu3 hnu3 (ng u hu w3 m3)
      have ru2 : (c H.R).Adj u w2 := H.isR nu2 hnu2 (ng u hu w2 m2)
      have hruv := H.REB (hsubO hu) (hsubO m2) (hsubO hv) nu2 nv2.symm huv ru2 rv2.symm hru hrv
      subst hruv
      exact H.no_red_P4_shared_RB (hsubO hu) (hsubO m3) (hsubO m2) (hsubO hv)
        nu2 huv nv3.symm ru3 r23.symm rv2.symm hru hrv
    ·
      exact star_kill v u w1 w2 w3 hv hu m1 m2 m3 huv.symm nv1 nv2 nv3 nu1 nu2 nu3 n12 n13 n23
        euv.symm (H.isR nu1 bu1 (ng u hu w1 m1)) (H.isR nu2 hnu2 (ng u hu w2 m2))
        (H.isR nu3 hnu3 (ng u hu w3 m3)) r12 r13 r23
  · by_cases bv2 : (c H.Bl).Adj v w2
    · have hnu1 : ¬ (c H.Bl).Adj u w1 := fun e => H.no_disj_blue_XB hu m1 hv m2 nu1 huv nu2 nv1.symm n12 nv2 e bv2
      have hnu3 : ¬ (c H.Bl).Adj u w3 := fun e => H.no_disj_blue_XB hu m3 hv m2 nu3 huv nu2 nv3.symm n23.symm nv2 e bv2
      by_cases bu2 : (c H.Bl).Adj u w2
      · have rv1 : (c H.R).Adj v w1 := H.isR nv1 bv1 (ng v hv w1 m1)
        have ru1 : (c H.R).Adj u w1 := H.isR nu1 hnu1 (ng u hu w1 m1)
        have ru3 : (c H.R).Adj u w3 := H.isR nu3 hnu3 (ng u hu w3 m3)
        have hruv := H.REB (hsubO hu) (hsubO m1) (hsubO hv) nu1 nv1.symm huv ru1 rv1.symm hru hrv
        subst hruv
        exact H.no_red_P4_shared_RB (hsubO hu) (hsubO m3) (hsubO m1) (hsubO hv)
          nu1 huv nv3.symm ru3 r13.symm rv1.symm hru hrv
      · exact star_kill v u w1 w2 w3 hv hu m1 m2 m3 huv.symm nv1 nv2 nv3 nu1 nu2 nu3 n12 n13 n23
          euv.symm (H.isR nu1 hnu1 (ng u hu w1 m1)) (H.isR nu2 bu2 (ng u hu w2 m2))
          (H.isR nu3 hnu3 (ng u hu w3 m3)) r12 r13 r23
    · by_cases bv3 : (c H.Bl).Adj v w3
      · have hnu1 : ¬ (c H.Bl).Adj u w1 := fun e => H.no_disj_blue_XB hu m1 hv m3 nu1 huv nu3 nv1.symm n13 nv3 e bv3
        have hnu2 : ¬ (c H.Bl).Adj u w2 := fun e => H.no_disj_blue_XB hu m2 hv m3 nu2 huv nu3 nv2.symm n23 nv3 e bv3
        by_cases bu3 : (c H.Bl).Adj u w3
        · have rv1 : (c H.R).Adj v w1 := H.isR nv1 bv1 (ng v hv w1 m1)
          have ru1 : (c H.R).Adj u w1 := H.isR nu1 hnu1 (ng u hu w1 m1)
          have ru2 : (c H.R).Adj u w2 := H.isR nu2 hnu2 (ng u hu w2 m2)
          have hruv := H.REB (hsubO hu) (hsubO m1) (hsubO hv) nu1 nv1.symm huv ru1 rv1.symm hru hrv
          subst hruv
          exact H.no_red_P4_shared_RB (hsubO hu) (hsubO m2) (hsubO m1) (hsubO hv)
            nu1 huv nv2.symm ru2 r12.symm rv1.symm hru hrv
        · exact star_kill v u w1 w2 w3 hv hu m1 m2 m3 huv.symm nv1 nv2 nv3 nu1 nu2 nu3 n12 n13 n23
            euv.symm (H.isR nu1 hnu1 (ng u hu w1 m1)) (H.isR nu2 hnu2 (ng u hu w2 m2))
            (H.isR nu3 bu3 (ng u hu w3 m3)) r12 r13 r23
      ·
        exact star_kill u v w1 w2 w3 hu hv m1 m2 m3 huv nu1 nu2 nu3 nv1 nv2 nv3 n12 n13 n23
          euv (H.isR nv1 bv1 (ng v hv w1 m1)) (H.isR nv2 bv2 (ng v hv w2 m2))
          (H.isR nv3 bv3 (ng v hv w3 m3)) r12 r13 r23
omit [∀ q, DecidableRel (c q).Adj] in

theorem no_ext_red2_K4 {v1 v2 v3 v4 u : Fin 17}
    (n12 : v1 ≠ v2) (n13 : v1 ≠ v3) (n14 : v1 ≠ v4) (n23 : v2 ≠ v3) (n24 : v2 ≠ v4) (n34 : v3 ≠ v4)
    (nu1 : u ≠ v1) (nu2 : u ≠ v2) (nu3 : u ≠ v3) (nu4 : u ≠ v4)
    (r13 : (c H.R).Adj v1 v3) (r34 : (c H.R).Adj v3 v4) (r42 : (c H.R).Adj v4 v2)
    (ru1 : (c H.R).Adj u v1) (ru2 : (c H.R).Adj u v2) : False :=
  H.cyc H.R
    (L1F.nd5 nu1 nu3 nu4 nu2 n13 n14 n12 n34 n23.symm n24.symm)
    ru1 r13 r34 r42 ru2.symm
omit [∀ q, DecidableRel (c q).Adj] in

theorem no_ext_blue2_K4 {v1 v2 v3 v4 u : Fin 17}
    (n12 : v1 ≠ v2) (n13 : v1 ≠ v3) (n14 : v1 ≠ v4) (n23 : v2 ≠ v3) (n24 : v2 ≠ v4) (n34 : v3 ≠ v4)
    (nu1 : u ≠ v1) (nu2 : u ≠ v2) (nu3 : u ≠ v3) (nu4 : u ≠ v4)
    (b13 : (c H.Bl).Adj v1 v3) (b34 : (c H.Bl).Adj v3 v4) (b42 : (c H.Bl).Adj v4 v2)
    (bu1 : (c H.Bl).Adj u v1) (bu2 : (c H.Bl).Adj u v2) : False :=
  H.cyc H.Bl
    (L1F.nd5 nu1 nu3 nu4 nu2 n13 n14 n12 n34 n23.symm n24.symm)
    bu1 b13 b34 b42 bu2.symm

theorem not_XR4_XB1 (h4 : 4 ≤ (H.GA' \ H.UB).card) (h1 : 1 ≤ (H.GA' ∩ H.UB).card) : False := by
  have h3 : 3 ≤ (H.GA' \ H.UB).card := by omega
  obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < (H.GA' ∩ H.UB).card)
  obtain ⟨u1, hu1⟩ := card_pos.1 (by omega : 0 < (H.GA' \ H.UB).card)
  have c1 := pred_card_le_card_erase (s := H.GA' \ H.UB) (a := u1)
  obtain ⟨u2, hu2⟩ := card_pos.1 (show 0 < ((H.GA' \ H.UB).erase u1).card by omega)
  have c2 := pred_card_le_card_erase (s := (H.GA' \ H.UB).erase u1) (a := u2)
  obtain ⟨u3, hu3⟩ := card_pos.1 (show 0 < (((H.GA' \ H.UB).erase u1).erase u2).card by omega)
  have c3 := pred_card_le_card_erase (s := ((H.GA' \ H.UB).erase u1).erase u2) (a := u3)
  obtain ⟨u4, hu4⟩ := card_pos.1 (show 0 < ((((H.GA' \ H.UB).erase u1).erase u2).erase u3).card by omega)
  simp only [mem_erase] at hu2 hu3 hu4
  have m1 := hu1; have m2 := hu2.2; have m3 := hu3.2.2; have m4 := hu4.2.2.2
  have n12 := hu2.1.symm; have n13 := hu3.2.1.symm; have n23 := hu3.1.symm
  have n14 := hu4.2.2.1.symm; have n24 := hu4.2.1.symm; have n34 := hu4.1.symm
  have hvA := (mem_sdiff.1 (mem_inter.1 hv).1).1
  have hvO := H.GA2_O hvA
  have hne : ∀ u ∈ H.GA' \ H.UB, v ≠ u := fun u hu h => (mem_sdiff.1 hu).2 (h ▸ (mem_inter.1 hv).2)
  have hred_le1 : ∀ x ∈ H.GA' \ H.UB, ∀ y ∈ H.GA' \ H.UB,
      (c H.R).Adj v x → (c H.R).Adj v y → x = y := by
    intro x hx y hy ex ey
    by_contra hxy
    have hxH := H.GA'_not_UB_sub_HB hx; have hyH := H.GA'_not_UB_sub_HB hy
    have hR := H.R2B (mem_filter.1 hxH).1 (mem_filter.1 hyH).1 hxy (mem_filter.1 hxH).2 (mem_filter.1 hyH).2
    obtain ⟨b1, hb1⟩ := card_pos.1 (by omega : 0 < (H.RB x).card)
    have hcb := pred_card_le_card_erase (s := H.RB x) (a := b1)
    obtain ⟨b2, hb2⟩ := card_pos.1 (show 0 < ((H.RB x).erase b1).card by omega)
    rw [mem_erase] at hb2
    exact hb2.1.symm (H.REB (mem_filter.1 hxH).1 hvO (mem_filter.1 hyH).1
      (hne x hx).symm (hne y hy) hxy ex.symm ey hb1 (hR.1 ▸ hb2.2))
  have hgr_le1 : ∀ x ∈ H.GA' \ H.UB, ∀ y ∈ H.GA' \ H.UB,
      (c H.G).Adj v x → (c H.G).Adj v y → x = y := fun x hx y hy ex ey =>
    H.GA2_deg_le1 hvA (mem_sdiff.1 (mem_sdiff.1 hx).1).1 (mem_sdiff.1 (mem_sdiff.1 hy).1).1 ex ey
  let U : Finset (Fin 17) := {u1, u2, u3, u4}
  let UB_v := U.filter (fun u => (c H.Bl).Adj v u)
  let UR_v := U.filter (fun u => (c H.R).Adj v u)
  let UG_v := U.filter (fun u => (c H.G).Adj v u)
  have hUsub : U ⊆ H.GA' \ H.UB := by
    intro x hx; simp only [U, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcU : U.card = 4 := by
    simp only [U]
    rw [card_insert_of_notMem (by simp [n12, n13, n14]),
        card_insert_of_notMem (by simp [n23, n24]),
        card_insert_of_notMem (by simp [n34]), card_singleton]
  have hcR : UR_v.card ≤ 1 := card_le_one.2 (fun x hx y hy =>
    hred_le1 x (hUsub (mem_filter.1 hx).1) y (hUsub (mem_filter.1 hy).1) (mem_filter.1 hx).2 (mem_filter.1 hy).2)
  have hcG : UG_v.card ≤ 1 := card_le_one.2 (fun x hx y hy =>
    hgr_le1 x (hUsub (mem_filter.1 hx).1) y (hUsub (mem_filter.1 hy).1) (mem_filter.1 hx).2 (mem_filter.1 hy).2)
  have hcov : U ⊆ UB_v ∪ UR_v ∪ UG_v := by
    intro x hx
    rcases H.cov _ _ (hne x (hUsub hx)) with er | eb | eg
    · exact mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_filter.2 ⟨hx, er⟩))))
    · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_filter.2 ⟨hx, eb⟩))))
    · exact mem_union.2 (Or.inr (mem_filter.2 ⟨hx, eg⟩))
  have hcB : 2 ≤ UB_v.card := by
    have h1 := card_le_card hcov
    have h2 := card_union_le (UB_v ∪ UR_v) UG_v
    have h3 := card_union_le UB_v UR_v
    omega
  obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < UB_v.card)
  have cp := pred_card_le_card_erase (s := UB_v) (a := p)
  obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (UB_v.erase p).card by omega)
  rw [mem_erase] at hq
  have hpU := (mem_filter.1 hp).1; have hqU := (mem_filter.1 hq.2).1
  have hbp := (mem_filter.1 hp).2; have hbq := (mem_filter.1 hq.2).2
  have c_er1 := pred_card_le_card_erase (s := U) (a := p)
  have c_er2 := pred_card_le_card_erase (s := U.erase p) (a := q)
  obtain ⟨r, hr⟩ := card_pos.1 (show 0 < ((U.erase p).erase q).card by omega)
  have c_er3 := pred_card_le_card_erase (s := (U.erase p).erase q) (a := r)
  obtain ⟨s, hs⟩ := card_pos.1 (show 0 < (((U.erase p).erase q).erase r).card by omega)
  simp only [mem_erase] at hr hs
  exact H.no_ext_blue2_K4 hq.1.symm hr.2.1.symm hs.2.2.1.symm hr.1.symm hs.2.1.symm hs.1.symm
    (hne p (hUsub hpU)) (hne q (hUsub hqU)) (hne r (hUsub hr.2.2)) (hne s (hUsub hs.2.2.2))
    (H.XR_blue_clique h3 (hUsub hpU) (hUsub hr.2.2) hr.2.1.symm)
    (H.XR_blue_clique h3 (hUsub hr.2.2) (hUsub hs.2.2.2) hs.1.symm)
    (H.XR_blue_clique h3 (hUsub hs.2.2.2) (hUsub hqU) hs.2.1)
    hbp hbq

theorem not_XR3_XB2 (h3 : 3 ≤ (H.GA' \ H.UB).card) (h2 : 2 ≤ (H.GA' ∩ H.UB).card) : False := by
  obtain ⟨u1, hu1⟩ := card_pos.1 (by omega : 0 < (H.GA' \ H.UB).card)
  have cu1 := pred_card_le_card_erase (s := H.GA' \ H.UB) (a := u1)
  obtain ⟨u2, hu2⟩ := card_pos.1 (show 0 < ((H.GA' \ H.UB).erase u1).card by omega)
  have cu2 := pred_card_le_card_erase (s := (H.GA' \ H.UB).erase u1) (a := u2)
  obtain ⟨u3, hu3⟩ := card_pos.1 (show 0 < (((H.GA' \ H.UB).erase u1).erase u2).card by omega)
  simp only [mem_erase] at hu2 hu3
  have mu1 := hu1; have mu2 := hu2.2; have mu3 := hu3.2.2
  have nu12 := hu2.1.symm; have nu13 := hu3.2.1.symm; have nu23 := hu3.1.symm
  obtain ⟨v1, hv1⟩ := card_pos.1 (by omega : 0 < (H.GA' ∩ H.UB).card)
  have cv1 := pred_card_le_card_erase (s := H.GA' ∩ H.UB) (a := v1)
  obtain ⟨v2, hv2⟩ := card_pos.1 (show 0 < ((H.GA' ∩ H.UB).erase v1).card by omega)
  rw [mem_erase] at hv2
  have mv1 := hv1; have mv2 := hv2.2; have nv12 := hv2.1.symm
  have hne : ∀ u ∈ H.GA' \ H.UB, ∀ v ∈ H.GA' ∩ H.UB, v ≠ u :=
    fun u hu v hv h => (mem_sdiff.1 hu).2 (h ▸ (mem_inter.1 hv).2)
  have b12 := H.XR_blue_clique h3 mu1 mu2 nu12
  have b13 := H.XR_blue_clique h3 mu1 mu3 nu13
  have b23 := H.XR_blue_clique h3 mu2 mu3 nu23
  have hv1A := (mem_sdiff.1 (mem_inter.1 mv1).1).1
  have hv2A := (mem_sdiff.1 (mem_inter.1 mv2).1).1
  have hv1O := H.GA2_O hv1A; have hv2O := H.GA2_O hv2A
  have blue_C5_diff : ∀ a b d : Fin 17,
      a ∈ H.GA' \ H.UB → b ∈ H.GA' \ H.UB → d ∈ H.GA' \ H.UB →
      a ≠ b → a ≠ d → b ≠ d →
      (c H.Bl).Adj v1 a → (c H.Bl).Adj v1 b →
      (c H.Bl).Adj v2 a → (c H.Bl).Adj v2 d → False := by
    intro a b d ha hb hd hab had hbd e1a e1b e2a e2d
    exact H.cyc H.Bl
      (L1F.nd5 (hne a ha v1 mv1) nv12 (hne d hd v1 mv1) (hne b hb v1 mv1)
        (hne a ha v2 mv2).symm had hab (hne d hd v2 mv2) (hne b hb v2 mv2) hbd.symm)
      e1a e2a.symm e2d (H.XR_blue_clique h3 hd hb hbd.symm) e1b.symm
  have hred_le1 : ∀ v ∈ H.GA' ∩ H.UB, ∀ x ∈ H.GA' \ H.UB, ∀ y ∈ H.GA' \ H.UB,
      (c H.R).Adj v x → (c H.R).Adj v y → x = y := by
    intro v hv x hx y hy ex ey
    by_contra hxy
    have hxH := H.GA'_not_UB_sub_HB hx; have hyH := H.GA'_not_UB_sub_HB hy
    have hR := H.R2B (mem_filter.1 hxH).1 (mem_filter.1 hyH).1 hxy (mem_filter.1 hxH).2 (mem_filter.1 hyH).2
    obtain ⟨b1, hb1⟩ := card_pos.1 (by omega : 0 < (H.RB x).card)
    have hcb := pred_card_le_card_erase (s := H.RB x) (a := b1)
    obtain ⟨b2, hb2⟩ := card_pos.1 (show 0 < ((H.RB x).erase b1).card by omega)
    rw [mem_erase] at hb2
    exact hb2.1.symm (H.REB (mem_filter.1 hxH).1 (H.GA2_O (mem_sdiff.1 (mem_inter.1 hv).1).1)
      (mem_filter.1 hyH).1 (hne x hx v hv).symm (hne y hy v hv) hxy ex.symm ey hb1 (hR.1 ▸ hb2.2))
  rcases H.cov _ _ nv12 with er12 | eb12 | eg12
  ·
    have hred_same : ∀ x ∈ H.GA' \ H.UB, ∀ y ∈ H.GA' \ H.UB,
        (c H.R).Adj v1 x → (c H.R).Adj v2 y → x = y := by
      intro x hx y hy ex ey
      by_contra hxy
      have hxH := H.GA'_not_UB_sub_HB hx; have hyH := H.GA'_not_UB_sub_HB hy
      have hR := H.R2B (mem_filter.1 hxH).1 (mem_filter.1 hyH).1 hxy (mem_filter.1 hxH).2 (mem_filter.1 hyH).2
      obtain ⟨b, hb⟩ := card_pos.1 (by omega : 0 < (H.RB x).card)
      exact H.no_red_P4_shared_RB (mem_filter.1 hxH).1 hv1O hv2O (mem_filter.1 hyH).1
        (hne x hx v2 mv2).symm hxy (hne y hy v1 mv1) ex.symm er12 ey hb (hR.1 ▸ hb)
    have ex_two : ∃ ua ub uc : Fin 17,
        ua ∈ H.GA' \ H.UB ∧ ub ∈ H.GA' \ H.UB ∧ uc ∈ H.GA' \ H.UB ∧
        ua ≠ ub ∧ ua ≠ uc ∧ ub ≠ uc ∧
        ¬ (c H.R).Adj v1 ua ∧ ¬ (c H.R).Adj v1 ub ∧
        ¬ (c H.R).Adj v2 ua ∧ ¬ (c H.R).Adj v2 ub := by
      by_cases r11 : (c H.R).Adj v1 u1 ∨ (c H.R).Adj v2 u1
      · refine ⟨u2, u3, u1, mu2, mu3, mu1, nu23, nu12.symm, nu13.symm, ?_, ?_, ?_, ?_⟩
        · intro h; rcases r11 with h1 | h2
          · exact nu12 (hred_le1 v1 mv1 u1 mu1 u2 mu2 h1 h)
          · exact nu12 (hred_same u2 mu2 u1 mu1 h h2).symm
        · intro h; rcases r11 with h1 | h2
          · exact nu13 (hred_le1 v1 mv1 u1 mu1 u3 mu3 h1 h)
          · exact nu13 (hred_same u3 mu3 u1 mu1 h h2).symm
        · intro h; rcases r11 with h1 | h2
          · exact nu12 (hred_same u1 mu1 u2 mu2 h1 h)
          · exact nu12 (hred_le1 v2 mv2 u1 mu1 u2 mu2 h2 h)
        · intro h; rcases r11 with h1 | h2
          · exact nu13 (hred_same u1 mu1 u3 mu3 h1 h)
          · exact nu13 (hred_le1 v2 mv2 u1 mu1 u3 mu3 h2 h)
      · push Not at r11
        by_cases r12 : (c H.R).Adj v1 u2 ∨ (c H.R).Adj v2 u2
        · refine ⟨u1, u3, u2, mu1, mu3, mu2, nu13, nu12, nu23.symm, r11.1, ?_, r11.2, ?_⟩
          · intro h; rcases r12 with h1 | h2
            · exact nu23 (hred_le1 v1 mv1 u2 mu2 u3 mu3 h1 h)
            · exact nu23 (hred_same u3 mu3 u2 mu2 h h2).symm
          · intro h; rcases r12 with h1 | h2
            · exact nu23 (hred_same u2 mu2 u3 mu3 h1 h)
            · exact nu23 (hred_le1 v2 mv2 u2 mu2 u3 mu3 h2 h)
        · push Not at r12
          exact ⟨u1, u2, u3, mu1, mu2, mu3, nu12, nu13, nu23, r11.1, r12.1, r11.2, r12.2⟩
    obtain ⟨ua, ub, uc, mua, mub, muc, nab, nac, nbc, nr1a, nr1b, nr2a, nr2b⟩ := ex_two
    have huaA := (mem_sdiff.1 (mem_sdiff.1 mua).1).1
    have hubA := (mem_sdiff.1 (mem_sdiff.1 mub).1).1
    have hucA := (mem_sdiff.1 (mem_sdiff.1 muc).1).1
    have kill_both_blue : (c H.Bl).Adj v1 ua → (c H.Bl).Adj v1 ub →
        (c H.Bl).Adj v2 ua → (c H.Bl).Adj v2 ub → False := by
      intro b1a b1b b2a b2b
      have nb1c : ¬ (c H.Bl).Adj v1 uc := fun e => blue_C5_diff ua uc ub mua muc mub nac nab nbc.symm b1a e b2a b2b
      have nb2c : ¬ (c H.Bl).Adj v2 uc := fun e => blue_C5_diff ua ub uc mua mub muc nab nac nbc b1a b1b b2a e
      have no_rg : ∀ p q : Fin 17, p ∈ H.GA' ∩ H.UB → q ∈ H.GA' ∩ H.UB → p ≠ q →
          (c H.R).Adj p q → (c H.R).Adj p uc → (c H.G).Adj q uc → False := by
        intro p q hp hq hpq erpq erp egq
        have hpA := (mem_sdiff.1 (mem_inter.1 hp).1).1
        have hqA := (mem_sdiff.1 (mem_inter.1 hq).1).1
        have hge := H.gEdge_GA hqA hucA hpA (hne uc muc q hq) hpq.symm (hne uc muc p hp).symm egq
        obtain ⟨aq, haqA, haqG, hGAq⟩ := H.GA_eq_erase hge.1
        obtain ⟨ap, hapA, hapG, hGAp⟩ := H.GA_eq_erase hge.2.2.1
        have hne_a : ap ≠ aq := fun h => hge.2.2.2 (by rw [hGAp, hGAq, h])
        have hrap := H.mem_RA_of_not_UA (H.GA2_O hpA) hapA hapG
          (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hp).2)
        have hraq := H.mem_RA_of_not_UA (H.GA2_O hqA) haqA haqG
          (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hq).2)
        exact hne_a (H.R1A (H.GA2_O hpA) (H.GA2_O hqA) hpq erpq hrap hraq)
      have hr1c : (c H.R).Adj v1 uc := H.isR (hne uc muc v1 mv1) nb1c (fun eg1 =>
        have hng2 : ¬ (c H.G).Adj v2 uc := fun eg2 => nv12 (H.GA2_deg_le1 hucA hv1A hv2A eg1.symm eg2.symm)
        no_rg v2 v1 mv2 mv1 nv12.symm er12.symm (H.isR (hne uc muc v2 mv2) nb2c hng2) eg1)
      have hr2c : (c H.R).Adj v2 uc := H.isR (hne uc muc v2 mv2) nb2c (fun eg2 =>
        no_rg v1 v2 mv1 mv2 nv12 er12 hr1c eg2)
      have hucH := H.GA'_not_UB_sub_HB muc
      have hRB_empty : ∀ v ∈ H.GA' ∩ H.UB, (c H.R).Adj v uc → H.RB v = ∅ := by
        intro v hv erv
        ext b; simp only [notMem_empty, iff_false]; intro hb
        obtain ⟨b1, hb1⟩ := card_pos.1 (show 0 < (H.RB uc).card by have := (mem_filter.1 hucH).2; omega)
        have hcb := pred_card_le_card_erase (s := H.RB uc) (a := b1)
        obtain ⟨b2, hb2⟩ := card_pos.1 (show 0 < ((H.RB uc).erase b1).card by have := (mem_filter.1 hucH).2; omega)
        rw [mem_erase] at hb2
        have h1 := H.R1B (H.GA2_O (mem_sdiff.1 (mem_inter.1 hv).1).1) (mem_filter.1 hucH).1 (hne uc muc v hv) erv hb hb1
        have h2 := H.R1B (H.GA2_O (mem_sdiff.1 (mem_inter.1 hv).1).1) (mem_filter.1 hucH).1 (hne uc muc v hv) erv hb hb2.2
        exact hb2.1 (h2.symm.trans h1)
      have hBB2 : ∀ v ∈ H.GA' ∩ H.UB, (c H.R).Adj v uc → 2 ≤ (H.BB v).card := by
        intro v hv erv
        have hvO := H.GA2_O (mem_sdiff.1 (mem_inter.1 hv).1).1
        have hgb : (H.GB v).card ≤ 1 := by
          by_contra h; exact (mem_sdiff.1 (mem_inter.1 hv).1).2 (mem_filter.2 ⟨hvO, by omega⟩)
        have s := H.sumB hvO; rw [hRB_empty v hv erv, card_empty] at s; omega
      have hBB1 := hBB2 v1 mv1 hr1c; have hBB2' := hBB2 v2 mv2 hr2c
      have hint : (H.BB v1 ∩ H.BB v2).Nonempty := by
        have h1 := card_union_add_card_inter (H.BB v1) (H.BB v2)
        have h2 : (H.BB v1 ∪ H.BB v2).card ≤ 3 := H.cB ▸ card_le_card (union_subset (nb_sub _ _ _ _) (nb_sub _ _ _ _))
        exact card_pos.1 (by omega)
      obtain ⟨b, hb⟩ := hint; rw [mem_inter] at hb
      have hbB := (mem_nb.1 hb.1).1
      exact H.cyc H.Bl
        (L1F.nd5 (H.neOB hv1O hbB).symm (H.neOB (H.GA2_O huaA) hbB).symm
          (H.neOB (H.GA2_O hubA) hbB).symm (H.neOB hv2O hbB).symm
          (hne ua mua v1 mv1) (hne ub mub v1 mv1) nv12 nab (hne ua mua v2 mv2).symm (hne ub mub v2 mv2).symm)
        ((mem_nb.1 hb.1).2.symm) b1a (H.XR_blue_clique h3 mua mub nab) b2b.symm (mem_nb.1 hb.2).2
    have no_green_v : ∀ p q : Fin 17, ∀ u : Fin 17,
        p ∈ H.GA' ∩ H.UB → q ∈ H.GA' ∩ H.UB → u ∈ H.GA' \ H.UB →
        p ≠ q → (c H.R).Adj p q → (c H.G).Adj p u → False := by
      intro p q u hp hq hu hpq erpq egpu
      have hpA := (mem_sdiff.1 (mem_inter.1 hp).1).1
      have hqA := (mem_sdiff.1 (mem_inter.1 hq).1).1
      have huA := (mem_sdiff.1 (mem_sdiff.1 hu).1).1
      have hge := H.gEdge_GA hpA huA hqA (hne u hu p hp) hpq (hne u hu q hq).symm egpu
      obtain ⟨ap, hapA, hapG, hGAp⟩ := H.GA_eq_erase hge.1
      obtain ⟨aq, haqA, haqG, hGAq⟩ := H.GA_eq_erase hge.2.2.1
      have hne_a : aq ≠ ap := fun h => hge.2.2.2 (by rw [hGAq, hGAp, h])
      have hrap := H.mem_RA_of_not_UA (H.GA2_O hpA) hapA hapG
        (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hp).2)
      have hraq := H.mem_RA_of_not_UA (H.GA2_O hqA) haqA haqG
        (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hq).2)
      exact hne_a.symm (H.R1A (H.GA2_O hpA) (H.GA2_O hqA) hpq erpq hrap hraq)
    exact kill_both_blue
      (H.isBl (hne ua mua v1 mv1) nr1a (no_green_v v1 v2 ua mv1 mv2 mua nv12 er12))
      (H.isBl (hne ub mub v1 mv1) nr1b (no_green_v v1 v2 ub mv1 mv2 mub nv12 er12))
      (H.isBl (hne ua mua v2 mv2) nr2a (no_green_v v2 v1 ua mv2 mv1 mua nv12.symm er12.symm))
      (H.isBl (hne ub mub v2 mv2) nr2b (no_green_v v2 v1 ub mv2 mv1 mub nv12.symm er12.symm))
  ·
    obtain ⟨_, _, _, ⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := H.XB_blue_RB_nonempty mv1 mv2 nv12 eb12
    have hnr : ∀ v ∈ H.GA' ∩ H.UB, (H.RB v).Nonempty → ∀ u ∈ H.GA' \ H.UB, ¬ (c H.R).Adj v u := by
      intro v hv ⟨rv, hrv⟩ u hu er
      have huH := H.GA'_not_UB_sub_HB hu
      obtain ⟨b1, hb1⟩ := card_pos.1 (show 0 < (H.RB u).card by have := (mem_filter.1 huH).2; omega)
      have hcb := pred_card_le_card_erase (s := H.RB u) (a := b1)
      obtain ⟨b2, hb2⟩ := card_pos.1 (show 0 < ((H.RB u).erase b1).card by have := (mem_filter.1 huH).2; omega)
      rw [mem_erase] at hb2
      have hvO := H.GA2_O (mem_sdiff.1 (mem_inter.1 hv).1).1
      have h1 := H.R1B hvO (mem_filter.1 huH).1 (hne u hu v hv) er hrv hb1
      have h2 := H.R1B hvO (mem_filter.1 huH).1 (hne u hu v hv) er hrv hb2.2
      exact hb2.1 (h2.symm.trans h1)
    have kill_b12 : ∀ a b d : Fin 17,
        a ∈ H.GA' \ H.UB → b ∈ H.GA' \ H.UB → d ∈ H.GA' \ H.UB →
        a ≠ b → a ≠ d → b ≠ d →
        (c H.Bl).Adj v1 a → (c H.Bl).Adj v2 d → False := by
      intro a b d ha hb hd hab had hbd e1a e2d
      exact H.cyc H.Bl
        (L1F.nd5 nv12 (hne d hd v1 mv1) (hne b hb v1 mv1) (hne a ha v1 mv1)
          (hne d hd v2 mv2) (hne b hb v2 mv2) (hne a ha v2 mv2) hbd.symm had.symm hab.symm)
        eb12 e2d (H.XR_blue_clique h3 hd hb hbd.symm) (H.XR_blue_clique h3 hb ha hab.symm) e1a.symm
    by_cases g11 : (c H.G).Adj v1 u1
    · have b12' : (c H.Bl).Adj v1 u2 := H.isBl (hne u2 mu2 v1 mv1) (hnr v1 mv1 ⟨r1, hr1⟩ u2 mu2)
        (fun e => nu12 (H.GA2_deg_le1 hv1A (mem_sdiff.1 (mem_sdiff.1 mu1).1).1 (mem_sdiff.1 (mem_sdiff.1 mu2).1).1 g11 e))
      have b21 : (c H.Bl).Adj v2 u1 := H.isBl (hne u1 mu1 v2 mv2) (hnr v2 mv2 ⟨r2, hr2⟩ u1 mu1)
        (fun e => nv12 (H.GA2_deg_le1 (mem_sdiff.1 (mem_sdiff.1 mu1).1).1 hv1A hv2A g11.symm e.symm))
      exact kill_b12 u2 u3 u1 mu2 mu3 mu1 nu23 nu12.symm nu13.symm b12' b21
    · have b11 : (c H.Bl).Adj v1 u1 := H.isBl (hne u1 mu1 v1 mv1) (hnr v1 mv1 ⟨r1, hr1⟩ u1 mu1) g11
      by_cases g22 : (c H.G).Adj v2 u2
      · have b23' : (c H.Bl).Adj v2 u3 := H.isBl (hne u3 mu3 v2 mv2) (hnr v2 mv2 ⟨r2, hr2⟩ u3 mu3)
          (fun e => nu23 (H.GA2_deg_le1 hv2A (mem_sdiff.1 (mem_sdiff.1 mu2).1).1 (mem_sdiff.1 (mem_sdiff.1 mu3).1).1 g22 e))
        exact kill_b12 u1 u2 u3 mu1 mu2 mu3 nu12 nu13 nu23 b11 b23'
      · exact kill_b12 u1 u3 u2 mu1 mu3 mu2 nu13 nu12 nu23.symm b11
          (H.isBl (hne u2 mu2 v2 mv2) (hnr v2 mv2 ⟨r2, hr2⟩ u2 mu2) g22)
  ·
    have hng : ∀ v ∈ ({v1, v2} : Finset (Fin 17)), ∀ u ∈ H.GA' \ H.UB, ¬ (c H.G).Adj v u := by
      intro v hv u hu e
      have huA := (mem_sdiff.1 (mem_sdiff.1 hu).1).1
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (hne u hu v2 mv2) (H.GA2_deg_le1 hv1A hv2A huA eg12 e)
      · exact (hne u hu v1 mv1) (H.GA2_deg_le1 hv2A hv1A huA eg12.symm e)
    have red_implies_UA : ∀ u ∈ H.GA' \ H.UB, (c H.R).Adj v1 u → u ∈ H.UA := by
      intro u hu er
      have huA := (mem_sdiff.1 (mem_sdiff.1 hu).1).1
      have hge := H.gEdge_GA hv1A hv2A huA nv12 (hne u hu v1 mv1) (hne u hu v2 mv2) eg12
      obtain ⟨av, havA, havG, hGAv⟩ := H.GA_eq_erase hge.1
      obtain ⟨au, hauA, hauG, hGAu⟩ := H.GA_eq_erase hge.2.2.1
      have hne_a : au ≠ av := fun h => hge.2.2.2 (by rw [hGAu, hGAv, h])
      have hrav := H.mem_RA_of_not_UA hv1O havA havG
        (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 mv1).2)
      by_contra hno
      have hrau := H.mem_RA_of_not_UA (H.GA2_O huA) hauA hauG hno
      exact hne_a.symm (H.R1A hv1O (H.GA2_O huA) (hne u hu v1 mv1) er hrav hrau)
    have hnr1 : ∀ u ∈ ({u1, u2, u3} : Finset (Fin 17)), ¬ (c H.R).Adj v1 u := by
      intro u hu er
      simp only [mem_insert, mem_singleton] at hu
      have kill_u : ∀ a b : Fin 17, a ∈ H.GA' \ H.UB → b ∈ H.GA' \ H.UB → a ≠ b → (c H.R).Adj v1 a → False := by
        intro a b ha hb hab era
        have haUA := red_implies_UA a ha era
        have hnr_b : ¬ (c H.R).Adj v1 b := fun erb => hab (hred_le1 v1 mv1 a ha b hb era erb)
        have hbb : (c H.Bl).Adj v1 b := H.isBl (hne b hb v1 mv1) hnr_b (hng v1 (by simp) b hb)
        obtain ⟨aa, haa⟩ := (mem_filter.1 haUA).2
        obtain ⟨bb, hbb'⟩ := (mem_filter.1 (mem_inter.1 mv1).2).2
        exact H.F3 (mem_filter.1 haUA).1 (H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hb).1).1) hv1O
          hab (hne b hb v1 mv1).symm (hne a ha v1 mv1).symm
          (H.XR_blue_clique h3 ha hb hab) hbb.symm haa hbb'
      rcases hu with rfl | rfl | rfl
      · exact kill_u u u2 mu1 mu2 nu12 er
      · exact kill_u u u1 mu2 mu1 nu12.symm er
      · exact kill_u u u1 mu3 mu1 nu13.symm er
    have b11 := H.isBl (hne u1 mu1 v1 mv1) (hnr1 u1 (by simp)) (hng v1 (by simp) u1 mu1)
    have b12' := H.isBl (hne u2 mu2 v1 mv1) (hnr1 u2 (by simp)) (hng v1 (by simp) u2 mu2)
    have b13' := H.isBl (hne u3 mu3 v1 mv1) (hnr1 u3 (by simp)) (hng v1 (by simp) u3 mu3)
    by_cases r21 : (c H.R).Adj v2 u1
    · have b22 := H.isBl (hne u2 mu2 v2 mv2) (fun e => nu12 (hred_le1 v2 mv2 u1 mu1 u2 mu2 r21 e)) (hng v2 (by simp) u2 mu2)
      have b23' := H.isBl (hne u3 mu3 v2 mv2) (fun e => nu13 (hred_le1 v2 mv2 u1 mu1 u3 mu3 r21 e)) (hng v2 (by simp) u3 mu3)
      exact blue_C5_diff u2 u1 u3 mu2 mu1 mu3 nu12.symm nu23 nu13 b12' b11 b22 b23'
    · have b21 := H.isBl (hne u1 mu1 v2 mv2) r21 (hng v2 (by simp) u1 mu1)
      by_cases r22 : (c H.R).Adj v2 u2
      · have b23' := H.isBl (hne u3 mu3 v2 mv2) (fun e => nu23 (hred_le1 v2 mv2 u2 mu2 u3 mu3 r22 e)) (hng v2 (by simp) u3 mu3)
        exact blue_C5_diff u1 u2 u3 mu1 mu2 mu3 nu12 nu13 nu23 b11 b12' b21 b23'
      · have b22 := H.isBl (hne u2 mu2 v2 mv2) r22 (hng v2 (by simp) u2 mu2)
        exact blue_C5_diff u1 u3 u2 mu1 mu3 mu2 nu13 nu12 nu23.symm b11 b13' b21 b22

theorem not_XR2_XB4 (h2 : 2 ≤ (H.GA' \ H.UB).card) (h4 : 4 ≤ (H.GA' ∩ H.UB).card) : False := by
  obtain ⟨u1, hu1⟩ := card_pos.1 (by omega : 0 < (H.GA' \ H.UB).card)
  have cu1 := pred_card_le_card_erase (s := H.GA' \ H.UB) (a := u1)
  obtain ⟨u2, hu2⟩ := card_pos.1 (show 0 < ((H.GA' \ H.UB).erase u1).card by omega)
  rw [mem_erase] at hu2
  have mu1 := hu1; have mu2 := hu2.2; have nu12 := hu2.1.symm
  obtain ⟨v1, hv1⟩ := card_pos.1 (by omega : 0 < (H.GA' ∩ H.UB).card)
  have cv1 := pred_card_le_card_erase (s := H.GA' ∩ H.UB) (a := v1)
  obtain ⟨v2, hv2⟩ := card_pos.1 (show 0 < ((H.GA' ∩ H.UB).erase v1).card by omega)
  have cv2 := pred_card_le_card_erase (s := (H.GA' ∩ H.UB).erase v1) (a := v2)
  obtain ⟨v3, hv3⟩ := card_pos.1 (show 0 < (((H.GA' ∩ H.UB).erase v1).erase v2).card by omega)
  have cv3 := pred_card_le_card_erase (s := ((H.GA' ∩ H.UB).erase v1).erase v2) (a := v3)
  obtain ⟨v4, hv4⟩ := card_pos.1 (show 0 < ((((H.GA' ∩ H.UB).erase v1).erase v2).erase v3).card by omega)
  simp only [mem_erase] at hv2 hv3 hv4
  have mv1 := hv1; have mv2 := hv2.2; have mv3 := hv3.2.2; have mv4 := hv4.2.2.2
  have n12 := hv2.1.symm; have n13 := hv3.2.1.symm; have n23 := hv3.1.symm
  have n14 := hv4.2.2.1.symm; have n24 := hv4.2.1.symm; have n34 := hv4.1.symm
  have hne : ∀ u ∈ H.GA' \ H.UB, ∀ v ∈ H.GA' ∩ H.UB, u ≠ v :=
    fun u hu v hv h => (mem_sdiff.1 hu).2 (h ▸ (mem_inter.1 hv).2)
  have ng : ∀ x ∈ H.GA' ∩ H.UB, ∀ y ∈ H.GA' ∩ H.UB, ¬ (c H.G).Adj x y :=
    fun x hx y hy e => H.XB_no_green_of_ge4 h4 hx hy e
  have hu1A := (mem_sdiff.1 (mem_sdiff.1 mu1).1).1
  have hu2A := (mem_sdiff.1 (mem_sdiff.1 mu2).1).1
  have hu1O := H.GA2_O hu1A; have hu2O := H.GA2_O hu2A
  have hnr12 : ¬ (c H.R).Adj u1 u2 := H.indR_HB _ (H.GA'_not_UB_sub_HB mu1) _ (H.GA'_not_UB_sub_HB mu2)
  have hsubO : ∀ v ∈ H.GA' ∩ H.UB, v ∈ H.O := fun v hv => H.GA2_O (mem_sdiff.1 (mem_inter.1 hv).1).1
  by_cases hexB : ∃ p ∈ ({v1, v2, v3, v4} : Finset (Fin 17)),
      ∃ q ∈ ({v1, v2, v3, v4} : Finset (Fin 17)), (c H.Bl).Adj p q
  ·
    obtain ⟨p, hp, q, hq, epq⟩ := hexB
    have hpq := epq.ne
    let V4 : Finset (Fin 17) := {v1, v2, v3, v4}
    have hV4 : V4 ⊆ H.GA' ∩ H.UB := by
      intro x hx; simp only [V4, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcV4 : V4.card = 4 := by
      simp only [V4]
      rw [card_insert_of_notMem (by simp [n12, n13, n14]),
          card_insert_of_notMem (by simp [n23, n24]),
          card_insert_of_notMem (by simp [n34]), card_singleton]
    have cp1 := pred_card_le_card_erase (s := V4) (a := p)
    have cp2 := pred_card_le_card_erase (s := V4.erase p) (a := q)
    obtain ⟨r, hr⟩ := card_pos.1 (show 0 < ((V4.erase p).erase q).card by omega)
    have cp3 := pred_card_le_card_erase (s := (V4.erase p).erase q) (a := r)
    obtain ⟨s, hs⟩ := card_pos.1 (show 0 < (((V4.erase p).erase q).erase r).card by omega)
    simp only [mem_erase] at hr hs
    have mp := hV4 hp; have mq := hV4 hq; have mr := hV4 hr.2.2; have ms := hV4 hs.2.2.2
    have npr := hr.2.1.symm; have nqr := hr.1.symm
    have nps := hs.2.2.1.symm; have nqs := hs.2.1.symm; have nrs := hs.1.symm
    obtain ⟨b0, hBBp, hBBq, ⟨rp, hrp⟩, ⟨rq, hrq⟩⟩ := H.XB_blue_RB_nonempty mp mq hpq epq
    have hb0p : b0 ∈ H.BB p := by rw [hBBp]; exact mem_singleton_self _
    have hb0q : b0 ∈ H.BB q := by rw [hBBq]; exact mem_singleton_self _
    have hb0B := (mem_nb.1 hb0p).1
    have hnr_pq : ∀ x ∈ ({p, q} : Finset (Fin 17)), ∀ u ∈ ({u1, u2} : Finset (Fin 17)), ¬ (c H.R).Adj x u := by
      intro x hx u hu er
      have hrx : (H.RB x).Nonempty := by
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exacts [⟨rp, hrp⟩, ⟨rq, hrq⟩]
      have hxX : x ∈ H.GA' ∩ H.UB := by
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exacts [mp, mq]
      have huX : u ∈ H.GA' \ H.UB := by
        simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exacts [mu1, mu2]
      obtain ⟨rx, hrx'⟩ := hrx
      have huH := H.GA'_not_UB_sub_HB huX
      obtain ⟨b1, hb1⟩ := card_pos.1 (show 0 < (H.RB u).card by have := (mem_filter.1 huH).2; omega)
      have hcb := pred_card_le_card_erase (s := H.RB u) (a := b1)
      obtain ⟨b2, hb2⟩ := card_pos.1 (show 0 < ((H.RB u).erase b1).card by have := (mem_filter.1 huH).2; omega)
      rw [mem_erase] at hb2
      have h1 := H.R1B (hsubO x hxX) (mem_filter.1 huH).1 (hne u huX x hxX).symm er hrx' hb1
      have h2 := H.R1B (hsubO x hxX) (mem_filter.1 huH).1 (hne u huX x hxX).symm er hrx' hb2.2
      exact hb2.1 (h2.symm.trans h1)
    rcases H.cov _ _ nu12 with er12 | eb12 | eg12
    · exact hnr12 er12
    ·
      have kill_match : ∀ a b : Fin 17, a ∈ ({p, q} : Finset (Fin 17)) → b ∈ ({p, q} : Finset (Fin 17)) →
          a ≠ b → (c H.Bl).Adj u1 a → (c H.Bl).Adj u2 b → False := by
        intro a b ha hb hab e1a e2b
        have haX : a ∈ H.GA' ∩ H.UB := by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl; exacts [mp, mq]
        have hbX : b ∈ H.GA' ∩ H.UB := by simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl; exacts [mp, mq]
        have hba : b0 ∈ H.BB a := by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl; exacts [hb0p, hb0q]
        have hbb : b0 ∈ H.BB b := by simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl; exacts [hb0p, hb0q]
        exact H.cyc H.Bl
          (L1F.nd5 (H.neOB (hsubO a haX) hb0B).symm (H.neOB hu1O hb0B).symm (H.neOB hu2O hb0B).symm
            (H.neOB (hsubO b hbX) hb0B).symm (hne u1 mu1 a haX).symm (hne u2 mu2 a haX).symm hab
            nu12 (hne u1 mu1 b hbX) (hne u2 mu2 b hbX))
          ((mem_nb.1 hba).2.symm) e1a.symm eb12 e2b (mem_nb.1 hbb).2
      have hpA := (mem_sdiff.1 (mem_inter.1 mp).1).1; have hqA := (mem_sdiff.1 (mem_inter.1 mq).1).1
      by_cases g1p : (c H.G).Adj u1 p
      · have b1q : (c H.Bl).Adj u1 q := H.isBl (hne u1 mu1 q mq) (fun e => hnr_pq q (by simp) u1 (by simp) e.symm)
          (fun e => hpq (H.GA2_deg_le1 hu1A hpA hqA g1p e))
        have b2p : (c H.Bl).Adj u2 p := H.isBl (hne u2 mu2 p mp) (fun e => hnr_pq p (by simp) u2 (by simp) e.symm)
          (fun e => nu12 (H.GA2_deg_le1 hpA hu1A hu2A g1p.symm e.symm))
        exact kill_match q p (by simp) (by simp) hpq.symm b1q b2p
      · have b1p : (c H.Bl).Adj u1 p := H.isBl (hne u1 mu1 p mp) (fun e => hnr_pq p (by simp) u1 (by simp) e.symm) g1p
        by_cases g2q : (c H.G).Adj u2 q
        · have b1q : (c H.Bl).Adj u1 q := H.isBl (hne u1 mu1 q mq) (fun e => hnr_pq q (by simp) u1 (by simp) e.symm)
            (fun e => nu12 (H.GA2_deg_le1 hqA hu1A hu2A e.symm g2q.symm))
          have b2p : (c H.Bl).Adj u2 p := H.isBl (hne u2 mu2 p mp) (fun e => hnr_pq p (by simp) u2 (by simp) e.symm)
            (fun e => hpq (H.GA2_deg_le1 hu2A hpA hqA e g2q))
          exact kill_match q p (by simp) (by simp) hpq.symm b1q b2p
        · exact kill_match p q (by simp) (by simp) hpq b1p
            (H.isBl (hne u2 mu2 q mq) (fun e => hnr_pq q (by simp) u2 (by simp) e.symm) g2q)
    ·
      have hng_u : ∀ x ∈ V4, ∀ u ∈ ({u1, u2} : Finset (Fin 17)), ¬ (c H.G).Adj x u := by
        intro x hx u hu e
        have hxA := (mem_sdiff.1 (mem_inter.1 (hV4 hx)).1).1
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact (hne u2 mu2 x (hV4 hx)) (H.GA2_deg_le1 hu1A hu2A hxA eg12 e.symm)
        · exact (hne u1 mu1 x (hV4 hx)) (H.GA2_deg_le1 hu2A hu1A hxA eg12.symm e.symm)
      have b1p : (c H.Bl).Adj u1 p := H.isBl (hne u1 mu1 p mp) (fun e => hnr_pq p (by simp) u1 (by simp) e.symm) (fun e => hng_u p hp u1 (by simp) e.symm)
      have b1q : (c H.Bl).Adj u1 q := H.isBl (hne u1 mu1 q mq) (fun e => hnr_pq q (by simp) u1 (by simp) e.symm) (fun e => hng_u q hq u1 (by simp) e.symm)
      have kill_bw : ∀ w ∈ V4, w ≠ p → w ≠ q → (c H.Bl).Adj w p → False := by
        intro w hw hwp hwq ewp
        obtain ⟨b', hBBw, hBBp', _, _⟩ := H.XB_blue_RB_nonempty (hV4 hw) mp hwp ewp
        have hbb : b0 = b' := singleton_injective (hBBp.symm.trans hBBp')
        subst hbb
        have hb0w : b0 ∈ H.BB w := by rw [hBBw]; exact mem_singleton_self _
        exact H.cyc H.Bl
          (L1F.nd5 (H.neOB (hsubO w (hV4 hw)) hb0B).symm (H.neOB (hsubO p mp) hb0B).symm
            (H.neOB hu1O hb0B).symm (H.neOB (hsubO q mq) hb0B).symm
            hwp (hne u1 mu1 w (hV4 hw)).symm hwq (hne u1 mu1 p mp).symm hpq (hne u1 mu1 q mq))
          ((mem_nb.1 hb0w).2.symm) ewp b1p.symm b1q (mem_nb.1 hb0q).2
      have kill_bwq : ∀ w ∈ V4, w ≠ p → w ≠ q → (c H.Bl).Adj w q → False := by
        intro w hw hwp hwq ewq
        obtain ⟨b', hBBw, hBBq', _, _⟩ := H.XB_blue_RB_nonempty (hV4 hw) mq hwq ewq
        have hbb : b0 = b' := singleton_injective (hBBq.symm.trans hBBq')
        subst hbb
        have hb0w : b0 ∈ H.BB w := by rw [hBBw]; exact mem_singleton_self _
        exact H.cyc H.Bl
          (L1F.nd5 (H.neOB (hsubO w (hV4 hw)) hb0B).symm (H.neOB (hsubO q mq) hb0B).symm
            (H.neOB hu1O hb0B).symm (H.neOB (hsubO p mp) hb0B).symm
            hwq (hne u1 mu1 w (hV4 hw)).symm hwp (hne u1 mu1 q mq).symm hpq.symm (hne u1 mu1 p mp))
          ((mem_nb.1 hb0w).2.symm) ewq b1q.symm b1p (mem_nb.1 hb0p).2
      have r_rs : (c H.R).Adj r s := H.isR nrs
        (fun e => H.no_disj_blue_XB mp mq mr ms hpq npr nps nqr nqs nrs epq e) (ng r mr s ms)
      have r_pr : (c H.R).Adj p r := H.isR npr (fun e => kill_bw r hr.2.2 npr.symm nqr.symm e.symm) (ng p mp r mr)
      have r_sq : (c H.R).Adj s q := H.isR nqs.symm (fun e => kill_bwq s hs.2.2.2 nps.symm nqs.symm e) (ng s ms q mq)
      have hRA_ne : ∀ v ∈ V4, (H.RA v).Nonempty := by
        intro v hv
        have hvA := (mem_sdiff.1 (mem_inter.1 (hV4 hv)).1).1
        have hge := H.gEdge_GA hu1A hu2A hvA nu12 (hne u1 mu1 v (hV4 hv)) (hne u2 mu2 v (hV4 hv)) eg12
        obtain ⟨a, haA, haG, _⟩ := H.GA_eq_erase hge.2.2.1
        exact ⟨a, H.mem_RA_of_not_UA (H.GA2_O hvA) haA haG
          (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 (hV4 hv)).2)⟩
      obtain ⟨ap, hap⟩ := hRA_ne p hp; obtain ⟨ar, har⟩ := hRA_ne r hr.2.2
      obtain ⟨as', has'⟩ := hRA_ne s hs.2.2.2; obtain ⟨aq, haq⟩ := hRA_ne q hq
      have h1 := H.R1A (hsubO p mp) (hsubO r mr) npr r_pr hap har
      have h2 := H.R1A (hsubO r mr) (hsubO s ms) nrs r_rs har has'
      have h3 := H.R1A (hsubO s ms) (hsubO q mq) nqs.symm r_sq has' haq
      subst h1; subst h2; subst h3
      have haA := (mem_nb.1 hap).1
      exact H.cyc H.R
        (L1F.nd5 (H.neOA (hsubO p mp) haA).symm (H.neOA (hsubO r mr) haA).symm
          (H.neOA (hsubO s ms) haA).symm (H.neOA (hsubO q mq) haA).symm
          npr nps hpq nrs nqr.symm nqs.symm)
        ((mem_nb.1 hap).2.symm) r_pr r_rs r_sq (mem_nb.1 haq).2
  ·
    push Not at hexB
    let V4 : Finset (Fin 17) := {v1, v2, v3, v4}
    have hV4 : V4 ⊆ H.GA' ∩ H.UB := by
      intro x hx; simp only [V4, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcV4 : V4.card = 4 := by
      simp only [V4]
      rw [card_insert_of_notMem (by simp [n12, n13, n14]),
          card_insert_of_notMem (by simp [n23, n24]),
          card_insert_of_notMem (by simp [n34]), card_singleton]
    have hred_V4 : ∀ x ∈ V4, ∀ y ∈ V4, x ≠ y → (c H.R).Adj x y :=
      fun x hx y hy hxy => H.isR hxy (hexB x hx y hy) (ng x (hV4 hx) y (hV4 hy))
    have hRA_le1 : ∀ p ∈ V4, ∀ q ∈ V4, (H.RA p).Nonempty → (H.RA q).Nonempty → p = q := by
      intro p hp q hq ⟨ap, hap⟩ ⟨aq, haq⟩
      by_contra hpq
      have h1 := H.R1A (hsubO p (hV4 hp)) (hsubO q (hV4 hq)) hpq (hred_V4 p hp q hq hpq) hap haq
      subst h1
      have cp1 := pred_card_le_card_erase (s := V4) (a := p)
      have cp2 := pred_card_le_card_erase (s := V4.erase p) (a := q)
      obtain ⟨r, hr⟩ := card_pos.1 (show 0 < ((V4.erase p).erase q).card by omega)
      have cp3 := pred_card_le_card_erase (s := (V4.erase p).erase q) (a := r)
      obtain ⟨s, hs⟩ := card_pos.1 (show 0 < (((V4.erase p).erase q).erase r).card by omega)
      simp only [mem_erase] at hr hs
      have haA := (mem_nb.1 hap).1
      exact H.cyc H.R
        (L1F.nd5 (H.neOA (hsubO p (hV4 hp)) haA).symm (H.neOA (hsubO r (hV4 hr.2.2)) haA).symm
          (H.neOA (hsubO s (hV4 hs.2.2.2)) haA).symm (H.neOA (hsubO q (hV4 hq)) haA).symm
          hr.2.1.symm hs.2.2.1.symm hpq hs.1.symm hr.1 hs.2.1)
        ((mem_nb.1 hap).2.symm) (hred_V4 p hp r hr.2.2 hr.2.1.symm)
        (hred_V4 r hr.2.2 s hs.2.2.2 hs.1.symm) (hred_V4 s hs.2.2.2 q hq hs.2.1) (mem_nb.1 haq).2
    have hRB_le1 : ∀ p ∈ V4, ∀ q ∈ V4, (H.RB p).Nonempty → (H.RB q).Nonempty → p = q := by
      intro p hp q hq ⟨bp, hbp⟩ ⟨bq, hbq⟩
      by_contra hpq
      have h1 := H.R1B (hsubO p (hV4 hp)) (hsubO q (hV4 hq)) hpq (hred_V4 p hp q hq hpq) hbp hbq
      subst h1
      have cp1 := pred_card_le_card_erase (s := V4) (a := p)
      have cp2 := pred_card_le_card_erase (s := V4.erase p) (a := q)
      obtain ⟨r, hr⟩ := card_pos.1 (show 0 < ((V4.erase p).erase q).card by omega)
      have cp3 := pred_card_le_card_erase (s := (V4.erase p).erase q) (a := r)
      obtain ⟨s, hs⟩ := card_pos.1 (show 0 < (((V4.erase p).erase q).erase r).card by omega)
      simp only [mem_erase] at hr hs
      exact H.no_red_P4_shared_RB (hsubO p (hV4 hp)) (hsubO r (hV4 hr.2.2))
        (hsubO s (hV4 hs.2.2.2)) (hsubO q (hV4 hq))
        hs.2.2.1.symm hpq hr.1
        (hred_V4 p hp r hr.2.2 hr.2.1.symm) (hred_V4 r hr.2.2 s hs.2.2.2 hs.1.symm)
        (hred_V4 s hs.2.2.2 q hq hs.2.1) hbp hbq
    have hng12 : ¬ (c H.G).Adj u1 u2 := by
      intro eg
      have hRA_all : ∀ v ∈ V4, (H.RA v).Nonempty := by
        intro v hv
        have hvA := (mem_sdiff.1 (mem_inter.1 (hV4 hv)).1).1
        have hge := H.gEdge_GA hu1A hu2A hvA nu12 (hne u1 mu1 v (hV4 hv)) (hne u2 mu2 v (hV4 hv)) eg
        obtain ⟨a, haA, haG, _⟩ := H.GA_eq_erase hge.2.2.1
        exact ⟨a, H.mem_RA_of_not_UA (H.GA2_O hvA) haA haG
          (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 (hV4 hv)).2)⟩
      exact n12 (hRA_le1 v1 (by simp [V4]) v2 (by simp [V4]) (hRA_all v1 (by simp [V4])) (hRA_all v2 (by simp [V4])))
    have eb12 : (c H.Bl).Adj u1 u2 := H.isBl nu12 hnr12 hng12
    let V4_B2 := V4.filter (fun v => 2 ≤ (H.BB v).card)
    have hV4_B2_card : 3 ≤ V4_B2.card := by
      have hsub : V4 \ V4_B2 ⊆ V4.filter (fun v => (H.RB v).Nonempty) := by
        intro v hv; rw [mem_sdiff] at hv
        refine mem_filter.2 ⟨hv.1, ?_⟩
        by_contra hno; rw [not_nonempty_iff_eq_empty] at hno
        have hvO := hsubO v (hV4 hv.1)
        have hgb : (H.GB v).card ≤ 1 := by
          by_contra h; exact (mem_sdiff.1 (mem_inter.1 (hV4 hv.1)).1).2 (mem_filter.2 ⟨hvO, by omega⟩)
        have s := H.sumB hvO; rw [hno, card_empty] at s
        exact hv.2 (mem_filter.2 ⟨hv.1, by omega⟩)
      have hc1 : (V4.filter (fun v => (H.RB v).Nonempty)).card ≤ 1 :=
        card_le_one.2 (fun p hp q hq => hRB_le1 p (mem_filter.1 hp).1 q (mem_filter.1 hq).1
          (mem_filter.1 hp).2 (mem_filter.1 hq).2)
      have hc2 := card_sdiff_of_subset (filter_subset (fun v => 2 ≤ (H.BB v).card) V4)
      have hc3 := card_le_card hsub
      change (V4 \ V4_B2).card = V4.card - V4_B2.card at hc2
      omega
    have hred_tot : ∀ u ∈ ({u1, u2} : Finset (Fin 17)), ∀ p ∈ V4,
        ∀ u' ∈ ({u1, u2} : Finset (Fin 17)), ∀ q ∈ V4,
        (c H.R).Adj u p → (c H.R).Adj u' q → u = u' ∧ p = q := by
      intro u hu p hp u' hu' q hq er1 er2
      by_cases huu' : u = u'
      · subst huu'
        refine ⟨rfl, ?_⟩
        by_contra hpq
        have cp1 := pred_card_le_card_erase (s := V4) (a := p)
        have cp2 := pred_card_le_card_erase (s := V4.erase p) (a := q)
        obtain ⟨r, hr⟩ := card_pos.1 (show 0 < ((V4.erase p).erase q).card by omega)
        have cp3 := pred_card_le_card_erase (s := (V4.erase p).erase q) (a := r)
        obtain ⟨s, hs⟩ := card_pos.1 (show 0 < (((V4.erase p).erase q).erase r).card by omega)
        simp only [mem_erase] at hr hs
        have huX : u ∈ H.GA' \ H.UB := by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exacts [mu1, mu2]
        exact H.no_ext_red2_K4 hpq hr.2.1.symm hs.2.2.1.symm hr.1.symm hs.2.1.symm hs.1.symm
          (hne u huX p (hV4 hp)) (hne u huX q (hV4 hq)) (hne u huX r (hV4 hr.2.2)) (hne u huX s (hV4 hs.2.2.2))
          (hred_V4 p hp r hr.2.2 hr.2.1.symm) (hred_V4 r hr.2.2 s hs.2.2.2 hs.1.symm)
          (hred_V4 s hs.2.2.2 q hq hs.2.1) er1 er2
      · exfalso
        have huX : u ∈ H.GA' \ H.UB := by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exacts [mu1, mu2]
        have hu'X : u' ∈ H.GA' \ H.UB := by simp only [mem_insert, mem_singleton] at hu'; rcases hu' with rfl | rfl; exacts [mu1, mu2]
        have huH := H.GA'_not_UB_sub_HB huX; have hu'H := H.GA'_not_UB_sub_HB hu'X
        have hR := H.R2B (mem_filter.1 huH).1 (mem_filter.1 hu'H).1 huu' (mem_filter.1 huH).2 (mem_filter.1 hu'H).2
        by_cases hpq : p = q
        · subst hpq
          obtain ⟨b1, hb1⟩ := card_pos.1 (by omega : 0 < (H.RB u).card)
          have hcb := pred_card_le_card_erase (s := H.RB u) (a := b1)
          obtain ⟨b2, hb2⟩ := card_pos.1 (show 0 < ((H.RB u).erase b1).card by omega)
          rw [mem_erase] at hb2
          exact hb2.1.symm (H.REB (mem_filter.1 huH).1 (hsubO p (hV4 hp)) (mem_filter.1 hu'H).1
            (hne u huX p (hV4 hp)) (hne u' hu'X p (hV4 hp)).symm huu' er1 er2.symm hb1 (hR.1 ▸ hb2.2))
        · obtain ⟨b, hb⟩ := card_pos.1 (by omega : 0 < (H.RB u).card)
          exact H.no_red_P4_shared_RB (mem_filter.1 huH).1 (hsubO p (hV4 hp)) (hsubO q (hV4 hq)) (mem_filter.1 hu'H).1
            (hne u huX q (hV4 hq)) huu' (hne u' hu'X p (hV4 hp)).symm
            er1 (hred_V4 p hp q hq hpq) er2.symm hb (hR.1 ▸ hb)
    let B1 := V4_B2.filter (fun v => (c H.Bl).Adj u1 v)
    let B2 := V4_B2.filter (fun v => (c H.Bl).Adj u2 v)
    have hbad_le : ∀ u ∈ ({u1, u2} : Finset (Fin 17)),
        (V4_B2.filter (fun v => (c H.G).Adj u v)).card ≤ 1 := by
      intro u hu
      have huX : u ∈ H.GA' \ H.UB := by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exacts [mu1, mu2]
      have huA := (mem_sdiff.1 (mem_sdiff.1 huX).1).1
      exact card_le_one.2 (fun x hx y hy =>
        H.GA2_deg_le1 huA (mem_sdiff.1 (mem_inter.1 (hV4 (mem_filter.1 (mem_filter.1 hx).1).1)).1).1
          (mem_sdiff.1 (mem_inter.1 (hV4 (mem_filter.1 (mem_filter.1 hy).1).1)).1).1
          (mem_filter.1 hx).2 (mem_filter.1 hy).2)
    have hnr_one : (∀ v ∈ V4_B2, ¬ (c H.R).Adj u1 v) ∨ (∀ v ∈ V4_B2, ¬ (c H.R).Adj u2 v) := by
      by_contra hno; push Not at hno
      obtain ⟨⟨p, hp, er1⟩, ⟨q, hq, er2⟩⟩ := hno
      exact nu12 (hred_tot u1 (by simp) p (mem_filter.1 hp).1 u2 (by simp) q (mem_filter.1 hq).1 er1 er2).1
    have hB1_ge : ∀ v_sub : Finset (Fin 17), v_sub ⊆ V4_B2 →
        (V4_B2.filter (fun v => (c H.R).Adj u1 v)).card ≤ 1 := by
      intro _ _; exact card_le_one.2 (fun x hx y hy =>
        (hred_tot u1 (by simp) x (mem_filter.1 (mem_filter.1 hx).1).1 u1 (by simp)
          y (mem_filter.1 (mem_filter.1 hy).1).1 (mem_filter.1 hx).2 (mem_filter.1 hy).2).2)
    have hR2_le1 : (V4_B2.filter (fun v => (c H.R).Adj u2 v)).card ≤ 1 :=
      card_le_one.2 (fun x hx y hy =>
        (hred_tot u2 (by simp) x (mem_filter.1 (mem_filter.1 hx).1).1 u2 (by simp)
          y (mem_filter.1 (mem_filter.1 hy).1).1 (mem_filter.1 hx).2 (mem_filter.1 hy).2).2)
    have hcov_u : ∀ u ∈ ({u1, u2} : Finset (Fin 17)),
        V4_B2 ⊆ V4_B2.filter (fun v => (c H.Bl).Adj u v) ∪
                V4_B2.filter (fun v => (c H.R).Adj u v) ∪
                V4_B2.filter (fun v => (c H.G).Adj u v) := by
      intro u hu v hv
      have huX : u ∈ H.GA' \ H.UB := by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exacts [mu1, mu2]
      rcases H.cov _ _ (hne u huX v (hV4 (mem_filter.1 hv).1)) with er | eb | eg
      · exact mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_filter.2 ⟨hv, er⟩))))
      · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_filter.2 ⟨hv, eb⟩))))
      · exact mem_union.2 (Or.inr (mem_filter.2 ⟨hv, eg⟩))
    have hcB1_1 : 1 ≤ B1.card := by
      have h1 : V4_B2.card ≤ (B1 ∪ V4_B2.filter (fun v => (c H.R).Adj u1 v) ∪ V4_B2.filter (fun v => (c H.G).Adj u1 v)).card := card_le_card (hcov_u u1 (by simp))
      have h2 := card_union_le (B1 ∪ V4_B2.filter (fun v => (c H.R).Adj u1 v)) (V4_B2.filter (fun v => (c H.G).Adj u1 v))
      have h3 := card_union_le B1 (V4_B2.filter (fun v => (c H.R).Adj u1 v))
      have h4 := hB1_ge V4_B2 Subset.rfl; have h5 := hbad_le u1 (by simp); omega
    have hcB2_1 : 1 ≤ B2.card := by
      have h1 : V4_B2.card ≤ (B2 ∪ V4_B2.filter (fun v => (c H.R).Adj u2 v) ∪ V4_B2.filter (fun v => (c H.G).Adj u2 v)).card := card_le_card (hcov_u u2 (by simp))
      have h2 := card_union_le (B2 ∪ V4_B2.filter (fun v => (c H.R).Adj u2 v)) (V4_B2.filter (fun v => (c H.G).Adj u2 v))
      have h3 := card_union_le B2 (V4_B2.filter (fun v => (c H.R).Adj u2 v))
      have h5 := hbad_le u2 (by simp); omega
    have hge2 : 2 ≤ B1.card ∨ 2 ≤ B2.card := by
      rcases hnr_one with hnr1 | hnr2
      · left
        have hR0 : (V4_B2.filter (fun v => (c H.R).Adj u1 v)).card = 0 :=
          card_eq_zero.2 (filter_eq_empty_iff.2 hnr1)
        have h1 : V4_B2.card ≤ (B1 ∪ V4_B2.filter (fun v => (c H.R).Adj u1 v) ∪ V4_B2.filter (fun v => (c H.G).Adj u1 v)).card := card_le_card (hcov_u u1 (by simp))
        have h2 := card_union_le (B1 ∪ V4_B2.filter (fun v => (c H.R).Adj u1 v)) (V4_B2.filter (fun v => (c H.G).Adj u1 v))
        have h3 := card_union_le B1 (V4_B2.filter (fun v => (c H.R).Adj u1 v))
        have h5 := hbad_le u1 (by simp); omega
      · right
        have hR0 : (V4_B2.filter (fun v => (c H.R).Adj u2 v)).card = 0 :=
          card_eq_zero.2 (filter_eq_empty_iff.2 hnr2)
        have h1 : V4_B2.card ≤ (B2 ∪ V4_B2.filter (fun v => (c H.R).Adj u2 v) ∪ V4_B2.filter (fun v => (c H.G).Adj u2 v)).card := card_le_card (hcov_u u2 (by simp))
        have h2 := card_union_le (B2 ∪ V4_B2.filter (fun v => (c H.R).Adj u2 v)) (V4_B2.filter (fun v => (c H.G).Adj u2 v))
        have h3 := card_union_le B2 (V4_B2.filter (fun v => (c H.R).Adj u2 v))
        have h5 := hbad_le u2 (by simp); omega
    have hex_pq : ∃ p ∈ B1, ∃ q ∈ B2, p ≠ q := by
      rcases hge2 with h1 | h2
      · obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < B2.card)
        have c1 := pred_card_le_card_erase (s := B1) (a := q)
        obtain ⟨p, hp⟩ := card_pos.1 (show 0 < (B1.erase q).card by omega)
        rw [mem_erase] at hp
        exact ⟨p, hp.2, q, hq, hp.1⟩
      · obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < B1.card)
        have c1 := pred_card_le_card_erase (s := B2) (a := p)
        obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (B2.erase p).card by omega)
        rw [mem_erase] at hq
        exact ⟨p, hp, q, hq.2, hq.1.symm⟩
    obtain ⟨p, hp, q, hq, hpq⟩ := hex_pq
    have hpV := (mem_filter.1 hp).1; have hqV := (mem_filter.1 hq).1
    have hbp := (mem_filter.1 hp).2; have hbq := (mem_filter.1 hq).2
    have hBBp := (mem_filter.1 hpV).2; have hBBq := (mem_filter.1 hqV).2
    have hint : (H.BB p ∩ H.BB q).Nonempty := by
      have h1 := card_union_add_card_inter (H.BB p) (H.BB q)
      have h2 : (H.BB p ∪ H.BB q).card ≤ 3 := H.cB ▸ card_le_card (union_subset (nb_sub _ _ _ _) (nb_sub _ _ _ _))
      exact card_pos.1 (by omega)
    obtain ⟨b, hb⟩ := hint; rw [mem_inter] at hb
    have hbB := (mem_nb.1 hb.1).1
    exact H.cyc H.Bl
      (L1F.nd5 (H.neOB (hsubO p (hV4 (mem_filter.1 hpV).1)) hbB).symm
        (H.neOB hu1O hbB).symm (H.neOB hu2O hbB).symm
        (H.neOB (hsubO q (hV4 (mem_filter.1 hqV).1)) hbB).symm
        (hne u1 mu1 p (hV4 (mem_filter.1 hpV).1)).symm (hne u2 mu2 p (hV4 (mem_filter.1 hpV).1)).symm
        hpq nu12 (hne u1 mu1 q (hV4 (mem_filter.1 hqV).1)) (hne u2 mu2 q (hV4 (mem_filter.1 hqV).1)))
      ((mem_nb.1 hb.1).2.symm) hbp.symm eb12 hbq (mem_nb.1 hb.2).2

theorem card_GA'_le5 : H.GA'.card ≤ 5 := by
  have hpart := card_sdiff_add_card_inter H.GA' H.UB
  have hR := H.card_GA'_not_UB_le4
  have hB := H.card_GA'_UB_le4
  by_contra h
  by_cases hR4 : 4 ≤ (H.GA' \ H.UB).card
  · exact H.not_XR4_XB1 hR4 (by omega)
  · by_cases hR3 : 3 ≤ (H.GA' \ H.UB).card
    · exact H.not_XR3_XB2 hR3 (by omega)
    · exact H.not_XR2_XB4 (by omega) (by omega)

theorem HA_RB_le1 {x y : Fin 17} (hx : x ∈ H.HA) (hy : y ∈ H.HA) (hxy : x ≠ y)
    (h1 : (H.RB x).Nonempty) (h2 : (H.RB y).Nonempty) : False := by
  obtain ⟨b1, hb1⟩ := h1; obtain ⟨b2, hb2⟩ := h2
  have hxO := (mem_filter.1 hx).1; have hyO := (mem_filter.1 hy).1
  have hR := H.R2A hxO hyO hxy (mem_filter.1 hx).2 (mem_filter.1 hy).2
  obtain ⟨a0, ha0⟩ := card_pos.1 (by omega : 0 < (H.RA x).card)
  have ha0y : a0 ∈ H.RA y := hR.1 ▸ ha0
  have hb12 : b1 ≠ b2 := fun h => (Finset.disjoint_left.1 (H.HA_disj_RB hx hy hxy) hb1) (h ▸ hb2)
  have ha0A := (mem_nb.1 ha0).1; have hb1B := (mem_nb.1 hb1).1; have hb2B := (mem_nb.1 hb2).1
  exact H.cyc H.R
    (L1F.nd5 (H.neOA hxO ha0A).symm (H.neAB ha0A hb1B) (H.neAB ha0A hb2B) (H.neOA hyO ha0A).symm
      (H.neOB hxO hb1B) (H.neOB hxO hb2B) hxy hb12 (H.neOB hyO hb1B).symm (H.neOB hyO hb2B).symm)
    ((mem_nb.1 ha0).2.symm) (mem_nb.1 hb1).2 (H.rB _ hb1B _ hb2B hb12) ((mem_nb.1 hb2).2.symm) (mem_nb.1 ha0y).2

theorem WA_no_blue {x y : Fin 17} (hx : x ∈ H.WA) (hy : y ∈ H.WA) (eb : (c H.Bl).Adj x y) : False := by
  have hrb := H.WA_blue_RB_nonempty hx hy eb
  exact H.HA_RB_le1 (H.WA_sub_HA hx) (H.WA_sub_HA hy) eb.ne hrb.1 hrb.2

theorem WA_green_clique {x y : Fin 17} (hx : x ∈ H.WA) (hy : y ∈ H.WA) (hxy : x ≠ y) :
    (c H.G).Adj x y :=
  H.isG hxy (H.indR_HA _ (H.WA_sub_HA hx) _ (H.WA_sub_HA hy)) (fun e => H.WA_no_blue hx hy e)

theorem WB_green_clique {x y : Fin 17} (hx : x ∈ H.WB) (hy : y ∈ H.WB) (hxy : x ≠ y) :
    (c H.G).Adj x y :=
  H.swap.WA_green_clique (H.swap_WA.symm ▸ hx) (H.swap_WA.symm ▸ hy) hxy

theorem WA_pair_struct {x1 x2 : Fin 17} (hx1 : x1 ∈ H.WA) (hx2 : x2 ∈ H.WA) (h12 : x1 ≠ x2) :
    ∃ a3 ∈ H.A, H.RA x1 = H.A.erase a3 ∧ H.RA x2 = H.A.erase a3 ∧
      H.GA x1 = {a3} ∧ H.GA x2 = {a3} := by
  have h1H := H.WA_sub_HA hx1; have h2H := H.WA_sub_HA hx2
  have o1 := (mem_filter.1 h1H).1; have o2 := (mem_filter.1 h2H).1
  have hR := H.R2A o1 o2 h12 (mem_filter.1 h1H).2 (mem_filter.1 h2H).2
  have hsub : H.RA x1 ⊆ H.A := nb_sub _ _ _ _
  have hc := card_sdiff_of_subset hsub
  rw [H.cA, hR.2] at hc
  obtain ⟨a3, ha3⟩ := card_pos.1 (show 0 < (H.A \ H.RA x1).card by omega)
  rw [mem_sdiff] at ha3
  have hRA1 : H.RA x1 = H.A.erase a3 := by
    apply eq_of_subset_of_card_le
    · intro a ha; exact mem_erase.2 ⟨fun h => ha3.2 (h ▸ ha), (mem_nb.1 ha).1⟩
    · rw [card_erase_of_mem ha3.1, H.cA, hR.2]
  have hRA2 : H.RA x2 = H.A.erase a3 := hR.1.symm.trans hRA1
  have hGA_eq : ∀ x ∈ H.WA, H.RA x = H.A.erase a3 → H.GA x = {a3} := by
    intro x hx hRAx
    have hxO := H.W_O (mem_inter.1 hx).1
    have hnotUA : x ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hx).2
    have hBA0 : H.BA x = ∅ := by
      by_contra hne; exact hnotUA (mem_filter.2 ⟨hxO, nonempty_iff_ne_empty.2 hne⟩)
    ext a; simp only [mem_singleton]
    constructor
    · intro ha
      by_contra hne
      have : a ∈ H.RA x := by rw [hRAx]; exact mem_erase.2 ⟨hne, (mem_nb.1 ha).1⟩
      exact H.dRG x a ⟨(mem_nb.1 this).2, (mem_nb.1 ha).2⟩
    · intro ha; subst ha
      refine mem_nb.2 ⟨ha3.1, H.isG (H.neOA hxO ha3.1)
        (fun e => by have : a ∈ H.RA x := mem_nb.2 ⟨ha3.1, e⟩; rw [hRAx] at this; exact (mem_erase.1 this).1 rfl)
        (fun e => by have : a ∈ H.BA x := mem_nb.2 ⟨ha3.1, e⟩; rw [hBA0] at this; exact notMem_empty _ this)⟩
  exact ⟨a3, ha3.1, hRA1, hRA2, hGA_eq x1 hx1 hRA1, hGA_eq x2 hx2 hRA2⟩

theorem pair_R1_not_UA_le1 {x1 x2 z1 z2 a3 : Fin 17}
    (o1 : x1 ∈ H.O) (o2 : x2 ∈ H.O) (h12 : x1 ≠ x2) (e12 : (c H.G).Adj x1 x2)
    (ha3A : a3 ∈ H.A) (hRA1 : H.RA x1 = H.A.erase a3) (hRA2 : H.RA x2 = H.A.erase a3)
    (hGA1 : H.GA x1 = {a3}) (hGA2 : H.GA x2 = {a3})
    (hz1O : z1 ∈ H.O) (hz2O : z2 ∈ H.O)
    (hz1A : z1 ∉ H.UA) (hz2A : z2 ∉ H.UA)
    (h1z1 : z1 ≠ x1) (h2z1 : z1 ≠ x2) (h1z2 : z2 ≠ x1) (h2z2 : z2 ≠ x2) (hz12 : z1 ≠ z2)
    (nb11 : ¬ (c H.Bl).Adj z1 x1) (nb12 : ¬ (c H.Bl).Adj z1 x2)
    (nb21 : ¬ (c H.Bl).Adj z2 x1) (nb22 : ¬ (c H.Bl).Adj z2 x2) : False := by
  have ha3_1 : a3 ∈ H.GA x1 := by rw [hGA1]; exact mem_singleton_self _
  have ha3_2 : a3 ∈ H.GA x2 := by rw [hGA2]; exact mem_singleton_self _
  have ha3S1 : a3 ∈ H.GS x1 := by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha3_1)
  have ha3S2 : a3 ∈ H.GS x2 := by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha3_2)
  have hce : (H.A.erase a3).card = 2 := by rw [card_erase_of_mem ha3A, H.cA]
  obtain ⟨a1, ha1⟩ := card_pos.1 (by omega : 0 < (H.A.erase a3).card)
  have hce2 := pred_card_le_card_erase (s := H.A.erase a3) (a := a1)
  obtain ⟨a2, ha2⟩ := card_pos.1 (show 0 < ((H.A.erase a3).erase a1).card by omega)
  rw [mem_erase] at ha1 ha2
  have ha1_1 : a1 ∈ H.RA x1 := by rw [hRA1]; exact mem_erase.2 ha1
  have ha2_1 : a2 ∈ H.RA x1 := by rw [hRA1]; exact ha2.2
  have ha1_2 : a1 ∈ H.RA x2 := by rw [hRA2]; exact mem_erase.2 ha1
  have ha2_2 : a2 ∈ H.RA x2 := by rw [hRA2]; exact ha2.2
  have not_both_R : ∀ z ∈ H.O, z ≠ x1 → z ≠ x2 → (c H.R).Adj z x1 → (c H.R).Adj z x2 → False :=
    fun z hz h1 h2 er1 er2 => ha2.1.symm (H.REA o1 hz o2 h1.symm h2 h12 er1.symm er2 ha1_1 ha2_2)
  have miss_a3 : ∀ z ∈ H.O, z ∉ H.UA → z ≠ x1 → z ≠ x2 →
      ¬ (c H.Bl).Adj z x1 → ¬ (c H.Bl).Adj z x2 → a3 ∉ H.GA z →
      (c H.G).Adj z x1 ∧ (c H.G).Adj z x2 ∧ a1 ∈ H.GA z := by
    intro z hzO hzA h1 h2 nb1 nb2 hna3
    have hra3 : a3 ∈ H.RA z := H.mem_RA_of_not_UA hzO ha3A hna3 hzA
    have hnr1 : ¬ (c H.R).Adj z x1 := fun er => ha1.1.symm (H.R1A hzO o1 h1 er hra3 ha1_1)
    have hnr2 : ¬ (c H.R).Adj z x2 := fun er => ha1.1.symm (H.R1A hzO o2 h2 er hra3 ha1_2)
    have ha1G : a1 ∈ H.GA z := by
      by_contra hno
      have hra1 : a1 ∈ H.RA z := H.mem_RA_of_not_UA hzO ha1.2 hno hzA
      have hcard : 2 ≤ (H.RA z).card := by
        have hsub : ({a3, a1} : Finset (Fin 17)) ⊆ H.RA z := by
          intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
        have hc := card_le_card hsub
        rw [card_insert_of_notMem (by simp [ha1.1.symm]), card_singleton] at hc; exact hc
      have hRz := (H.R2A hzO o1 h1 hcard (by rw [hRA1]; exact hce ▸ le_rfl)).1
      rw [hRz, hRA1] at hra3; exact (mem_erase.1 hra3).1 rfl
    exact ⟨H.isG h1 hnr1 nb1, H.isG h2 hnr2 nb2, ha1G⟩
  have both_a3 : a3 ∈ H.GA z1 → a3 ∈ H.GA z2 → False := by
    intro ha3_z1 ha3_z2
    have hs1 : a3 ∈ H.GS z1 := by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha3_z1)
    have hs2 : a3 ∈ H.GS z2 := by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha3_z2)
    have g1 : (c H.G).Adj z1 x1 ∨ (c H.G).Adj z1 x2 := by
      by_contra hno; push Not at hno
      exact not_both_R z1 hz1O h1z1 h2z1 (H.isR h1z1 nb11 hno.1) (H.isR h2z1 nb12 hno.2)
    have g2 : (c H.G).Adj z2 x1 ∨ (c H.G).Adj z2 x2 := by
      by_contra hno; push Not at hno
      exact not_both_R z2 hz2O h1z2 h2z2 (H.isR h1z2 nb21 hno.1) (H.isR h2z2 nb22 hno.2)
    by_cases h11 : (c H.G).Adj z1 x1
    · by_cases h22 : (c H.G).Adj z2 x2
      · exact H.P4_G hz1O o1 o2 hz2O h1z1 h2z1 hz12 h12 h1z2.symm h2z2.symm h11 e12 h22.symm hs1 hs2
      ·
        have r22 : (c H.R).Adj z2 x2 := H.isR h2z2 nb22 h22
        have g21 : (c H.G).Adj z2 x1 := g2.resolve_right h22
        by_cases h12' : (c H.G).Adj z1 x2
        · exact H.P4_G hz1O o2 o1 hz2O h2z1 h1z1 hz12 h12.symm h2z2.symm h1z2.symm h12' e12.symm g21.symm hs1 hs2
        ·
          have r12 : (c H.R).Adj z1 x2 := H.isR h2z1 nb12 h12'
          have ha1_z1 : a1 ∈ H.GA z1 := by
            by_contra hno
            have hra1 := H.mem_RA_of_not_UA hz1O ha1.2 hno hz1A
            exact ha2.1 (H.R1A hz1O o2 h2z1 r12 hra1 ha2_2).symm
          have ha1_z2 : a1 ∈ H.GA z2 := by
            by_contra hno
            have hra1 := H.mem_RA_of_not_UA hz2O ha1.2 hno hz2A
            exact ha2.1 (H.R1A hz2O o2 h2z2 r22 hra1 ha2_2).symm
          exact ha1.1.symm (H.GR_G o1 hz2O hz1O h1z2.symm h1z1.symm hz12.symm g21.symm
            ha3S1 hs1 (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha1_z1))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha1_z2)))
    ·
      have r11 : (c H.R).Adj z1 x1 := H.isR h1z1 nb11 h11
      have g12 : (c H.G).Adj z1 x2 := g1.resolve_left h11
      by_cases h21 : (c H.G).Adj z2 x1
      · exact H.P4_G hz1O o2 o1 hz2O h2z1 h1z1 hz12 h12.symm h2z2.symm h1z2.symm g12 e12.symm h21.symm hs1 hs2
      ·
        have r21 : (c H.R).Adj z2 x1 := H.isR h1z2 nb21 h21
        have g22 : (c H.G).Adj z2 x2 := g2.resolve_left h21
        have ha1_z1 : a1 ∈ H.GA z1 := by
          by_contra hno
          have hra1 := H.mem_RA_of_not_UA hz1O ha1.2 hno hz1A
          exact ha2.1 (H.R1A hz1O o1 h1z1 r11 hra1 ha2_1).symm
        have ha1_z2 : a1 ∈ H.GA z2 := by
          by_contra hno
          have hra1 := H.mem_RA_of_not_UA hz2O ha1.2 hno hz2A
          exact ha2.1 (H.R1A hz2O o1 h1z2 r21 hra1 ha2_1).symm
        exact ha1.1.symm (H.GR_G o2 hz2O hz1O h2z2.symm h2z1.symm hz12.symm g22.symm
          ha3S2 hs1 (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha1_z1))
          (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha1_z2)))
  have one_miss : ∀ p q : Fin 17, p ∈ H.O → q ∈ H.O → p ∉ H.UA →
      p ≠ x1 → p ≠ x2 → q ≠ x1 → q ≠ x2 → p ≠ q →
      ¬ (c H.Bl).Adj p x1 → ¬ (c H.Bl).Adj p x2 →
      ¬ (c H.Bl).Adj q x1 → ¬ (c H.Bl).Adj q x2 →
      a3 ∉ H.GA p → a3 ∈ H.GA q → False := by
    intro p q hpO hqO hpA hp1 hp2 hq1 hq2 hpq nbp1 nbp2 nbq1 nbq2 hna3 ha3q
    obtain ⟨gp1, gp2, _⟩ := miss_a3 p hpO hpA hp1 hp2 nbp1 nbp2 hna3
    have gq : (c H.G).Adj q x1 ∨ (c H.G).Adj q x2 := by
      by_contra hno; push Not at hno
      exact not_both_R q hqO hq1 hq2 (H.isR hq1 nbq1 hno.1) (H.isR hq2 nbq2 hno.2)
    rcases gq with gq1 | gq2
    · exact H.cyc H.G
        (L1F.nd5 (H.neOA o2 ha3A).symm (H.neOA hpO ha3A).symm (H.neOA o1 ha3A).symm (H.neOA hqO ha3A).symm
          hp2.symm h12.symm hq2.symm hp1 hpq hq1.symm)
        ((mem_nb.1 ha3_2).2.symm) gp2.symm gp1 gq1.symm (mem_nb.1 ha3q).2
    · exact H.cyc H.G
        (L1F.nd5 (H.neOA o1 ha3A).symm (H.neOA hpO ha3A).symm (H.neOA o2 ha3A).symm (H.neOA hqO ha3A).symm
          hp1.symm h12 hq1.symm hp2 hpq hq2.symm)
        ((mem_nb.1 ha3_1).2.symm) gp1.symm gp2 gq2.symm (mem_nb.1 ha3q).2
  by_cases ha3_z1 : a3 ∈ H.GA z1
  · by_cases ha3_z2 : a3 ∈ H.GA z2
    · exact both_a3 ha3_z1 ha3_z2
    · exact one_miss z2 z1 hz2O hz1O hz2A h1z2 h2z2 h1z1 h2z1 hz12.symm nb21 nb22 nb11 nb12 ha3_z2 ha3_z1
  · by_cases ha3_z2 : a3 ∈ H.GA z2
    · exact one_miss z1 z2 hz1O hz2O hz1A h1z1 h2z1 h1z2 h2z2 hz12 nb11 nb12 nb21 nb22 ha3_z1 ha3_z2
    · obtain ⟨g11, _, ha1_z1⟩ := miss_a3 z1 hz1O hz1A h1z1 h2z1 nb11 nb12 ha3_z1
      obtain ⟨_, g22, ha1_z2⟩ := miss_a3 z2 hz2O hz2A h1z2 h2z2 nb21 nb22 ha3_z2
      exact H.P4_G hz1O o1 o2 hz2O h1z1 h2z1 hz12 h12 h1z2.symm h2z2.symm g11 e12 g22.symm
        (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha1_z1))
        (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha1_z2))

theorem WA2_R1_not_UA_le1 {x1 x2 z1 z2 : Fin 17}
    (hx1 : x1 ∈ H.WA) (hx2 : x2 ∈ H.WA) (h12 : x1 ≠ x2)
    (hz1O : z1 ∈ H.O) (hz2O : z2 ∈ H.O)
    (hz1A : z1 ∉ H.UA) (hz2A : z2 ∉ H.UA)
    (h1z1 : z1 ≠ x1) (h2z1 : z1 ≠ x2) (h1z2 : z2 ≠ x1) (h2z2 : z2 ≠ x2) (hz12 : z1 ≠ z2)
    (nb11 : ¬ (c H.Bl).Adj z1 x1) (nb12 : ¬ (c H.Bl).Adj z1 x2)
    (nb21 : ¬ (c H.Bl).Adj z2 x1) (nb22 : ¬ (c H.Bl).Adj z2 x2) : False := by
  obtain ⟨a3, ha3A, hRA1, hRA2, hGA1, hGA2⟩ := H.WA_pair_struct hx1 hx2 h12
  exact H.pair_R1_not_UA_le1 (H.W_O (mem_inter.1 hx1).1) (H.W_O (mem_inter.1 hx2).1) h12
    (H.WA_green_clique hx1 hx2 h12) ha3A hRA1 hRA2 hGA1 hGA2
    hz1O hz2O hz1A hz2A h1z1 h2z1 h1z2 h2z2 hz12 nb11 nb12 nb21 nb22

theorem blue_UB_same_BB {x y b1 b2 : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O)
    (eb : (c H.Bl).Adj x y) (hb1 : b1 ∈ H.BB x) (hb2 : b2 ∈ H.BB y) : b1 = b2 :=
  H.F2B hx hy eb.ne eb hb1 hb2

theorem blue_UA_same_BA {x y a1 a2 : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O)
    (eb : (c H.Bl).Adj x y) (ha1 : a1 ∈ H.BA x) (ha2 : a2 ∈ H.BA y) : a1 = a2 :=
  H.F2A hx hy eb.ne eb ha1 ha2

theorem UB_BA_empty {x : Fin 17} (hx : x ∈ H.UB) : H.BA x = ∅ := by
  have ox := (mem_filter.1 hx).1; obtain ⟨b, hb⟩ := (mem_filter.1 hx).2
  rw [eq_empty_iff_forall_notMem]; intro a ha; exact H.F1 ox ha hb

theorem UA_BB_empty {x : Fin 17} (hx : x ∈ H.UA) : H.BB x = ∅ := by
  have ox := (mem_filter.1 hx).1; obtain ⟨a, ha⟩ := (mem_filter.1 hx).2
  rw [eq_empty_iff_forall_notMem]; intro b hb; exact H.F1 ox ha hb

theorem blue_UB_eq_singleton {x y : Fin 17} (hx : x ∈ H.UB) (hy : y ∈ H.UB)
    (eb : (c H.Bl).Adj x y) : ∃ b0, b0 ∈ H.B ∧ H.BB x = {b0} ∧ H.BB y = {b0} := by
  have ox := (mem_filter.1 hx).1; have oy := (mem_filter.1 hy).1
  obtain ⟨b0, hb0x⟩ := (mem_filter.1 hx).2; obtain ⟨b1, hb1y⟩ := (mem_filter.1 hy).2
  have h01 : b0 = b1 := H.blue_UB_same_BB ox oy eb hb0x hb1y
  subst h01
  refine ⟨b0, (mem_nb.1 hb0x).1, ?_, ?_⟩
  · ext b; simp only [mem_singleton]
    exact ⟨fun hb => H.blue_UB_same_BB ox oy eb hb hb1y, fun h => h ▸ hb0x⟩
  · ext b; simp only [mem_singleton]
    exact ⟨fun hb => (H.blue_UB_same_BB ox oy eb hb0x hb).symm, fun h => h ▸ hb1y⟩

theorem blue_UA_eq_singleton {x y : Fin 17} (hx : x ∈ H.UA) (hy : y ∈ H.UA)
    (eb : (c H.Bl).Adj x y) : ∃ a0, a0 ∈ H.A ∧ H.BA x = {a0} ∧ H.BA y = {a0} := by
  have ox := (mem_filter.1 hx).1; have oy := (mem_filter.1 hy).1
  obtain ⟨a0, ha0x⟩ := (mem_filter.1 hx).2; obtain ⟨a1, ha1y⟩ := (mem_filter.1 hy).2
  have h01 : a0 = a1 := H.blue_UA_same_BA ox oy eb ha0x ha1y
  subst h01
  refine ⟨a0, (mem_nb.1 ha0x).1, ?_, ?_⟩
  · ext a; simp only [mem_singleton]
    exact ⟨fun ha => H.blue_UA_same_BA ox oy eb ha ha1y, fun h => h ▸ ha0x⟩
  · ext a; simp only [mem_singleton]
    exact ⟨fun ha => (H.blue_UA_same_BA ox oy eb ha0x ha).symm, fun h => h ▸ ha1y⟩

theorem WA_no_GA3_and_green {w u v a3 : Fin 17}
    (hw : w ∈ H.WA) (hu : u ∈ H.GA') (hv : v ∈ H.GA') (huv : u ≠ v)
    (ha3 : a3 ∈ H.GA w) (hGAu : H.GA u = H.A) (eg : (c H.G).Adj w v) : False := by
  have ow := H.W_O (mem_inter.1 hw).1
  have ou := H.GA2_O (mem_sdiff.1 hu).1; have ov := H.GA2_O (mem_sdiff.1 hv).1
  have ha3A := (mem_nb.1 ha3).1
  have h2v : 2 ≤ (H.GA v).card := (mem_filter.1 (mem_sdiff.1 hv).1).2
  have hpos : 0 < ((H.GA v).erase a3).card := by
    have := pred_card_le_card_erase (s := H.GA v) (a := a3); omega
  obtain ⟨a, ha⟩ := card_pos.1 hpos; rw [mem_erase] at ha
  have haA := (mem_nb.1 ha.2).1
  have haGu : a ∈ H.GA u := hGAu.symm ▸ haA
  have ha3Gu : a3 ∈ H.GA u := hGAu.symm ▸ ha3A
  have hwu : w ≠ u := fun h => (mem_sdiff.1 (mem_inter.1 hw).1).2 (by rw [h]; exact mem_union_left _ (mem_sdiff.1 hu).1)
  have hwv : w ≠ v := eg.ne
  exact H.cyc H.G
    (L1F.nd5 (H.neOA ow ha3A).symm (H.neOA ov ha3A).symm ha.1.symm (H.neOA ou ha3A).symm
      hwv (H.neOA ow haA) hwu (H.neOA ov haA) huv.symm (H.neOA ou haA).symm)
    (mem_nb.1 ha3).2.symm eg (mem_nb.1 ha.2).2 (mem_nb.1 haGu).2.symm (mem_nb.1 ha3Gu).2

theorem WA2_XB_blue_struct {w1 w2 x : Fin 17}
    (hw1 : w1 ∈ H.WA) (hw2 : w2 ∈ H.WA) (h12 : w1 ≠ w2)
    (_hx : x ∈ H.GA') (hxB : x ∈ H.UB) (eb : (c H.Bl).Adj x w1) :
    (∃ b0, b0 ∈ H.B ∧ H.BB w1 = {b0} ∧ H.BB x = {b0}) ∧
    (H.RB w1).Nonempty ∧ H.RB w2 = ∅ ∧ 2 ≤ (H.BB w2).card ∧
    (∀ y, y ∈ H.UB → y ≠ w2 → ¬ (c H.Bl).Adj y w2) := by
  have ow1 := H.W_O (mem_inter.1 hw1).1; have ow2 := H.W_O (mem_inter.1 hw2).1
  have hw1B := (mem_inter.1 hw1).2; have hw2B := (mem_inter.1 hw2).2
  obtain ⟨b0, hb0B, hBBx, hBB1⟩ := H.blue_UB_eq_singleton hxB hw1B eb
  have hGB1 : (H.GB w1).card ≤ 1 := by
    have hnot : w1 ∉ H.GB2 := fun h => (mem_sdiff.1 (mem_inter.1 hw1).1).2 (mem_union_right _ h)
    have : ¬ 2 ≤ (H.GB w1).card := fun h => hnot (mem_filter.2 ⟨ow1, h⟩); omega
  have hRB1_ne : (H.RB w1).Nonempty := by
    have hsum := H.sumB ow1; rw [hBB1, card_singleton] at hsum
    exact card_pos.1 (by omega)
  have hHA1 : w1 ∈ H.HA := by
    obtain ⟨a3, ha3A, hRA1, _, _, _⟩ := H.WA_pair_struct hw1 hw2 h12
    exact mem_filter.2 ⟨ow1, by rw [hRA1, card_erase_of_mem ha3A, H.cA]⟩
  have hHA2 : w2 ∈ H.HA := by
    obtain ⟨a3, ha3A, _, hRA2, _, _⟩ := H.WA_pair_struct hw1 hw2 h12
    exact mem_filter.2 ⟨ow2, by rw [hRA2, card_erase_of_mem ha3A, H.cA]⟩
  have hRB2_em : H.RB w2 = ∅ := by
    by_contra hne
    exact H.HA_RB_le1 hHA1 hHA2 h12 hRB1_ne (nonempty_iff_ne_empty.2 hne)
  have hGB2 : (H.GB w2).card ≤ 1 := by
    have hnot : w2 ∉ H.GB2 := fun h => (mem_sdiff.1 (mem_inter.1 hw2).1).2 (mem_union_right _ h)
    have : ¬ 2 ≤ (H.GB w2).card := fun h => hnot (mem_filter.2 ⟨ow2, h⟩); omega
  have hBB2 : 2 ≤ (H.BB w2).card := by
    have hsum := H.sumB ow2; rw [hRB2_em, card_empty] at hsum; omega
  refine ⟨⟨b0, hb0B, hBB1, hBBx⟩, hRB1_ne, hRB2_em, hBB2, ?_⟩
  intro y hyB _ eby
  obtain ⟨b', _, _, hBB2'⟩ := H.blue_UB_eq_singleton hyB hw2B eby
  rw [hBB2', card_singleton] at hBB2; omega

theorem WA2_XB_blue_forces_GA'_blue {w1 w2 x y : Fin 17}
    (hw1 : w1 ∈ H.WA) (hw2 : w2 ∈ H.WA) (h12 : w1 ≠ w2)
    (hx : x ∈ H.GA') (hxB : x ∈ H.UB) (eb : (c H.Bl).Adj x w1)
    (hy : y ∈ H.GA') (hxy : x ≠ y) :
    (c H.Bl).Adj y w1 ∨ (c H.Bl).Adj y w2 := by
  by_contra hno; push Not at hno
  obtain ⟨hnb1, hnb2⟩ := hno
  obtain ⟨⟨b0, hb0B, hBB1, hBBx⟩, ⟨b1, hb1R⟩, _, _, hnoB2⟩ :=
    H.WA2_XB_blue_struct hw1 hw2 h12 hx hxB eb
  obtain ⟨a3, ha3A, hRA1, hRA2, hGA1, hGA2⟩ := H.WA_pair_struct hw1 hw2 h12
  have eg12 : (c H.G).Adj w1 w2 := H.WA_green_clique hw1 hw2 h12
  have ow1 := H.W_O (mem_inter.1 hw1).1; have ow2 := H.W_O (mem_inter.1 hw2).1
  have ox := H.GA2_O (mem_sdiff.1 hx).1; have oy := H.GA2_O (mem_sdiff.1 hy).1
  have ha3G1 : a3 ∈ H.GA w1 := hGA1.symm ▸ mem_singleton_self a3
  have ha3G2 : a3 ∈ H.GA w2 := hGA2.symm ▸ mem_singleton_self a3
  have hxw2 : x ≠ w2 := fun h => (mem_sdiff.1 (mem_inter.1 hw2).1).2 (by rw [← h]; exact mem_union_left _ (mem_sdiff.1 hx).1)
  have hyw1 : y ≠ w1 := fun h => (mem_sdiff.1 (mem_inter.1 hw1).1).2 (by rw [← h]; exact mem_union_left _ (mem_sdiff.1 hy).1)
  have hyw2 : y ≠ w2 := fun h => (mem_sdiff.1 (mem_inter.1 hw2).1).2 (by rw [← h]; exact mem_union_left _ (mem_sdiff.1 hy).1)
  have hxw1 : x ≠ w1 := eb.ne
  have hnotRR : ¬ ((c H.R).Adj y w1 ∧ (c H.R).Adj y w2) := by
    rintro ⟨er1, er2⟩
    have h2 : (H.A.erase a3).card = 2 := by rw [card_erase_of_mem ha3A, H.cA]
    obtain ⟨a1, ha1⟩ := card_pos.1 (by omega : 0 < (H.A.erase a3).card)
    have h2' : 0 < ((H.A.erase a3).erase a1).card := by
      have := pred_card_le_card_erase (s := H.A.erase a3) (a := a1); omega
    obtain ⟨a2, ha2⟩ := card_pos.1 h2'; rw [mem_erase] at ha2
    have ha1A := (mem_erase.1 ha1).2; have ha2A := (mem_erase.1 ha2.2).2
    have ha1R1 : a1 ∈ H.RA w1 := hRA1.symm ▸ ha1
    have ha2R2 : a2 ∈ H.RA w2 := hRA2.symm ▸ ha2.2
    exact H.cyc H.R
      (L1F.nd5 (H.neOA ow1 ha1A).symm (H.neOA oy ha1A).symm (H.neOA ow2 ha1A).symm ha2.1.symm
        hyw1.symm h12 (H.neOA ow1 ha2A) hyw2 (H.neOA oy ha2A) (H.neOA ow2 ha2A))
      (mem_nb.1 ha1R1).2.symm er1.symm er2 (mem_nb.1 ha2R2).2 (H.rA a2 ha2A a1 ha1A ha2.1)
  have hnbx2 : ¬ (c H.Bl).Adj x w2 := hnoB2 x hxB hxw2
  have egx2 : (c H.G).Adj x w2 := by
    rcases H.cov x w2 hxw2 with erx2 | ebx2 | egx2
    · have hRAx : H.RA x = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro a ha
        have hpos : 0 < ((H.RA w2).erase a).card := by
          have : (H.RA w2).card = 2 := by rw [hRA2, card_erase_of_mem ha3A, H.cA]
          have := pred_card_le_card_erase (s := H.RA w2) (a := a); omega
        obtain ⟨a', ha'⟩ := card_pos.1 hpos; rw [mem_erase] at ha'
        exact ha'.1 (H.R1A ox ow2 hxw2 erx2 ha ha'.2).symm
      have hBAx : H.BA x = ∅ := H.UB_BA_empty hxB
      have hGAx : H.GA x = H.A := eq_of_subset_of_card_le (nb_sub c H.G x H.A) (by
        have hs := H.sumA ox; rw [hRAx, hBAx, card_empty] at hs; rw [H.cA]; omega)
      rcases H.cov y w1 hyw1 with er1 | eb1 | eg1
      · rcases H.cov y w2 hyw2 with er2 | eb2 | eg2
        · exact absurd ⟨er1, er2⟩ hnotRR
        · exact absurd eb2 hnb2
        · exact absurd eg2.symm (H.WA_no_GA3_and_green hw2 hx hy hxy ha3G2 hGAx)
      · exact absurd eb1 hnb1
      · exact absurd eg1.symm (H.WA_no_GA3_and_green hw1 hx hy hxy ha3G1 hGAx)
    · exact absurd ebx2 hnbx2
    · exact egx2
  rcases H.cov y w1 hyw1 with er1 | eb1 | eg1
  · have eg2 : (c H.G).Adj y w2 := by
      rcases H.cov y w2 hyw2 with er2 | eb2 | eg2
      · exact absurd ⟨er1, er2⟩ hnotRR
      · exact absurd eb2 hnb2
      · exact eg2
    have hRAy : H.RA y = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro a ha
      have hpos : 0 < ((H.RA w1).erase a).card := by
        have : (H.RA w1).card = 2 := by rw [hRA1, card_erase_of_mem ha3A, H.cA]
        have := pred_card_le_card_erase (s := H.RA w1) (a := a); omega
      obtain ⟨a', ha'⟩ := card_pos.1 hpos; rw [mem_erase] at ha'
      exact ha'.1 (H.R1A oy ow1 hyw1 er1 ha ha'.2).symm
    by_cases hyA : y ∈ H.UA
    · have hBBy : H.BB y = ∅ := H.UA_BB_empty hyA
      have hGBy : (H.GB y).card ≤ 1 := by
        have hnot := (mem_sdiff.1 hy).2
        have : ¬ 2 ≤ (H.GB y).card := fun h => hnot (mem_filter.2 ⟨oy, h⟩); omega
      have hRBy2 : 2 ≤ (H.RB y).card := by
        have hs := H.sumB oy; rw [hBBy, card_empty] at hs; omega
      have hpos : 0 < ((H.RB y).erase b1).card := by
        have := pred_card_le_card_erase (s := H.RB y) (a := b1); omega
      obtain ⟨b', hb'⟩ := card_pos.1 hpos; rw [mem_erase] at hb'
      exact hb'.1 (H.R1B oy ow1 hyw1 er1 hb'.2 hb1R)
    · have hBAy : H.BA y = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro a ha
        exact hyA (mem_filter.2 ⟨oy, ⟨a, ha⟩⟩)
      have hGAy : H.GA y = H.A := eq_of_subset_of_card_le (nb_sub c H.G y H.A) (by
        have hs := H.sumA oy; rw [hRAy, hBAy, card_empty] at hs; rw [H.cA]; omega)
      exact H.WA_no_GA3_and_green hw2 hy hx hxy.symm ha3G2 hGAy egx2.symm
  · exact absurd eb1 hnb1
  · rcases H.cov y w2 hyw2 with er2 | eb2 | eg2
    · have hRAy : H.RA y = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro a ha
        have hpos : 0 < ((H.RA w2).erase a).card := by
          have : (H.RA w2).card = 2 := by rw [hRA2, card_erase_of_mem ha3A, H.cA]
          have := pred_card_le_card_erase (s := H.RA w2) (a := a); omega
        obtain ⟨a', ha'⟩ := card_pos.1 hpos; rw [mem_erase] at ha'
        exact ha'.1 (H.R1A oy ow2 hyw2 er2 ha ha'.2).symm
      by_cases hyA : y ∈ H.UA
      · obtain ⟨a0, ha0By⟩ := (mem_filter.1 hyA).2
        have ha0A := (mem_nb.1 ha0By).1
        rcases H.cov x y hxy with erxy | ebxy | egxy
        · by_cases hRAx : (H.RA x).Nonempty
          · obtain ⟨a1, ha1Rx⟩ := hRAx
            have ha1A := (mem_nb.1 ha1Rx).1
            have hpos : 0 < ((H.RA w2).erase a1).card := by
              have : (H.RA w2).card = 2 := by rw [hRA2, card_erase_of_mem ha3A, H.cA]
              have := pred_card_le_card_erase (s := H.RA w2) (a := a1); omega
            obtain ⟨a2, ha2⟩ := card_pos.1 hpos; rw [mem_erase] at ha2
            have ha2A := (mem_nb.1 ha2.2).1
            exact H.cyc H.R
              (L1F.nd5 ha2.1.symm (H.neOA ow2 ha1A).symm (H.neOA oy ha1A).symm (H.neOA ox ha1A).symm
                (H.neOA ow2 ha2A).symm (H.neOA oy ha2A).symm (H.neOA ox ha2A).symm hyw2.symm hxw2.symm hxy.symm)
              (H.rA a1 ha1A a2 ha2A ha2.1.symm) (mem_nb.1 ha2.2).2.symm er2.symm erxy.symm (mem_nb.1 ha1Rx).2
          · rw [not_nonempty_iff_eq_empty] at hRAx
            have hGAx : H.GA x = H.A := eq_of_subset_of_card_le (nb_sub c H.G x H.A) (by
              have hs := H.sumA ox; rw [hRAx, H.UB_BA_empty hxB, card_empty] at hs; rw [H.cA]; omega)
            exact H.WA_no_GA3_and_green hw1 hx hy hxy ha3G1 hGAx eg1.symm
        · have hb0w1 : b0 ∈ H.BB w1 := hBB1.symm ▸ mem_singleton_self b0
          exact H.cyc H.Bl
            (L1F.nd5 (H.neAB ha0A hb0B) (H.neOA ow1 ha0A).symm (H.neOA ox ha0A).symm (H.neOA oy ha0A).symm
              (H.neOB ow1 hb0B).symm (H.neOB ox hb0B).symm (H.neOB oy hb0B).symm hxw1.symm hyw1.symm hxy)
            (H.bAB a0 ha0A b0 hb0B) (mem_nb.1 hb0w1).2.symm eb.symm ebxy (mem_nb.1 ha0By).2
        · exact H.cyc H.G
            (L1F.nd5 (H.neOA ow1 ha3A).symm (H.neOA oy ha3A).symm (H.neOA ox ha3A).symm (H.neOA ow2 ha3A).symm
              hyw1.symm hxw1.symm h12 hxy.symm hyw2 hxw2)
            (mem_nb.1 ha3G1).2.symm eg1.symm egxy.symm egx2 (mem_nb.1 ha3G2).2
      · have hBAy : H.BA y = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro a ha
          exact hyA (mem_filter.2 ⟨oy, ⟨a, ha⟩⟩)
        have hGAy : H.GA y = H.A := eq_of_subset_of_card_le (nb_sub c H.G y H.A) (by
          have hs := H.sumA oy; rw [hRAy, hBAy, card_empty] at hs; rw [H.cA]; omega)
        exact H.WA_no_GA3_and_green hw2 hy hx hxy.symm ha3G2 hGAy egx2.symm
    · exact absurd eb2 hnb2
    · have h2x : 2 ≤ (H.GA x).card := (mem_filter.1 (mem_sdiff.1 hx).1).2
      have h2y : 2 ≤ (H.GA y).card := (mem_filter.1 (mem_sdiff.1 hy).1).2
      have hinter : 0 < (H.GA x ∩ H.GA y).card := by
        have hu := card_union_add_card_inter (H.GA x) (H.GA y)
        have hle : (H.GA x ∪ H.GA y).card ≤ 3 := by
          have := card_le_card (union_subset (nb_sub c H.G x H.A) (nb_sub c H.G y H.A))
          rwa [H.cA] at this
        omega
      obtain ⟨a, ha⟩ := card_pos.1 hinter; rw [mem_inter] at ha
      have haA := (mem_nb.1 ha.1).1
      by_cases haa3 : a = a3
      · subst haa3
        exact H.cyc H.G
          (L1F.nd5 (H.neOA ow1 haA).symm (H.neOA oy haA).symm (H.neOA ow2 haA).symm (H.neOA ox haA).symm
            hyw1.symm h12 hxw1.symm hyw2 hxy.symm hxw2.symm)
          (mem_nb.1 ha3G1).2.symm eg1.symm eg2 egx2.symm (mem_nb.1 ha.1).2
      · exact H.cyc H.G
          (L1F.nd5 (H.neOA ox haA).symm (H.neOA ow2 haA).symm (H.neOA ow1 haA).symm (H.neOA oy haA).symm
            hxw2 hxw1 hxy h12.symm hyw2.symm hyw1.symm)
          (mem_nb.1 ha.1).2.symm egx2 eg12.symm eg1.symm (mem_nb.1 ha.2).2

theorem WA2_2XB_green_struct {w1 w2 x1 x2 a3 b0 b1 b2 : Fin 17}
    (hw1 : w1 ∈ H.WA) (hw2 : w2 ∈ H.WA)
    (hx1 : x1 ∈ H.GA') (hx2 : x2 ∈ H.GA') (hx12 : x1 ≠ x2)
    (hx1B : x1 ∈ H.UB) (hx2B : x2 ∈ H.UB)
    (ha3A : a3 ∈ H.A) (hRA1 : H.RA w1 = H.A.erase a3) (hGA2 : H.GA w2 = {a3})
    (_hb0B : b0 ∈ H.B) (hb2B : b2 ∈ H.B) (hb20 : b2 ≠ b0) (hb21 : b2 ≠ b1)
    (hBB1 : H.BB w1 = {b0}) (hBBx1 : H.BB x1 = {b0}) (hBBx2 : H.BB x2 = {b0})
    (hb1R1 : b1 ∈ H.RB w1)
    (eg1 : (c H.G).Adj x1 w2) (eg2 : (c H.G).Adj x2 w2) :
    a3 ∉ H.GA x1 ∧ H.GA x1 = H.A.erase a3 ∧ a3 ∈ H.RA x1 ∧
    b2 ∈ H.RB x1 ∧ b1 ∈ H.GB x1 := by
  have ow1 := H.W_O (mem_inter.1 hw1).1; have ow2 := H.W_O (mem_inter.1 hw2).1
  have ox1 := H.GA2_O (mem_sdiff.1 hx1).1; have ox2 := H.GA2_O (mem_sdiff.1 hx2).1
  have hb1B := (mem_nb.1 hb1R1).1
  have hb01 : b0 ≠ b1 := fun h => H.dRB _ _ ⟨(mem_nb.1 hb1R1).2, h ▸ (mem_nb.1 (hBB1.symm ▸ mem_singleton_self b0)).2⟩
  have ha3G2 : a3 ∈ H.GA w2 := hGA2.symm ▸ mem_singleton_self a3
  have h21 : 2 ≤ (H.GA x1).card := (mem_filter.1 (mem_sdiff.1 hx1).1).2
  have h22 : 2 ≤ (H.GA x2).card := (mem_filter.1 (mem_sdiff.1 hx2).1).2
  have hx1w2 : x1 ≠ w2 := eg1.ne; have hx2w2 : x2 ≠ w2 := eg2.ne
  have hRB_of_RA : ∀ x ∈ H.GA', H.BB x = {b0} → (H.RA x).Nonempty →
      b2 ∈ H.RB x ∧ b1 ∈ H.GB x := by
    intro x hx hBBx ⟨a, haRx⟩
    have ox := H.GA2_O (mem_sdiff.1 hx).1; have haA := (mem_nb.1 haRx).1
    have hxw1 : x ≠ w1 := fun h => (mem_sdiff.1 (mem_inter.1 hw1).1).2 (by rw [← h]; exact mem_union_left _ (mem_sdiff.1 hx).1)
    have hb1_notRx : b1 ∉ H.RB x := fun hb1Rx => by
      have hpos : 0 < ((H.RA w1).erase a).card := by
        have : (H.RA w1).card = 2 := by rw [hRA1, card_erase_of_mem ha3A, H.cA]
        have := pred_card_le_card_erase (s := H.RA w1) (a := a); omega
      obtain ⟨a', ha'⟩ := card_pos.1 hpos; rw [mem_erase] at ha'
      have ha'A := (mem_nb.1 ha'.2).1
      exact H.cyc H.R
        (L1F.nd5 (H.neOA ox haA).symm (H.neAB haA hb1B) (H.neOA ow1 haA).symm ha'.1.symm
          (H.neOB ox hb1B) hxw1 (H.neOA ox ha'A) (H.neOB ow1 hb1B).symm (H.neAB ha'A hb1B).symm (H.neOA ow1 ha'A))
        (mem_nb.1 haRx).2.symm (mem_nb.1 hb1Rx).2 (mem_nb.1 hb1R1).2.symm (mem_nb.1 ha'.2).2 (H.rA a' ha'A a haA ha'.1)
    have hb1_notBx : b1 ∉ H.BB x := by rw [hBBx, mem_singleton]; exact hb01.symm
    have hb2_notBx : b2 ∉ H.BB x := by rw [hBBx, mem_singleton]; exact hb20
    have hb1Gx : b1 ∈ H.GB x := mem_nb.2 ⟨hb1B, H.isG (H.neOB ox hb1B)
      (fun er => hb1_notRx (mem_nb.2 ⟨hb1B, er⟩)) (fun eb => hb1_notBx (mem_nb.2 ⟨hb1B, eb⟩))⟩
    have hGBx1 : (H.GB x).card ≤ 1 := by
      have hnot := (mem_sdiff.1 hx).2
      have : ¬ 2 ≤ (H.GB x).card := fun h => hnot (mem_filter.2 ⟨ox, h⟩); omega
    have hb2_notGx : b2 ∉ H.GB x := fun hb2Gx => by
      have : ({b1, b2} : Finset (Fin 17)) ⊆ H.GB x := by
        intro b hb; simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl <;> assumption
      have hc := card_le_card this; rw [card_pair hb21.symm] at hc; omega
    have hb2Rx : b2 ∈ H.RB x := mem_nb.2 ⟨hb2B, H.isR (H.neOB ox hb2B)
      (fun eb => hb2_notBx (mem_nb.2 ⟨hb2B, eb⟩)) (fun eg => hb2_notGx (mem_nb.2 ⟨hb2B, eg⟩))⟩
    exact ⟨hb2Rx, hb1Gx⟩
  have ha3_not1 : a3 ∉ H.GA x1 := by
    intro ha3G1'
    have hpos : 0 < ((H.GA x2).erase a3).card := by
      have := pred_card_le_card_erase (s := H.GA x2) (a := a3); omega
    obtain ⟨a1, ha1⟩ := card_pos.1 hpos; rw [mem_erase] at ha1
    have ha1A := (mem_nb.1 ha1.2).1
    by_cases ha1G1 : a1 ∈ H.GA x1
    · exact H.cyc H.G
        (L1F.nd5 (H.neOA ox1 ha3A).symm ha1.1.symm (H.neOA ox2 ha3A).symm (H.neOA ow2 ha3A).symm
          (H.neOA ox1 ha1A) hx12 hx1w2 (H.neOA ox2 ha1A).symm (H.neOA ow2 ha1A).symm hx2w2)
        (mem_nb.1 ha3G1').2.symm (mem_nb.1 ha1G1).2 (mem_nb.1 ha1.2).2.symm eg2 (mem_nb.1 ha3G2).2
    · have ha1Rx1 : a1 ∈ H.RA x1 := mem_nb.2 ⟨ha1A, H.isR (H.neOA ox1 ha1A)
        (fun eb => by have := H.UB_BA_empty hx1B; exact (eq_empty_iff_forall_notMem.1 this a1) (mem_nb.2 ⟨ha1A, eb⟩))
        (fun eg => ha1G1 (mem_nb.2 ⟨ha1A, eg⟩))⟩
      have hpos1 : 0 < ((H.GA x1).erase a3).card := by
        have := pred_card_le_card_erase (s := H.GA x1) (a := a3); omega
      obtain ⟨a2, ha2⟩ := card_pos.1 hpos1; rw [mem_erase] at ha2
      have ha2A := (mem_nb.1 ha2.2).1
      have ha2_notG2 : a2 ∉ H.GA x2 := fun ha2G2 =>
        H.cyc H.G
          (L1F.nd5 (H.neOA ox1 ha3A).symm ha2.1.symm (H.neOA ox2 ha3A).symm (H.neOA ow2 ha3A).symm
            (H.neOA ox1 ha2A) hx12 hx1w2 (H.neOA ox2 ha2A).symm (H.neOA ow2 ha2A).symm hx2w2)
          (mem_nb.1 ha3G1').2.symm (mem_nb.1 ha2.2).2 (mem_nb.1 ha2G2).2.symm eg2 (mem_nb.1 ha3G2).2
      have ha2Rx2 : a2 ∈ H.RA x2 := mem_nb.2 ⟨ha2A, H.isR (H.neOA ox2 ha2A)
        (fun eb => by have := H.UB_BA_empty hx2B; exact (eq_empty_iff_forall_notMem.1 this a2) (mem_nb.2 ⟨ha2A, eb⟩))
        (fun eg => ha2_notG2 (mem_nb.2 ⟨ha2A, eg⟩))⟩
      have ha3G2' : a3 ∈ H.GA x2 := by
        by_contra hnot
        have hsub : H.GA x2 ⊆ (H.A.erase a3).erase a2 := fun a ha =>
          mem_erase.2 ⟨fun h => ha2_notG2 (h ▸ ha), mem_erase.2 ⟨fun h => hnot (h ▸ ha), (mem_nb.1 ha).1⟩⟩
        have hc := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.2 ⟨ha2.1, ha2A⟩), card_erase_of_mem ha3A, H.cA] at hc; omega
      have hb1Gx1 := (hRB_of_RA x1 hx1 hBBx1 ⟨a1, ha1Rx1⟩).2
      have hb1Gx2 := (hRB_of_RA x2 hx2 hBBx2 ⟨a2, ha2Rx2⟩).2
      exact H.cyc H.G
        (L1F.nd5 (H.neOA ox1 ha3A).symm (H.neAB ha3A hb1B) (H.neOA ox2 ha3A).symm (H.neOA ow2 ha3A).symm
          (H.neOB ox1 hb1B) hx12 hx1w2 (H.neOB ox2 hb1B).symm (H.neOB ow2 hb1B).symm hx2w2)
        (mem_nb.1 ha3G1').2.symm (mem_nb.1 hb1Gx1).2 (mem_nb.1 hb1Gx2).2.symm eg2 (mem_nb.1 ha3G2).2
  have hGAx1 : H.GA x1 = H.A.erase a3 := eq_of_subset_of_card_le
    (fun a ha => mem_erase.2 ⟨fun h => ha3_not1 (h ▸ ha), (mem_nb.1 ha).1⟩)
    (by rw [card_erase_of_mem ha3A, H.cA]; exact h21)
  have ha3Rx1 : a3 ∈ H.RA x1 := mem_nb.2 ⟨ha3A, H.isR (H.neOA ox1 ha3A)
    (fun eb => by have := H.UB_BA_empty hx1B; exact (eq_empty_iff_forall_notMem.1 this a3) (mem_nb.2 ⟨ha3A, eb⟩))
    (fun eg => ha3_not1 (mem_nb.2 ⟨ha3A, eg⟩))⟩
  obtain ⟨hb2R, hb1G⟩ := hRB_of_RA x1 hx1 hBBx1 ⟨a3, ha3Rx1⟩
  exact ⟨ha3_not1, hGAx1, ha3Rx1, hb2R, hb1G⟩

theorem not_0R3B_WA2 (hB3 : 3 ≤ (H.GA' ∩ H.UB).card) (hW2 : 2 ≤ H.WA.card) : False := by
  obtain ⟨w1, hw1⟩ := card_pos.1 (by omega : 0 < H.WA.card)
  obtain ⟨w2, hw2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.WA) (a := w1); omega : 0 < (H.WA.erase w1).card)
  rw [mem_erase] at hw2'; obtain ⟨h21, hw2⟩ := hw2'; have h12 := h21.symm
  obtain ⟨x1, hx1⟩ := card_pos.1 (by omega : 0 < (H.GA' ∩ H.UB).card)
  obtain ⟨x2, hx2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA' ∩ H.UB) (a := x1); omega : 0 < ((H.GA' ∩ H.UB).erase x1).card)
  rw [mem_erase] at hx2'; obtain ⟨hx21, hx2⟩ := hx2'; have hx12 := hx21.symm
  obtain ⟨x3, hx3'⟩ := card_pos.1 (by have := erase2 (H.GA' ∩ H.UB) x1 x2; omega : 0 < (((H.GA' ∩ H.UB).erase x1).erase x2).card)
  rw [mem_erase, mem_erase] at hx3'; obtain ⟨hx32, hx31, hx3⟩ := hx3'
  have hx1G := (mem_inter.1 hx1).1; have hx1B := (mem_inter.1 hx1).2
  have hx2G := (mem_inter.1 hx2).1; have hx2B := (mem_inter.1 hx2).2
  have hx3G := (mem_inter.1 hx3).1; have hx3B := (mem_inter.1 hx3).2
  have hex : ∃ wa wb xa xb xc, wa ∈ H.WA ∧ wb ∈ H.WA ∧ wa ≠ wb ∧
      xa ∈ H.GA' ∧ xb ∈ H.GA' ∧ xc ∈ H.GA' ∧
      xa ∈ H.UB ∧ xb ∈ H.UB ∧ xc ∈ H.UB ∧
      xa ≠ xb ∧ xb ≠ xc ∧ xa ≠ xc ∧ (c H.Bl).Adj xa wa := by
    by_contra hno; push Not at hno
    have ox1 := H.GA2_O (mem_sdiff.1 hx1G).1; have ox2 := H.GA2_O (mem_sdiff.1 hx2G).1
    have h1nA : x1 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hx1B
    have h2nA : x2 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hx2B
    have neW : ∀ x ∈ H.GA', ∀ w ∈ H.WA, x ≠ w := fun x hx w hw h =>
      (mem_sdiff.1 (mem_inter.1 hw).1).2 (by rw [← h]; exact mem_union_left _ (mem_sdiff.1 hx).1)
    exact H.WA2_R1_not_UA_le1 hw1 hw2 h12 ox1 ox2 h1nA h2nA
      (neW x1 hx1G w1 hw1) (neW x1 hx1G w2 hw2) (neW x2 hx2G w1 hw1) (neW x2 hx2G w2 hw2) hx12
      (hno w1 w2 x1 x2 x3 hw1 hw2 h12 hx1G hx2G hx3G hx1B hx2B hx3B hx12 hx32.symm hx31.symm)
      (hno w2 w1 x1 x2 x3 hw2 hw1 h21 hx1G hx2G hx3G hx1B hx2B hx3B hx12 hx32.symm hx31.symm)
      (hno w1 w2 x2 x1 x3 hw1 hw2 h12 hx2G hx1G hx3G hx2B hx1B hx3B hx21 hx31.symm hx32.symm)
      (hno w2 w1 x2 x1 x3 hw2 hw1 h21 hx2G hx1G hx3G hx2B hx1B hx3B hx21 hx31.symm hx32.symm)
  obtain ⟨wa, wb, xa, xb, xc, hwa, hwb, hwab, hxa, hxb, hxc, hxaB, hxbB, hxcB, hab, hbc, hac, eba⟩ := hex
  obtain ⟨⟨b0, hb0B, hBBa, hBBxa⟩, ⟨b1, hb1Ra⟩, _, _, hnoBb⟩ :=
    H.WA2_XB_blue_struct hwa hwb hwab hxa hxaB eba
  have neWb : ∀ x ∈ H.GA', x ≠ wb := fun x hx h =>
    (mem_sdiff.1 (mem_inter.1 hwb).1).2 (by rw [← h]; exact mem_union_left _ (mem_sdiff.1 hx).1)
  have ebb : (c H.Bl).Adj xb wa :=
    (H.WA2_XB_blue_forces_GA'_blue hwa hwb hwab hxa hxaB eba hxb hab).resolve_right (hnoBb xb hxbB (neWb xb hxb))
  have ebc : (c H.Bl).Adj xc wa :=
    (H.WA2_XB_blue_forces_GA'_blue hwa hwb hwab hxa hxaB eba hxc hac).resolve_right (hnoBb xc hxcB (neWb xc hxc))
  obtain ⟨⟨b0', _, hBBa', hBBxb⟩, _, _, _, _⟩ := H.WA2_XB_blue_struct hwa hwb hwab hxb hxbB ebb
  have hb0'_eq : b0' = b0 := singleton_injective (hBBa'.symm.trans hBBa)
  rw [hb0'_eq] at hBBxb
  obtain ⟨⟨b0'', _, hBBa'', hBBxc⟩, _, _, _, _⟩ := H.WA2_XB_blue_struct hwa hwb hwab hxc hxcB ebc
  have hb0''_eq : b0'' = b0 := singleton_injective (hBBa''.symm.trans hBBa)
  rw [hb0''_eq] at hBBxc
  obtain ⟨a3, ha3A, hRAa, hRAb, _, hGAb⟩ := H.WA_pair_struct hwa hwb hwab
  have ha3Gb : a3 ∈ H.GA wb := hGAb.symm ▸ mem_singleton_self a3
  have owa := H.W_O (mem_inter.1 hwa).1; have owb := H.W_O (mem_inter.1 hwb).1
  have oxa := H.GA2_O (mem_sdiff.1 hxa).1; have oxb := H.GA2_O (mem_sdiff.1 hxb).1; have oxc := H.GA2_O (mem_sdiff.1 hxc).1
  have hGA3_of_R : ∀ x ∈ H.GA', x ∈ H.UB → (c H.R).Adj x wb → H.GA x = H.A := by
    intro x hx hxB er
    have ox := H.GA2_O (mem_sdiff.1 hx).1
    have hRAx : H.RA x = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro a ha
      have hpos : 0 < ((H.RA wb).erase a).card := by
        have : (H.RA wb).card = 2 := by rw [hRAb, card_erase_of_mem ha3A, H.cA]
        have := pred_card_le_card_erase (s := H.RA wb) (a := a); omega
      obtain ⟨a', ha'⟩ := card_pos.1 hpos; rw [mem_erase] at ha'
      exact ha'.1 (H.R1A ox owb (neWb x hx) er ha ha'.2).symm
    exact eq_of_subset_of_card_le (nb_sub c H.G x H.A) (by
      have hs := H.sumA ox; rw [hRAx, H.UB_BA_empty hxB, card_empty] at hs; rw [H.cA]; omega)
  have hnotRG : ∀ x y, x ∈ H.GA' → y ∈ H.GA' → x ∈ H.UB → x ≠ y →
      (c H.R).Adj x wb → (c H.G).Adj y wb → False :=
    fun x y hx hy hxB hxy er eg => H.WA_no_GA3_and_green hwb hx hy hxy ha3Gb (hGA3_of_R x hx hxB er) eg.symm
  have hnb_a := hnoBb xa hxaB (neWb xa hxa)
  have hnb_b := hnoBb xb hxbB (neWb xb hxb)
  have hnb_c := hnoBb xc hxcB (neWb xc hxc)
  have hb0wa : b0 ∈ H.BB wa := hBBa.symm ▸ mem_singleton_self b0
  have hb0xa : b0 ∈ H.BB xa := hBBxa.symm ▸ mem_singleton_self b0
  have hb0xb : b0 ∈ H.BB xb := hBBxb.symm ▸ mem_singleton_self b0
  have hb0xc : b0 ∈ H.BB xc := hBBxc.symm ▸ mem_singleton_self b0
  have hno_blue_P3 : ∀ u v w, u ∈ ({xa, xb, xc} : Finset (Fin 17)) → v ∈ ({xa, xb, xc} : Finset (Fin 17)) →
      w ∈ ({xa, xb, xc} : Finset (Fin 17)) → u ≠ v → v ≠ w → u ≠ w →
      (c H.Bl).Adj u v → (c H.Bl).Adj v w → False := by
    have hB : ∀ x ∈ ({xa, xb, xc} : Finset (Fin 17)), x ∈ H.O ∧ (c H.Bl).Adj x wa ∧ b0 ∈ H.BB x := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨oxa, eba, hb0xa⟩
      · exact ⟨oxb, ebb, hb0xb⟩
      · exact ⟨oxc, ebc, hb0xc⟩
    intro u v w hu hv hw huv hvw huw eb1 eb2
    obtain ⟨ou, ebu, hb0u⟩ := hB u hu; obtain ⟨ov, ebv, _⟩ := hB v hv; obtain ⟨ow, ebw, _⟩ := hB w hw
    exact H.cyc H.Bl
      (L1F.nd5 (H.neOB ou hb0B).symm (H.neOB ov hb0B).symm (H.neOB ow hb0B).symm (H.neOB owa hb0B).symm
        huv huw ebu.ne hvw ebv.ne ebw.ne)
      (mem_nb.1 hb0u).2.symm eb1 eb2 ebw (mem_nb.1 hb0wa).2
  rcases H.cov xa wb (neWb xa hxa) with era | eba' | ega
  · have erb : (c H.R).Adj xb wb := (H.cov xb wb (neWb xb hxb)).resolve_right
      (not_or.2 ⟨hnb_b, fun eg => hnotRG xa xb hxa hxb hxaB hab era eg⟩)
    have erc : (c H.R).Adj xc wb := (H.cov xc wb (neWb xc hxc)).resolve_right
      (not_or.2 ⟨hnb_c, fun eg => hnotRG xa xc hxa hxc hxaB hac era eg⟩)
    have hGAa' := hGA3_of_R xa hxa hxaB era
    have hGAb' := hGA3_of_R xb hxb hxbB erb
    have hng : ∀ u v t, u ∈ H.GA' → v ∈ H.GA' → t ∈ H.GA' → H.GA u = H.A → u ≠ v → u ≠ t → v ≠ t → ¬ (c H.G).Adj u v := by
      intro u v t hu hv ht hGAu huv hut hvt eg
      have hcard := (H.gEdge_GA (mem_sdiff.1 hu).1 (mem_sdiff.1 hv).1 (mem_sdiff.1 ht).1 huv hut hvt eg).1
      rw [hGAu, H.cA] at hcard; omega
    have hRBne : ∀ x ∈ H.GA', H.BB x = {b0} → (H.RB x).Nonempty := by
      intro x hx hBBx
      have ox := H.GA2_O (mem_sdiff.1 hx).1
      have hGBx : (H.GB x).card ≤ 1 := by
        have hnot := (mem_sdiff.1 hx).2
        have : ¬ 2 ≤ (H.GB x).card := fun h => hnot (mem_filter.2 ⟨ox, h⟩); omega
      have hs := H.sumB ox; rw [hBBx, card_singleton] at hs
      exact card_pos.1 (by omega)
    have hno_red_P3 : ∀ u v w, u ∈ H.GA' → v ∈ H.GA' → w ∈ H.GA' →
        H.BB u = {b0} → H.BB v = {b0} → H.BB w = {b0} →
        u ≠ v → v ≠ w → u ≠ w →
        (c H.R).Adj u wb → (c H.R).Adj v wb → (c H.R).Adj w wb →
        (c H.R).Adj u v → (c H.R).Adj v w → False := by
      intro u v w hu hv hw hBu hBv hBw huv hvw huw eru _ erw er1 er2
      have ou := H.GA2_O (mem_sdiff.1 hu).1; have ov := H.GA2_O (mem_sdiff.1 hv).1; have ow := H.GA2_O (mem_sdiff.1 hw).1
      obtain ⟨bu, hbu⟩ := hRBne u hu hBu; obtain ⟨bv, hbv⟩ := hRBne v hv hBv; obtain ⟨bw, hbw⟩ := hRBne w hw hBw
      have hbuv : bu = bv := H.R1B ou ov huv er1 hbu hbv
      have hbvw : bv = bw := H.R1B ov ow hvw er2 hbv hbw
      subst hbuv; subst hbvw
      have hbuB := (mem_nb.1 hbu).1
      exact H.cyc H.R
        (L1F.nd5 (H.neOB ou hbuB).symm (H.neOB owb hbuB).symm (H.neOB ow hbuB).symm (H.neOB ov hbuB).symm
          (neWb u hu) huw huv (neWb w hw).symm (neWb v hv).symm hvw.symm)
        (mem_nb.1 hbu).2.symm eru erw.symm er2.symm (mem_nb.1 hbv).2
    have hab' : (c H.R).Adj xa xb ∨ (c H.Bl).Adj xa xb := (H.cov xa xb hab).imp_right (fun h => h.resolve_right (hng xa xb xc hxa hxb hxc hGAa' hab hac hbc))
    have hbc' : (c H.R).Adj xb xc ∨ (c H.Bl).Adj xb xc := (H.cov xb xc hbc).imp_right (fun h => h.resolve_right (hng xb xc xa hxb hxc hxa hGAb' hbc hab.symm hac.symm))
    have hac' : (c H.R).Adj xa xc ∨ (c H.Bl).Adj xa xc := (H.cov xa xc hac).imp_right (fun h => h.resolve_right (hng xa xc xb hxa hxc hxb hGAa' hac hab hbc.symm))
    have ma : xa ∈ ({xa, xb, xc} : Finset (Fin 17)) := by simp
    have mb : xb ∈ ({xa, xb, xc} : Finset (Fin 17)) := by simp
    have mc : xc ∈ ({xa, xb, xc} : Finset (Fin 17)) := by simp
    rcases hab' with rab | bab <;> rcases hbc' with rbc | bbc <;> rcases hac' with rac | bac
    · exact hno_red_P3 xa xb xc hxa hxb hxc hBBxa hBBxb hBBxc hab hbc hac era erb erc rab rbc
    · exact hno_red_P3 xa xb xc hxa hxb hxc hBBxa hBBxb hBBxc hab hbc hac era erb erc rab rbc
    · exact hno_red_P3 xb xa xc hxb hxa hxc hBBxb hBBxa hBBxc hab.symm hac hbc erb era erc rab.symm rac
    · exact hno_blue_P3 xb xc xa mb mc ma hbc hac.symm hab.symm bbc bac.symm
    · exact hno_red_P3 xa xc xb hxa hxc hxb hBBxa hBBxc hBBxb hac hbc.symm hab era erc erb rac rbc.symm
    · exact hno_blue_P3 xb xa xc mb ma mc hab.symm hac hbc bab.symm bac
    · exact hno_blue_P3 xa xb xc ma mb mc hab hbc hac bab bbc
    · exact hno_blue_P3 xa xb xc ma mb mc hab hbc hac bab bbc
  · exact absurd eba' hnb_a
  · have egb : (c H.G).Adj xb wb := (H.cov xb wb (neWb xb hxb)).resolve_left
      (fun er => hnotRG xb xa hxb hxa hxbB hab.symm er ega) |>.resolve_left hnb_b
    have egc : (c H.G).Adj xc wb := (H.cov xc wb (neWb xc hxc)).resolve_left
      (fun er => hnotRG xc xa hxc hxa hxcB hac.symm er ega) |>.resolve_left hnb_c
    have hb1B := (mem_nb.1 hb1Ra).1
    obtain ⟨b2, hb2B, hb20, hb21⟩ := third3 H.cB (a := b0) (a' := b1)
    obtain ⟨_, _, ha3Ra, hb2Ra, hb1Ga⟩ :=
      H.WA2_2XB_green_struct hwa hwb hxa hxb hab hxaB hxbB ha3A hRAa hGAb hb0B hb2B hb20 hb21 hBBa hBBxa hBBxb hb1Ra ega egb
    obtain ⟨_, _, ha3Rb, hb2Rb, hb1Gb⟩ :=
      H.WA2_2XB_green_struct hwa hwb hxb hxa hab.symm hxbB hxaB ha3A hRAa hGAb hb0B hb2B hb20 hb21 hBBa hBBxb hBBxa hb1Ra egb ega
    obtain ⟨_, _, ha3Rc, hb2Rc, hb1Gc⟩ :=
      H.WA2_2XB_green_struct hwa hwb hxc hxa hac.symm hxcB hxaB ha3A hRAa hGAb hb0B hb2B hb20 hb21 hBBa hBBxc hBBxa hb1Ra egc ega
    have hno_g : ∀ u v w, u ∈ ({xa, xb, xc} : Finset (Fin 17)) → v ∈ ({xa, xb, xc} : Finset (Fin 17)) →
        w ∈ ({xa, xb, xc} : Finset (Fin 17)) → u ≠ v → v ≠ w → u ≠ w → ¬ (c H.G).Adj u v := by
      have hG : ∀ x ∈ ({xa, xb, xc} : Finset (Fin 17)), x ∈ H.O ∧ (c H.G).Adj x wb ∧ b1 ∈ H.GB x := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨oxa, ega, hb1Ga⟩
        · exact ⟨oxb, egb, hb1Gb⟩
        · exact ⟨oxc, egc, hb1Gc⟩
      intro u v w hu hv hw huv hvw huw eguv
      obtain ⟨ou, egu, hb1u⟩ := hG u hu; obtain ⟨ov, egv, _⟩ := hG v hv; obtain ⟨ow, egw, hb1w⟩ := hG w hw
      exact H.cyc H.G
        (L1F.nd5 (H.neOB ou hb1B).symm (H.neOB ov hb1B).symm (H.neOB owb hb1B).symm (H.neOB ow hb1B).symm
          huv egu.ne huw egv.ne hvw egw.ne.symm)
        (mem_nb.1 hb1u).2.symm eguv egv egw.symm (mem_nb.1 hb1w).2
    have hno_rP3 : ∀ u v w, u ∈ ({xa, xb, xc} : Finset (Fin 17)) → v ∈ ({xa, xb, xc} : Finset (Fin 17)) →
        w ∈ ({xa, xb, xc} : Finset (Fin 17)) → u ≠ v → v ≠ w → u ≠ w →
        (c H.R).Adj u v → (c H.R).Adj v w → False := by
      have hR : ∀ x ∈ ({xa, xb, xc} : Finset (Fin 17)), x ∈ H.O ∧ a3 ∈ H.RA x ∧ b2 ∈ H.RB x := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨oxa, ha3Ra, hb2Ra⟩
        · exact ⟨oxb, ha3Rb, hb2Rb⟩
        · exact ⟨oxc, ha3Rc, hb2Rc⟩
      intro u v w hu hv hw huv hvw huw _ er2
      obtain ⟨ou, ha3u, hb2u⟩ := hR u hu; obtain ⟨ov, ha3v, _⟩ := hR v hv; obtain ⟨ow, _, hb2w⟩ := hR w hw
      exact H.cyc H.R
        (L1F.nd5 (H.neOA ou ha3A).symm (H.neAB ha3A hb2B) (H.neOA ow ha3A).symm (H.neOA ov ha3A).symm
          (H.neOB ou hb2B) huw huv (H.neOB ow hb2B).symm (H.neOB ov hb2B).symm hvw.symm)
        (mem_nb.1 ha3u).2.symm (mem_nb.1 hb2u).2 (mem_nb.1 hb2w).2.symm er2.symm (mem_nb.1 ha3v).2
    have ma : xa ∈ ({xa, xb, xc} : Finset (Fin 17)) := by simp
    have mb : xb ∈ ({xa, xb, xc} : Finset (Fin 17)) := by simp
    have mc : xc ∈ ({xa, xb, xc} : Finset (Fin 17)) := by simp
    have hab' : (c H.R).Adj xa xb ∨ (c H.Bl).Adj xa xb := (H.cov xa xb hab).imp_right (fun h => h.resolve_right (hno_g xa xb xc ma mb mc hab hbc hac))
    have hbc' : (c H.R).Adj xb xc ∨ (c H.Bl).Adj xb xc := (H.cov xb xc hbc).imp_right (fun h => h.resolve_right (hno_g xb xc xa mb mc ma hbc hac.symm hab.symm))
    have hac' : (c H.R).Adj xa xc ∨ (c H.Bl).Adj xa xc := (H.cov xa xc hac).imp_right (fun h => h.resolve_right (hno_g xa xc xb ma mc mb hac hbc.symm hab))
    rcases hab' with rab | bab <;> rcases hbc' with rbc | bbc <;> rcases hac' with rac | bac
    · exact hno_rP3 xa xb xc ma mb mc hab hbc hac rab rbc
    · exact hno_rP3 xa xb xc ma mb mc hab hbc hac rab rbc
    · exact hno_rP3 xb xa xc mb ma mc hab.symm hac hbc rab.symm rac
    · exact hno_blue_P3 xb xc xa mb mc ma hbc hac.symm hab.symm bbc bac.symm
    · exact hno_rP3 xa xc xb ma mc mb hac hbc.symm hab rac rbc.symm
    · exact hno_blue_P3 xb xa xc mb ma mc hab.symm hac hbc bab.symm bac
    · exact hno_blue_P3 xa xb xc ma mb mc hab hbc hac bab bbc
    · exact hno_blue_P3 xa xb xc ma mb mc hab hbc hac bab bbc

theorem not_1R2B_WA2 (hR1 : 1 ≤ (H.GA' \ H.UB).card) (hB2 : 2 ≤ (H.GA' ∩ H.UB).card)
    (hW2 : 2 ≤ H.WA.card) : False := by
  obtain ⟨w1, hw1⟩ := card_pos.1 (by omega : 0 < H.WA.card)
  obtain ⟨w2, hw2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.WA) (a := w1); omega : 0 < (H.WA.erase w1).card)
  rw [mem_erase] at hw2'; obtain ⟨h21, hw2⟩ := hw2'; have h12 := h21.symm
  obtain ⟨r, hr⟩ := card_pos.1 (by omega : 0 < (H.GA' \ H.UB).card)
  have hrG := (mem_sdiff.1 hr).1; have hrnB := (mem_sdiff.1 hr).2
  obtain ⟨x1, hx1⟩ := card_pos.1 (by omega : 0 < (H.GA' ∩ H.UB).card)
  obtain ⟨x2, hx2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA' ∩ H.UB) (a := x1); omega : 0 < ((H.GA' ∩ H.UB).erase x1).card)
  rw [mem_erase] at hx2'; obtain ⟨hx21, hx2⟩ := hx2'; have hx12 := hx21.symm
  have hx1G := (mem_inter.1 hx1).1; have hx1B := (mem_inter.1 hx1).2
  have hx2G := (mem_inter.1 hx2).1; have hx2B := (mem_inter.1 hx2).2
  have hrx1 : r ≠ x1 := fun h => hrnB (h ▸ hx1B)
  have hrx2 : r ≠ x2 := fun h => hrnB (h ▸ hx2B)
  have neW : ∀ x ∈ H.GA', ∀ w ∈ H.WA, x ≠ w := fun x hx w hw h =>
    (mem_sdiff.1 (mem_inter.1 hw).1).2 (by rw [← h]; exact mem_union_left _ (mem_sdiff.1 hx).1)
  have hex : ∃ wa wb xa xb, wa ∈ H.WA ∧ wb ∈ H.WA ∧ wa ≠ wb ∧
      xa ∈ H.GA' ∧ xb ∈ H.GA' ∧ xa ∈ H.UB ∧ xb ∈ H.UB ∧
      xa ≠ xb ∧ r ≠ xa ∧ r ≠ xb ∧ (c H.Bl).Adj xa wa := by
    by_contra hno; push Not at hno
    have ox1 := H.GA2_O (mem_sdiff.1 hx1G).1; have ox2 := H.GA2_O (mem_sdiff.1 hx2G).1
    have h1nA : x1 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hx1B
    have h2nA : x2 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hx2B
    exact H.WA2_R1_not_UA_le1 hw1 hw2 h12 ox1 ox2 h1nA h2nA
      (neW x1 hx1G w1 hw1) (neW x1 hx1G w2 hw2) (neW x2 hx2G w1 hw1) (neW x2 hx2G w2 hw2) hx12
      (hno w1 w2 x1 x2 hw1 hw2 h12 hx1G hx2G hx1B hx2B hx12 hrx1 hrx2)
      (hno w2 w1 x1 x2 hw2 hw1 h21 hx1G hx2G hx1B hx2B hx12 hrx1 hrx2)
      (hno w1 w2 x2 x1 hw1 hw2 h12 hx2G hx1G hx2B hx1B hx21 hrx2 hrx1)
      (hno w2 w1 x2 x1 hw2 hw1 h21 hx2G hx1G hx2B hx1B hx21 hrx2 hrx1)
  obtain ⟨wa, wb, xa, xb, hwa, hwb, hwab, hxa, hxb, hxaB, hxbB, hab, hra, hrb, eba⟩ := hex
  obtain ⟨⟨b0, hb0B, hBBa, hBBxa⟩, ⟨b1, hb1Ra⟩, _, _, hnoBb⟩ :=
    H.WA2_XB_blue_struct hwa hwb hwab hxa hxaB eba
  have ebb : (c H.Bl).Adj xb wa :=
    (H.WA2_XB_blue_forces_GA'_blue hwa hwb hwab hxa hxaB eba hxb hab).resolve_right (hnoBb xb hxbB (neW xb hxb wb hwb))
  obtain ⟨⟨b0', _, hBBa', hBBxb⟩, _, _, _, _⟩ := H.WA2_XB_blue_struct hwa hwb hwab hxb hxbB ebb
  have hb0'_eq : b0' = b0 := singleton_injective (hBBa'.symm.trans hBBa)
  rw [hb0'_eq] at hBBxb
  have or_ : r ∈ H.O := H.GA2_O (mem_sdiff.1 hrG).1
  have hrHB : r ∈ H.HB := H.GA'_not_UB_sub_HB hr
  have hRBr2 : 2 ≤ (H.RB r).card := (mem_filter.1 hrHB).2
  have oxa := H.GA2_O (mem_sdiff.1 hxa).1; have oxb := H.GA2_O (mem_sdiff.1 hxb).1
  have owa := H.W_O (mem_inter.1 hwa).1; have owb := H.W_O (mem_inter.1 hwb).1
  obtain ⟨a3, ha3A, hRAa, hRAb, hGAa, hGAb⟩ := H.WA_pair_struct hwa hwb hwab
  have ha3Ga : a3 ∈ H.GA wa := hGAa.symm ▸ mem_singleton_self a3
  have ha3Gb : a3 ∈ H.GA wb := hGAb.symm ▸ mem_singleton_self a3
  have hRBne : ∀ x ∈ H.GA', H.BB x = {b0} → (H.RB x).Nonempty := by
    intro x hx hBBx
    have ox := H.GA2_O (mem_sdiff.1 hx).1
    have hGBx : (H.GB x).card ≤ 1 := by
      have hnot := (mem_sdiff.1 hx).2
      have : ¬ 2 ≤ (H.GB x).card := fun h => hnot (mem_filter.2 ⟨ox, h⟩); omega
    have hs := H.sumB ox; rw [hBBx, card_singleton] at hs; exact card_pos.1 (by omega)
  have hnr_rx : ∀ x ∈ H.GA', H.BB x = {b0} → r ≠ x → ¬ (c H.R).Adj r x := by
    intro x hx hBBx hrx er
    obtain ⟨bx, hbx⟩ := hRBne x hx hBBx
    have hpos : 0 < ((H.RB r).erase bx).card := by
      have := pred_card_le_card_erase (s := H.RB r) (a := bx); omega
    obtain ⟨br, hbr⟩ := card_pos.1 hpos; rw [mem_erase] at hbr
    exact hbr.1 (H.R1B or_ (H.GA2_O (mem_sdiff.1 hx).1) hrx er hbr.2 hbx)
  have hGA3_of_R : ∀ x ∈ H.GA', x ∈ H.UB → (c H.R).Adj x wb → H.GA x = H.A := by
    intro x hx hxB er
    have ox := H.GA2_O (mem_sdiff.1 hx).1
    have hRAx : H.RA x = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro a ha
      have hpos : 0 < ((H.RA wb).erase a).card := by
        have : (H.RA wb).card = 2 := by rw [hRAb, card_erase_of_mem ha3A, H.cA]
        have := pred_card_le_card_erase (s := H.RA wb) (a := a); omega
      obtain ⟨a', ha'⟩ := card_pos.1 hpos; rw [mem_erase] at ha'
      exact ha'.1 (H.R1A ox owb (neW x hx wb hwb) er ha ha'.2).symm
    exact eq_of_subset_of_card_le (nb_sub c H.G x H.A) (by
      have hs := H.sumA ox; rw [hRAx, H.UB_BA_empty hxB, card_empty] at hs; rw [H.cA]; omega)
  have hnotRG : ∀ x y, x ∈ H.GA' → y ∈ H.GA' → x ∈ H.UB → x ≠ y →
      (c H.R).Adj x wb → (c H.G).Adj y wb → False :=
    fun x y hx hy hxB hxy er eg => H.WA_no_GA3_and_green hwb hx hy hxy ha3Gb (hGA3_of_R x hx hxB er) eg.symm
  have hnb_a := hnoBb xa hxaB (neW xa hxa wb hwb)
  have hnb_b := hnoBb xb hxbB (neW xb hxb wb hwb)
  have hnr_rwa : ¬ (c H.R).Adj r wa := fun er => by
    have hpos : 0 < ((H.RB r).erase b1).card := by
      have := pred_card_le_card_erase (s := H.RB r) (a := b1); omega
    obtain ⟨br, hbr⟩ := card_pos.1 hpos; rw [mem_erase] at hbr
    exact hbr.1 (H.R1B or_ owa (neW r hrG wa hwa) er hbr.2 hb1Ra)
  have hb0xa : b0 ∈ H.BB xa := hBBxa.symm ▸ mem_singleton_self b0
  have hb0xb : b0 ∈ H.BB xb := hBBxb.symm ▸ mem_singleton_self b0
  have hno_both_B : (c H.Bl).Adj r wa → (c H.Bl).Adj r xa → (c H.Bl).Adj r xb → False := fun erwa _ erxb =>
    H.cyc H.Bl
      (L1F.nd5 (H.neOB oxa hb0B).symm (H.neOB owa hb0B).symm (H.neOB or_ hb0B).symm (H.neOB oxb hb0B).symm
        eba.ne hra.symm hab (neW r hrG wa hwa).symm ebb.ne.symm hrb)
      (mem_nb.1 hb0xa).2.symm eba erwa.symm erxb (mem_nb.1 hb0xb).2
  rcases H.cov xa wb (neW xa hxa wb hwb) with era | eba' | ega
  · have erb : (c H.R).Adj xb wb := (H.cov xb wb (neW xb hxb wb hwb)).resolve_right
      (not_or.2 ⟨hnb_b, fun eg => hnotRG xa xb hxa hxb hxaB hab era eg⟩)
    have hGAa' := hGA3_of_R xa hxa hxaB era
    have hGAb' := hGA3_of_R xb hxb hxbB erb
    have ebrwa : (c H.Bl).Adj r wa := (H.cov r wa (neW r hrG wa hwa)).resolve_left hnr_rwa |>.resolve_right
      (fun eg => H.WA_no_GA3_and_green hwa hxa hrG hra.symm ha3Ga hGAa' eg.symm)
    have ebrxa : (c H.Bl).Adj r xa := (H.cov r xa hra).resolve_left (hnr_rx xa hxa hBBxa hra) |>.resolve_right
      (fun eg => by
        have hc := (H.gEdge_GA (mem_sdiff.1 hxa).1 (mem_sdiff.1 hrG).1 (mem_sdiff.1 hxb).1 hra.symm hab hrb eg.symm).1
        rw [hGAa', H.cA] at hc; omega)
    have ebrxb : (c H.Bl).Adj r xb := (H.cov r xb hrb).resolve_left (hnr_rx xb hxb hBBxb hrb) |>.resolve_right
      (fun eg => by
        have hc := (H.gEdge_GA (mem_sdiff.1 hxb).1 (mem_sdiff.1 hrG).1 (mem_sdiff.1 hxa).1 hrb.symm hab.symm hra eg.symm).1
        rw [hGAb', H.cA] at hc; omega)
    exact hno_both_B ebrwa ebrxa ebrxb
  · exact absurd eba' hnb_a
  · have egb : (c H.G).Adj xb wb := (H.cov xb wb (neW xb hxb wb hwb)).resolve_left
      (fun er => hnotRG xb xa hxb hxa hxbB hab.symm er ega) |>.resolve_left hnb_b
    obtain ⟨b2, hb2B, hb20, hb21⟩ := third3 H.cB (a := b0) (a' := b1)
    obtain ⟨_, hGAxa, _, _, _⟩ :=
      H.WA2_2XB_green_struct hwa hwb hxa hxb hab hxaB hxbB ha3A hRAa hGAb hb0B hb2B hb20 hb21 hBBa hBBxa hBBxb hb1Ra ega egb
    obtain ⟨_, hGAxb, _, _, _⟩ :=
      H.WA2_2XB_green_struct hwa hwb hxb hxa hab.symm hxbB hxaB ha3A hRAa hGAb hb0B hb2B hb20 hb21 hBBa hBBxb hBBxa hb1Ra egb ega
    have hng_rx : ∀ u v, u ∈ H.GA' → v ∈ H.GA' → H.GA u = H.A.erase a3 → H.GA v = H.A.erase a3 →
        r ≠ u → r ≠ v → u ≠ v → ¬ (c H.G).Adj r u := by
      intro u v hu hv hGu hGv hru hrv huv eg
      have hg := H.gEdge_GA (mem_sdiff.1 hrG).1 (mem_sdiff.1 hu).1 (mem_sdiff.1 hv).1 hru hrv huv eg
      exact hg.2.2.2 (hGv.trans (hGu.symm.trans hg.2.1.symm))
    have ebrxa : (c H.Bl).Adj r xa := (H.cov r xa hra).resolve_left (hnr_rx xa hxa hBBxa hra) |>.resolve_right
      (hng_rx xa xb hxa hxb hGAxa hGAxb hra hrb hab)
    have ebrxb : (c H.Bl).Adj r xb := (H.cov r xb hrb).resolve_left (hnr_rx xb hxb hBBxb hrb) |>.resolve_right
      (hng_rx xb xa hxb hxa hGAxb hGAxa hrb hra hab.symm)
    have egrwa : (c H.G).Adj r wa := (H.cov r wa (neW r hrG wa hwa)).resolve_left hnr_rwa |>.resolve_left
      (fun eb => hno_both_B eb ebrxa ebrxb)
    have h2r : 2 ≤ (H.GA r).card := (mem_filter.1 (mem_sdiff.1 hrG).1).2
    have hpos : 0 < ((H.GA r).erase a3).card := by
      have := pred_card_le_card_erase (s := H.GA r) (a := a3); omega
    obtain ⟨a, ha⟩ := card_pos.1 hpos; rw [mem_erase] at ha
    have haA := (mem_nb.1 ha.2).1
    have haGxa : a ∈ H.GA xa := hGAxa.symm ▸ mem_erase.2 ⟨ha.1, haA⟩
    have egab : (c H.G).Adj wa wb := H.WA_green_clique hwa hwb hwab
    exact H.cyc H.G
      (L1F.nd5 (H.neOA or_ haA).symm (H.neOA owa haA).symm (H.neOA owb haA).symm (H.neOA oxa haA).symm
        (neW r hrG wa hwa) (neW r hrG wb hwb) hra hwab eba.ne.symm (neW xa hxa wb hwb).symm)
      (mem_nb.1 ha.2).2.symm egrwa egab ega.symm (mem_nb.1 haGxa).2

theorem WA_XR_not_UA_blue {w u v a3 : Fin 17}
    (hw : w ∈ H.WA) (hu : u ∈ H.GA' \ H.UB) (hv : v ∈ H.GA' \ H.UB) (huv : u ≠ v)
    (hunA : u ∉ H.UA) (hvnA : v ∉ H.UA)
    (ha3A : a3 ∈ H.A) (hRAw : H.RA w = H.A.erase a3) (hGAw : H.GA w = {a3}) :
    (c H.Bl).Adj u w ∨ (c H.Bl).Adj v w := by
  by_contra hno; push Not at hno; obtain ⟨hnbu, hnbv⟩ := hno
  have huG := (mem_sdiff.1 hu).1; have hvG := (mem_sdiff.1 hv).1
  have ow := H.W_O (mem_inter.1 hw).1
  have ou := H.GA2_O (mem_sdiff.1 huG).1; have ov := H.GA2_O (mem_sdiff.1 hvG).1
  have huw : u ≠ w := fun h => (mem_sdiff.1 (mem_inter.1 hw).1).2 (by rw [← h]; exact mem_union_left _ (mem_sdiff.1 huG).1)
  have hvw : v ≠ w := fun h => (mem_sdiff.1 (mem_inter.1 hw).1).2 (by rw [← h]; exact mem_union_left _ (mem_sdiff.1 hvG).1)
  obtain ⟨hGB_eq, hGB_c1⟩ := H.XR_same_GB hu hv huv
  obtain ⟨b0, hb0u⟩ := card_pos.1 (by omega : 0 < (H.GB u).card)
  have hb0v : b0 ∈ H.GB v := hGB_eq ▸ hb0u
  have hb0B := (mem_nb.1 hb0u).1
  have hBBu : H.BB u = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro b hb
    exact (mem_sdiff.1 hu).2 (mem_filter.2 ⟨ou, ⟨b, hb⟩⟩)
  have hBBv : H.BB v = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro b hb
    exact (mem_sdiff.1 hv).2 (mem_filter.2 ⟨ov, ⟨b, hb⟩⟩)
  have hRBu : H.RB u = H.B.erase b0 := eq_of_subset_of_card_le
    (fun b hb => mem_erase.2 ⟨fun h => H.dRG _ _ ⟨(mem_nb.1 hb).2, h ▸ (mem_nb.1 hb0u).2⟩, (mem_nb.1 hb).1⟩)
    (by have hs := H.sumB ou; rw [hBBu, card_empty, hGB_c1] at hs; rw [card_erase_of_mem hb0B, H.cB]; omega)
  have hRBv : H.RB v = H.B.erase b0 := eq_of_subset_of_card_le
    (fun b hb => mem_erase.2 ⟨fun h => H.dRG _ _ ⟨(mem_nb.1 hb).2, h ▸ (mem_nb.1 hb0v).2⟩, (mem_nb.1 hb).1⟩)
    (by have hs := H.sumB ov; rw [hBBv, card_empty, ← hGB_eq, hGB_c1] at hs; rw [card_erase_of_mem hb0B, H.cB]; omega)
  have ha3Gw : a3 ∈ H.GA w := hGAw.symm ▸ mem_singleton_self a3
  have hGA3_of_R : ∀ x, x ∈ H.GA' \ H.UB → x ∉ H.UA → (c H.R).Adj x w → H.GA x = H.A := by
    intro x hx hxnA er
    have ox := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hx).1).1
    have hxw : x ≠ w := er.ne
    have hRAx : H.RA x = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro a ha
      have hpos : 0 < ((H.RA w).erase a).card := by
        have : (H.RA w).card = 2 := by rw [hRAw, card_erase_of_mem ha3A, H.cA]
        have := pred_card_le_card_erase (s := H.RA w) (a := a); omega
      obtain ⟨a', ha'⟩ := card_pos.1 hpos; rw [mem_erase] at ha'
      exact ha'.1 (H.R1A ox ow hxw er ha ha'.2).symm
    have hBAx : H.BA x = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro a ha; exact hxnA (mem_filter.2 ⟨ox, ⟨a, ha⟩⟩)
    exact eq_of_subset_of_card_le (nb_sub c H.G x H.A) (by
      have hs := H.sumA ox; rw [hRAx, hBAx, card_empty] at hs; rw [H.cA]; omega)
  rcases H.cov u w huw with eru | ebu | egu
  · rcases H.cov v w hvw with erv | ebv | egv
    · obtain ⟨b1, hb1⟩ := card_pos.1 (by rw [card_erase_of_mem hb0B, H.cB]; omega : 0 < (H.B.erase b0).card)
      obtain ⟨b2, hb2⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.B.erase b0) (a := b1); rw [card_erase_of_mem hb0B, H.cB] at this; omega : 0 < ((H.B.erase b0).erase b1).card)
      rw [mem_erase] at hb2
      have hb1B := (mem_erase.1 hb1).2; have hb2B := (mem_erase.1 hb2.2).2
      exact H.cyc H.R
        (L1F.nd5 (H.neOB ou hb1B).symm (H.neOB ow hb1B).symm (H.neOB ov hb1B).symm hb2.1.symm
          huw huv (H.neOB ou hb2B) hvw.symm (H.neOB ow hb2B) (H.neOB ov hb2B))
        (mem_nb.1 (hRBu.symm ▸ hb1)).2.symm eru erv.symm (mem_nb.1 (hRBv.symm ▸ hb2.2)).2 (H.rB b2 hb2B b1 hb1B hb2.1)
    · exact absurd ebv hnbv
    · exact H.WA_no_GA3_and_green hw huG hvG huv ha3Gw (hGA3_of_R u hu hunA eru) egv.symm
  · exact absurd ebu hnbu
  · rcases H.cov v w hvw with erv | ebv | egv
    · exact H.WA_no_GA3_and_green hw hvG huG huv.symm ha3Gw (hGA3_of_R v hv hvnA erv) egu.symm
    · exact absurd ebv hnbv
    · have hcase_a3 : ∀ x y, x ∈ H.GA' \ H.UB → y ∈ H.GA' \ H.UB → x ≠ y →
          (c H.G).Adj x w → (c H.G).Adj y w → b0 ∈ H.GB x → b0 ∈ H.GB y → a3 ∈ H.GA x → False := by
        intro x y hx hy hxy egx egy hb0x hb0y ha3Gx
        have ox := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hx).1).1
        have oy := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hy).1).1
        have h2y : 2 ≤ (H.GA y).card := (mem_filter.1 (mem_sdiff.1 (mem_sdiff.1 hy).1).1).2
        have hpos : 0 < ((H.GA y).erase a3).card := by
          have := pred_card_le_card_erase (s := H.GA y) (a := a3); omega
        obtain ⟨a1, ha1⟩ := card_pos.1 hpos; rw [mem_erase] at ha1
        have ha1A := (mem_nb.1 ha1.2).1
        by_cases ha1Gx : a1 ∈ H.GA x
        · exact H.cyc H.G
            (L1F.nd5 (H.neOA ox ha3A).symm ha1.1.symm (H.neOA oy ha3A).symm (H.neOA ow ha3A).symm
              (H.neOA ox ha1A) hxy egx.ne (H.neOA oy ha1A).symm (H.neOA ow ha1A).symm egy.ne)
            (mem_nb.1 ha3Gx).2.symm (mem_nb.1 ha1Gx).2 (mem_nb.1 ha1.2).2.symm egy (mem_nb.1 ha3Gw).2
        · by_cases ha3Gy : a3 ∈ H.GA y
          · exact H.cyc H.G
              (L1F.nd5 (H.neOA ox ha3A).symm (H.neAB ha3A hb0B) (H.neOA oy ha3A).symm (H.neOA ow ha3A).symm
                (H.neOB ox hb0B) hxy egx.ne (H.neOB oy hb0B).symm (H.neOB ow hb0B).symm egy.ne)
              (mem_nb.1 ha3Gx).2.symm (mem_nb.1 hb0x).2 (mem_nb.1 hb0y).2.symm egy (mem_nb.1 ha3Gw).2
          · have hGy : H.GA y = H.A.erase a3 := eq_of_subset_of_card_le
              (fun a ha => mem_erase.2 ⟨fun h => ha3Gy (h ▸ ha), (mem_nb.1 ha).1⟩)
              (by rw [card_erase_of_mem ha3A, H.cA]; exact h2y)
            have h2x : 2 ≤ (H.GA x).card := (mem_filter.1 (mem_sdiff.1 (mem_sdiff.1 hx).1).1).2
            have hpos2 : 0 < ((H.GA x).erase a3).card := by
              have := pred_card_le_card_erase (s := H.GA x) (a := a3); omega
            obtain ⟨a2, ha2⟩ := card_pos.1 hpos2; rw [mem_erase] at ha2
            have ha2A := (mem_nb.1 ha2.2).1
            have ha2Gy : a2 ∈ H.GA y := hGy.symm ▸ mem_erase.2 ⟨ha2.1, ha2A⟩
            exact H.cyc H.G
              (L1F.nd5 (H.neOA ox ha3A).symm ha2.1.symm (H.neOA oy ha3A).symm (H.neOA ow ha3A).symm
                (H.neOA ox ha2A) hxy egx.ne (H.neOA oy ha2A).symm (H.neOA ow ha2A).symm egy.ne)
              (mem_nb.1 ha3Gx).2.symm (mem_nb.1 ha2.2).2 (mem_nb.1 ha2Gy).2.symm egy (mem_nb.1 ha3Gw).2
      by_cases ha3u : a3 ∈ H.GA u
      · exact hcase_a3 u v hu hv huv egu egv hb0u hb0v ha3u
      · by_cases ha3v : a3 ∈ H.GA v
        · exact hcase_a3 v u hv hu huv.symm egv egu hb0v hb0u ha3v
        · have ha3Ru : a3 ∈ H.RA u := mem_nb.2 ⟨ha3A, H.isR (H.neOA ou ha3A)
            (fun eb => hunA (mem_filter.2 ⟨ou, ⟨a3, mem_nb.2 ⟨ha3A, eb⟩⟩⟩))
            (fun eg => ha3u (mem_nb.2 ⟨ha3A, eg⟩))⟩
          have ha3Rv : a3 ∈ H.RA v := mem_nb.2 ⟨ha3A, H.isR (H.neOA ov ha3A)
            (fun eb => hvnA (mem_filter.2 ⟨ov, ⟨a3, mem_nb.2 ⟨ha3A, eb⟩⟩⟩))
            (fun eg => ha3v (mem_nb.2 ⟨ha3A, eg⟩))⟩
          obtain ⟨b1, hb1⟩ := card_pos.1 (by rw [card_erase_of_mem hb0B, H.cB]; omega : 0 < (H.B.erase b0).card)
          obtain ⟨b2, hb2⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.B.erase b0) (a := b1); rw [card_erase_of_mem hb0B, H.cB] at this; omega : 0 < ((H.B.erase b0).erase b1).card)
          rw [mem_erase] at hb2
          have hb1B := (mem_erase.1 hb1).2; have hb2B := (mem_erase.1 hb2.2).2
          exact H.cyc H.R
            (L1F.nd5 hb2.1.symm (H.neOB ov hb1B).symm (H.neAB ha3A hb1B).symm (H.neOB ou hb1B).symm
              (H.neOB ov hb2B).symm (H.neAB ha3A hb2B).symm (H.neOB ou hb2B).symm
              (H.neOA ov ha3A) huv.symm (H.neOA ou ha3A).symm)
            (H.rB b1 hb1B b2 hb2B hb2.1.symm) (mem_nb.1 (hRBv.symm ▸ hb2.2)).2.symm
            (mem_nb.1 ha3Rv).2 (mem_nb.1 ha3Ru).2.symm (mem_nb.1 (hRBu.symm ▸ hb1)).2

theorem not_3R0B_WA2 (hR3 : 3 ≤ (H.GA' \ H.UB).card) (hW2 : 2 ≤ H.WA.card) : False := by
  obtain ⟨w1, hw1⟩ := card_pos.1 (by omega : 0 < H.WA.card)
  obtain ⟨w2, hw2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.WA) (a := w1); omega : 0 < (H.WA.erase w1).card)
  rw [mem_erase] at hw2'; obtain ⟨h21, hw2⟩ := hw2'; have h12 := h21.symm
  obtain ⟨r1, hr1⟩ := card_pos.1 (by omega : 0 < (H.GA' \ H.UB).card)
  obtain ⟨r2, hr2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA' \ H.UB) (a := r1); omega : 0 < ((H.GA' \ H.UB).erase r1).card)
  rw [mem_erase] at hr2'; obtain ⟨hr21, hr2⟩ := hr2'; have hr12 := hr21.symm
  obtain ⟨r3, hr3'⟩ := card_pos.1 (by have := erase2 (H.GA' \ H.UB) r1 r2; omega : 0 < (((H.GA' \ H.UB).erase r1).erase r2).card)
  rw [mem_erase, mem_erase] at hr3'; obtain ⟨hr32, hr31, hr3⟩ := hr3'
  have ow1 := H.W_O (mem_inter.1 hw1).1; have ow2 := H.W_O (mem_inter.1 hw2).1
  obtain ⟨a3, ha3A, hRA1, hRA2, hGA1, hGA2⟩ := H.WA_pair_struct hw1 hw2 h12
  have eg12 : (c H.G).Adj w1 w2 := H.WA_green_clique hw1 hw2 h12
  have neW : ∀ r ∈ H.GA' \ H.UB, ∀ w ∈ H.WA, r ≠ w := fun r hr w hw h =>
    (mem_sdiff.1 (mem_inter.1 hw).1).2 (by rw [← h]; exact mem_union_left _ (mem_sdiff.1 (mem_sdiff.1 hr).1).1)
  have eb12 : (c H.Bl).Adj r1 r2 := H.XR_blue_clique hR3 hr1 hr2 hr12
  have eb23 : (c H.Bl).Adj r2 r3 := H.XR_blue_clique hR3 hr2 hr3 hr32.symm
  have eb13 : (c H.Bl).Adj r1 r3 := H.XR_blue_clique hR3 hr1 hr3 hr31.symm
  have hnot_two_UA : ∀ u v, u ∈ H.GA' \ H.UB → v ∈ H.GA' \ H.UB → u ≠ v →
      (c H.Bl).Adj u v → u ∈ H.UA → v ∈ H.UA → False := by
    intro u v hu hv huv ebuv huA hvA
    have ou := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hu).1).1
    have ov := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hv).1).1
    obtain ⟨a0, ha0A, hBAu, hBAv⟩ := H.blue_UA_eq_singleton huA hvA ebuv
    have ha0u : a0 ∈ H.BA u := hBAu.symm ▸ mem_singleton_self a0
    have ha0v : a0 ∈ H.BA v := hBAv.symm ▸ mem_singleton_self a0
    have hnb : ∀ x y w, x ∈ H.O → y ∈ H.O → w ∈ H.WA → x ≠ y → (c H.Bl).Adj x y →
        a0 ∈ H.BA y → ¬ (c H.Bl).Adj x w := by
      intro x y w ox oy hw hxy ebxy ha0y ebxw
      obtain ⟨bw, hbw⟩ := (mem_filter.1 (mem_inter.1 hw).2).2
      have hbwB := (mem_nb.1 hbw).1; have ow := H.W_O (mem_inter.1 hw).1
      have hyw : y ≠ w := fun h => by
        have hny : y ∉ H.UB := fun h' => (Finset.disjoint_left.1 H.disj_UA_UB (mem_filter.2 ⟨oy, ⟨a0, ha0y⟩⟩)) h'
        exact hny (h ▸ (mem_inter.1 hw).2)
      exact H.cyc H.Bl
        (L1F.nd5 (H.neOA oy ha0A).symm (H.neOA ox ha0A).symm (H.neOA ow ha0A).symm (H.neAB ha0A hbwB)
          hxy.symm hyw (H.neOB oy hbwB) ebxw.ne (H.neOB ox hbwB) (H.neOB ow hbwB))
        (mem_nb.1 ha0y).2.symm ebxy.symm ebxw (mem_nb.1 hbw).2 (H.bAB a0 ha0A bw hbwB).symm
    have hnb_u1 := hnb u v w1 ou ov hw1 huv ebuv ha0v
    have hnb_u2 := hnb u v w2 ou ov hw2 huv ebuv ha0v
    have hnb_v1 := hnb v u w1 ov ou hw1 huv.symm ebuv.symm ha0u
    have hnb_v2 := hnb v u w2 ov ou hw2 huv.symm ebuv.symm ha0u
    obtain ⟨hGBeq, hGB1⟩ := H.XR_same_GB hu hv huv
    obtain ⟨b0, hb0u⟩ := card_pos.1 (by omega : 0 < (H.GB u).card)
    have hb0v : b0 ∈ H.GB v := hGBeq ▸ hb0u; have hb0B := (mem_nb.1 hb0u).1
    have hRBu : H.RB u = H.B.erase b0 := eq_of_subset_of_card_le
      (fun b hb => mem_erase.2 ⟨fun h => H.dRG _ _ ⟨(mem_nb.1 hb).2, h ▸ (mem_nb.1 hb0u).2⟩, (mem_nb.1 hb).1⟩)
      (by have hs := H.sumB ou; have hBB : H.BB u = ∅ := H.UA_BB_empty huA; rw [hBB, card_empty, hGB1] at hs; rw [card_erase_of_mem hb0B, H.cB]; omega)
    have hRBv : H.RB v = H.B.erase b0 := eq_of_subset_of_card_le
      (fun b hb => mem_erase.2 ⟨fun h => H.dRG _ _ ⟨(mem_nb.1 hb).2, h ▸ (mem_nb.1 hb0v).2⟩, (mem_nb.1 hb).1⟩)
      (by have hs := H.sumB ov; have hBB : H.BB v = ∅ := H.UA_BB_empty hvA; rw [hBB, card_empty, ← hGBeq, hGB1] at hs; rw [card_erase_of_mem hb0B, H.cB]; omega)
    have hGAu : H.GA u = H.A.erase a0 := eq_of_subset_of_card_le
      (fun a ha => mem_erase.2 ⟨fun h => H.dBG _ _ ⟨(mem_nb.1 ha0u).2, h ▸ (mem_nb.1 ha).2⟩, (mem_nb.1 ha).1⟩)
      (by rw [card_erase_of_mem ha0A, H.cA]; exact (mem_filter.1 (mem_sdiff.1 (mem_sdiff.1 hu).1).1).2)
    have hGAv : H.GA v = H.A.erase a0 := eq_of_subset_of_card_le
      (fun a ha => mem_erase.2 ⟨fun h => H.dBG _ _ ⟨(mem_nb.1 ha0v).2, h ▸ (mem_nb.1 ha).2⟩, (mem_nb.1 ha).1⟩)
      (by rw [card_erase_of_mem ha0A, H.cA]; exact (mem_filter.1 (mem_sdiff.1 (mem_sdiff.1 hv).1).1).2)
    have hrow : ∀ x, x ∈ H.GA' \ H.UB → ¬ ((c H.R).Adj x w1 ∧ (c H.R).Adj x w2) := by
      rintro x hx ⟨er1, er2⟩
      have ox := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hx).1).1
      obtain ⟨a1, ha1⟩ := card_pos.1 (by rw [card_erase_of_mem ha3A, H.cA]; omega : 0 < (H.A.erase a3).card)
      obtain ⟨a2, ha2⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.A.erase a3) (a := a1); rw [card_erase_of_mem ha3A, H.cA] at this; omega : 0 < ((H.A.erase a3).erase a1).card)
      rw [mem_erase] at ha2
      have ha1A := (mem_erase.1 ha1).2; have ha2A := (mem_erase.1 ha2.2).2
      exact H.cyc H.R
        (L1F.nd5 (H.neOA ow1 ha1A).symm (H.neOA ox ha1A).symm (H.neOA ow2 ha1A).symm ha2.1.symm
          er1.ne.symm h12 (H.neOA ow1 ha2A) er2.ne (H.neOA ox ha2A) (H.neOA ow2 ha2A))
        (mem_nb.1 (hRA1.symm ▸ ha1)).2.symm er1.symm er2 (mem_nb.1 (hRA2.symm ▸ ha2.2)).2 (H.rA a2 ha2A a1 ha1A ha2.1)
    have hcol : ∀ w ∈ H.WA, ¬ ((c H.R).Adj u w ∧ (c H.R).Adj v w) := by
      rintro w hw ⟨er1, er2⟩
      have ow := H.W_O (mem_inter.1 hw).1
      obtain ⟨b1, hb1⟩ := card_pos.1 (by rw [card_erase_of_mem hb0B, H.cB]; omega : 0 < (H.B.erase b0).card)
      obtain ⟨b2, hb2⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.B.erase b0) (a := b1); rw [card_erase_of_mem hb0B, H.cB] at this; omega : 0 < ((H.B.erase b0).erase b1).card)
      rw [mem_erase] at hb2
      have hb1B := (mem_erase.1 hb1).2; have hb2B := (mem_erase.1 hb2.2).2
      exact H.cyc H.R
        (L1F.nd5 (H.neOB ou hb1B).symm (H.neOB ow hb1B).symm (H.neOB ov hb1B).symm hb2.1.symm
          er1.ne huv (H.neOB ou hb2B) er2.ne.symm (H.neOB ow hb2B) (H.neOB ov hb2B))
        (mem_nb.1 (hRBu.symm ▸ hb1)).2.symm er1 er2.symm (mem_nb.1 (hRBv.symm ▸ hb2.2)).2 (H.rB b2 hb2B b1 hb1B hb2.1)
    obtain ⟨a1, ha1⟩ := card_pos.1 (by rw [card_erase_of_mem ha0A, H.cA]; omega : 0 < (H.A.erase a0).card)
    have ha1A := (mem_erase.1 ha1).2
    have hdiag1 : ¬ ((c H.G).Adj u w1 ∧ (c H.G).Adj v w2) := by
      rintro ⟨eg1, eg2⟩
      exact H.cyc H.G
        (L1F.nd5 (H.neOA ou ha1A).symm (H.neOA ow1 ha1A).symm (H.neOA ow2 ha1A).symm (H.neOA ov ha1A).symm
          eg1.ne (neW u hu w2 hw2) huv h12 (neW v hv w1 hw1).symm eg2.ne.symm)
        (mem_nb.1 (hGAu.symm ▸ ha1)).2.symm eg1 eg12 eg2.symm (mem_nb.1 (hGAv.symm ▸ ha1)).2
    have hdiag2 : ¬ ((c H.G).Adj u w2 ∧ (c H.G).Adj v w1) := by
      rintro ⟨eg1, eg2⟩
      exact H.cyc H.G
        (L1F.nd5 (H.neOA ou ha1A).symm (H.neOA ow2 ha1A).symm (H.neOA ow1 ha1A).symm (H.neOA ov ha1A).symm
          eg1.ne (neW u hu w1 hw1) huv h21 (neW v hv w2 hw2).symm eg2.ne.symm)
        (mem_nb.1 (hGAu.symm ▸ ha1)).2.symm eg1 eg12.symm eg2.symm (mem_nb.1 (hGAv.symm ▸ ha1)).2
    rcases (H.cov u w1 (neW u hu w1 hw1)).imp_right (fun h => h.resolve_left hnb_u1) with ru1 | gu1
    · rcases (H.cov u w2 (neW u hu w2 hw2)).imp_right (fun h => h.resolve_left hnb_u2) with ru2 | gu2
      · exact hrow u hu ⟨ru1, ru2⟩
      · rcases (H.cov v w1 (neW v hv w1 hw1)).imp_right (fun h => h.resolve_left hnb_v1) with rv1 | gv1
        · exact hcol w1 hw1 ⟨ru1, rv1⟩
        · exact hdiag2 ⟨gu2, gv1⟩
    · rcases (H.cov v w2 (neW v hv w2 hw2)).imp_right (fun h => h.resolve_left hnb_v2) with rv2 | gv2
      · rcases (H.cov u w2 (neW u hu w2 hw2)).imp_right (fun h => h.resolve_left hnb_u2) with ru2 | gu2
        · exact hcol w2 hw2 ⟨ru2, rv2⟩
        · rcases (H.cov v w1 (neW v hv w1 hw1)).imp_right (fun h => h.resolve_left hnb_v1) with rv1 | gv1
          · exact hrow v hv ⟨rv1, rv2⟩
          · exact hdiag2 ⟨gu2, gv1⟩
      · exact hdiag1 ⟨gu1, gv2⟩
  have hnotUA_of_B : ∀ u v w, u ∈ H.GA' \ H.UB → v ∈ H.GA' \ H.UB → w ∈ H.WA →
      u ≠ v → (c H.Bl).Adj u v → (c H.Bl).Adj u w → v ∉ H.UA := by
    intro u v w hu hv hw huv ebuv ebuw hvA
    obtain ⟨a0, ha0v⟩ := (mem_filter.1 hvA).2; have ha0A := (mem_nb.1 ha0v).1
    obtain ⟨bw, hbw⟩ := (mem_filter.1 (mem_inter.1 hw).2).2; have hbwB := (mem_nb.1 hbw).1
    have ou := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hu).1).1
    have ov := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hv).1).1
    have ow := H.W_O (mem_inter.1 hw).1
    exact H.cyc H.Bl
      (L1F.nd5 (H.neAB ha0A hbwB) (H.neOA ow ha0A).symm (H.neOA ou ha0A).symm (H.neOA ov ha0A).symm
        (H.neOB ow hbwB).symm (H.neOB ou hbwB).symm (H.neOB ov hbwB).symm ebuw.ne.symm (neW v hv w hw).symm huv)
      (H.bAB a0 ha0A bw hbwB) (mem_nb.1 hbw).2.symm ebuw.symm ebuv (mem_nb.1 ha0v).2
  have hall_nUA : r1 ∉ H.UA ∧ r2 ∉ H.UA ∧ r3 ∉ H.UA := by
    have hstep : ∀ x y z, x ∈ H.GA' \ H.UB → y ∈ H.GA' \ H.UB → z ∈ H.GA' \ H.UB →
        x ≠ y → y ≠ z → x ≠ z →
        (c H.Bl).Adj x y → (c H.Bl).Adj y z → (c H.Bl).Adj x z →
        x ∉ H.UA → y ∉ H.UA → x ∉ H.UA ∧ y ∉ H.UA ∧ z ∉ H.UA := by
      intro x y z hx hy hz hxy hyz hxz _ ebyz ebxz hxn hyn
      rcases H.WA_XR_not_UA_blue hw1 hx hy hxy hxn hyn ha3A hRA1 hGA1 with ebx1 | eby1
      · exact ⟨hxn, hyn, hnotUA_of_B x z w1 hx hz hw1 hxz ebxz ebx1⟩
      · exact ⟨hxn, hyn, hnotUA_of_B y z w1 hy hz hw1 hyz ebyz eby1⟩
    by_cases h1 : r1 ∈ H.UA
    · have h2 : r2 ∉ H.UA := fun h2 => hnot_two_UA r1 r2 hr1 hr2 hr12 eb12 h1 h2
      have h3 : r3 ∉ H.UA := fun h3 => hnot_two_UA r1 r3 hr1 hr3 hr31.symm eb13 h1 h3
      have ⟨_, _, h1n⟩ := hstep r2 r3 r1 hr2 hr3 hr1 hr32.symm hr31 hr21 eb23 eb13.symm eb12.symm h2 h3
      exact absurd h1 h1n
    · by_cases h2 : r2 ∈ H.UA
      · have h3 : r3 ∉ H.UA := fun h3 => hnot_two_UA r2 r3 hr2 hr3 hr32.symm eb23 h2 h3
        have ⟨_, _, h2n⟩ := hstep r1 r3 r2 hr1 hr3 hr2 hr31.symm hr32 hr12 eb13 eb23.symm eb12 h1 h3
        exact absurd h2 h2n
      · exact hstep r1 r2 r3 hr1 hr2 hr3 hr12 hr32.symm hr31.symm eb12 eb23 eb13 h1 h2
  obtain ⟨h1n, h2n, h3n⟩ := hall_nUA
  have hB1_12 := H.WA_XR_not_UA_blue hw1 hr1 hr2 hr12 h1n h2n ha3A hRA1 hGA1
  have hB1_23 := H.WA_XR_not_UA_blue hw1 hr2 hr3 hr32.symm h2n h3n ha3A hRA1 hGA1
  have hB1_13 := H.WA_XR_not_UA_blue hw1 hr1 hr3 hr31.symm h1n h3n ha3A hRA1 hGA1
  have hB2_12 := H.WA_XR_not_UA_blue hw2 hr1 hr2 hr12 h1n h2n ha3A hRA2 hGA2
  have hB2_23 := H.WA_XR_not_UA_blue hw2 hr2 hr3 hr32.symm h2n h3n ha3A hRA2 hGA2
  have hB2_13 := H.WA_XR_not_UA_blue hw2 hr1 hr3 hr31.symm h1n h3n ha3A hRA2 hGA2
  have hkill_diff : ∀ x y z, x ∈ H.GA' \ H.UB → y ∈ H.GA' \ H.UB → z ∈ H.GA' \ H.UB →
      x ≠ y → y ≠ z → x ≠ z →
      (c H.Bl).Adj x w1 → (c H.Bl).Adj x w2 → (c H.Bl).Adj y w1 → (c H.Bl).Adj z w2 → False := by
    intro x y z _ hy hz hxy hyz hxz ebx1 ebx2 eby1 ebz2
    have ebyz : (c H.Bl).Adj y z := H.XR_blue_clique hR3 hy hz hyz
    exact H.cyc H.Bl
      (L1F.nd5 eby1.ne.symm (neW z hz w1 hw1).symm h12 ebx1.ne.symm
        hyz (neW y hy w2 hw2) hxy.symm ebz2.ne hxz.symm ebx2.ne.symm)
      eby1.symm ebyz ebz2 ebx2.symm ebx1
  have hkill_K22 : ∀ x y z, x ∈ H.GA' \ H.UB → y ∈ H.GA' \ H.UB → z ∈ H.GA' \ H.UB →
      x ≠ y → y ≠ z → x ≠ z → x ∉ H.UA → y ∉ H.UA → z ∉ H.UA →
      (c H.Bl).Adj x w1 → (c H.Bl).Adj x w2 → (c H.Bl).Adj y w1 → (c H.Bl).Adj y w2 →
      ¬ (c H.Bl).Adj z w1 → ¬ (c H.Bl).Adj z w2 → False := by
    intro x y z hx hy hz hxy hyz hxz hxn hyn hzn ebx1 ebx2 eby1 eby2 hnbz1 hnbz2
    have ebxy : (c H.Bl).Adj x y := H.XR_blue_clique hR3 hx hy hxy
    have hBBdisj : Disjoint (H.BB w1) (H.BB w2) := Finset.disjoint_left.2 fun b hb1 hb2 => by
      have hbB := (mem_nb.1 hb1).1
      have ox := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hx).1).1
      have oy := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hy).1).1
      exact H.cyc H.Bl
        (L1F.nd5 (H.neOB ow1 hbB).symm (H.neOB ox hbB).symm (H.neOB oy hbB).symm (H.neOB ow2 hbB).symm
          ebx1.ne.symm eby1.ne.symm h12 hxy ebx2.ne eby2.ne)
        (mem_nb.1 hb1).2.symm ebx1.symm ebxy eby2 (mem_nb.1 hb2).2
    have h_one_RB : (H.RB w1).Nonempty ∨ (H.RB w2).Nonempty := by
      by_contra hno; push Not at hno
      have hRB1 : H.RB w1 = ∅ := hno.1
      have hRB2 : H.RB w2 = ∅ := hno.2
      have hGB1 : (H.GB w1).card ≤ 1 := by
        have hnot : w1 ∉ H.GB2 := fun h => (mem_sdiff.1 (mem_inter.1 hw1).1).2 (mem_union_right _ h)
        have : ¬ 2 ≤ (H.GB w1).card := fun h => hnot (mem_filter.2 ⟨ow1, h⟩); omega
      have hGB2 : (H.GB w2).card ≤ 1 := by
        have hnot : w2 ∉ H.GB2 := fun h => (mem_sdiff.1 (mem_inter.1 hw2).1).2 (mem_union_right _ h)
        have : ¬ 2 ≤ (H.GB w2).card := fun h => hnot (mem_filter.2 ⟨ow2, h⟩); omega
      have hs1 := H.sumB ow1; rw [hRB1, card_empty] at hs1
      have hs2 := H.sumB ow2; rw [hRB2, card_empty] at hs2
      have hu : (H.BB w1 ∪ H.BB w2).card ≤ H.B.card := card_le_card (union_subset (nb_sub c H.Bl w1 H.B) (nb_sub c H.Bl w2 H.B))
      rw [card_union_of_disjoint hBBdisj, H.cB] at hu; omega
    have hfin : ∀ wa, wa ∈ H.WA → H.RA wa = H.A.erase a3 → H.GA wa = {a3} →
        (H.RB wa).Nonempty → ¬ (c H.Bl).Adj z wa → False := by
      intro wa hwa hRAa hGAa ⟨b1, hb1Ra⟩ hnbza
      have owa := H.W_O (mem_inter.1 hwa).1
      have ox := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hx).1).1
      have oy := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hy).1).1
      have oz := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hz).1).1
      have hzHB := H.GA'_not_UB_sub_HB hz
      have hRBz2 : 2 ≤ (H.RB z).card := (mem_filter.1 hzHB).2
      have egza : (c H.G).Adj z wa := (H.cov z wa (neW z hz wa hwa)).resolve_left (fun er => by
        have hpos : 0 < ((H.RB z).erase b1).card := by
          have := pred_card_le_card_erase (s := H.RB z) (a := b1); omega
        obtain ⟨bz, hbz⟩ := card_pos.1 hpos; rw [mem_erase] at hbz
        exact hbz.1 (H.R1B oz owa (neW z hz wa hwa) er hbz.2 hb1Ra)) |>.resolve_left hnbza
      have ha3_xy : a3 ∈ H.GA x ∨ a3 ∈ H.GA y := by
        by_contra hno; push Not at hno
        have ha3Rx : a3 ∈ H.RA x := mem_nb.2 ⟨ha3A, H.isR (H.neOA ox ha3A)
          (fun eb => hxn (mem_filter.2 ⟨ox, ⟨a3, mem_nb.2 ⟨ha3A, eb⟩⟩⟩))
          (fun eg => hno.1 (mem_nb.2 ⟨ha3A, eg⟩))⟩
        have ha3Ry : a3 ∈ H.RA y := mem_nb.2 ⟨ha3A, H.isR (H.neOA oy ha3A)
          (fun eb => hyn (mem_filter.2 ⟨oy, ⟨a3, mem_nb.2 ⟨ha3A, eb⟩⟩⟩))
          (fun eg => hno.2 (mem_nb.2 ⟨ha3A, eg⟩))⟩
        obtain ⟨hGBeq, hGB1⟩ := H.XR_same_GB hx hy hxy
        obtain ⟨b0, hb0x⟩ := card_pos.1 (by omega : 0 < (H.GB x).card)
        have hb0y : b0 ∈ H.GB y := hGBeq ▸ hb0x; have hb0B := (mem_nb.1 hb0x).1
        have hBBx : H.BB x = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro b hb; exact (mem_sdiff.1 hx).2 (mem_filter.2 ⟨ox, ⟨b, hb⟩⟩)
        have hBBy : H.BB y = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro b hb; exact (mem_sdiff.1 hy).2 (mem_filter.2 ⟨oy, ⟨b, hb⟩⟩)
        have hRBx : H.RB x = H.B.erase b0 := eq_of_subset_of_card_le
          (fun b hb => mem_erase.2 ⟨fun h => H.dRG _ _ ⟨(mem_nb.1 hb).2, h ▸ (mem_nb.1 hb0x).2⟩, (mem_nb.1 hb).1⟩)
          (by have hs := H.sumB ox; rw [hBBx, card_empty, hGB1] at hs; rw [card_erase_of_mem hb0B, H.cB]; omega)
        have hRBy : H.RB y = H.B.erase b0 := eq_of_subset_of_card_le
          (fun b hb => mem_erase.2 ⟨fun h => H.dRG _ _ ⟨(mem_nb.1 hb).2, h ▸ (mem_nb.1 hb0y).2⟩, (mem_nb.1 hb).1⟩)
          (by have hs := H.sumB oy; rw [hBBy, card_empty, ← hGBeq, hGB1] at hs; rw [card_erase_of_mem hb0B, H.cB]; omega)
        obtain ⟨b', hb'⟩ := card_pos.1 (by rw [card_erase_of_mem hb0B, H.cB]; omega : 0 < (H.B.erase b0).card)
        obtain ⟨b'', hb''⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.B.erase b0) (a := b'); rw [card_erase_of_mem hb0B, H.cB] at this; omega : 0 < ((H.B.erase b0).erase b').card)
        rw [mem_erase] at hb''
        have hb'B := (mem_erase.1 hb').2; have hb''B := (mem_erase.1 hb''.2).2
        exact H.cyc H.R
          (L1F.nd5 hb''.1.symm (H.neOB oy hb'B).symm (H.neAB ha3A hb'B).symm (H.neOB ox hb'B).symm
            (H.neOB oy hb''B).symm (H.neAB ha3A hb''B).symm (H.neOB ox hb''B).symm
            (H.neOA oy ha3A) hxy.symm (H.neOA ox ha3A).symm)
          (H.rB b' hb'B b'' hb''B hb''.1.symm) (mem_nb.1 (hRBy.symm ▸ hb''.2)).2.symm
          (mem_nb.1 ha3Ry).2 (mem_nb.1 ha3Rx).2.symm (mem_nb.1 (hRBx.symm ▸ hb')).2
      have hfin_u : ∀ u, u ∈ H.GA' \ H.UB → u ≠ z → a3 ∈ H.GA u → False := by
        intro u hu huz ha3Gu
        have ou := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hu).1).1
        have h2u : 2 ≤ (H.GA u).card := (mem_filter.1 (mem_sdiff.1 (mem_sdiff.1 hu).1).1).2
        have hpos : 0 < ((H.GA u).erase a3).card := by
          have := pred_card_le_card_erase (s := H.GA u) (a := a3); omega
        obtain ⟨a1, ha1⟩ := card_pos.1 hpos; rw [mem_erase] at ha1
        have ha1A := (mem_nb.1 ha1.2).1
        by_cases ha1Gz : a1 ∈ H.GA z
        · have ha3Gwa : a3 ∈ H.GA wa := hGAa.symm ▸ mem_singleton_self a3
          exact H.cyc H.G
            (L1F.nd5 (H.neOA owa ha3A).symm (H.neOA oz ha3A).symm ha1.1.symm (H.neOA ou ha3A).symm
              egza.ne.symm (H.neOA owa ha1A) (neW u hu wa hwa).symm (H.neOA oz ha1A) huz.symm (H.neOA ou ha1A).symm)
            (mem_nb.1 ha3Gwa).2.symm egza.symm (mem_nb.1 ha1Gz).2 (mem_nb.1 ha1.2).2.symm (mem_nb.1 ha3Gu).2
        · have ha1Rz : a1 ∈ H.RA z := mem_nb.2 ⟨ha1A, H.isR (H.neOA oz ha1A)
            (fun eb => hzn (mem_filter.2 ⟨oz, ⟨a1, mem_nb.2 ⟨ha1A, eb⟩⟩⟩))
            (fun eg => ha1Gz (mem_nb.2 ⟨ha1A, eg⟩))⟩
          have ha1Rwa : a1 ∈ H.RA wa := hRAa.symm ▸ mem_erase.2 ⟨ha1.1, ha1A⟩
          have hposb : 0 < ((H.RB z).erase b1).card := by
            have := pred_card_le_card_erase (s := H.RB z) (a := b1); omega
          obtain ⟨b', hb'⟩ := card_pos.1 hposb; rw [mem_erase] at hb'
          have hb1B := (mem_nb.1 hb1Ra).1; have hb'B := (mem_nb.1 hb'.2).1
          exact H.cyc H.R
            (L1F.nd5 (H.neOA owa ha1A).symm (H.neAB ha1A hb1B) (H.neAB ha1A hb'B) (H.neOA oz ha1A).symm
              (H.neOB owa hb1B) (H.neOB owa hb'B) egza.ne.symm hb'.1.symm (H.neOB oz hb1B).symm (H.neOB oz hb'B).symm)
            (mem_nb.1 ha1Rwa).2.symm (mem_nb.1 hb1Ra).2 (H.rB b1 hb1B b' hb'B hb'.1.symm)
            (mem_nb.1 hb'.2).2.symm (mem_nb.1 ha1Rz).2
      rcases ha3_xy with h | h
      · exact hfin_u x hx hxz h
      · exact hfin_u y hy hyz h
    rcases h_one_RB with h | h
    · exact hfin w1 hw1 hRA1 hGA1 h hnbz1
    · exact hfin w2 hw2 hRA2 hGA2 h hnbz2
  by_cases b11 : (c H.Bl).Adj r1 w1 <;> by_cases b21 : (c H.Bl).Adj r2 w1 <;> by_cases b31 : (c H.Bl).Adj r3 w1 <;>
  by_cases b12 : (c H.Bl).Adj r1 w2 <;> by_cases b22 : (c H.Bl).Adj r2 w2 <;> by_cases b32 : (c H.Bl).Adj r3 w2
  all_goals
    first
    | exact absurd hB1_12 (not_or.2 ⟨b11, b21⟩)
    | exact absurd hB1_23 (not_or.2 ⟨b21, b31⟩)
    | exact absurd hB1_13 (not_or.2 ⟨b11, b31⟩)
    | exact absurd hB2_12 (not_or.2 ⟨b12, b22⟩)
    | exact absurd hB2_23 (not_or.2 ⟨b22, b32⟩)
    | exact absurd hB2_13 (not_or.2 ⟨b12, b32⟩)
    | exact hkill_diff r1 r2 r3 hr1 hr2 hr3 hr12 hr32.symm hr31.symm b11 b12 b21 b32
    | exact hkill_diff r1 r3 r2 hr1 hr3 hr2 hr31.symm hr32 hr12 b11 b12 b31 b22
    | exact hkill_diff r2 r1 r3 hr2 hr1 hr3 hr21 hr31.symm hr32.symm b21 b22 b11 b32
    | exact hkill_diff r2 r3 r1 hr2 hr3 hr1 hr32.symm hr31 hr21 b21 b22 b31 b12
    | exact hkill_diff r3 r1 r2 hr3 hr1 hr2 hr31 hr12 hr32 b31 b32 b11 b22
    | exact hkill_diff r3 r2 r1 hr3 hr2 hr1 hr32 hr21 hr31 b31 b32 b21 b12
    | exact hkill_K22 r1 r2 r3 hr1 hr2 hr3 hr12 hr32.symm hr31.symm h1n h2n h3n b11 b12 b21 b22 b31 b32
    | exact hkill_K22 r1 r3 r2 hr1 hr3 hr2 hr31.symm hr32 hr12 h1n h3n h2n b11 b12 b31 b32 b21 b22
    | exact hkill_K22 r2 r3 r1 hr2 hr3 hr1 hr32.symm hr31 hr21 h2n h3n h1n b21 b22 b31 b32 b11 b12

theorem GA4_WA_le1 (h4 : 4 ≤ H.GA'.card) : H.WA.card ≤ 1 := by
  by_contra h2; push Not at h2
  have hpart : (H.GA' \ H.UB).card + (H.GA' ∩ H.UB).card = H.GA'.card :=
    Finset.card_sdiff_add_card_inter H.GA' H.UB
  by_cases hB3 : 3 ≤ (H.GA' ∩ H.UB).card
  · exact H.not_0R3B_WA2 hB3 h2
  · by_cases hR3 : 3 ≤ (H.GA' \ H.UB).card
    · exact H.not_3R0B_WA2 hR3 h2
    · exact H.not_1R2B_WA2 (by omega) (by omega) h2

theorem XR2_WHB_blue {r1 r2 w : Fin 17}
    (hr1 : r1 ∈ H.GA' \ H.UB) (hr2 : r2 ∈ H.GA' \ H.UB) (h12 : r1 ≠ r2)
    (hw : w ∈ H.W) (hwnB : w ∉ H.UB) :
    (∃ b0, b0 ∈ H.B ∧ H.GB r1 = {b0} ∧ H.GB r2 = {b0} ∧ H.GB w = {b0} ∧
      H.RB r1 = H.B.erase b0 ∧ H.RB r2 = H.B.erase b0 ∧ H.RB w = H.B.erase b0) ∧
    (c H.Bl).Adj r1 w ∧ (c H.Bl).Adj r2 w := by
  have hr1G := (mem_sdiff.1 hr1).1; have hr2G := (mem_sdiff.1 hr2).1
  have or1 := H.GA2_O (mem_sdiff.1 hr1G).1; have or2 := H.GA2_O (mem_sdiff.1 hr2G).1
  have ow := H.W_O hw
  have hr1H := H.GA'_not_UB_sub_HB hr1; have hr2H := H.GA'_not_UB_sub_HB hr2
  have hBBw : H.BB w = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro b hb; exact hwnB (mem_filter.2 ⟨ow, ⟨b, hb⟩⟩)
  have hGBw1 : (H.GB w).card ≤ 1 := by
    have hnot : w ∉ H.GB2 := fun h => (mem_sdiff.1 hw).2 (mem_union_right _ h)
    have : ¬ 2 ≤ (H.GB w).card := fun h => hnot (mem_filter.2 ⟨ow, h⟩); omega
  have hRBw2 : 2 ≤ (H.RB w).card := by
    have hs := H.sumB ow; rw [hBBw, card_empty] at hs; omega
  have hwH : w ∈ H.HB := mem_filter.2 ⟨ow, hRBw2⟩
  obtain ⟨hGBeq, hGB1⟩ := H.XR_same_GB hr1 hr2 h12
  obtain ⟨b0, hb01⟩ := card_pos.1 (by omega : 0 < (H.GB r1).card)
  have hb02 : b0 ∈ H.GB r2 := hGBeq ▸ hb01
  have hb0B := (mem_nb.1 hb01).1
  have hGB1_eq : H.GB r1 = {b0} := (eq_of_subset_of_card_le (singleton_subset_iff.2 hb01) (by rw [card_singleton]; omega)).symm
  have hGB2_eq : H.GB r2 = {b0} := hGBeq.symm.trans hGB1_eq
  have hBB1 : H.BB r1 = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro b hb; exact (mem_sdiff.1 hr1).2 (mem_filter.2 ⟨or1, ⟨b, hb⟩⟩)
  have hBB2 : H.BB r2 = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro b hb; exact (mem_sdiff.1 hr2).2 (mem_filter.2 ⟨or2, ⟨b, hb⟩⟩)
  have hRB1 : H.RB r1 = H.B.erase b0 := eq_of_subset_of_card_le
    (fun b hb => mem_erase.2 ⟨fun h => H.dRG _ _ ⟨(mem_nb.1 hb).2, h ▸ (mem_nb.1 hb01).2⟩, (mem_nb.1 hb).1⟩)
    (by have hs := H.sumB or1; rw [hBB1, card_empty, hGB1] at hs; rw [card_erase_of_mem hb0B, H.cB]; omega)
  have hRB2 : H.RB r2 = H.B.erase b0 := eq_of_subset_of_card_le
    (fun b hb => mem_erase.2 ⟨fun h => H.dRG _ _ ⟨(mem_nb.1 hb).2, h ▸ (mem_nb.1 hb02).2⟩, (mem_nb.1 hb).1⟩)
    (by have hs := H.sumB or2; rw [hBB2, card_empty, ← hGBeq, hGB1] at hs; rw [card_erase_of_mem hb0B, H.cB]; omega)
  have hr1w : r1 ≠ w := fun h => (mem_sdiff.1 hw).2 (by rw [← h]; exact mem_union_left _ (mem_sdiff.1 hr1G).1)
  have hr2w : r2 ≠ w := fun h => (mem_sdiff.1 hw).2 (by rw [← h]; exact mem_union_left _ (mem_sdiff.1 hr2G).1)
  have hRBw_eq : H.RB w = H.B.erase b0 := (H.R2B or1 ow hr1w (mem_filter.1 hr1H).2 hRBw2).1.symm.trans hRB1
  have hGBw_eq : H.GB w = {b0} := eq_of_subset_of_card_le
    (fun b hb => by
      rw [mem_singleton]; by_contra hne
      have hbR : b ∈ H.RB w := hRBw_eq.symm ▸ mem_erase.2 ⟨hne, (mem_nb.1 hb).1⟩
      exact H.dRG _ _ ⟨(mem_nb.1 hbR).2, (mem_nb.1 hb).2⟩)
    (by have hs := H.sumB ow; rw [hBBw, card_empty, hRBw_eq, card_erase_of_mem hb0B, H.cB] at hs; rw [card_singleton]; omega)
  have hb0w : b0 ∈ H.GB w := hGBw_eq.symm ▸ mem_singleton_self b0
  have hinter : 0 < (H.GA r1 ∩ H.GA r2).card := by
    have h21 : 2 ≤ (H.GA r1).card := (mem_filter.1 (mem_sdiff.1 hr1G).1).2
    have h22 : 2 ≤ (H.GA r2).card := (mem_filter.1 (mem_sdiff.1 hr2G).1).2
    have hu := card_union_add_card_inter (H.GA r1) (H.GA r2)
    have hle : (H.GA r1 ∪ H.GA r2).card ≤ 3 := by
      have := card_le_card (union_subset (nb_sub c H.G r1 H.A) (nb_sub c H.G r2 H.A))
      rwa [H.cA] at this
    omega
  obtain ⟨a, ha⟩ := card_pos.1 hinter; rw [mem_inter] at ha
  have haA := (mem_nb.1 ha.1).1
  have eb1 : (c H.Bl).Adj r1 w := H.isBl hr1w (H.indR_HB _ hr1H _ hwH) (fun eg =>
    H.cyc H.G
      (L1F.nd5 (H.neOA or1 haA).symm (H.neOA ow haA).symm (H.neAB haA hb0B) (H.neOA or2 haA).symm
        hr1w (H.neOB or1 hb0B) h12 (H.neOB ow hb0B) hr2w.symm (H.neOB or2 hb0B).symm)
      (mem_nb.1 ha.1).2.symm eg (mem_nb.1 hb0w).2 (mem_nb.1 hb02).2.symm (mem_nb.1 ha.2).2)
  have eb2 : (c H.Bl).Adj r2 w := H.isBl hr2w (H.indR_HB _ hr2H _ hwH) (fun eg =>
    H.cyc H.G
      (L1F.nd5 (H.neOA or2 haA).symm (H.neOA ow haA).symm (H.neAB haA hb0B) (H.neOA or1 haA).symm
        hr2w (H.neOB or2 hb0B) h12.symm (H.neOB ow hb0B) hr1w.symm (H.neOB or1 hb0B).symm)
      (mem_nb.1 ha.2).2.symm eg (mem_nb.1 hb0w).2 (mem_nb.1 hb01).2.symm (mem_nb.1 ha.1).2)
  exact ⟨⟨b0, hb0B, hGB1_eq, hGB2_eq, hGBw_eq, hRB1, hRB2, hRBw_eq⟩, eb1, eb2⟩

theorem XR2_no_green_GA' {r1 r2 x : Fin 17}
    (hr1 : r1 ∈ H.GA' \ H.UB) (hr2 : r2 ∈ H.GA' \ H.UB) (h12 : r1 ≠ r2)
    (hx : x ∈ H.GA') (hx1 : x ≠ r1) (hx2 : x ≠ r2) : ¬ (c H.G).Adj r1 x := by
  intro eg
  have hr1G := (mem_sdiff.1 hr1).1; have hr2G := (mem_sdiff.1 hr2).1
  have or1 := H.GA2_O (mem_sdiff.1 hr1G).1; have or2 := H.GA2_O (mem_sdiff.1 hr2G).1
  have ox := H.GA2_O (mem_sdiff.1 hx).1
  obtain ⟨hGBeq, hGB1⟩ := H.XR_same_GB hr1 hr2 h12
  obtain ⟨b0, hb01⟩ := card_pos.1 (by omega : 0 < (H.GB r1).card)
  have hb02 : b0 ∈ H.GB r2 := hGBeq ▸ hb01; have hb0B := (mem_nb.1 hb01).1
  have hGAeq := (H.gEdge_GA (mem_sdiff.1 hr1G).1 (mem_sdiff.1 hx).1 (mem_sdiff.1 hr2G).1 hx1.symm h12 hx2 eg).2.1
  have hinter : 0 < (H.GA r1 ∩ H.GA r2).card := by
    have h21 : 2 ≤ (H.GA r1).card := (mem_filter.1 (mem_sdiff.1 hr1G).1).2
    have h22 : 2 ≤ (H.GA r2).card := (mem_filter.1 (mem_sdiff.1 hr2G).1).2
    have hu := card_union_add_card_inter (H.GA r1) (H.GA r2)
    have hle : (H.GA r1 ∪ H.GA r2).card ≤ 3 := by
      have := card_le_card (union_subset (nb_sub c H.G r1 H.A) (nb_sub c H.G r2 H.A))
      rwa [H.cA] at this
    omega
  obtain ⟨a, ha⟩ := card_pos.1 hinter; rw [mem_inter] at ha
  have haA := (mem_nb.1 ha.1).1
  have haGx : a ∈ H.GA x := hGAeq ▸ ha.1
  exact H.cyc H.G
    (L1F.nd5 (H.neOA or2 haA).symm (H.neAB haA hb0B) (H.neOA or1 haA).symm (H.neOA ox haA).symm
      (H.neOB or2 hb0B) h12.symm hx2.symm (H.neOB or1 hb0B).symm (H.neOB ox hb0B).symm hx1.symm)
    (mem_nb.1 ha.2).2.symm (mem_nb.1 hb02).2 (mem_nb.1 hb01).2.symm eg (mem_nb.1 haGx).2

theorem not_2R1B_WB (hR2 : 2 ≤ (H.GA' \ H.UB).card) (hB1 : 1 ≤ (H.GA' ∩ H.UB).card)
    (hWB1 : 1 ≤ H.WB.card) : False := by
  obtain ⟨r1, hr1⟩ := card_pos.1 (by omega : 0 < (H.GA' \ H.UB).card)
  obtain ⟨r2, hr2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA' \ H.UB) (a := r1); omega : 0 < ((H.GA' \ H.UB).erase r1).card)
  rw [mem_erase] at hr2'; obtain ⟨h21, hr2⟩ := hr2'; have h12 := h21.symm
  obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (H.GA' ∩ H.UB).card)
  obtain ⟨wb, hwb⟩ := card_pos.1 (by omega : 0 < H.WB.card)
  have hxG := (mem_inter.1 hx).1; have hxB := (mem_inter.1 hx).2
  have hwbW := (mem_inter.1 hwb).1; have hwbA := (mem_inter.1 hwb).2
  have hwbnB : wb ∉ H.UB := fun h => (Finset.disjoint_left.1 H.disj_UA_UB hwbA) h
  obtain ⟨⟨b0, hb0B, _, _, _, hRB1, hRB2, _⟩, eb1, eb2⟩ := H.XR2_WHB_blue hr1 hr2 h12 hwbW hwbnB
  have hr1x : r1 ≠ x := fun h => (mem_sdiff.1 hr1).2 (h ▸ hxB)
  have hr2x : r2 ≠ x := fun h => (mem_sdiff.1 hr2).2 (h ▸ hxB)
  have hng1 := H.XR2_no_green_GA' hr1 hr2 h12 hxG hr1x.symm hr2x.symm
  have hng2 := H.XR2_no_green_GA' hr2 hr1 h21 hxG hr2x.symm hr1x.symm
  obtain ⟨a0, ha0wb⟩ := (mem_filter.1 hwbA).2; have ha0A := (mem_nb.1 ha0wb).1
  obtain ⟨bx, hbxx⟩ := (mem_filter.1 hxB).2; have hbxB := (mem_nb.1 hbxx).1
  have or1 := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hr1).1).1
  have or2 := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hr2).1).1
  have ox := H.GA2_O (mem_sdiff.1 hxG).1; have owb := H.W_O hwbW
  have hxwb : x ≠ wb := fun h => (mem_sdiff.1 hwbW).2 (by rw [← h]; exact mem_union_left _ (mem_sdiff.1 hxG).1)
  have hnb1 : ¬ (c H.Bl).Adj r1 x := fun eb =>
    H.cyc H.Bl
      (L1F.nd5 (H.neOA owb ha0A).symm (H.neOA or1 ha0A).symm (H.neOA ox ha0A).symm (H.neAB ha0A hbxB)
        eb1.ne.symm hxwb.symm (H.neOB owb hbxB) hr1x (H.neOB or1 hbxB) (H.neOB ox hbxB))
      (mem_nb.1 ha0wb).2.symm eb1.symm eb (mem_nb.1 hbxx).2 (H.bAB a0 ha0A bx hbxB).symm
  have hnb2 : ¬ (c H.Bl).Adj r2 x := fun eb =>
    H.cyc H.Bl
      (L1F.nd5 (H.neOA owb ha0A).symm (H.neOA or2 ha0A).symm (H.neOA ox ha0A).symm (H.neAB ha0A hbxB)
        eb2.ne.symm hxwb.symm (H.neOB owb hbxB) hr2x (H.neOB or2 hbxB) (H.neOB ox hbxB))
      (mem_nb.1 ha0wb).2.symm eb2.symm eb (mem_nb.1 hbxx).2 (H.bAB a0 ha0A bx hbxB).symm
  have er1 : (c H.R).Adj r1 x := H.isR hr1x hnb1 hng1
  have er2 : (c H.R).Adj r2 x := H.isR hr2x hnb2 hng2
  obtain ⟨b1, hb1⟩ := card_pos.1 (by rw [card_erase_of_mem hb0B, H.cB]; omega : 0 < (H.B.erase b0).card)
  obtain ⟨b2, hb2⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.B.erase b0) (a := b1); rw [card_erase_of_mem hb0B, H.cB] at this; omega : 0 < ((H.B.erase b0).erase b1).card)
  rw [mem_erase] at hb2
  have hb1B := (mem_erase.1 hb1).2; have hb2B := (mem_erase.1 hb2.2).2
  exact H.cyc H.R
    (L1F.nd5 (H.neOB or1 hb1B).symm (H.neOB ox hb1B).symm (H.neOB or2 hb1B).symm hb2.1.symm
      hr1x h12 (H.neOB or1 hb2B) hr2x.symm (H.neOB ox hb2B) (H.neOB or2 hb2B))
    (mem_nb.1 (hRB1.symm ▸ hb1)).2.symm er1 er2.symm (mem_nb.1 (hRB2.symm ▸ hb2.2)).2 (H.rB b2 hb2B b1 hb1B hb2.1)

theorem XB4_not_red_K4_blue_P3 {x1 x2 x3 x4 : Fin 17}
    (h1 : x1 ∈ H.GA' ∩ H.UB) (h2 : x2 ∈ H.GA' ∩ H.UB) (h3 : x3 ∈ H.GA' ∩ H.UB) (h4 : x4 ∈ H.GA' ∩ H.UB)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (hnotR : ¬ (c H.R).Adj x1 x2) :
    ∃ u1 u2 u3 b0, u1 ∈ ({x1, x2, x3, x4} : Finset (Fin 17)) ∧ u2 ∈ ({x1, x2, x3, x4} : Finset (Fin 17)) ∧
      u3 ∈ ({x1, x2, x3, x4} : Finset (Fin 17)) ∧ u1 ≠ u2 ∧ u2 ≠ u3 ∧ u1 ≠ u3 ∧
      b0 ∈ H.B ∧ H.BB u1 = {b0} ∧ H.BB u2 = {b0} ∧ H.BB u3 = {b0} ∧
      (H.RB u1).Nonempty ∧ (H.RB u2).Nonempty ∧ (H.RB u3).Nonempty ∧
      (c H.Bl).Adj u1 u2 ∧ (c H.Bl).Adj u2 u3 := by
  have hcard4 : 4 ≤ (H.GA' ∩ H.UB).card := by
    have hsub : ({x1, x2, x3, x4} : Finset (Fin 17)) ⊆ H.GA' ∩ H.UB := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [h12, h13, h14]), card_insert_of_notMem (by simp [h23, h24]),
        card_pair h34] at hc
    exact hc
  have hng : ∀ u v, u ∈ H.GA' ∩ H.UB → v ∈ H.GA' ∩ H.UB → ¬ (c H.G).Adj u v :=
    fun u v hu hv => H.XB_no_green_of_ge4 hcard4 hu hv
  have eb12 : (c H.Bl).Adj x1 x2 := H.isBl h12 hnotR (hng x1 x2 h1 h2)
  have er34 : (c H.R).Adj x3 x4 := H.isR h34
    (fun eb => H.no_disj_blue_XB h1 h2 h3 h4 h12 h13 h14 h23 h24 h34 eb12 eb)
    (hng x3 x4 h3 h4)
  have hRB_of_B : ∀ u v, u ∈ H.GA' ∩ H.UB → v ∈ H.GA' ∩ H.UB → (c H.Bl).Adj u v →
      (H.RB u).Nonempty ∧ (H.RB v).Nonempty := by
    intro u v hu hv eb
    obtain ⟨b0, _, hBu, hBv⟩ := H.blue_UB_eq_singleton (mem_inter.1 hu).2 (mem_inter.1 hv).2 eb
    have ou := H.GA2_O (mem_sdiff.1 (mem_inter.1 hu).1).1; have ov := H.GA2_O (mem_sdiff.1 (mem_inter.1 hv).1).1
    have hGu : (H.GB u).card ≤ 1 := by
      have hnot := (mem_sdiff.1 (mem_inter.1 hu).1).2
      have : ¬ 2 ≤ (H.GB u).card := fun h => hnot (mem_filter.2 ⟨ou, h⟩); omega
    have hGv : (H.GB v).card ≤ 1 := by
      have hnot := (mem_sdiff.1 (mem_inter.1 hv).1).2
      have : ¬ 2 ≤ (H.GB v).card := fun h => hnot (mem_filter.2 ⟨ov, h⟩); omega
    exact ⟨card_pos.1 (by have hs := H.sumB ou; rw [hBu, card_singleton] at hs; omega),
           card_pos.1 (by have hs := H.sumB ov; rw [hBv, card_singleton] at hs; omega)⟩
  have hkill_1B : ∀ u v w z, u ∈ H.GA' ∩ H.UB → v ∈ H.GA' ∩ H.UB → w ∈ H.GA' ∩ H.UB → z ∈ H.GA' ∩ H.UB →
      u ≠ v → u ≠ w → u ≠ z → v ≠ w → v ≠ z → w ≠ z →
      (c H.Bl).Adj u v → (c H.R).Adj u w → (c H.R).Adj v w → (c H.R).Adj u z → (c H.R).Adj v z → (c H.R).Adj w z → False := by
    intro u v w z hu hv hw hz huv huw huz hvw hvz hwz ebuv eruw ervw eruz ervz erwz
    obtain ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩ := hRB_of_B u v hu hv ebuv
    have ou := H.GA2_O (mem_sdiff.1 (mem_inter.1 hu).1).1; have ov := H.GA2_O (mem_sdiff.1 (mem_inter.1 hv).1).1
    have ow := H.GA2_O (mem_sdiff.1 (mem_inter.1 hw).1).1; have oz := H.GA2_O (mem_sdiff.1 (mem_inter.1 hz).1).1
    have hb1B := (mem_nb.1 hb1).1; have hb2B := (mem_nb.1 hb2).1
    by_cases h12b : b1 = b2
    · subst h12b
      exact H.cyc H.R
        (L1F.nd5 (H.neOB ou hb1B).symm (H.neOB ow hb1B).symm (H.neOB oz hb1B).symm (H.neOB ov hb1B).symm
          huw huz huv hwz hvw.symm hvz.symm)
        (mem_nb.1 hb1).2.symm eruw erwz ervz.symm (mem_nb.1 hb2).2
    ·
      exact H.cyc H.R
        (L1F.nd5 h12b (H.neOB ov hb1B).symm (H.neOB ow hb1B).symm (H.neOB ou hb1B).symm
          (H.neOB ov hb2B).symm (H.neOB ow hb2B).symm (H.neOB ou hb2B).symm hvw huv.symm huw.symm)
        (H.rB b1 hb1B b2 hb2B h12b) (mem_nb.1 hb2).2.symm ervw eruw.symm (mem_nb.1 hb1).2
  have hmk : ∀ a b d, a ∈ ({x1, x2, x3, x4} : Finset (Fin 17)) → b ∈ ({x1, x2, x3, x4} : Finset (Fin 17)) →
      d ∈ ({x1, x2, x3, x4} : Finset (Fin 17)) →
      a ∈ H.GA' ∩ H.UB → b ∈ H.GA' ∩ H.UB → d ∈ H.GA' ∩ H.UB →
      a ≠ b → b ≠ d → a ≠ d → (c H.Bl).Adj a b → (c H.Bl).Adj b d →
      ∃ u1 u2 u3 b0, u1 ∈ ({x1, x2, x3, x4} : Finset (Fin 17)) ∧ u2 ∈ ({x1, x2, x3, x4} : Finset (Fin 17)) ∧
        u3 ∈ ({x1, x2, x3, x4} : Finset (Fin 17)) ∧ u1 ≠ u2 ∧ u2 ≠ u3 ∧ u1 ≠ u3 ∧
        b0 ∈ H.B ∧ H.BB u1 = {b0} ∧ H.BB u2 = {b0} ∧ H.BB u3 = {b0} ∧
        (H.RB u1).Nonempty ∧ (H.RB u2).Nonempty ∧ (H.RB u3).Nonempty ∧
        (c H.Bl).Adj u1 u2 ∧ (c H.Bl).Adj u2 u3 := by
    intro a b d ma mb md ha hb hd hab hbd had ebab ebbd
    obtain ⟨b0, hb0B, hBa, hBb⟩ := H.blue_UB_eq_singleton (mem_inter.1 ha).2 (mem_inter.1 hb).2 ebab
    obtain ⟨b0', _, hBb', hBd⟩ := H.blue_UB_eq_singleton (mem_inter.1 hb).2 (mem_inter.1 hd).2 ebbd
    have heq : b0' = b0 := singleton_injective (hBb'.symm.trans hBb)
    rw [heq] at hBd
    obtain ⟨hRa, hRb⟩ := hRB_of_B a b ha hb ebab
    obtain ⟨_, hRd⟩ := hRB_of_B b d hb hd ebbd
    exact ⟨a, b, d, b0, ma, mb, md, hab, hbd, had, hb0B, hBa, hBb, hBd, hRa, hRb, hRd, ebab, ebbd⟩
  have m1 : x1 ∈ ({x1, x2, x3, x4} : Finset (Fin 17)) := by simp
  have m2 : x2 ∈ ({x1, x2, x3, x4} : Finset (Fin 17)) := by simp
  have m3 : x3 ∈ ({x1, x2, x3, x4} : Finset (Fin 17)) := by simp
  have m4 : x4 ∈ ({x1, x2, x3, x4} : Finset (Fin 17)) := by simp
  rcases (H.cov x1 x3 h13).imp_right (fun h => h.resolve_right (hng x1 x3 h1 h3)) with er13 | eb13
  · rcases (H.cov x1 x4 h14).imp_right (fun h => h.resolve_right (hng x1 x4 h1 h4)) with er14 | eb14
    · rcases (H.cov x2 x3 h23).imp_right (fun h => h.resolve_right (hng x2 x3 h2 h3)) with er23 | eb23
      · rcases (H.cov x2 x4 h24).imp_right (fun h => h.resolve_right (hng x2 x4 h2 h4)) with er24 | eb24
        · exact absurd (hkill_1B x1 x2 x3 x4 h1 h2 h3 h4 h12 h13 h14 h23 h24 h34 eb12 er13 er23 er14 er24 er34) False.elim
        · exact hmk x1 x2 x4 m1 m2 m4 h1 h2 h4 h12 h24 h14 eb12 eb24
      · exact hmk x1 x2 x3 m1 m2 m3 h1 h2 h3 h12 h23 h13 eb12 eb23
    · exact hmk x2 x1 x4 m2 m1 m4 h2 h1 h4 h12.symm h14 h24 eb12.symm eb14
  · exact hmk x2 x1 x3 m2 m1 m3 h2 h1 h3 h12.symm h13 h23 eb12.symm eb13

theorem red_K4_ext_le1 {T : Finset (Fin 17)} (hT4 : 4 ≤ T.card)
    (hcl : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (c H.R).Adj u v)
    {z x1 x2 : Fin 17} (hz : z ∉ T) (hx1 : x1 ∈ T) (hx2 : x2 ∈ T) (h12 : x1 ≠ x2)
    (e1 : (c H.R).Adj z x1) (e2 : (c H.R).Adj z x2) : False := by
  obtain ⟨x3, hx3'⟩ := card_pos.1 (by have := erase2 T x1 x2; omega : 0 < ((T.erase x1).erase x2).card)
  rw [mem_erase, mem_erase] at hx3'; obtain ⟨h32, h31, hx3⟩ := hx3'
  obtain ⟨x4, hx4'⟩ := card_pos.1 (by
    have c1 := erase2 T x1 x2; have c2 := pred_card_le_card_erase (s := (T.erase x1).erase x2) (a := x3); omega :
    0 < (((T.erase x1).erase x2).erase x3).card)
  rw [mem_erase, mem_erase, mem_erase] at hx4'; obtain ⟨h43, h42, h41, hx4⟩ := hx4'
  have hz1 : z ≠ x1 := fun h => hz (h ▸ hx1); have hz2 : z ≠ x2 := fun h => hz (h ▸ hx2)
  have hz3 : z ≠ x3 := fun h => hz (h ▸ hx3); have hz4 : z ≠ x4 := fun h => hz (h ▸ hx4)
  exact H.cyc H.R
    (L1F.nd5 hz1 hz3 hz4 hz2 h31.symm h41.symm h12 h43.symm h32 h42)
    e1 (hcl x1 hx1 x3 hx3 h31.symm) (hcl x3 hx3 x4 hx4 h43.symm) (hcl x4 hx4 x2 hx2 h42) e2.symm

theorem red_K4_RA_le1 {T : Finset (Fin 17)} (hT : T ⊆ H.O) (hT4 : 4 ≤ T.card)
    (hcl : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (c H.R).Adj u v)
    {x1 x2 : Fin 17} (hx1 : x1 ∈ T) (hx2 : x2 ∈ T) (h12 : x1 ≠ x2)
    (h1 : (H.RA x1).Nonempty) (h2 : (H.RA x2).Nonempty) : False := by
  obtain ⟨a1, ha1⟩ := h1; obtain ⟨a2, ha2⟩ := h2
  have ha1A := (mem_nb.1 ha1).1; have ha2A := (mem_nb.1 ha2).1
  obtain ⟨x3, hx3'⟩ := card_pos.1 (by have := erase2 T x1 x2; omega : 0 < ((T.erase x1).erase x2).card)
  rw [mem_erase, mem_erase] at hx3'; obtain ⟨h32, h31, hx3⟩ := hx3'
  by_cases ha12 : a1 = a2
  · subst ha12
    have ha1nT : a1 ∉ T := fun h => (H.neOA (hT h) ha1A) rfl
    exact H.red_K4_ext_le1 hT4 hcl ha1nT hx1 hx2 h12 (mem_nb.1 ha1).2.symm (mem_nb.1 ha2).2.symm
  · exact H.cyc H.R
      (L1F.nd5 ha12 (H.neOA (hT hx2) ha1A).symm (H.neOA (hT hx3) ha1A).symm (H.neOA (hT hx1) ha1A).symm
        (H.neOA (hT hx2) ha2A).symm (H.neOA (hT hx3) ha2A).symm (H.neOA (hT hx1) ha2A).symm
        h32.symm h12.symm h31)
      (H.rA a1 ha1A a2 ha2A ha12) (mem_nb.1 ha2).2.symm (hcl x2 hx2 x3 hx3 h32.symm)
      (hcl x3 hx3 x1 hx1 h31) (mem_nb.1 ha1).2

theorem red_K4_RB_le1 {T : Finset (Fin 17)} (hT : T ⊆ H.O) (hT4 : 4 ≤ T.card)
    (hcl : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (c H.R).Adj u v)
    {x1 x2 : Fin 17} (hx1 : x1 ∈ T) (hx2 : x2 ∈ T) (h12 : x1 ≠ x2)
    (h1 : (H.RB x1).Nonempty) (h2 : (H.RB x2).Nonempty) : False :=
  H.swap.red_K4_RA_le1 (H.swap_O.symm ▸ hT) hT4 hcl hx1 hx2 h12 h1 h2

theorem XB_K4_WA_RA_eq_A (hB4 : 4 ≤ (H.GA' ∩ H.UB).card)
    (hcl : ∀ u ∈ H.GA' ∩ H.UB, ∀ v ∈ H.GA' ∩ H.UB, u ≠ v → (c H.R).Adj u v)
    {wa : Fin 17} (hwa : wa ∈ H.WA) : H.GA wa = ∅ ∧ H.RA wa = H.A := by
  set T := H.GA' ∩ H.UB
  have hTO : T ⊆ H.O := fun x hx => H.GA2_O (mem_sdiff.1 (mem_inter.1 hx).1).1
  have hwanT : wa ∉ T := fun h => (mem_sdiff.1 (mem_inter.1 hwa).1).2 (mem_union_left _ (mem_sdiff.1 (mem_inter.1 h).1).1)
  have owa := H.W_O (mem_inter.1 hwa).1; have hwaB := (mem_inter.1 hwa).2
  have hB_le1 : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (c H.Bl).Adj wa u → (c H.Bl).Adj wa v → False := by
    intro u hu v hv huv ebu ebv
    obtain ⟨bu, _, _, hBu⟩ := H.blue_UB_eq_singleton hwaB (mem_inter.1 hu).2 ebu
    obtain ⟨bv, _, _, hBv⟩ := H.blue_UB_eq_singleton hwaB (mem_inter.1 hv).2 ebv
    have ou := hTO hu; have ov := hTO hv
    have hGu : (H.GB u).card ≤ 1 := by
      have hnot := (mem_sdiff.1 (mem_inter.1 hu).1).2
      have : ¬ 2 ≤ (H.GB u).card := fun h => hnot (mem_filter.2 ⟨ou, h⟩); omega
    have hGv : (H.GB v).card ≤ 1 := by
      have hnot := (mem_sdiff.1 (mem_inter.1 hv).1).2
      have : ¬ 2 ≤ (H.GB v).card := fun h => hnot (mem_filter.2 ⟨ov, h⟩); omega
    have hRu : (H.RB u).Nonempty := card_pos.1 (by have hs := H.sumB ou; rw [hBu, card_singleton] at hs; omega)
    have hRv : (H.RB v).Nonempty := card_pos.1 (by have hs := H.sumB ov; rw [hBv, card_singleton] at hs; omega)
    exact H.red_K4_RB_le1 hTO hB4 hcl hu hv huv hRu hRv
  have hG2 : 2 ≤ (T.filter (fun x => (c H.G).Adj wa x)).card := by
    have hRle1 : (T.filter (fun x => (c H.R).Adj wa x)).card ≤ 1 := by
      by_contra h2; push Not at h2
      obtain ⟨x1, hx1⟩ := card_pos.1 (by omega : 0 < (T.filter (fun x => (c H.R).Adj wa x)).card)
      obtain ⟨x2, hx2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := T.filter (fun x => (c H.R).Adj wa x)) (a := x1); omega : 0 < ((T.filter (fun x => (c H.R).Adj wa x)).erase x1).card)
      rw [mem_erase] at hx2'
      exact H.red_K4_ext_le1 hB4 hcl hwanT (mem_filter.1 hx1).1 (mem_filter.1 hx2'.2).1 hx2'.1.symm
        (mem_filter.1 hx1).2 (mem_filter.1 hx2'.2).2
    have hBle1 : (T.filter (fun x => (c H.Bl).Adj wa x)).card ≤ 1 := by
      by_contra h2; push Not at h2
      obtain ⟨x1, hx1⟩ := card_pos.1 (by omega : 0 < (T.filter (fun x => (c H.Bl).Adj wa x)).card)
      obtain ⟨x2, hx2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := T.filter (fun x => (c H.Bl).Adj wa x)) (a := x1); omega : 0 < ((T.filter (fun x => (c H.Bl).Adj wa x)).erase x1).card)
      rw [mem_erase] at hx2'
      exact hB_le1 x1 (mem_filter.1 hx1).1 x2 (mem_filter.1 hx2'.2).1 hx2'.1.symm
        (mem_filter.1 hx1).2 (mem_filter.1 hx2'.2).2
    have hcov : T ⊆ (T.filter (fun x => (c H.R).Adj wa x)) ∪ (T.filter (fun x => (c H.Bl).Adj wa x)) ∪
        (T.filter (fun x => (c H.G).Adj wa x)) := by
      intro x hx
      have hne : wa ≠ x := fun h => hwanT (h ▸ hx)
      rcases H.cov wa x hne with er | eb | eg
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, er⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, eb⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨hx, eg⟩)
    have hc := le_trans (card_le_card hcov) (le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  obtain ⟨x1, hx1⟩ := card_pos.1 (by omega : 0 < (T.filter (fun x => (c H.G).Adj wa x)).card)
  obtain ⟨x2, hx2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := T.filter (fun x => (c H.G).Adj wa x)) (a := x1); omega : 0 < ((T.filter (fun x => (c H.G).Adj wa x)).erase x1).card)
  rw [mem_erase] at hx2'
  have hx1T := (mem_filter.1 hx1).1; have eg1 := (mem_filter.1 hx1).2
  have hx2T := (mem_filter.1 hx2'.2).1; have eg2 := (mem_filter.1 hx2'.2).2
  have h12 : x1 ≠ x2 := hx2'.1.symm
  have hGA_one : H.GA x1 = H.A ∨ H.GA x2 = H.A := by
    by_cases h1 : (H.RA x1).Nonempty
    · right
      have h2em : H.RA x2 = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro a ha
        exact H.red_K4_RA_le1 hTO hB4 hcl hx1T hx2T h12 h1 ⟨a, ha⟩
      exact eq_of_subset_of_card_le (nb_sub c H.G x2 H.A) (by
        have hs := H.sumA (hTO hx2T); rw [h2em, H.UB_BA_empty (mem_inter.1 hx2T).2, card_empty] at hs; rw [H.cA]; omega)
    · left
      have h1em : H.RA x1 = ∅ := not_nonempty_iff_eq_empty.1 h1
      exact eq_of_subset_of_card_le (nb_sub c H.G x1 H.A) (by
        have hs := H.sumA (hTO hx1T); rw [h1em, H.UB_BA_empty (mem_inter.1 hx1T).2, card_empty] at hs; rw [H.cA]; omega)
  have hGAwa : H.GA wa = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro a ha
    rcases hGA_one with hGA1 | hGA2
    · exact H.WA_no_GA3_and_green hwa (mem_inter.1 hx1T).1 (mem_inter.1 hx2T).1 h12 ha hGA1 eg2
    · exact H.WA_no_GA3_and_green hwa (mem_inter.1 hx2T).1 (mem_inter.1 hx1T).1 h12.symm ha hGA2 eg1
  have hRAwa : H.RA wa = H.A := eq_of_subset_of_card_le (nb_sub c H.R wa H.A) (by
    have hs := H.sumA owa; rw [hGAwa, H.UB_BA_empty hwaB, card_empty] at hs; rw [H.cA]; omega)
  exact ⟨hGAwa, hRAwa⟩

theorem XB_K4_not_WA_W0 (hB4 : 4 ≤ (H.GA' ∩ H.UB).card)
    (hcl : ∀ u ∈ H.GA' ∩ H.UB, ∀ v ∈ H.GA' ∩ H.UB, u ≠ v → (c H.R).Adj u v)
    {wa w0 : Fin 17} (hwa : wa ∈ H.WA) (hw0 : w0 ∈ H.W0) : False := by
  have hRAwa := (H.XB_K4_WA_RA_eq_A hB4 hcl hwa).2
  have owa := H.W_O (mem_inter.1 hwa).1; have ow0 := H.W_O (mem_inter.1 hw0).1
  have hw0nA : w0 ∉ H.UA := fun h => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_left _ h)
  have hRAw0 : 2 ≤ (H.RA w0).card := by
    have hBA : H.BA w0 = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro a ha; exact hw0nA (mem_filter.2 ⟨ow0, ⟨a, ha⟩⟩)
    have hGA : (H.GA w0).card ≤ 1 := by
      have hnot : w0 ∉ H.GA2 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).1).2 (mem_union_left _ h)
      have : ¬ 2 ≤ (H.GA w0).card := fun h => hnot (mem_filter.2 ⟨ow0, h⟩); omega
    have hs := H.sumA ow0; rw [hBA, card_empty] at hs; omega
  have hne : wa ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_right _ (h ▸ (mem_inter.1 hwa).2))
  have hc := (H.R2A owa ow0 hne (by rw [hRAwa, H.cA]; omega) hRAw0).2
  rw [hRAwa, H.cA] at hc; omega

theorem XB_K4_not_WA_WB (hB4 : 4 ≤ (H.GA' ∩ H.UB).card)
    (hcl : ∀ u ∈ H.GA' ∩ H.UB, ∀ v ∈ H.GA' ∩ H.UB, u ≠ v → (c H.R).Adj u v)
    {wa wb : Fin 17} (hwa : wa ∈ H.WA) (hwb : wb ∈ H.WB) : False := by
  set T := H.GA' ∩ H.UB
  have hTO : T ⊆ H.O := fun x hx => H.GA2_O (mem_sdiff.1 (mem_inter.1 hx).1).1
  have hwanT : wa ∉ T := fun h => (mem_sdiff.1 (mem_inter.1 hwa).1).2 (mem_union_left _ (mem_sdiff.1 (mem_inter.1 h).1).1)
  have owa := H.W_O (mem_inter.1 hwa).1; have owb := H.W_O (mem_inter.1 hwb).1
  have hwaB := (mem_inter.1 hwa).2; have hwbA := (mem_inter.1 hwb).2
  obtain ⟨S4, hS4T, hS4c⟩ := exists_subset_card_eq hB4
  have hwa_blue_T : ∃ x1 ∈ T, (c H.Bl).Adj wa x1 := by
    by_contra hno; push Not at hno
    have hI5 : (insert wa S4).card = 5 := by rw [card_insert_of_notMem (fun h => hwanT (hS4T h)), hS4c]
    have hIO : insert wa S4 ⊆ H.O := insert_subset owa (hS4T.trans hTO)
    have hnoBA : ∀ x ∈ insert wa S4, H.BA x = ∅ := by
      intro x hx; rcases mem_insert.1 hx with rfl | hx'
      · exact H.UB_BA_empty hwaB
      · exact H.UB_BA_empty (mem_inter.1 (hS4T hx')).2
    have hind : ∀ u ∈ insert wa S4, ∀ v ∈ insert wa S4, ¬ (c H.Bl).Adj u v := by
      intro u hu v hv eb
      rcases mem_insert.1 hu with rfl | hu' <;> rcases mem_insert.1 hv with rfl | hv'
      · exact eb.ne rfl
      · exact hno v (hS4T hv') eb
      · exact hno u (hS4T hu') eb.symm
      · exact H.dRB _ _ ⟨hcl u (hS4T hu') v (hS4T hv') eb.ne, eb⟩
    have := H.alphaB_TA hIO hnoBA hind; omega
  obtain ⟨x1, hx1T, ebw1⟩ := hwa_blue_T
  obtain ⟨b0, hb0B, hBBwa, hBBx1⟩ := H.blue_UB_eq_singleton hwaB (mem_inter.1 hx1T).2 ebw1
  have ox1 := hTO hx1T
  have hRBx1 : (H.RB x1).Nonempty := card_pos.1 (by
    have hGx1 : (H.GB x1).card ≤ 1 := by
      have hnot := (mem_sdiff.1 (mem_inter.1 hx1T).1).2
      have : ¬ 2 ≤ (H.GB x1).card := fun h => hnot (mem_filter.2 ⟨ox1, h⟩); omega
    have hs := H.sumB ox1; rw [hBBx1, card_singleton] at hs; omega)
  have hRBwa : (H.RB wa).Nonempty := card_pos.1 (by
    have hGwa : (H.GB wa).card ≤ 1 := by
      have hnot : wa ∉ H.GB2 := fun h => (mem_sdiff.1 (mem_inter.1 hwa).1).2 (mem_union_right _ h)
      have : ¬ 2 ≤ (H.GB wa).card := fun h => hnot (mem_filter.2 ⟨owa, h⟩); omega
    have hs := H.sumB owa; rw [hBBwa, card_singleton] at hs; omega)
  have hnoB_other : ∀ y ∈ T.erase x1, ¬ (c H.Bl).Adj wa y := by
    intro y hy eb
    rw [mem_erase] at hy
    obtain ⟨_, _, _, hBy⟩ := H.blue_UB_eq_singleton hwaB (mem_inter.1 hy.2).2 eb
    have oy := hTO hy.2
    have hGy : (H.GB y).card ≤ 1 := by
      have hnot := (mem_sdiff.1 (mem_inter.1 hy.2).1).2
      have : ¬ 2 ≤ (H.GB y).card := fun h => hnot (mem_filter.2 ⟨oy, h⟩); omega
    have hRy : (H.RB y).Nonempty := card_pos.1 (by have hs := H.sumB oy; rw [hBy, card_singleton] at hs; omega)
    exact H.red_K4_RB_le1 hTO hB4 hcl hx1T hy.2 hy.1.symm hRBx1 hRy
  have hx2_ex : ∃ x2 ∈ T.erase x1, (c H.G).Adj wa x2 := by
    by_contra hno; push Not at hno
    have h3 : 3 ≤ (T.erase x1).card := by have := pred_card_le_card_erase (s := T) (a := x1); omega
    obtain ⟨y1, hy1⟩ := card_pos.1 (by omega : 0 < (T.erase x1).card)
    obtain ⟨y2, hy2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := T.erase x1) (a := y1); omega : 0 < ((T.erase x1).erase y1).card)
    rw [mem_erase] at hy2'
    have er1 : (c H.R).Adj wa y1 := H.isR (fun h => hwanT (h ▸ (mem_erase.1 hy1).2)) (hnoB_other y1 hy1) (hno y1 hy1)
    have er2 : (c H.R).Adj wa y2 := H.isR (fun h => hwanT (h ▸ (mem_erase.1 hy2'.2).2)) (hnoB_other y2 hy2'.2) (hno y2 hy2'.2)
    exact H.red_K4_ext_le1 hB4 hcl hwanT (mem_erase.1 hy1).2 (mem_erase.1 hy2'.2).2 hy2'.1.symm er1 er2
  obtain ⟨x2, hx2', egw2⟩ := hx2_ex; rw [mem_erase] at hx2'
  have h21 : x2 ≠ x1 := hx2'.1; have hx2T := hx2'.2; have ox2 := hTO hx2T
  obtain ⟨a0, ha0wb⟩ := (mem_filter.1 hwbA).2; have ha0A := (mem_nb.1 ha0wb).1
  have hRBwb2 : 2 ≤ (H.RB wb).card := by
    have hGwb : (H.GB wb).card ≤ 1 := by
      have hnot : wb ∉ H.GB2 := fun h => (mem_sdiff.1 (mem_inter.1 hwb).1).2 (mem_union_right _ h)
      have : ¬ 2 ≤ (H.GB wb).card := fun h => hnot (mem_filter.2 ⟨owb, h⟩); omega
    have hs := H.sumB owb; rw [H.UA_BB_empty hwbA, card_empty] at hs; omega
  have hwab : wa ≠ wb := fun h => (Finset.disjoint_left.1 H.disj_UA_UB hwbA) (h ▸ hwaB)
  have hx1wb : x1 ≠ wb := fun h => (Finset.disjoint_left.1 H.disj_UA_UB hwbA) (h ▸ (mem_inter.1 hx1T).2)
  have hb0wa : b0 ∈ H.BB wa := hBBwa.symm ▸ mem_singleton_self b0
  have hb0x1 : b0 ∈ H.BB x1 := hBBx1.symm ▸ mem_singleton_self b0
  have egwab : (c H.G).Adj wa wb := H.isG hwab
    (fun er => by
      obtain ⟨bwa, hbwa⟩ := hRBwa
      have hpos : 0 < ((H.RB wb).erase bwa).card := by have := pred_card_le_card_erase (s := H.RB wb) (a := bwa); omega
      obtain ⟨b', hb'⟩ := card_pos.1 hpos; rw [mem_erase] at hb'
      exact hb'.1 (H.R1B owa owb hwab er hbwa hb'.2).symm)
    (fun eb => H.cyc H.Bl
      (L1F.nd5 (H.neOA owb ha0A).symm (H.neOA owa ha0A).symm (H.neOA ox1 ha0A).symm (H.neAB ha0A hb0B)
        hwab.symm hx1wb.symm (H.neOB owb hb0B) ebw1.ne (H.neOB owa hb0B) (H.neOB ox1 hb0B))
      (mem_nb.1 ha0wb).2.symm eb.symm ebw1 (mem_nb.1 hb0x1).2 (H.bAB a0 ha0A b0 hb0B).symm)
  have egx1wb : (c H.G).Adj x1 wb := H.isG hx1wb
    (fun er => by
      obtain ⟨bx1, hbx1⟩ := hRBx1
      have hpos : 0 < ((H.RB wb).erase bx1).card := by have := pred_card_le_card_erase (s := H.RB wb) (a := bx1); omega
      obtain ⟨b', hb'⟩ := card_pos.1 hpos; rw [mem_erase] at hb'
      exact hb'.1 (H.R1B ox1 owb hx1wb er hbx1 hb'.2).symm)
    (fun eb => H.cyc H.Bl
      (L1F.nd5 (H.neOA owb ha0A).symm (H.neOA ox1 ha0A).symm (H.neOA owa ha0A).symm (H.neAB ha0A hb0B)
        hx1wb.symm hwab.symm (H.neOB owb hb0B) ebw1.ne.symm (H.neOB ox1 hb0B) (H.neOB owa hb0B))
      (mem_nb.1 ha0wb).2.symm eb.symm ebw1.symm (mem_nb.1 hb0wa).2 (H.bAB a0 ha0A b0 hb0B).symm)
  have hinter : 0 < (H.GA x1 ∩ H.GA x2).card := by
    have h21' : 2 ≤ (H.GA x1).card := (mem_filter.1 (mem_sdiff.1 (mem_inter.1 hx1T).1).1).2
    have h22' : 2 ≤ (H.GA x2).card := (mem_filter.1 (mem_sdiff.1 (mem_inter.1 hx2T).1).1).2
    have hu := card_union_add_card_inter (H.GA x1) (H.GA x2)
    have hle : (H.GA x1 ∪ H.GA x2).card ≤ 3 := by
      have := card_le_card (union_subset (nb_sub c H.G x1 H.A) (nb_sub c H.G x2 H.A))
      rwa [H.cA] at this
    omega
  obtain ⟨a, ha⟩ := card_pos.1 hinter; rw [mem_inter] at ha; have haA := (mem_nb.1 ha.1).1
  have hx2wb : x2 ≠ wb := fun h => (Finset.disjoint_left.1 H.disj_UA_UB hwbA) (h ▸ (mem_inter.1 hx2T).2)
  exact H.cyc H.G
    (L1F.nd5 (H.neOA ox1 haA).symm (H.neOA owb haA).symm (H.neOA owa haA).symm (H.neOA ox2 haA).symm
      hx1wb ebw1.ne.symm h21.symm hwab.symm hx2wb.symm egw2.ne)
    (mem_nb.1 ha.1).2.symm egx1wb egwab.symm egw2 (mem_nb.1 ha.2).2

theorem W0_sub_HA {w0 : Fin 17} (hw0 : w0 ∈ H.W0) : w0 ∈ H.HA := by
  have ow0 := H.W_O (mem_inter.1 hw0).1
  have hBA0 : H.BA w0 = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro a ha
    exact (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_left _ (mem_filter.2 ⟨ow0, ⟨a, ha⟩⟩))
  have hG : (H.GA w0).card ≤ 1 := by
    have hnot : w0 ∉ H.GA2 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).1).2 (mem_union_left _ h)
    have : ¬ 2 ≤ (H.GA w0).card := fun h => hnot (mem_filter.2 ⟨ow0, h⟩); omega
  have hs := H.sumA ow0; rw [hBA0, card_empty] at hs
  exact mem_filter.2 ⟨ow0, by omega⟩

theorem W0_sub_HB {w0 : Fin 17} (hw0 : w0 ∈ H.W0) : w0 ∈ H.HB := by
  have ow0 := H.W_O (mem_inter.1 hw0).1
  have hBB0 : H.BB w0 = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro b hb
    exact (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_right _ (mem_filter.2 ⟨ow0, ⟨b, hb⟩⟩))
  have hG : (H.GB w0).card ≤ 1 := by
    have hnot : w0 ∉ H.GB2 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).1).2 (mem_union_right _ h)
    have : ¬ 2 ≤ (H.GB w0).card := fun h => hnot (mem_filter.2 ⟨ow0, h⟩); omega
  have hs := H.sumB ow0; rw [hBB0, card_empty] at hs
  exact mem_filter.2 ⟨ow0, by omega⟩

theorem not_4R0B_WB (hR4 : 4 ≤ (H.GA' \ H.UB).card) (hWB1 : 1 ≤ H.WB.card) : False := by
  obtain ⟨wb, hwb⟩ := card_pos.1 (by omega : 0 < H.WB.card)
  have hwbW : wb ∈ H.W := (mem_inter.1 hwb).1
  have hwb_notB : wb ∉ H.UB := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 hwb).2) h
  have hwb_notXR : wb ∉ H.GA' \ H.UB := fun h =>
    (mem_sdiff.1 hwbW).2 (mem_union_left _ (mem_sdiff.1 (mem_sdiff.1 h).1).1)
  have hcl : ∀ u ∈ insert wb (H.GA' \ H.UB), ∀ v ∈ insert wb (H.GA' \ H.UB), u ≠ v → (c H.Bl).Adj u v := by
    intro u hu v hv huv
    rcases mem_insert.1 hu with rfl | huR <;> rcases mem_insert.1 hv with rfl | hvR
    · exact absurd rfl huv
    · obtain ⟨r2, hr2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA' \ H.UB) (a := v); omega : 0 < ((H.GA' \ H.UB).erase v).card)
      rw [mem_erase] at hr2'
      exact (H.XR2_WHB_blue hvR hr2'.2 hr2'.1.symm hwbW hwb_notB).2.1.symm
    · obtain ⟨r2, hr2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA' \ H.UB) (a := u); omega : 0 < ((H.GA' \ H.UB).erase u).card)
      rw [mem_erase] at hr2'
      exact (H.XR2_WHB_blue huR hr2'.2 hr2'.1.symm hwbW hwb_notB).2.1
    · exact H.XR_blue_clique (by omega) huR hvR huv
  have h5 := H.clique_le4 H.Bl hcl
  rw [card_insert_of_notMem hwb_notXR] at h5; omega

theorem XB4_WB2_red_K4 (hB4 : 4 ≤ (H.GA' ∩ H.UB).card) (hWB2 : 2 ≤ H.WB.card) :
    ∀ u ∈ H.GA' ∩ H.UB, ∀ v ∈ H.GA' ∩ H.UB, u ≠ v → (c H.R).Adj u v := by
  intro x1 hx1 x2 hx2 h12
  by_contra hnotR
  obtain ⟨x3, hx3'⟩ := card_pos.1 (by have := erase2 (H.GA' ∩ H.UB) x1 x2; omega : 0 < (((H.GA' ∩ H.UB).erase x1).erase x2).card)
  rw [mem_erase, mem_erase] at hx3'; obtain ⟨h32, h31, hx3⟩ := hx3'
  obtain ⟨x4, hx4'⟩ := card_pos.1 (by
    have c1 := erase2 (H.GA' ∩ H.UB) x1 x2
    have c2 := pred_card_le_card_erase (s := ((H.GA' ∩ H.UB).erase x1).erase x2) (a := x3); omega :
    0 < ((((H.GA' ∩ H.UB).erase x1).erase x2).erase x3).card)
  rw [mem_erase, mem_erase, mem_erase] at hx4'; obtain ⟨h43, h42, h41, hx4⟩ := hx4'
  obtain ⟨u1, u2, u3, b0, mu1, mu2, mu3, hu12, hu23, hu13, hb0B, hBB1, hBB2, hBB3, hRB1, hRB2, hRB3, eb12, eb23⟩ :=
    H.XB4_not_red_K4_blue_P3 hx1 hx2 hx3 hx4 h12 h31.symm h41.symm h32.symm h42.symm h43.symm hnotR
  have hmem : ∀ z, z ∈ ({x1, x2, x3, x4} : Finset (Fin 17)) → z ∈ H.GA' ∩ H.UB := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hu1 := hmem u1 mu1; have hu2 := hmem u2 mu2; have hu3 := hmem u3 mu3
  have ou1 := H.GA2_O (mem_sdiff.1 (mem_inter.1 hu1).1).1
  have ou2 := H.GA2_O (mem_sdiff.1 (mem_inter.1 hu2).1).1
  have ou3 := H.GA2_O (mem_sdiff.1 (mem_inter.1 hu3).1).1
  obtain ⟨w1, hw1⟩ := card_pos.1 (by omega : 0 < H.WB.card)
  obtain ⟨w2, hw2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.WB) (a := w1); omega : 0 < (H.WB.erase w1).card)
  rw [mem_erase] at hw2'; obtain ⟨hw21, hw2⟩ := hw2'
  have eg12 : (c H.G).Adj w1 w2 := H.WB_green_clique hw1 hw2 hw21.symm
  have hG_wb : ∀ wb ∈ H.WB, (c H.G).Adj wb u1 ∧ (c H.G).Adj wb u2 := by
    intro wb hwb
    have owb := H.W_O (mem_inter.1 hwb).1
    have hwbHB : wb ∈ H.HB := H.WB_sub_HB hwb
    have hRBwb : 2 ≤ (H.RB wb).card := H.HB_card hwbHB
    obtain ⟨a0, ha0⟩ := (mem_filter.1 (mem_inter.1 hwb).2).2
    have ha0A := (mem_nb.1 ha0).1
    have hne1 : wb ≠ u1 := fun h => (mem_sdiff.1 (mem_inter.1 hwb).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hu1).1).1))
    have hne2 : wb ≠ u2 := fun h => (mem_sdiff.1 (mem_inter.1 hwb).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hu2).1).1))
    have hnr1 : ¬ (c H.R).Adj wb u1 := by
      intro er; obtain ⟨b1, hb1⟩ := hRB1
      obtain ⟨b2, hb2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RB wb) (a := b1); omega : 0 < ((H.RB wb).erase b1).card)
      rw [mem_erase] at hb2'
      exact hb2'.1 (H.R1B owb ou1 hne1 er hb2'.2 hb1)
    have hnr2 : ¬ (c H.R).Adj wb u2 := by
      intro er; obtain ⟨b1, hb1⟩ := hRB2
      obtain ⟨b2, hb2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RB wb) (a := b1); omega : 0 < ((H.RB wb).erase b1).card)
      rw [mem_erase] at hb2'
      exact hb2'.1 (H.R1B owb ou2 hne2 er hb2'.2 hb1)
    have hnb1 : ¬ (c H.Bl).Adj wb u1 := by
      intro eb
      have hb02 : b0 ∈ H.BB u2 := by rw [hBB2]; exact mem_singleton_self b0
      exact H.cyc H.Bl
        (L1F.nd5 (H.neOA owb ha0A).symm (H.neOA ou1 ha0A).symm (H.neOA ou2 ha0A).symm (H.neAB ha0A hb0B)
          hne1 hne2 (H.neOB owb hb0B) hu12 (H.neOB ou1 hb0B) (H.neOB ou2 hb0B))
        (mem_nb.1 ha0).2.symm eb eb12 (mem_nb.1 hb02).2 (H.bAB a0 ha0A b0 hb0B).symm
    have hnb2 : ¬ (c H.Bl).Adj wb u2 := by
      intro eb
      have hb01 : b0 ∈ H.BB u1 := by rw [hBB1]; exact mem_singleton_self b0
      exact H.cyc H.Bl
        (L1F.nd5 (H.neOA owb ha0A).symm (H.neOA ou2 ha0A).symm (H.neOA ou1 ha0A).symm (H.neAB ha0A hb0B)
          hne2 hne1 (H.neOB owb hb0B) hu12.symm (H.neOB ou2 hb0B) (H.neOB ou1 hb0B))
        (mem_nb.1 ha0).2.symm eb eb12.symm (mem_nb.1 hb01).2 (H.bAB a0 ha0A b0 hb0B).symm
    exact ⟨H.isG hne1 hnr1 hnb1, H.isG hne2 hnr2 hnb2⟩
  have hinter : (H.GA u1 ∩ H.GA u2).Nonempty := card_pos.1 (by
    have h1 := card_union_add_card_inter (H.GA u1) (H.GA u2)
    have h2 : (H.GA u1 ∪ H.GA u2).card ≤ 3 := by
      have := card_le_card (union_subset (nb_sub c H.G u1 H.A) (nb_sub c H.G u2 H.A)); rwa [H.cA] at this
    have c1 := (mem_filter.1 (mem_sdiff.1 (mem_inter.1 hu1).1).1).2
    have c2 := (mem_filter.1 (mem_sdiff.1 (mem_inter.1 hu2).1).1).2; omega)
  obtain ⟨a, ha⟩ := hinter; rw [mem_inter] at ha; have haA := (mem_nb.1 ha.1).1
  have egw1u1 := (hG_wb w1 hw1).1; have egw2u2 := (hG_wb w2 hw2).2
  have ow1 := H.W_O (mem_inter.1 hw1).1; have ow2 := H.W_O (mem_inter.1 hw2).1
  have hne_w1u2 : w1 ≠ u2 := fun h => (mem_sdiff.1 (mem_inter.1 hw1).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hu2).1).1))
  have hne_w2u1 : w2 ≠ u1 := fun h => (mem_sdiff.1 (mem_inter.1 hw2).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hu1).1).1))
  exact H.cyc H.G
    (L1F.nd5 (H.neOA ou1 haA).symm (H.neOA ow1 haA).symm (H.neOA ow2 haA).symm (H.neOA ou2 haA).symm
      egw1u1.ne.symm hne_w2u1.symm hu12 hw21.symm hne_w1u2 egw2u2.ne)
    (mem_nb.1 ha.1).2.symm egw1u1.symm eg12 egw2u2 (mem_nb.1 ha.2).2

theorem WB3_W0_no_blue_XB (hWB3 : 3 ≤ H.WB.card) {w0 x : Fin 17}
    (hw0 : w0 ∈ H.W0) (hx : x ∈ H.GA' ∩ H.UB) : ¬ (c H.Bl).Adj w0 x := by
  intro ebw0x
  obtain ⟨w1, hw1⟩ := card_pos.1 (by omega : 0 < H.WB.card)
  obtain ⟨w2, hw2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.WB) (a := w1); omega : 0 < (H.WB.erase w1).card)
  rw [mem_erase] at hw2'; obtain ⟨h21, hw2⟩ := hw2'
  obtain ⟨w3, hw3'⟩ := card_pos.1 (by have := erase2 H.WB w1 w2; omega : 0 < ((H.WB.erase w1).erase w2).card)
  rw [mem_erase, mem_erase] at hw3'; obtain ⟨h32, h31, hw3⟩ := hw3'
  have ow1 := H.W_O (mem_inter.1 hw1).1; have ow2 := H.W_O (mem_inter.1 hw2).1
  have ow3 := H.W_O (mem_inter.1 hw3).1; have ow0 := H.W_O (mem_inter.1 hw0).1
  have ox := H.GA2_O (mem_sdiff.1 (mem_inter.1 hx).1).1
  have h12B := H.swap.WA_pair_struct (H.swap_WA.symm ▸ hw1) (H.swap_WA.symm ▸ hw2) h21.symm
  obtain ⟨b3, hb3B, hRB1, hRB2, hb3w1, hb3w2⟩ := h12B
  change b3 ∈ H.B at hb3B; change H.RB w1 = H.B.erase b3 at hRB1
  have hw1HB := H.WB_sub_HB hw1; have hw2HB := H.WB_sub_HB hw2; have hw3HB := H.WB_sub_HB hw3
  have hw0HB := H.W0_sub_HB hw0
  have h10 : w1 ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_left _ (h ▸ (mem_inter.1 hw1).2))
  have h20 : w2 ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_left _ (h ▸ (mem_inter.1 hw2).2))
  have h30 : w3 ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_left _ (h ▸ (mem_inter.1 hw3).2))
  have hRB3 : H.RB w3 = H.B.erase b3 :=
    (H.R2B ow1 ow3 h31.symm (by rw [hRB1, card_erase_of_mem hb3B, H.cB]) (H.HB_card hw3HB)).1.symm.trans hRB1
  have hRB0 : H.RB w0 = H.B.erase b3 :=
    (H.R2B ow1 ow0 h10 (by rw [hRB1, card_erase_of_mem hb3B, H.cB]) (H.HB_card hw0HB)).1.symm.trans hRB1
  have hb3w3 : b3 ∈ H.GB w3 := mem_nb.2 ⟨hb3B, H.isG (H.neOB ow3 hb3B)
    (fun er => by have h : b3 ∈ H.RB w3 := mem_nb.2 ⟨hb3B, er⟩; rw [hRB3] at h; exact (mem_erase.1 h).1 rfl)
    (fun eb => (eq_empty_iff_forall_notMem.1 (H.UA_BB_empty (mem_inter.1 hw3).2) b3) (mem_nb.2 ⟨hb3B, eb⟩))⟩
  have hBBw0 : H.BB w0 = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro b hb
    exact (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_right _ (mem_filter.2 ⟨ow0, ⟨b, hb⟩⟩))
  have hb3w0 : b3 ∈ H.GB w0 := mem_nb.2 ⟨hb3B, H.isG (H.neOB ow0 hb3B)
    (fun er => by have h : b3 ∈ H.RB w0 := mem_nb.2 ⟨hb3B, er⟩; rw [hRB0] at h; exact (mem_erase.1 h).1 rfl)
    (fun eb => (eq_empty_iff_forall_notMem.1 hBBw0 b3) (mem_nb.2 ⟨hb3B, eb⟩))⟩
  have ebw0w1 : (c H.Bl).Adj w0 w1 := H.isBl h10.symm (H.indR_HB w0 hw0HB w1 hw1HB) (fun eg =>
    H.cyc H.G
      (L1F.nd5 (H.neOB ow0 hb3B).symm (H.neOB ow1 hb3B).symm (H.neOB ow2 hb3B).symm (H.neOB ow3 hb3B).symm
        h10.symm h20.symm h30.symm h21.symm h31.symm h32.symm)
      (mem_nb.1 hb3w0).2.symm eg (H.WB_green_clique hw1 hw2 h21.symm) (H.WB_green_clique hw2 hw3 h32.symm) (mem_nb.1 hb3w3).2)
  obtain ⟨a0, ha0⟩ := (mem_filter.1 (mem_inter.1 hw1).2).2
  obtain ⟨b0, hb0⟩ := (mem_filter.1 (mem_inter.1 hx).2).2
  have ha0A := (mem_nb.1 ha0).1; have hb0B := (mem_nb.1 hb0).1
  have h1x : w1 ≠ x := fun h => (mem_sdiff.1 (mem_inter.1 hw1).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hx).1).1))
  exact H.cyc H.Bl
    (L1F.nd5 (H.neOA ow1 ha0A).symm (H.neOA ow0 ha0A).symm (H.neOA ox ha0A).symm (H.neAB ha0A hb0B)
      h10 h1x (H.neOB ow1 hb0B) ebw0x.ne (H.neOB ow0 hb0B) (H.neOB ox hb0B))
    (mem_nb.1 ha0).2.symm ebw0w1.symm ebw0x (mem_nb.1 hb0).2 (H.bAB a0 ha0A b0 hb0B).symm

theorem WA_not_R_and_G_XB {wa u v a0 : Fin 17} (hwa : wa ∈ H.WA) (ha0 : a0 ∈ H.GA wa) (hRA2 : 2 ≤ (H.RA wa).card)
    (hu : u ∈ H.GA' ∩ H.UB) (hv : v ∈ H.GA' ∩ H.UB) (huv : u ≠ v)
    (eru : (c H.R).Adj wa u) (egv : (c H.G).Adj wa v) : False := by
  have owa := H.W_O (mem_inter.1 hwa).1
  have ou := H.GA2_O (mem_sdiff.1 (mem_inter.1 hu).1).1
  have ov := H.GA2_O (mem_sdiff.1 (mem_inter.1 hv).1).1
  have ha0A := (mem_nb.1 ha0).1
  have hRAu : H.RA u = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro a ha
    obtain ⟨a', ha'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RA wa) (a := a); omega : 0 < ((H.RA wa).erase a).card)
    rw [mem_erase] at ha'
    exact ha'.1 (H.R1A owa ou eru.ne eru ha'.2 ha)
  have hBAu : H.BA u = ∅ := H.UB_BA_empty (mem_inter.1 hu).2
  have hGAu : ∀ a ∈ H.A, a ∈ H.GA u := fun a haA => mem_nb.2 ⟨haA, H.isG (H.neOA ou haA)
    (fun er => (eq_empty_iff_forall_notMem.1 hRAu a) (mem_nb.2 ⟨haA, er⟩))
    (fun eb => (eq_empty_iff_forall_notMem.1 hBAu a) (mem_nb.2 ⟨haA, eb⟩))⟩
  have hGv2 : 2 ≤ (H.GA v).card := (mem_filter.1 (mem_sdiff.1 (mem_inter.1 hv).1).1).2
  obtain ⟨a1, ha1'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA v) (a := a0); omega : 0 < ((H.GA v).erase a0).card)
  rw [mem_erase] at ha1'; obtain ⟨ha10, ha1Gv⟩ := ha1'
  have ha1A := (mem_nb.1 ha1Gv).1
  exact H.cyc H.G
    (L1F.nd5 (H.neOA ou ha0A).symm ha10.symm (H.neOA ov ha0A).symm (H.neOA owa ha0A).symm
      (H.neOA ou ha1A) huv eru.ne.symm (H.neOA ov ha1A).symm (H.neOA owa ha1A).symm egv.ne.symm)
    (mem_nb.1 (hGAu a0 ha0A)).2.symm (mem_nb.1 (hGAu a1 ha1A)).2 (mem_nb.1 ha1Gv).2.symm egv.symm (mem_nb.1 ha0).2

theorem not_0R4B_WA_W0 (hB4 : 4 ≤ (H.GA' ∩ H.UB).card) (hWA1 : 1 ≤ H.WA.card) (hW01 : 1 ≤ H.W0.card) : False := by
  obtain ⟨wa, hwa⟩ := card_pos.1 (by omega : 0 < H.WA.card)
  obtain ⟨w0, hw0⟩ := card_pos.1 (by omega : 0 < H.W0.card)
  by_cases hK4 : ∀ u ∈ H.GA' ∩ H.UB, ∀ v ∈ H.GA' ∩ H.UB, u ≠ v → (c H.R).Adj u v
  · exact H.XB_K4_not_WA_W0 hB4 hK4 hwa hw0
  · push Not at hK4
    obtain ⟨x1, hx1, x2, hx2, h12, hnotR⟩ := hK4
    obtain ⟨x3, hx3'⟩ := card_pos.1 (by have := erase2 (H.GA' ∩ H.UB) x1 x2; omega : 0 < (((H.GA' ∩ H.UB).erase x1).erase x2).card)
    rw [mem_erase, mem_erase] at hx3'; obtain ⟨h32, h31, hx3⟩ := hx3'
    obtain ⟨x4, hx4'⟩ := card_pos.1 (by
      have c1 := erase2 (H.GA' ∩ H.UB) x1 x2
      have c2 := pred_card_le_card_erase (s := ((H.GA' ∩ H.UB).erase x1).erase x2) (a := x3); omega :
      0 < ((((H.GA' ∩ H.UB).erase x1).erase x2).erase x3).card)
    rw [mem_erase, mem_erase, mem_erase] at hx4'; obtain ⟨h43, h42, h41, hx4⟩ := hx4'
    obtain ⟨u1, u2, u3, b0, mu1, mu2, mu3, hu12, hu23, hu13, hb0B, hBB1, hBB2, hBB3, hRB1, hRB2, hRB3, eb12, eb23⟩ :=
      H.XB4_not_red_K4_blue_P3 hx1 hx2 hx3 hx4 h12 h31.symm h41.symm h32.symm h42.symm h43.symm hnotR
    set S4 : Finset (Fin 17) := {x1, x2, x3, x4}
    have hS4sub : ∀ z ∈ S4, z ∈ H.GA' ∩ H.UB := by
      intro z hz; simp only [S4, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hS4c : S4.card = 4 := by
      simp only [S4]
      rw [card_insert_of_notMem (by simp [h12, h31.symm, h41.symm]),
          card_insert_of_notMem (by simp [h32.symm, h42.symm]),
          card_insert_of_notMem (by simp [h43.symm]), card_singleton]
    obtain ⟨u4, hu4'⟩ := card_pos.1 (by
      have c1 := erase2 S4 u1 u2; have c2 := pred_card_le_card_erase (s := (S4.erase u1).erase u2) (a := u3); omega :
      0 < (((S4.erase u1).erase u2).erase u3).card)
    rw [mem_erase, mem_erase, mem_erase] at hu4'; obtain ⟨hu43, hu42, hu41, mu4⟩ := hu4'
    have hu1 := hS4sub u1 mu1; have hu2 := hS4sub u2 mu2; have hu3 := hS4sub u3 mu3; have hu4 := hS4sub u4 mu4
    have owa := H.W_O (mem_inter.1 hwa).1; have ow0 := H.W_O (mem_inter.1 hw0).1
    have ou1 := H.GA2_O (mem_sdiff.1 (mem_inter.1 hu1).1).1
    have ou2 := H.GA2_O (mem_sdiff.1 (mem_inter.1 hu2).1).1
    have ou3 := H.GA2_O (mem_sdiff.1 (mem_inter.1 hu3).1).1
    have ou4 := H.GA2_O (mem_sdiff.1 (mem_inter.1 hu4).1).1
    have hwaHA := H.WA_sub_HA hwa; have hw0HA := H.W0_sub_HA hw0
    have hwa0 : wa ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_right _ (h ▸ (mem_inter.1 hwa).2))
    have hRBw0 : (H.RB w0).Nonempty := card_pos.1 (by have := H.HB_card (H.W0_sub_HB hw0); omega)
    have hRBwa : H.RB wa = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro b hb
      exact H.HA_RB_le1 hwaHA hw0HA hwa0 ⟨b, hb⟩ hRBw0
    have hBBwa2 : 2 ≤ (H.BB wa).card := by
      have hG : (H.GB wa).card ≤ 1 := by
        have hnot : wa ∉ H.GB2 := fun h => (mem_sdiff.1 (mem_inter.1 hwa).1).2 (mem_union_right _ h)
        have : ¬ 2 ≤ (H.GB wa).card := fun h => hnot (mem_filter.2 ⟨owa, h⟩); omega
      have hs := H.sumB owa; rw [hRBwa, card_empty] at hs; omega
    have hnoB_wa : ∀ x ∈ H.GA' ∩ H.UB, ¬ (c H.Bl).Adj wa x := by
      intro x hx eb
      obtain ⟨_, _, hBw, _⟩ := H.blue_UB_eq_singleton (mem_inter.1 hwa).2 (mem_inter.1 hx).2 eb
      rw [hBw, card_singleton] at hBBwa2; omega
    have hRAwa2 : (H.RA wa).card = 2 := (H.R2A owa ow0 hwa0 (H.HA_card hwaHA) (H.HA_card hw0HA)).2
    have hBAwa0 : H.BA wa = ∅ := H.UB_BA_empty (mem_inter.1 hwa).2
    have hGAwa1 : (H.GA wa).card = 1 := by have hs := H.sumA owa; rw [hBAwa0, card_empty] at hs; omega
    obtain ⟨a0, ha0wa⟩ := card_pos.1 (by omega : 0 < (H.GA wa).card)
    have ha0A := (mem_nb.1 ha0wa).1
    have hne_wa : ∀ x ∈ H.GA' ∩ H.UB, wa ≠ x := fun x hx h =>
      (mem_sdiff.1 (mem_inter.1 hwa).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hx).1).1))
    rcases H.cov wa u1 (hne_wa u1 hu1) with er1 | eb1 | eg1
    ·
      have hR_all : ∀ x ∈ H.GA' ∩ H.UB, (c H.R).Adj wa x := by
        intro x hx
        by_cases hxu1 : x = u1
        · exact hxu1 ▸ er1
        · rcases H.cov wa x (hne_wa x hx) with er | eb | eg
          · exact er
          · exact absurd eb (hnoB_wa x hx)
          · exact absurd (H.WA_not_R_and_G_XB hwa ha0wa (by omega) hu1 hx (Ne.symm hxu1) er1 eg) False.elim
      have er2 := hR_all u2 hu2; have er3 := hR_all u3 hu3; have er4 := hR_all u4 hu4
      have eb13 : (c H.Bl).Adj u1 u3 := by
        refine H.isBl hu13 (fun er13 => ?_) (H.XB_no_green_of_ge4 hB4 hu1 hu3)
        obtain ⟨b1, hb1⟩ := hRB1; obtain ⟨b2, hb2⟩ := hRB2; obtain ⟨b3, hb3⟩ := hRB3
        have hb1B := (mem_nb.1 hb1).1; have hb2B := (mem_nb.1 hb2).1; have hb3B := (mem_nb.1 hb3).1
        by_cases h12b : b1 ≠ b2
        ·
          exact H.cyc H.R
            (L1F.nd5 h12b (H.neOB ou2 hb1B).symm (H.neOB owa hb1B).symm (H.neOB ou1 hb1B).symm
              (H.neOB ou2 hb2B).symm (H.neOB owa hb2B).symm (H.neOB ou1 hb2B).symm er2.ne.symm hu12.symm er1.ne)
            (H.rB b1 hb1B b2 hb2B h12b) (mem_nb.1 hb2).2.symm er2.symm er1 (mem_nb.1 hb1).2
        · push Not at h12b
          exact H.cyc H.R
            (L1F.nd5 (H.neOB ou1 hb1B).symm (H.neOB ou3 hb1B).symm (H.neOB owa hb1B).symm (H.neOB ou2 hb1B).symm
              hu13 er1.ne.symm hu12 er3.ne.symm hu23.symm er2.ne)
            (mem_nb.1 hb1).2.symm er13 er3.symm er2 (h12b ▸ (mem_nb.1 hb2).2)
      have er41 : (c H.R).Adj u4 u1 := H.isR hu41
        (fun eb => H.XB_no_blue_P4 hu4 hu1 hu2 hu3 hu42 hu43 hu13 eb eb12 eb23)
        (H.XB_no_green_of_ge4 hB4 hu4 hu1)
      have er42 : (c H.R).Adj u4 u2 := H.isR hu42
        (fun eb => H.XB_no_blue_P4 hu4 hu2 hu1 hu3 hu41 hu43 hu23 eb eb12.symm eb13)
        (H.XB_no_green_of_ge4 hB4 hu4 hu2)
      obtain ⟨b1, hb1⟩ := hRB1; obtain ⟨b2, hb2⟩ := hRB2
      have hb1B := (mem_nb.1 hb1).1; have hb2B := (mem_nb.1 hb2).1
      by_cases h12b : b1 ≠ b2
      ·
        exact H.cyc H.R
          (L1F.nd5 h12b (H.neOB ou2 hb1B).symm (H.neOB ou4 hb1B).symm (H.neOB ou1 hb1B).symm
            (H.neOB ou2 hb2B).symm (H.neOB ou4 hb2B).symm (H.neOB ou1 hb2B).symm hu42.symm hu12.symm hu41)
          (H.rB b1 hb1B b2 hb2B h12b) (mem_nb.1 hb2).2.symm er42.symm er41 (mem_nb.1 hb1).2
      · push Not at h12b
        exact H.cyc H.R
          (L1F.nd5 (H.neOB ou1 hb1B).symm (H.neOB ou4 hb1B).symm (H.neOB owa hb1B).symm (H.neOB ou2 hb1B).symm
            hu41.symm er1.ne.symm hu12 er4.ne.symm hu42 er2.ne)
          (mem_nb.1 hb1).2.symm er41.symm er4.symm er2 (h12b ▸ (mem_nb.1 hb2).2)
    · exact absurd eb1 (hnoB_wa u1 hu1)
    ·
      have hG_all : ∀ x ∈ H.GA' ∩ H.UB, (c H.G).Adj wa x := by
        intro x hx
        by_cases hxu1 : x = u1
        · exact hxu1 ▸ eg1
        · rcases H.cov wa x (hne_wa x hx) with er | eb | eg
          · exact absurd (H.WA_not_R_and_G_XB hwa ha0wa (by omega) hx hu1 hxu1 er eg1) False.elim
          · exact absurd eb (hnoB_wa x hx)
          · exact eg
      have hnotG_a0 : ∀ u ∈ S4, a0 ∉ H.GA u := by
        intro u mu ha0u
        obtain ⟨v, hv'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := S4) (a := u); omega : 0 < (S4.erase u).card)
        rw [mem_erase] at hv'; obtain ⟨hvu, mv⟩ := hv'
        obtain ⟨w, hw'⟩ := card_pos.1 (by have := erase2 S4 u v; omega : 0 < ((S4.erase u).erase v).card)
        rw [mem_erase, mem_erase] at hw'; obtain ⟨hwv, hwu, mw⟩ := hw'
        have huX := hS4sub u mu; have hvX := hS4sub v mv; have hwX := hS4sub w mw
        have ou := H.GA2_O (mem_sdiff.1 (mem_inter.1 huX).1).1
        have ov := H.GA2_O (mem_sdiff.1 (mem_inter.1 hvX).1).1
        have ow := H.GA2_O (mem_sdiff.1 (mem_inter.1 hwX).1).1
        have hGu2 : 2 ≤ (H.GA u).card := (mem_filter.1 (mem_sdiff.1 (mem_inter.1 huX).1).1).2
        obtain ⟨a1, ha1'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA u) (a := a0); omega : 0 < ((H.GA u).erase a0).card)
        rw [mem_erase] at ha1'; obtain ⟨ha10, ha1u⟩ := ha1'
        have ha1A := (mem_nb.1 ha1u).1
        have hkill : ∀ p q a', p ∈ S4 → q ∈ S4 → p ≠ q → a' ∈ H.A → a' ≠ a0 →
            a0 ∈ H.GA p → a' ∈ H.GA p → a' ∈ H.GA q → False := by
          intro p q a' mp mq hpq ha'A ha'0 ha0p ha'p ha'q
          have hpX := hS4sub p mp; have hqX := hS4sub q mq
          have op := H.GA2_O (mem_sdiff.1 (mem_inter.1 hpX).1).1
          have oq := H.GA2_O (mem_sdiff.1 (mem_inter.1 hqX).1).1
          have egp := hG_all p hpX; have egq := hG_all q hqX
          exact H.cyc H.G
            (L1F.nd5 (H.neOA op ha0A).symm ha'0.symm (H.neOA oq ha0A).symm (H.neOA owa ha0A).symm
              (H.neOA op ha'A) hpq egp.ne.symm (H.neOA oq ha'A).symm (H.neOA owa ha'A).symm egq.ne.symm)
            (mem_nb.1 ha0p).2.symm (mem_nb.1 ha'p).2 (mem_nb.1 ha'q).2.symm egq.symm (mem_nb.1 ha0wa).2
        by_cases h1v : a1 ∈ H.GA v
        · exact hkill u v a1 mu mv hvu.symm ha1A ha10 ha0u ha1u h1v
        · by_cases h1w : a1 ∈ H.GA w
          · exact hkill u w a1 mu mw hwu.symm ha1A ha10 ha0u ha1u h1w
          ·
            obtain ⟨a2, ha2A, ha20, ha21⟩ := third3 H.cA (a := a0) (a' := a1)
            have hGv_sub : H.GA v ⊆ ({a0, a2} : Finset (Fin 17)) := by
              intro a ha; have haA := (mem_nb.1 ha).1
              have hne1 : a ≠ a1 := fun h => h1v (h ▸ ha)
              by_cases h0 : a = a0
              · exact mem_insert.2 (Or.inl h0)
              · by_cases h2 : a = a2
                · exact mem_insert.2 (Or.inr (mem_singleton.2 h2))
                · exfalso
                  have hsub3 : ({a0, a1, a2, a} : Finset (Fin 17)) ⊆ H.A := by
                    intro z hz; simp only [mem_insert, mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl | rfl <;> assumption
                  have hc4 := card_le_card hsub3
                  rw [card_insert_of_notMem (by simp [ha10.symm, ha20.symm, Ne.symm h0]),
                      card_insert_of_notMem (by simp [ha21.symm, Ne.symm hne1]),
                      card_insert_of_notMem (by simp [Ne.symm h2]), card_singleton, H.cA] at hc4; omega
            have hGv_eq : H.GA v = ({a0, a2} : Finset (Fin 17)) := eq_of_subset_of_card_le hGv_sub (by
              rw [card_pair ha20.symm]; exact (mem_filter.1 (mem_sdiff.1 (mem_inter.1 hvX).1).1).2)
            have hGw_sub : H.GA w ⊆ ({a0, a2} : Finset (Fin 17)) := by
              intro a ha; have haA := (mem_nb.1 ha).1
              have hne1 : a ≠ a1 := fun h => h1w (h ▸ ha)
              by_cases h0 : a = a0
              · exact mem_insert.2 (Or.inl h0)
              · by_cases h2 : a = a2
                · exact mem_insert.2 (Or.inr (mem_singleton.2 h2))
                · exfalso
                  have hsub3 : ({a0, a1, a2, a} : Finset (Fin 17)) ⊆ H.A := by
                    intro z hz; simp only [mem_insert, mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl | rfl <;> assumption
                  have hc4 := card_le_card hsub3
                  rw [card_insert_of_notMem (by simp [ha10.symm, ha20.symm, Ne.symm h0]),
                      card_insert_of_notMem (by simp [ha21.symm, Ne.symm hne1]),
                      card_insert_of_notMem (by simp [Ne.symm h2]), card_singleton, H.cA] at hc4; omega
            have hGw_eq : H.GA w = ({a0, a2} : Finset (Fin 17)) := eq_of_subset_of_card_le hGw_sub (by
              rw [card_pair ha20.symm]; exact (mem_filter.1 (mem_sdiff.1 (mem_inter.1 hwX).1).1).2)
            exact hkill v w a2 mv mw hwv.symm ha2A ha20
              (by rw [hGv_eq]; exact mem_insert_self _ _)
              (by rw [hGv_eq]; exact mem_insert_of_mem (mem_singleton_self _))
              (by rw [hGw_eq]; exact mem_insert_of_mem (mem_singleton_self _))
      have hRA_a0 : ∀ u ∈ S4, a0 ∈ H.RA u := fun u mu =>
        H.mem_RA_of_not_UA (H.GA2_O (mem_sdiff.1 (mem_inter.1 (hS4sub u mu)).1).1) ha0A (hnotG_a0 u mu)
          (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 (hS4sub u mu)).2)
      have hRB_eq : ∀ p q b1 b2, p ∈ S4 → q ∈ S4 → p ≠ q → b1 ∈ H.RB p → b2 ∈ H.RB q → b1 = b2 := by
        intro p q b1 b2 mp mq hpq hb1 hb2
        by_contra hne
        have op := H.GA2_O (mem_sdiff.1 (mem_inter.1 (hS4sub p mp)).1).1
        have oq := H.GA2_O (mem_sdiff.1 (mem_inter.1 (hS4sub q mq)).1).1
        have hb1B := (mem_nb.1 hb1).1; have hb2B := (mem_nb.1 hb2).1
        exact H.cyc H.R
          (L1F.nd5 hne (H.neOB oq hb1B).symm (H.neAB ha0A hb1B).symm (H.neOB op hb1B).symm
            (H.neOB oq hb2B).symm (H.neAB ha0A hb2B).symm (H.neOB op hb2B).symm (H.neOA oq ha0A) hpq.symm (H.neOA op ha0A).symm)
          (H.rB b1 hb1B b2 hb2B hne) (mem_nb.1 hb2).2.symm (mem_nb.1 (hRA_a0 q mq)).2 (mem_nb.1 (hRA_a0 p mp)).2.symm (mem_nb.1 hb1).2
      obtain ⟨b1, hb1⟩ := hRB1; obtain ⟨b2, hb2⟩ := hRB2; obtain ⟨b3, hb3⟩ := hRB3
      have hb12 : b1 = b2 := hRB_eq u1 u2 b1 b2 mu1 mu2 hu12 hb1 hb2
      have hb1B := (mem_nb.1 hb1).1
      have eb13 : (c H.Bl).Adj u1 u3 := H.isBl hu13 (fun er13 =>
        H.cyc H.R
          (L1F.nd5 (H.neOA ou2 ha0A).symm (H.neAB ha0A hb1B) (H.neOA ou1 ha0A).symm (H.neOA ou3 ha0A).symm
            (H.neOB ou2 hb1B) hu12.symm hu23 (H.neOB ou1 hb1B).symm (H.neOB ou3 hb1B).symm hu13)
          (mem_nb.1 (hRA_a0 u2 mu2)).2.symm (hb12 ▸ (mem_nb.1 hb2).2) (mem_nb.1 hb1).2.symm er13 (mem_nb.1 (hRA_a0 u3 mu3)).2)
        (H.XB_no_green_of_ge4 hB4 hu1 hu3)
      have er42 : (c H.R).Adj u4 u2 := H.isR hu42
        (fun eb => H.XB_no_blue_P4 hu4 hu2 hu1 hu3 hu41 hu43 hu23 eb eb12.symm eb13)
        (H.XB_no_green_of_ge4 hB4 hu4 hu2)
      exact H.cyc H.R
        (L1F.nd5 (H.neOA ou1 ha0A).symm (H.neAB ha0A hb1B) (H.neOA ou2 ha0A).symm (H.neOA ou4 ha0A).symm
          (H.neOB ou1 hb1B) hu12 hu41.symm (H.neOB ou2 hb1B).symm (H.neOB ou4 hb1B).symm hu42.symm)
        (mem_nb.1 (hRA_a0 u1 mu1)).2.symm (mem_nb.1 hb1).2 (hb12 ▸ (mem_nb.1 hb2).2).symm er42.symm (mem_nb.1 (hRA_a0 u4 mu4)).2

theorem XR_GA'_HB_not_green {r x w : Fin 17} (hr : r ∈ H.GA' \ H.UB) (hx : x ∈ H.GA') (hxr : x ≠ r)
    (hw : w ∈ H.W) (hw_notB : w ∉ H.UB) : ¬ (c H.G).Adj x w := by
  intro egxw
  have or_ := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hr).1).1
  have ox := H.GA2_O (mem_sdiff.1 hx).1
  have ow := H.W_O hw
  have hrHB : r ∈ H.HB := H.GA'_not_UB_sub_HB hr
  have hwHB : w ∈ H.HB := by
    have hBB0 : H.BB w = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro b hb; exact hw_notB (mem_filter.2 ⟨ow, ⟨b, hb⟩⟩)
    have hGw : (H.GB w).card ≤ 1 := by
      have hnot : w ∉ H.GB2 := fun h => (mem_sdiff.1 hw).2 (mem_union_right _ h)
      have : ¬ 2 ≤ (H.GB w).card := fun h => hnot (mem_filter.2 ⟨ow, h⟩); omega
    have hs := H.sumB ow; rw [hBB0, card_empty] at hs; exact mem_filter.2 ⟨ow, by omega⟩
  have hrw : r ≠ w := fun h => (mem_sdiff.1 hw).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_sdiff.1 hr).1).1))
  have hR2 := H.R2B or_ ow hrw (H.HB_card hrHB) (H.HB_card hwHB)
  have hBBr : H.BB r = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro b hb; exact (mem_sdiff.1 hr).2 (mem_filter.2 ⟨or_, ⟨b, hb⟩⟩)
  have hBBw : H.BB w = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro b hb; exact hw_notB (mem_filter.2 ⟨ow, ⟨b, hb⟩⟩)
  obtain ⟨b3, hb3r⟩ := card_pos.1 (by have hs := H.sumB or_; rw [hBBr, card_empty, hR2.2] at hs; omega : 0 < (H.GB r).card)
  have hb3B := (mem_nb.1 hb3r).1
  have hb3w : b3 ∈ H.GB w := mem_nb.2 ⟨hb3B, H.isG (H.neOB ow hb3B)
    (fun er => by
      have h1 : b3 ∈ H.RB r := hR2.1.symm ▸ mem_nb.2 ⟨hb3B, er⟩
      exact H.dRG _ _ ⟨(mem_nb.1 h1).2, (mem_nb.1 hb3r).2⟩)
    (fun eb => (eq_empty_iff_forall_notMem.1 hBBw b3) (mem_nb.2 ⟨hb3B, eb⟩))⟩
  have hinter : (H.GA r ∩ H.GA x).Nonempty := card_pos.1 (by
    have h1 := card_union_add_card_inter (H.GA r) (H.GA x)
    have h2 : (H.GA r ∪ H.GA x).card ≤ 3 := by
      have := card_le_card (union_subset (nb_sub c H.G r H.A) (nb_sub c H.G x H.A)); rwa [H.cA] at this
    have c1 := (mem_filter.1 (mem_sdiff.1 (mem_sdiff.1 hr).1).1).2
    have c2 := (mem_filter.1 (mem_sdiff.1 hx).1).2; omega)
  obtain ⟨a1, ha1⟩ := hinter; rw [mem_inter] at ha1; have ha1A := (mem_nb.1 ha1.1).1
  exact H.cyc H.G
    (L1F.nd5 (H.neOA or_ ha1A).symm (H.neAB ha1A hb3B) (H.neOA ow ha1A).symm (H.neOA ox ha1A).symm
      (H.neOB or_ hb3B) hrw hxr.symm (H.neOB ow hb3B).symm (H.neOB ox hb3B).symm egxw.ne.symm)
    (mem_nb.1 ha1.1).2.symm (mem_nb.1 hb3r).2 (mem_nb.1 hb3w).2.symm egxw.symm (mem_nb.1 ha1.2).2

theorem XR_red_GA'_HB_blue {r x w : Fin 17} (hr : r ∈ H.GA' \ H.UB) (hx : x ∈ H.GA') (hxr : x ≠ r)
    (hw : w ∈ H.W) (hw_notB : w ∉ H.UB) (erx : (c H.R).Adj r x) : (c H.Bl).Adj x w := by
  have hxw : x ≠ w := fun h => (mem_sdiff.1 hw).2 (mem_union_left _ (h ▸ (mem_sdiff.1 hx).1))
  refine H.isBl hxw (fun erxw => ?_) (H.XR_GA'_HB_not_green hr hx hxr hw hw_notB)
  have or_ := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hr).1).1
  have ox := H.GA2_O (mem_sdiff.1 hx).1; have ow := H.W_O hw
  have hrHB : r ∈ H.HB := H.GA'_not_UB_sub_HB hr
  have hwHB : w ∈ H.HB := by
    have hBB0 : H.BB w = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro b hb; exact hw_notB (mem_filter.2 ⟨ow, ⟨b, hb⟩⟩)
    have hGw : (H.GB w).card ≤ 1 := by
      have hnot : w ∉ H.GB2 := fun h => (mem_sdiff.1 hw).2 (mem_union_right _ h)
      have : ¬ 2 ≤ (H.GB w).card := fun h => hnot (mem_filter.2 ⟨ow, h⟩); omega
    have hs := H.sumB ow; rw [hBB0, card_empty] at hs; exact mem_filter.2 ⟨ow, by omega⟩
  have hrw : r ≠ w := fun h => (mem_sdiff.1 hw).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_sdiff.1 hr).1).1))
  have hR2 := H.R2B or_ ow hrw (H.HB_card hrHB) (H.HB_card hwHB)
  obtain ⟨b1, hb1⟩ := card_pos.1 (by have := hR2.2; omega : 0 < (H.RB r).card)
  obtain ⟨b2, hb2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RB r) (a := b1); omega : 0 < ((H.RB r).erase b1).card)
  rw [mem_erase] at hb2'; obtain ⟨hb21, hb2⟩ := hb2'
  have hb1B := (mem_nb.1 hb1).1; have hb2B := (mem_nb.1 hb2).1
  have hb1w : b1 ∈ H.RB w := hR2.1 ▸ hb1
  exact H.cyc H.R
    (L1F.nd5 hb21.symm (H.neOB or_ hb1B).symm (H.neOB ox hb1B).symm (H.neOB ow hb1B).symm
      (H.neOB or_ hb2B).symm (H.neOB ox hb2B).symm (H.neOB ow hb2B).symm hxr.symm hrw hxw)
    (H.rB b1 hb1B b2 hb2B hb21.symm) (mem_nb.1 hb2).2.symm erx erxw (mem_nb.1 hb1w).2

theorem XR_not_G_and_R_XB {r x1 x2 : Fin 17} (hr : r ∈ H.GA' \ H.UB)
    (hx1 : x1 ∈ H.GA' ∩ H.UB) (hx2 : x2 ∈ H.GA' ∩ H.UB) (h12 : x1 ≠ x2)
    (eg1 : (c H.G).Adj r x1) (er2 : (c H.R).Adj r x2) : False := by
  have hrA := (mem_sdiff.1 (mem_sdiff.1 hr).1).1
  have hx1A := (mem_sdiff.1 (mem_inter.1 hx1).1).1; have hx2A := (mem_sdiff.1 (mem_inter.1 hx2).1).1
  have or_ := H.GA2_O hrA; have ox1 := H.GA2_O hx1A; have ox2 := H.GA2_O hx2A
  have hrx1 : r ≠ x1 := eg1.ne; have hrx2 : r ≠ x2 := er2.ne
  have hge := H.gEdge_GA hrA hx1A hx2A hrx1 hrx2 h12 eg1
  obtain ⟨a0, ha0A, ha0G1, hGA1⟩ := H.GA_eq_erase hge.1
  have hGAx1 : H.GA x1 = H.A.erase a0 := hge.2.1.symm.trans hGA1
  obtain ⟨a2, ha2A, ha2G2, hGAx2⟩ := H.GA_eq_erase hge.2.2.1
  have ha02 : a0 ≠ a2 := fun h => hge.2.2.2 (by rw [hGAx2, hGA1, h])
  have ha0Rx1 : a0 ∈ H.RA x1 := H.mem_RA_of_not_UA ox1 ha0A (by rw [hGAx1]; exact notMem_erase _ _)
    (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hx1).2)
  have ha2Rx2 : a2 ∈ H.RA x2 := H.mem_RA_of_not_UA ox2 ha2A ha2G2
    (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hx2).2)
  have eb12 : (c H.Bl).Adj x1 x2 := H.isBl h12
    (fun er => ha02 (H.R1A ox1 ox2 h12 er ha0Rx1 ha2Rx2))
    (fun eg => hrx2.symm (H.GA2_deg_le1 hx1A hx2A hrA eg eg1.symm))
  obtain ⟨_, _, _, hBB2⟩ := H.blue_UB_eq_singleton (mem_inter.1 hx1).2 (mem_inter.1 hx2).2 eb12
  have hGx2 : (H.GB x2).card ≤ 1 := by
    have hnot := (mem_sdiff.1 (mem_inter.1 hx2).1).2
    have : ¬ 2 ≤ (H.GB x2).card := fun h => hnot (mem_filter.2 ⟨ox2, h⟩); omega
  obtain ⟨b1, hb1⟩ := card_pos.1 (by have hs := H.sumB ox2; rw [hBB2, card_singleton] at hs; omega : 0 < (H.RB x2).card)
  have hrHB : 2 ≤ (H.RB r).card := H.HB_card (H.GA'_not_UB_sub_HB hr)
  obtain ⟨b2, hb2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RB r) (a := b1); omega : 0 < ((H.RB r).erase b1).card)
  rw [mem_erase] at hb2'
  exact hb2'.1 (H.R1B or_ ox2 hrx2 er2 hb2'.2 hb1)

theorem XB_not_G_and_R {x1 x2 x3 : Fin 17}
    (hx1 : x1 ∈ H.GA' ∩ H.UB) (hx2 : x2 ∈ H.GA' ∩ H.UB) (hx3 : x3 ∈ H.GA' ∩ H.UB)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (eg12 : (c H.G).Adj x1 x2) (er13 : (c H.R).Adj x1 x3) : False := by
  have hx1A := (mem_sdiff.1 (mem_inter.1 hx1).1).1
  have hx2A := (mem_sdiff.1 (mem_inter.1 hx2).1).1; have hx3A := (mem_sdiff.1 (mem_inter.1 hx3).1).1
  have ox1 := H.GA2_O hx1A; have ox3 := H.GA2_O hx3A
  have hge := H.gEdge_GA hx1A hx2A hx3A h12 h13 h23 eg12
  obtain ⟨a0, ha0A, ha0G1, hGA1⟩ := H.GA_eq_erase hge.1
  obtain ⟨a2, ha2A, ha2G3, hGA3⟩ := H.GA_eq_erase hge.2.2.1
  have ha02 : a0 ≠ a2 := fun h => hge.2.2.2 (by rw [hGA3, hGA1, h])
  have ha0Rx1 : a0 ∈ H.RA x1 := H.mem_RA_of_not_UA ox1 ha0A ha0G1
    (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hx1).2)
  have ha2Rx3 : a2 ∈ H.RA x3 := H.mem_RA_of_not_UA ox3 ha2A ha2G3
    (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hx3).2)
  exact ha02 (H.R1A ox1 ox3 h13 er13 ha0Rx1 ha2Rx3)

theorem GA4_1R3B_WB3_not_W4 (hR1 : 1 ≤ (H.GA' \ H.UB).card) (hB3 : 3 ≤ (H.GA' ∩ H.UB).card)
    (hWB3 : 3 ≤ H.WB.card) (hW4 : 4 ≤ H.W.card) : False := by
  obtain ⟨r, hr⟩ := card_pos.1 (by omega : 0 < (H.GA' \ H.UB).card)
  obtain ⟨x1, hx1⟩ := card_pos.1 (by omega : 0 < (H.GA' ∩ H.UB).card)
  obtain ⟨x2, hx2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA' ∩ H.UB) (a := x1); omega : 0 < ((H.GA' ∩ H.UB).erase x1).card)
  rw [mem_erase] at hx2'; obtain ⟨h21, hx2⟩ := hx2'
  obtain ⟨x3, hx3'⟩ := card_pos.1 (by have := erase2 (H.GA' ∩ H.UB) x1 x2; omega : 0 < (((H.GA' ∩ H.UB).erase x1).erase x2).card)
  rw [mem_erase, mem_erase] at hx3'; obtain ⟨h32, h31, hx3⟩ := hx3'
  obtain ⟨w1, hw1⟩ := card_pos.1 (by omega : 0 < H.WB.card)
  obtain ⟨w2, hw2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.WB) (a := w1); omega : 0 < (H.WB.erase w1).card)
  rw [mem_erase] at hw2'; obtain ⟨hw21, hw2⟩ := hw2'
  obtain ⟨w3, hw3'⟩ := card_pos.1 (by have := erase2 H.WB w1 w2; omega : 0 < ((H.WB.erase w1).erase w2).card)
  rw [mem_erase, mem_erase] at hw3'; obtain ⟨hw32, hw31, hw3⟩ := hw3'
  have or_ := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hr).1).1
  have ow1 := H.W_O (mem_inter.1 hw1).1; have ow2 := H.W_O (mem_inter.1 hw2).1; have ow3 := H.W_O (mem_inter.1 hw3).1
  have hrHB := H.GA'_not_UB_sub_HB hr
  have hw1HB := H.WB_sub_HB hw1; have hw2HB := H.WB_sub_HB hw2; have hw3HB := H.WB_sub_HB hw3
  obtain ⟨b3, hb3B, hRB1, hRB2, hb3w1, hb3w2⟩ := H.swap.WA_pair_struct (H.swap_WA.symm ▸ hw1) (H.swap_WA.symm ▸ hw2) hw21.symm
  change b3 ∈ H.B at hb3B; change H.RB w1 = H.B.erase b3 at hRB1
  have h1r : w1 ≠ r := fun h => (mem_sdiff.1 (mem_inter.1 hw1).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_sdiff.1 hr).1).1))
  have h2r : w2 ≠ r := fun h => (mem_sdiff.1 (mem_inter.1 hw2).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_sdiff.1 hr).1).1))
  have h3r : w3 ≠ r := fun h => (mem_sdiff.1 (mem_inter.1 hw3).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_sdiff.1 hr).1).1))
  have hRBr : H.RB r = H.B.erase b3 := (H.R2B ow1 or_ h1r (by rw [hRB1, card_erase_of_mem hb3B, H.cB]) (H.HB_card hrHB)).1.symm.trans hRB1
  have hRB3 : H.RB w3 = H.B.erase b3 := (H.R2B ow1 ow3 hw31.symm (by rw [hRB1, card_erase_of_mem hb3B, H.cB]) (H.HB_card hw3HB)).1.symm.trans hRB1
  have hBBr : H.BB r = ∅ := by rw [eq_empty_iff_forall_notMem]; intro b hb; exact (mem_sdiff.1 hr).2 (mem_filter.2 ⟨or_, ⟨b, hb⟩⟩)
  have hb3r : b3 ∈ H.GB r := mem_nb.2 ⟨hb3B, H.isG (H.neOB or_ hb3B)
    (fun er => by have h : b3 ∈ H.RB r := mem_nb.2 ⟨hb3B, er⟩; rw [hRBr] at h; exact (mem_erase.1 h).1 rfl)
    (fun eb => (eq_empty_iff_forall_notMem.1 hBBr b3) (mem_nb.2 ⟨hb3B, eb⟩))⟩
  have hb3w3 : b3 ∈ H.GB w3 := mem_nb.2 ⟨hb3B, H.isG (H.neOB ow3 hb3B)
    (fun er => by have h : b3 ∈ H.RB w3 := mem_nb.2 ⟨hb3B, er⟩; rw [hRB3] at h; exact (mem_erase.1 h).1 rfl)
    (fun eb => (eq_empty_iff_forall_notMem.1 (H.UA_BB_empty (mem_inter.1 hw3).2) b3) (mem_nb.2 ⟨hb3B, eb⟩))⟩
  have hBr_wb : ∀ w ∈ H.WB, (c H.Bl).Adj r w := by
    intro w hw
    have ow := H.W_O (mem_inter.1 hw).1
    have hrw : r ≠ w := fun h => (mem_sdiff.1 (mem_inter.1 hw).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_sdiff.1 hr).1).1))
    refine H.isBl hrw (H.indR_HB r hrHB w (H.WB_sub_HB hw)) (fun eg => ?_)
    obtain ⟨u, hu'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.WB) (a := w); omega : 0 < (H.WB.erase w).card)
    rw [mem_erase] at hu'; obtain ⟨huw, hu⟩ := hu'
    obtain ⟨v, hv'⟩ := card_pos.1 (by have := erase2 H.WB w u; omega : 0 < ((H.WB.erase w).erase u).card)
    rw [mem_erase, mem_erase] at hv'; obtain ⟨hvu, hvw, hv⟩ := hv'
    have ou := H.W_O (mem_inter.1 hu).1; have ov := H.W_O (mem_inter.1 hv).1
    have hru : r ≠ u := fun h => (mem_sdiff.1 (mem_inter.1 hu).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_sdiff.1 hr).1).1))
    have hrv : r ≠ v := fun h => (mem_sdiff.1 (mem_inter.1 hv).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_sdiff.1 hr).1).1))
    have hRBv : H.RB v = H.B.erase b3 := by
      by_cases h1v : w1 = v
      · exact h1v ▸ hRB1
      · exact (H.R2B ow1 ov h1v (by rw [hRB1, card_erase_of_mem hb3B, H.cB]) (H.HB_card (H.WB_sub_HB hv))).1.symm.trans hRB1
    have hb3v : b3 ∈ H.GB v := mem_nb.2 ⟨hb3B, H.isG (H.neOB ov hb3B)
      (fun er => by have h : b3 ∈ H.RB v := mem_nb.2 ⟨hb3B, er⟩; rw [hRBv] at h; exact (mem_erase.1 h).1 rfl)
      (fun eb => (eq_empty_iff_forall_notMem.1 (H.UA_BB_empty (mem_inter.1 hv).2) b3) (mem_nb.2 ⟨hb3B, eb⟩))⟩
    exact H.cyc H.G
      (L1F.nd5 (H.neOB or_ hb3B).symm (H.neOB ow hb3B).symm (H.neOB ou hb3B).symm (H.neOB ov hb3B).symm
        hrw hru hrv huw.symm hvw.symm hvu.symm)
      (mem_nb.1 hb3r).2.symm eg (H.WB_green_clique hw hu huw.symm) (H.WB_green_clique hu hv hvu.symm) (mem_nb.1 hb3v).2
  have hnoB_rX : ∀ x ∈ H.GA' ∩ H.UB, ¬ (c H.Bl).Adj r x := by
    intro x hx eb
    obtain ⟨a0, ha0⟩ := (mem_filter.1 (mem_inter.1 hw1).2).2
    obtain ⟨b0, hb0⟩ := (mem_filter.1 (mem_inter.1 hx).2).2
    have ha0A := (mem_nb.1 ha0).1; have hb0B := (mem_nb.1 hb0).1
    have ox := H.GA2_O (mem_sdiff.1 (mem_inter.1 hx).1).1
    have h1x : w1 ≠ x := fun h => (mem_sdiff.1 (mem_inter.1 hw1).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hx).1).1))
    exact H.cyc H.Bl
      (L1F.nd5 (H.neOA ow1 ha0A).symm (H.neOA or_ ha0A).symm (H.neOA ox ha0A).symm (H.neAB ha0A hb0B)
        h1r h1x (H.neOB ow1 hb0B) eb.ne (H.neOB or_ hb0B) (H.neOB ox hb0B))
      (mem_nb.1 ha0).2.symm (hBr_wb w1 hw1).symm eb (mem_nb.1 hb0).2 (H.bAB a0 ha0A b0 hb0B).symm
  have hR_rX : ∀ x ∈ H.GA' ∩ H.UB, (c H.R).Adj r x := by
    intro x hx
    have hrx : r ≠ x := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hx).2)
    refine H.isR hrx (hnoB_rX x hx) (fun eg => ?_)
    obtain ⟨y, hy'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA' ∩ H.UB) (a := x); omega : 0 < ((H.GA' ∩ H.UB).erase x).card)
    rw [mem_erase] at hy'; obtain ⟨hyx, hy⟩ := hy'
    have hry : r ≠ y := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hy).2)
    have hng : ¬ (c H.G).Adj r y := fun eg2 => hyx (H.GA2_deg_le1 (mem_sdiff.1 (mem_sdiff.1 hr).1).1
      (mem_sdiff.1 (mem_inter.1 hx).1).1 (mem_sdiff.1 (mem_inter.1 hy).1).1 eg eg2).symm
    exact H.XR_not_G_and_R_XB hr hx hy hyx.symm eg (H.isR hry (hnoB_rX y hy) hng)
  have hRBx0 : ∀ x ∈ H.GA' ∩ H.UB, H.RB x = ∅ := by
    intro x hx; rw [eq_empty_iff_forall_notMem]; intro b hb
    have ox := H.GA2_O (mem_sdiff.1 (mem_inter.1 hx).1).1
    have hrx : r ≠ x := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hx).2)
    obtain ⟨b', hb'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RB r) (a := b); have := H.HB_card hrHB; omega : 0 < ((H.RB r).erase b).card)
    rw [mem_erase] at hb'
    exact hb'.1 (H.R1B or_ ox hrx (hR_rX x hx) hb'.2 hb)
  have hBBx2 : ∀ x ∈ H.GA' ∩ H.UB, 2 ≤ (H.BB x).card := by
    intro x hx
    have ox := H.GA2_O (mem_sdiff.1 (mem_inter.1 hx).1).1
    have hGx : (H.GB x).card ≤ 1 := by
      have hnot := (mem_sdiff.1 (mem_inter.1 hx).1).2
      have : ¬ 2 ≤ (H.GB x).card := fun h => hnot (mem_filter.2 ⟨ox, h⟩); omega
    have hs := H.sumB ox; rw [hRBx0 x hx, card_empty] at hs; omega
  have hBx_wb : ∀ x ∈ H.GA' ∩ H.UB, ∀ w ∈ H.WB, (c H.Bl).Adj x w := fun x hx w hw =>
    H.XR_red_GA'_HB_blue hr (mem_inter.1 hx).1 (fun h => (mem_sdiff.1 hr).2 (h.symm ▸ (mem_inter.1 hx).2))
      (mem_inter.1 hw).1 (fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 hw).2) h) (hR_rX x hx)
  have hXB_R : ∀ u ∈ H.GA' ∩ H.UB, ∀ v ∈ H.GA' ∩ H.UB, u ≠ v → (c H.R).Adj u v := by
    intro u hu v hv huv
    refine H.isR huv (fun eb => ?_) (fun eg => ?_)
    · obtain ⟨_, _, hBu, _⟩ := H.blue_UB_eq_singleton (mem_inter.1 hu).2 (mem_inter.1 hv).2 eb
      have := hBBx2 u hu; rw [hBu, card_singleton] at this; omega
    ·
      have huA := (mem_sdiff.1 (mem_inter.1 hu).1).1; have hvA := (mem_sdiff.1 (mem_inter.1 hv).1).1
      have hrA := (mem_sdiff.1 (mem_sdiff.1 hr).1).1
      have ou := H.GA2_O huA; have ov := H.GA2_O hvA
      have hru : r ≠ u := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hu).2)
      have hrv : r ≠ v := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hv).2)
      have hge := H.gEdge_GA huA hvA hrA huv hru.symm hrv.symm eg
      obtain ⟨a0, ha0A, ha0Gu, hGAu⟩ := H.GA_eq_erase hge.1
      obtain ⟨a2, ha2A, ha2Gr, hGAr⟩ := H.GA_eq_erase hge.2.2.1
      have ha02 : a0 ≠ a2 := fun h => hge.2.2.2 (by rw [hGAr, hGAu, h])
      have ha0Ru : a0 ∈ H.RA u := H.mem_RA_of_not_UA ou ha0A ha0Gu
        (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hu).2)
      have ha2_notRr : a2 ∉ H.RA r := fun h => ha02 (H.R1A ou or_ hru.symm (hR_rX u hu).symm ha0Ru h)
      have ha2Br : a2 ∈ H.BA r := mem_nb.2 ⟨ha2A, H.isBl (H.neOA or_ ha2A)
        (fun er => ha2_notRr (mem_nb.2 ⟨ha2A, er⟩)) (fun eg' => ha2Gr (mem_nb.2 ⟨ha2A, eg'⟩))⟩
      obtain ⟨b0, hb0v⟩ := (mem_filter.1 (mem_inter.1 hv).2).2
      have hb0B := (mem_nb.1 hb0v).1
      have h1v : w1 ≠ v := fun h => (mem_sdiff.1 (mem_inter.1 hw1).1).2 (mem_union_left _ (h ▸ hvA))
      exact H.cyc H.Bl
        (L1F.nd5 (H.neAB ha2A hb0B) (H.neOA ov ha2A).symm (H.neOA ow1 ha2A).symm (H.neOA or_ ha2A).symm
          (H.neOB ov hb0B).symm (H.neOB ow1 hb0B).symm (H.neOB or_ hb0B).symm h1v.symm hrv.symm h1r)
        (H.bAB a2 ha2A b0 hb0B) (mem_nb.1 hb0v).2.symm (hBx_wb v hv w1 hw1) (hBr_wb w1 hw1).symm (mem_nb.1 ha2Br).2
  have hr_notUA : H.BA r = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro a ha
    have haA := (mem_nb.1 ha).1
    obtain ⟨b0, hb0⟩ := (mem_filter.1 (mem_inter.1 hx1).2).2; have hb0B := (mem_nb.1 hb0).1
    have ox1 := H.GA2_O (mem_sdiff.1 (mem_inter.1 hx1).1).1
    have hrx1 : r ≠ x1 := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hx1).2)
    have h1x1 : w1 ≠ x1 := fun h => (mem_sdiff.1 (mem_inter.1 hw1).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hx1).1).1))
    exact H.cyc H.Bl
      (L1F.nd5 (H.neAB haA hb0B) (H.neOA ox1 haA).symm (H.neOA ow1 haA).symm (H.neOA or_ haA).symm
        (H.neOB ox1 hb0B).symm (H.neOB ow1 hb0B).symm (H.neOB or_ hb0B).symm h1x1.symm hrx1.symm h1r)
      (H.bAB a haA b0 hb0B) (mem_nb.1 hb0).2.symm (hBx_wb x1 hx1 w1 hw1) (hBr_wb w1 hw1).symm (mem_nb.1 ha).2
  have hWB_le3 : H.WB.card ≤ 3 := by
    by_contra h4; push Not at h4
    have hclG : ∀ u ∈ insert b3 H.WB, ∀ v ∈ insert b3 H.WB, u ≠ v → (c H.G).Adj u v := by
      intro u hu v hv huv
      have hgb : ∀ w ∈ H.WB, b3 ∈ H.GB w := fun w hw => by
        have ow := H.W_O (mem_inter.1 hw).1
        have hRBw : H.RB w = H.B.erase b3 := by
          by_cases h : w1 = w
          · exact h ▸ hRB1
          · exact (H.R2B ow1 ow h (by rw [hRB1, card_erase_of_mem hb3B, H.cB]) (H.HB_card (H.WB_sub_HB hw))).1.symm.trans hRB1
        exact mem_nb.2 ⟨hb3B, H.isG (H.neOB ow hb3B)
          (fun er => by have h : b3 ∈ H.RB w := mem_nb.2 ⟨hb3B, er⟩; rw [hRBw] at h; exact (mem_erase.1 h).1 rfl)
          (fun eb => (eq_empty_iff_forall_notMem.1 (H.UA_BB_empty (mem_inter.1 hw).2) b3) (mem_nb.2 ⟨hb3B, eb⟩))⟩
      rcases mem_insert.1 hu with rfl | huW <;> rcases mem_insert.1 hv with rfl | hvW
      · exact absurd rfl huv
      · exact (mem_nb.1 (hgb v hvW)).2.symm
      · exact (mem_nb.1 (hgb u huW)).2
      · exact H.WB_green_clique huW hvW huv
    have h5 := H.clique_le4 H.G hclG
    have hb3_notWB : b3 ∉ H.WB := fun h => H.neOB (H.W_O (mem_inter.1 h).1) hb3B rfl
    rw [card_insert_of_notMem hb3_notWB] at h5; omega
  have hWBsub : H.WB ⊆ H.W := inter_subset_left
  obtain ⟨v, hv'⟩ := card_pos.1 (by rw [card_sdiff, inter_eq_left.2 hWBsub]; omega : 0 < (H.W \ H.WB).card)
  rw [mem_sdiff] at hv'; obtain ⟨hvW, hvnWB⟩ := hv'
  have ov := H.W_O hvW
  have hv_notUA : H.BA v = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro a ha
    exact hvnWB (mem_inter.2 ⟨hvW, mem_filter.2 ⟨ov, ⟨a, ha⟩⟩⟩)
  set K4 : Finset (Fin 17) := {r, x1, x2, x3}
  have hrx1 : r ≠ x1 := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hx1).2)
  have hrx2 : r ≠ x2 := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hx2).2)
  have hrx3 : r ≠ x3 := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hx3).2)
  have hK4_notv : v ∉ K4 := by
    intro h; simp only [K4, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact (mem_sdiff.1 hvW).2 (mem_union_left _ (mem_sdiff.1 (mem_sdiff.1 hr).1).1)
    · exact (mem_sdiff.1 hvW).2 (mem_union_left _ (mem_sdiff.1 (mem_inter.1 hx1).1).1)
    · exact (mem_sdiff.1 hvW).2 (mem_union_left _ (mem_sdiff.1 (mem_inter.1 hx2).1).1)
    · exact (mem_sdiff.1 hvW).2 (mem_union_left _ (mem_sdiff.1 (mem_inter.1 hx3).1).1)
  have hK4c : K4.card = 4 := by
    simp only [K4]
    rw [card_insert_of_notMem (by simp [hrx1, hrx2, hrx3]),
        card_insert_of_notMem (by simp [h21.symm, h31.symm]),
        card_insert_of_notMem (by simp [h32.symm]), card_singleton]
  have hK4_R : ∀ a ∈ K4, ∀ b ∈ K4, a ≠ b → (c H.R).Adj a b := by
    intro a ha b hb hab; simp only [K4, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | exact hR_rX _ ‹_› | exact (hR_rX _ ‹_›).symm | exact hXB_R _ ‹_› _ ‹_› hab
  have hK4_Bwb : ∀ u ∈ K4, ∀ w ∈ H.WB, (c H.Bl).Adj u w := by
    intro u hu w hw; simp only [K4, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hBr_wb w hw
    · exact hBx_wb u hx1 w hw
    · exact hBx_wb u hx2 w hw
    · exact hBx_wb u hx3 w hw
  have hK4_O : ∀ u ∈ K4, u ∈ H.O := by
    intro u hu; simp only [K4, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact or_
    · exact H.GA2_O (mem_sdiff.1 (mem_inter.1 hx1).1).1
    · exact H.GA2_O (mem_sdiff.1 (mem_inter.1 hx2).1).1
    · exact H.GA2_O (mem_sdiff.1 (mem_inter.1 hx3).1).1
  have hK4_noA : ∀ u ∈ K4, H.BA u = ∅ := by
    intro u hu; simp only [K4, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hr_notUA
    · exact H.UB_BA_empty (mem_inter.1 hx1).2
    · exact H.UB_BA_empty (mem_inter.1 hx2).2
    · exact H.UB_BA_empty (mem_inter.1 hx3).2
  have hex_B : ∃ u ∈ K4, (c H.Bl).Adj v u := by
    by_contra hno; push Not at hno
    have hI5 := H.alphaB_TA (I := insert v K4)
      (fun u hu => by rcases mem_insert.1 hu with rfl | huK; exacts [ov, hK4_O u huK])
      (fun u hu => by rcases mem_insert.1 hu with rfl | huK; exacts [hv_notUA, hK4_noA u huK])
      (fun a ha b hb eb => by
        rcases mem_insert.1 ha with rfl | haK <;> rcases mem_insert.1 hb with rfl | hbK
        · exact eb.ne rfl
        · exact hno b hbK eb
        · exact hno a haK eb.symm
        · exact H.dRB _ _ ⟨hK4_R a haK b hbK eb.ne, eb⟩)
    rw [card_insert_of_notMem hK4_notv, hK4c] at hI5; omega
  obtain ⟨u, huK, ebvu⟩ := hex_B
  by_cases hvB : v ∈ H.UB
  · obtain ⟨a0, ha0⟩ := (mem_filter.1 (mem_inter.1 hw1).2).2
    obtain ⟨bv, hbv⟩ := (mem_filter.1 hvB).2
    have ha0A := (mem_nb.1 ha0).1; have hbvB := (mem_nb.1 hbv).1
    have h1u : w1 ≠ u := (hK4_Bwb u huK w1 hw1).ne.symm
    have h1v : w1 ≠ v := fun h => hvnWB (h ▸ hw1)
    exact H.cyc H.Bl
      (L1F.nd5 (H.neOA ow1 ha0A).symm (H.neOA (hK4_O u huK) ha0A).symm (H.neOA ov ha0A).symm (H.neAB ha0A hbvB)
        h1u h1v (H.neOB ow1 hbvB) ebvu.ne.symm (H.neOB (hK4_O u huK) hbvB) (H.neOB ov hbvB))
      (mem_nb.1 ha0).2.symm (hK4_Bwb u huK w1 hw1).symm ebvu.symm (mem_nb.1 hbv).2 (H.bAB a0 ha0A bv hbvB).symm
  ·
    have hvW0 : v ∈ H.W0 := mem_inter.2 ⟨hvW, mem_sdiff.2 ⟨ov, fun h => by
      rcases mem_union.1 h with hA | hB
      · exact hvnWB (mem_inter.2 ⟨hvW, hA⟩)
      · exact hvB hB⟩⟩
    have hvHB := H.W0_sub_HB hvW0
    have h1v : w1 ≠ v := fun h => hvnWB (h ▸ hw1)
    have h2v : w2 ≠ v := fun h => hvnWB (h ▸ hw2)
    have h3v : w3 ≠ v := fun h => hvnWB (h ▸ hw3)
    have hRBv : H.RB v = H.B.erase b3 := (H.R2B ow1 ov h1v (by rw [hRB1, card_erase_of_mem hb3B, H.cB]) (H.HB_card hvHB)).1.symm.trans hRB1
    have hBBv : H.BB v = ∅ := by rw [eq_empty_iff_forall_notMem]; intro b hb; exact hvB (mem_filter.2 ⟨ov, ⟨b, hb⟩⟩)
    have hb3v : b3 ∈ H.GB v := mem_nb.2 ⟨hb3B, H.isG (H.neOB ov hb3B)
      (fun er => by have h : b3 ∈ H.RB v := mem_nb.2 ⟨hb3B, er⟩; rw [hRBv] at h; exact (mem_erase.1 h).1 rfl)
      (fun eb => (eq_empty_iff_forall_notMem.1 hBBv b3) (mem_nb.2 ⟨hb3B, eb⟩))⟩
    have ebvw2 : (c H.Bl).Adj v w2 := H.isBl h2v.symm (H.indR_HB v hvHB w2 hw2HB) (fun eg =>
      H.cyc H.G
        (L1F.nd5 (H.neOB ov hb3B).symm (H.neOB ow2 hb3B).symm (H.neOB ow1 hb3B).symm (H.neOB ow3 hb3B).symm
          h2v.symm h1v.symm h3v.symm hw21 hw32.symm hw31.symm)
        (mem_nb.1 hb3v).2.symm eg (H.WB_green_clique hw2 hw1 hw21) (H.WB_green_clique hw1 hw3 hw31.symm) (mem_nb.1 hb3w3).2)
    obtain ⟨u', hu'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := K4) (a := u); omega : 0 < (K4.erase u).card)
    rw [mem_erase] at hu'; obtain ⟨hu'u, hu'K⟩ := hu'
    have hvu' : v ≠ u' := fun h => hK4_notv (h ▸ hu'K)
    have h1u : w1 ≠ u := (hK4_Bwb u huK w1 hw1).ne.symm
    have h1u' : w1 ≠ u' := (hK4_Bwb u' hu'K w1 hw1).ne.symm
    have h2u : w2 ≠ u := (hK4_Bwb u huK w2 hw2).ne.symm
    have h2u' : w2 ≠ u' := (hK4_Bwb u' hu'K w2 hw2).ne.symm
    exact H.cyc H.Bl
      (L1F.nd5 ebvu.ne h1v.symm hvu' h2v.symm h1u.symm hu'u.symm h2u.symm h1u' hw21.symm h2u'.symm)
      ebvu (hK4_Bwb u huK w1 hw1) (hK4_Bwb u' hu'K w1 hw1).symm (hK4_Bwb u' hu'K w2 hw2) ebvw2.symm

theorem GA4_1R3B_W0_XB_red (hR1 : 1 ≤ (H.GA' \ H.UB).card) (hB3 : 3 ≤ (H.GA' ∩ H.UB).card)
    {w0 : Fin 17} (hw0 : w0 ∈ H.W0) :
    (∀ r ∈ H.GA' \ H.UB, ∀ x ∈ H.GA' ∩ H.UB, ¬ (c H.G).Adj r x) ∧
    (∀ u ∈ H.GA' ∩ H.UB, ∀ v ∈ H.GA' ∩ H.UB, u ≠ v → (c H.R).Adj u v) := by
  have ow0 := H.W_O (mem_inter.1 hw0).1
  have hw0HB := H.W0_sub_HB hw0
  have hw0_notB : w0 ∉ H.UB := fun h => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_right _ h)
  have hBBw0 : H.BB w0 = ∅ := by rw [eq_empty_iff_forall_notMem]; intro b hb; exact hw0_notB (mem_filter.2 ⟨ow0, ⟨b, hb⟩⟩)
  have hnoG_rX : ∀ r ∈ H.GA' \ H.UB, ∀ x ∈ H.GA' ∩ H.UB, ¬ (c H.G).Adj r x := by
    intro r hr x1 hx1 egr1
    obtain ⟨x2, hx2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA' ∩ H.UB) (a := x1); omega : 0 < ((H.GA' ∩ H.UB).erase x1).card)
    rw [mem_erase] at hx2'; obtain ⟨h21, hx2⟩ := hx2'
    have hrA := (mem_sdiff.1 (mem_sdiff.1 hr).1).1
    have hx1A := (mem_sdiff.1 (mem_inter.1 hx1).1).1; have hx2A := (mem_sdiff.1 (mem_inter.1 hx2).1).1
    have or_ := H.GA2_O hrA; have ox1 := H.GA2_O hx1A; have ox2 := H.GA2_O hx2A
    have hrHB := H.GA'_not_UB_sub_HB hr
    have hrx1 : r ≠ x1 := egr1.ne; have hrx2 : r ≠ x2 := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hx2).2)
    have hrw0 : r ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).1).2 (mem_union_left _ (h ▸ hrA))
    have ebr2 : (c H.Bl).Adj r x2 := H.isBl hrx2 (fun er => H.XR_not_G_and_R_XB hr hx1 hx2 h21.symm egr1 er)
      (fun eg => h21 (H.GA2_deg_le1 hrA hx1A hx2A egr1 eg).symm)
    have hge := H.gEdge_GA hrA hx1A hx2A hrx1 hrx2 h21.symm egr1
    obtain ⟨a0, ha0A, ha0Gr, hGAr⟩ := H.GA_eq_erase hge.1
    have hGAx1 : H.GA x1 = H.A.erase a0 := hge.2.1.symm.trans hGAr
    obtain ⟨a2, ha2A, ha2Gx2, hGAx2⟩ := H.GA_eq_erase hge.2.2.1
    have ha02 : a0 ≠ a2 := fun h => hge.2.2.2 (by rw [hGAx2, hGAr, h])
    have ha0Rx1 : a0 ∈ H.RA x1 := H.mem_RA_of_not_UA ox1 ha0A (by rw [hGAx1]; exact notMem_erase _ _)
      (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hx1).2)
    have ha2Rx2 : a2 ∈ H.RA x2 := H.mem_RA_of_not_UA ox2 ha2A ha2Gx2
      (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hx2).2)
    have eb12 : (c H.Bl).Adj x1 x2 := H.isBl h21.symm
      (fun er => ha02 (H.R1A ox1 ox2 h21.symm er ha0Rx1 ha2Rx2))
      (fun eg => hrx2.symm (H.GA2_deg_le1 hx1A hx2A hrA eg egr1.symm))
    obtain ⟨b0, hb0B, hBB1, hBB2⟩ := H.blue_UB_eq_singleton (mem_inter.1 hx1).2 (mem_inter.1 hx2).2 eb12
    have hR2 := H.R2B or_ ow0 hrw0 (H.HB_card hrHB) (H.HB_card hw0HB)
    have hBBr : H.BB r = ∅ := by rw [eq_empty_iff_forall_notMem]; intro b hb; exact (mem_sdiff.1 hr).2 (mem_filter.2 ⟨or_, ⟨b, hb⟩⟩)
    obtain ⟨b3, hb3r⟩ := card_pos.1 (by have hs := H.sumB or_; rw [hBBr, card_empty, hR2.2] at hs; omega : 0 < (H.GB r).card)
    have hb3B := (mem_nb.1 hb3r).1
    have hb3w0 : b3 ∈ H.GB w0 := mem_nb.2 ⟨hb3B, H.isG (H.neOB ow0 hb3B)
      (fun er => H.dRG _ _ ⟨(mem_nb.1 (hR2.1.symm ▸ (show b3 ∈ H.RB w0 from mem_nb.2 ⟨hb3B, er⟩))).2, (mem_nb.1 hb3r).2⟩)
      (fun eb => (eq_empty_iff_forall_notMem.1 hBBw0 b3) (mem_nb.2 ⟨hb3B, eb⟩))⟩
    have hnotGw0 : ∀ a ∈ H.GA x1, a ∉ H.GA w0 := by
      intro a ha haGw0
      have haA := (mem_nb.1 ha).1
      exact H.cyc H.G
        (L1F.nd5 (H.neOA ox1 haA).symm (H.neOA or_ haA).symm (H.neAB haA hb3B) (H.neOA ow0 haA).symm
          hrx1.symm (H.neOB ox1 hb3B) (fun h => (mem_sdiff.1 (mem_inter.1 hw0).1).2 (mem_union_left _ (h ▸ hx1A)))
          (H.neOB or_ hb3B) hrw0 (H.neOB ow0 hb3B).symm)
        (mem_nb.1 ha).2.symm egr1.symm (mem_nb.1 hb3r).2 (mem_nb.1 hb3w0).2.symm (mem_nb.1 haGw0).2
    have hBAw0 : H.BA w0 = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro a ha
      exact (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_left _ (mem_filter.2 ⟨ow0, ⟨a, ha⟩⟩))
    have ha2Gx1 : a2 ∈ H.GA x1 := by rw [hGAx1]; exact mem_erase.2 ⟨ha02.symm, ha2A⟩
    have ha2Rw0 : a2 ∈ H.RA w0 := mem_nb.2 ⟨ha2A, H.isR (H.neOA ow0 ha2A)
      (fun eb => (eq_empty_iff_forall_notMem.1 hBAw0 a2) (mem_nb.2 ⟨ha2A, eb⟩)) (fun eg => hnotGw0 a2 ha2Gx1 (mem_nb.2 ⟨ha2A, eg⟩))⟩
    rcases H.cov r a0 (H.neOA or_ ha0A) with er_ra0 | eb_ra0 | eg_ra0
    · obtain ⟨b1, hb1r⟩ := card_pos.1 (by have := hR2.2; omega : 0 < (H.RB r).card)
      have hb1w0 : b1 ∈ H.RB w0 := hR2.1 ▸ hb1r; have hb1B := (mem_nb.1 hb1r).1
      exact H.cyc H.R
        (L1F.nd5 ha02 (H.neOA ow0 ha0A).symm (H.neAB ha0A hb1B) (H.neOA or_ ha0A).symm
          (H.neOA ow0 ha2A).symm (H.neAB ha2A hb1B) (H.neOA or_ ha2A).symm (H.neOB ow0 hb1B) hrw0.symm (H.neOB or_ hb1B).symm)
        (H.rA a0 ha0A a2 ha2A ha02) (mem_nb.1 ha2Rw0).2.symm (mem_nb.1 hb1w0).2 (mem_nb.1 hb1r).2.symm er_ra0
    · have hb0x1 : b0 ∈ H.BB x1 := by rw [hBB1]; exact mem_singleton_self b0
      exact H.cyc H.Bl
        (L1F.nd5 (H.neOA or_ ha0A).symm (H.neOA ox2 ha0A).symm (H.neOA ox1 ha0A).symm (H.neAB ha0A hb0B)
          hrx2 hrx1 (H.neOB or_ hb0B) h21 (H.neOB ox2 hb0B) (H.neOB ox1 hb0B))
        eb_ra0.symm ebr2 eb12.symm (mem_nb.1 hb0x1).2 (H.bAB a0 ha0A b0 hb0B).symm
    · exact ha0Gr (mem_nb.2 ⟨ha0A, eg_ra0⟩)
  have hnoB_XB : ∀ u ∈ H.GA' ∩ H.UB, ∀ v ∈ H.GA' ∩ H.UB, ¬ (c H.Bl).Adj u v := by
    intro x1 hx1 x2 hx2 eb12
    obtain ⟨r, hr⟩ := card_pos.1 (by omega : 0 < (H.GA' \ H.UB).card)
    obtain ⟨x3, hx3'⟩ := card_pos.1 (by have := erase2 (H.GA' ∩ H.UB) x1 x2; omega : 0 < (((H.GA' ∩ H.UB).erase x1).erase x2).card)
    rw [mem_erase, mem_erase] at hx3'; obtain ⟨h32, h31, hx3⟩ := hx3'
    have or_ := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hr).1).1
    have ox1 := H.GA2_O (mem_sdiff.1 (mem_inter.1 hx1).1).1
    have ox2 := H.GA2_O (mem_sdiff.1 (mem_inter.1 hx2).1).1
    have ox3 := H.GA2_O (mem_sdiff.1 (mem_inter.1 hx3).1).1
    have hrHB := H.GA'_not_UB_sub_HB hr
    have hrw0 : r ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_sdiff.1 hr).1).1))
    have hR2 := H.R2B or_ ow0 hrw0 (H.HB_card hrHB) (H.HB_card hw0HB)
    obtain ⟨b0, hb0B, hBB1, hBB2⟩ := H.blue_UB_eq_singleton (mem_inter.1 hx1).2 (mem_inter.1 hx2).2 eb12
    have hGx1 : (H.GB x1).card ≤ 1 := by
      have hnot := (mem_sdiff.1 (mem_inter.1 hx1).1).2; have : ¬ 2 ≤ (H.GB x1).card := fun h => hnot (mem_filter.2 ⟨ox1, h⟩); omega
    have hGx2 : (H.GB x2).card ≤ 1 := by
      have hnot := (mem_sdiff.1 (mem_inter.1 hx2).1).2; have : ¬ 2 ≤ (H.GB x2).card := fun h => hnot (mem_filter.2 ⟨ox2, h⟩); omega
    obtain ⟨b1, hb1⟩ := card_pos.1 (by have hs := H.sumB ox1; rw [hBB1, card_singleton] at hs; omega : 0 < (H.RB x1).card)
    obtain ⟨b2, hb2⟩ := card_pos.1 (by have hs := H.sumB ox2; rw [hBB2, card_singleton] at hs; omega : 0 < (H.RB x2).card)
    have hnr_HB : ∀ y ∈ H.HB, ∀ x ∈ H.GA' ∩ H.UB, (H.RB x).Nonempty → y ≠ x → ¬ (c H.R).Adj y x := by
      intro y hy x hx ⟨bx, hbx⟩ hyx er
      obtain ⟨by_, hby'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RB y) (a := bx); have := H.HB_card hy; omega : 0 < ((H.RB y).erase bx).card)
      rw [mem_erase] at hby'
      exact hby'.1 (H.R1B (H.HB_O hy) (H.GA2_O (mem_sdiff.1 (mem_inter.1 hx).1).1) hyx er hby'.2 hbx)
    have hrx1 : r ≠ x1 := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hx1).2)
    have hrx2 : r ≠ x2 := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hx2).2)
    have hrx3 : r ≠ x3 := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hx3).2)
    have hw0x1 : w0 ≠ x1 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hx1).1).1))
    have hw0x2 : w0 ≠ x2 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hx2).1).1))
    have hw0x3 : w0 ≠ x3 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hx3).1).1))
    have ebr1 : (c H.Bl).Adj r x1 := H.isBl hrx1 (hnr_HB r hrHB x1 hx1 ⟨b1, hb1⟩ hrx1) (hnoG_rX r hr x1 hx1)
    have ebr2 : (c H.Bl).Adj r x2 := H.isBl hrx2 (hnr_HB r hrHB x2 hx2 ⟨b2, hb2⟩ hrx2) (hnoG_rX r hr x2 hx2)
    have ebw1 : (c H.Bl).Adj w0 x1 := H.isBl hw0x1 (hnr_HB w0 hw0HB x1 hx1 ⟨b1, hb1⟩ hw0x1)
      (fun eg => H.XR_GA'_HB_not_green hr (mem_inter.1 hx1).1 hrx1.symm (mem_inter.1 hw0).1 hw0_notB eg.symm)
    have ebw2 : (c H.Bl).Adj w0 x2 := H.isBl hw0x2 (hnr_HB w0 hw0HB x2 hx2 ⟨b2, hb2⟩ hw0x2)
      (fun eg => H.XR_GA'_HB_not_green hr (mem_inter.1 hx2).1 hrx2.symm (mem_inter.1 hw0).1 hw0_notB eg.symm)
    have hnr_3 : ∀ y ∈ H.HB, y ≠ x1 → y ≠ x3 → ¬ (c H.R).Adj y x3 := by
      intro y hy hy1 hy3 ery3
      rcases H.cov x1 x3 h31.symm with er13 | eb13 | eg13
      · obtain ⟨by_, hby'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RB y) (a := b1); have := H.HB_card hy; omega : 0 < ((H.RB y).erase b1).card)
        rw [mem_erase] at hby'
        have hb1B := (mem_nb.1 hb1).1; have hbyB := (mem_nb.1 hby'.2).1
        exact H.cyc H.R
          (L1F.nd5 hby'.1.symm (H.neOB (H.HB_O hy) hb1B).symm (H.neOB ox3 hb1B).symm (H.neOB ox1 hb1B).symm
            (H.neOB (H.HB_O hy) hbyB).symm (H.neOB ox3 hbyB).symm (H.neOB ox1 hbyB).symm hy3 hy1 h31)
          (H.rB b1 hb1B by_ hbyB hby'.1.symm) (mem_nb.1 hby'.2).2.symm ery3 er13.symm (mem_nb.1 hb1).2
      · obtain ⟨_, _, _, hBB3⟩ := H.blue_UB_eq_singleton (mem_inter.1 hx1).2 (mem_inter.1 hx3).2 eb13
        have hGx3 : (H.GB x3).card ≤ 1 := by
          have hnot := (mem_sdiff.1 (mem_inter.1 hx3).1).2; have : ¬ 2 ≤ (H.GB x3).card := fun h => hnot (mem_filter.2 ⟨ox3, h⟩); omega
        have hRB3 : (H.RB x3).Nonempty := card_pos.1 (by have hs := H.sumB ox3; rw [hBB3, card_singleton] at hs; omega)
        exact hnr_HB y hy x3 hx3 hRB3 hy3 ery3
      · have eb32 : (c H.Bl).Adj x3 x2 := H.isBl h32
          (fun er => H.XB_not_G_and_R hx3 hx1 hx2 h31 h32 eb12.ne eg13.symm er)
          (fun eg => eb12.ne (H.GA2_deg_le1 (mem_sdiff.1 (mem_inter.1 hx3).1).1 (mem_sdiff.1 (mem_inter.1 hx1).1).1
            (mem_sdiff.1 (mem_inter.1 hx2).1).1 eg13.symm eg))
        obtain ⟨_, _, hBB3, _⟩ := H.blue_UB_eq_singleton (mem_inter.1 hx3).2 (mem_inter.1 hx2).2 eb32
        have hGx3 : (H.GB x3).card ≤ 1 := by
          have hnot := (mem_sdiff.1 (mem_inter.1 hx3).1).2; have : ¬ 2 ≤ (H.GB x3).card := fun h => hnot (mem_filter.2 ⟨ox3, h⟩); omega
        have hRB3 : (H.RB x3).Nonempty := card_pos.1 (by have hs := H.sumB ox3; rw [hBB3, card_singleton] at hs; omega)
        exact hnr_HB y hy x3 hx3 hRB3 hy3 ery3
    have ebr3 : (c H.Bl).Adj r x3 := H.isBl hrx3 (hnr_3 r hrHB hrx1 hrx3) (hnoG_rX r hr x3 hx3)
    have ebw3 : (c H.Bl).Adj w0 x3 := H.isBl hw0x3 (hnr_3 w0 hw0HB hw0x1 hw0x3)
      (fun eg => H.XR_GA'_HB_not_green hr (mem_inter.1 hx3).1 hrx3.symm (mem_inter.1 hw0).1 hw0_notB eg.symm)
    exact H.cyc H.Bl
      (L1F.nd5 hrx1 hrx2 hrw0 hrx3 eb12.ne hw0x1.symm h31.symm hw0x2.symm h32.symm hw0x3)
      ebr1 eb12 ebw2.symm ebw3 ebr3.symm
  refine ⟨hnoG_rX, fun x1 hx1 x2 hx2 h12 => H.isR h12 (hnoB_XB x1 hx1 x2 hx2) (fun eg12 => ?_)⟩
  obtain ⟨x3, hx3'⟩ := card_pos.1 (by have := erase2 (H.GA' ∩ H.UB) x1 x2; omega : 0 < (((H.GA' ∩ H.UB).erase x1).erase x2).card)
  rw [mem_erase, mem_erase] at hx3'; obtain ⟨h32, h31, hx3⟩ := hx3'
  have er13 : (c H.R).Adj x1 x3 := H.isR h31.symm (hnoB_XB x1 hx1 x3 hx3)
    (fun eg => h32.symm (H.GA2_deg_le1 (mem_sdiff.1 (mem_inter.1 hx1).1).1 (mem_sdiff.1 (mem_inter.1 hx2).1).1
      (mem_sdiff.1 (mem_inter.1 hx3).1).1 eg12 eg))
  exact H.XB_not_G_and_R hx1 hx2 hx3 h12 h31.symm h32.symm eg12 er13

theorem GA4_1R3B_WA_W0_struct (hR1 : 1 ≤ (H.GA' \ H.UB).card) (hB3 : 3 ≤ (H.GA' ∩ H.UB).card)
    {wa w0 : Fin 17} (hwa : wa ∈ H.WA) (hw0 : w0 ∈ H.W0) :
    (c H.Bl).Adj wa w0 ∧ ∀ r ∈ H.GA' \ H.UB, (c H.Bl).Adj r wa ∧ (c H.G).Adj r w0 := by
  obtain ⟨hnoG_rX, hXB_R⟩ := H.GA4_1R3B_W0_XB_red hR1 hB3 hw0
  obtain ⟨x1, hx1⟩ := card_pos.1 (by omega : 0 < (H.GA' ∩ H.UB).card)
  obtain ⟨x2, hx2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA' ∩ H.UB) (a := x1); omega : 0 < ((H.GA' ∩ H.UB).erase x1).card)
  rw [mem_erase] at hx2'; obtain ⟨h21, hx2⟩ := hx2'
  have er12 : (c H.R).Adj x1 x2 := hXB_R x1 hx1 x2 hx2 h21.symm
  have owa := H.W_O (mem_inter.1 hwa).1; have ow0 := H.W_O (mem_inter.1 hw0).1
  have ox1 := H.GA2_O (mem_sdiff.1 (mem_inter.1 hx1).1).1
  have ox2 := H.GA2_O (mem_sdiff.1 (mem_inter.1 hx2).1).1
  have hwaHA := H.WA_sub_HA hwa; have hw0HA := H.W0_sub_HA hw0; have hw0HB := H.W0_sub_HB hw0
  have hwa0 : wa ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_right _ (h ▸ (mem_inter.1 hwa).2))
  have hw0_notB : w0 ∉ H.UB := fun h => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_right _ h)
  have hBBw0 : H.BB w0 = ∅ := by rw [eq_empty_iff_forall_notMem]; intro b hb; exact hw0_notB (mem_filter.2 ⟨ow0, ⟨b, hb⟩⟩)
  have hBAw0 : H.BA w0 = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro a ha; exact (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_left _ (mem_filter.2 ⟨ow0, ⟨a, ha⟩⟩))
  have hRBwa : H.RB wa = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro b hb
    exact H.HA_RB_le1 hwaHA hw0HA hwa0 ⟨b, hb⟩ (card_pos.1 (by have := H.HB_card hw0HB; omega))
  have hBBwa2 : 2 ≤ (H.BB wa).card := by
    have hG : (H.GB wa).card ≤ 1 := by
      have hnot : wa ∉ H.GB2 := fun h => (mem_sdiff.1 (mem_inter.1 hwa).1).2 (mem_union_right _ h)
      have : ¬ 2 ≤ (H.GB wa).card := fun h => hnot (mem_filter.2 ⟨owa, h⟩); omega
    have hs := H.sumB owa; rw [hRBwa, card_empty] at hs; omega
  have hnoB_wa : ∀ x ∈ H.GA' ∩ H.UB, ¬ (c H.Bl).Adj wa x := by
    intro x hx eb
    obtain ⟨_, _, hBw, _⟩ := H.blue_UB_eq_singleton (mem_inter.1 hwa).2 (mem_inter.1 hx).2 eb
    rw [hBw, card_singleton] at hBBwa2; omega
  have hR2A := H.R2A owa ow0 hwa0 (H.HA_card hwaHA) (H.HA_card hw0HA)
  have hBAwa0 : H.BA wa = ∅ := H.UB_BA_empty (mem_inter.1 hwa).2
  obtain ⟨a0, ha0wa⟩ := card_pos.1 (by have hs := H.sumA owa; rw [hBAwa0, card_empty, hR2A.2] at hs; omega : 0 < (H.GA wa).card)
  have ha0A := (mem_nb.1 ha0wa).1
  have ha0w0 : a0 ∈ H.GA w0 := mem_nb.2 ⟨ha0A, H.isG (H.neOA ow0 ha0A)
    (fun er => H.dRG _ _ ⟨(mem_nb.1 (hR2A.1.symm ▸ (show a0 ∈ H.RA w0 from mem_nb.2 ⟨ha0A, er⟩))).2, (mem_nb.1 ha0wa).2⟩)
    (fun eb => (eq_empty_iff_forall_notMem.1 hBAw0 a0) (mem_nb.2 ⟨ha0A, eb⟩))⟩
  have hBr_wa : ∀ r ∈ H.GA' \ H.UB, (c H.Bl).Adj r wa := by
    intro r hr
    have or_ := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hr).1).1
    have hrHB := H.GA'_not_UB_sub_HB hr
    have hrwa : r ≠ wa := fun h => (mem_sdiff.1 (mem_inter.1 hwa).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_sdiff.1 hr).1).1))
    have hrw0 : r ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_sdiff.1 hr).1).1))
    have hR2B := H.R2B or_ ow0 hrw0 (H.HB_card hrHB) (H.HB_card hw0HB)
    refine H.isBl hrwa (fun er => ?_) (fun eg => ?_)
    · obtain ⟨a1, ha1wa⟩ := card_pos.1 (by have := hR2A.2; omega : 0 < (H.RA wa).card)
      obtain ⟨b1, hb1r⟩ := card_pos.1 (by have := hR2B.2; omega : 0 < (H.RB r).card)
      have ha1w0 : a1 ∈ H.RA w0 := hR2A.1 ▸ ha1wa; have hb1w0 : b1 ∈ H.RB w0 := hR2B.1 ▸ hb1r
      have ha1A := (mem_nb.1 ha1wa).1; have hb1B := (mem_nb.1 hb1r).1
      exact H.cyc H.R
        (L1F.nd5 (H.neOA owa ha1A).symm (H.neOA or_ ha1A).symm (H.neAB ha1A hb1B) (H.neOA ow0 ha1A).symm
          hrwa.symm (H.neOB owa hb1B) hwa0 (H.neOB or_ hb1B) hrw0 (H.neOB ow0 hb1B).symm)
        (mem_nb.1 ha1wa).2.symm er.symm (mem_nb.1 hb1r).2 (mem_nb.1 hb1w0).2.symm (mem_nb.1 ha1w0).2
    · have hBBr : H.BB r = ∅ := by rw [eq_empty_iff_forall_notMem]; intro b hb; exact (mem_sdiff.1 hr).2 (mem_filter.2 ⟨or_, ⟨b, hb⟩⟩)
      obtain ⟨b3, hb3r⟩ := card_pos.1 (by have hs := H.sumB or_; rw [hBBr, card_empty, hR2B.2] at hs; omega : 0 < (H.GB r).card)
      have hb3B := (mem_nb.1 hb3r).1
      have hb3w0 : b3 ∈ H.GB w0 := mem_nb.2 ⟨hb3B, H.isG (H.neOB ow0 hb3B)
        (fun er => H.dRG _ _ ⟨(mem_nb.1 (hR2B.1.symm ▸ (show b3 ∈ H.RB w0 from mem_nb.2 ⟨hb3B, er⟩))).2, (mem_nb.1 hb3r).2⟩)
        (fun eb => (eq_empty_iff_forall_notMem.1 hBBw0 b3) (mem_nb.2 ⟨hb3B, eb⟩))⟩
      exact H.cyc H.G
        (L1F.nd5 (H.neOA owa ha0A).symm (H.neOA or_ ha0A).symm (H.neAB ha0A hb3B) (H.neOA ow0 ha0A).symm
          hrwa.symm (H.neOB owa hb3B) hwa0 (H.neOB or_ hb3B) hrw0 (H.neOB ow0 hb3B).symm)
        (mem_nb.1 ha0wa).2.symm eg.symm (mem_nb.1 hb3r).2 (mem_nb.1 hb3w0).2.symm (mem_nb.1 ha0w0).2
  have hGr_w0_of : (c H.Bl).Adj w0 x1 → (c H.Bl).Adj w0 x2 → ∀ r ∈ H.GA' \ H.UB, (c H.G).Adj r w0 := by
    intro ebw1 ebw2 r hr
    have or_ := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hr).1).1
    have hrHB := H.GA'_not_UB_sub_HB hr
    have hrw0 : r ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_sdiff.1 hr).1).1))
    have hrx1 : r ≠ x1 := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hx1).2)
    have hrx2 : r ≠ x2 := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hx2).2)
    refine H.isG hrw0 (H.indR_HB r hrHB w0 hw0HB) (fun ebrw0 => ?_)
    have ebrwa := hBr_wa r hr
    by_cases h1 : (H.BB x1 ∩ H.BB wa).Nonempty
    · obtain ⟨b, hb⟩ := h1; rw [mem_inter] at hb; have hbB := (mem_nb.1 hb.1).1
      exact H.cyc H.Bl
        (L1F.nd5 (H.neOB owa hbB).symm (H.neOB or_ hbB).symm (H.neOB ow0 hbB).symm (H.neOB ox1 hbB).symm
          ebrwa.ne.symm hwa0 (fun h => (mem_sdiff.1 (mem_inter.1 hwa).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hx1).1).1)))
          hrw0 hrx1 ebw1.ne)
        (mem_nb.1 hb.2).2.symm ebrwa.symm ebrw0 ebw1 (mem_nb.1 hb.1).2
    · by_cases h2 : (H.BB x2 ∩ H.BB wa).Nonempty
      · obtain ⟨b, hb⟩ := h2; rw [mem_inter] at hb; have hbB := (mem_nb.1 hb.1).1
        exact H.cyc H.Bl
          (L1F.nd5 (H.neOB owa hbB).symm (H.neOB or_ hbB).symm (H.neOB ow0 hbB).symm (H.neOB ox2 hbB).symm
            ebrwa.ne.symm hwa0 (fun h => (mem_sdiff.1 (mem_inter.1 hwa).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hx2).1).1)))
            hrw0 hrx2 ebw2.ne)
          (mem_nb.1 hb.2).2.symm ebrwa.symm ebrw0 ebw2 (mem_nb.1 hb.1).2
      ·
        obtain ⟨b1, hb1⟩ := (mem_filter.1 (mem_inter.1 hx1).2).2
        obtain ⟨b2, hb2⟩ := (mem_filter.1 (mem_inter.1 hx2).2).2
        have hb1n : b1 ∉ H.BB wa := fun hm => h1 ⟨b1, mem_inter.2 ⟨hb1, hm⟩⟩
        have hb2n : b2 ∉ H.BB wa := fun hm => h2 ⟨b2, mem_inter.2 ⟨hb2, hm⟩⟩
        have hb12 : b1 = b2 := by
          by_contra hne
          have hsub : H.BB wa ⊆ H.B \ {b1, b2} := fun b hb => mem_sdiff.2 ⟨(mem_nb.1 hb).1, fun hm => by
            simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exacts [hb1n hb, hb2n hb]⟩
          have hc := card_le_card hsub
          have hp : ({b1, b2} : Finset (Fin 17)) ⊆ H.B := fun b hb => by
            simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl; exacts [(mem_nb.1 hb1).1, (mem_nb.1 hb2).1]
          rw [card_sdiff, inter_eq_left.2 hp, card_pair hne, H.cB] at hc; omega
        have hBB1c : (H.BB x1).card = 1 := by
          have hsub : H.BB x1 ⊆ H.B \ H.BB wa := fun b hb => mem_sdiff.2 ⟨(mem_nb.1 hb).1, fun hm => h1 ⟨b, mem_inter.2 ⟨hb, hm⟩⟩⟩
          have hc := card_le_card hsub; rw [card_sdiff, inter_eq_left.2 (show H.BB wa ⊆ H.B from nb_sub c H.Bl wa H.B), H.cB] at hc
          have hpos : 1 ≤ (H.BB x1).card := card_pos.2 ⟨b1, hb1⟩; omega
        have hBB2c : (H.BB x2).card = 1 := by
          have hsub : H.BB x2 ⊆ H.B \ H.BB wa := fun b hb => mem_sdiff.2 ⟨(mem_nb.1 hb).1, fun hm => h2 ⟨b, mem_inter.2 ⟨hb, hm⟩⟩⟩
          have hc := card_le_card hsub; rw [card_sdiff, inter_eq_left.2 (show H.BB wa ⊆ H.B from nb_sub c H.Bl wa H.B), H.cB] at hc
          have hpos : 1 ≤ (H.BB x2).card := card_pos.2 ⟨b2, hb2⟩; omega
        have hGx1 : (H.GB x1).card ≤ 1 := by
          have hnot := (mem_sdiff.1 (mem_inter.1 hx1).1).2; have : ¬ 2 ≤ (H.GB x1).card := fun h => hnot (mem_filter.2 ⟨ox1, h⟩); omega
        have hGx2 : (H.GB x2).card ≤ 1 := by
          have hnot := (mem_sdiff.1 (mem_inter.1 hx2).1).2; have : ¬ 2 ≤ (H.GB x2).card := fun h => hnot (mem_filter.2 ⟨ox2, h⟩); omega
        obtain ⟨rb1, hrb1⟩ := card_pos.1 (by have hs := H.sumB ox1; omega : 0 < (H.RB x1).card)
        obtain ⟨rb2, hrb2⟩ := card_pos.1 (by have hs := H.sumB ox2; omega : 0 < (H.RB x2).card)
        have ebr1 : (c H.Bl).Adj r x1 := H.isBl hrx1 (fun er => by
          obtain ⟨br, hbr'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RB r) (a := rb1); have := H.HB_card hrHB; omega : 0 < ((H.RB r).erase rb1).card)
          rw [mem_erase] at hbr'; exact hbr'.1 (H.R1B or_ ox1 hrx1 er hbr'.2 hrb1)) (hnoG_rX r hr x1 hx1)
        have ebr2 : (c H.Bl).Adj r x2 := H.isBl hrx2 (fun er => by
          obtain ⟨br, hbr'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RB r) (a := rb2); have := H.HB_card hrHB; omega : 0 < ((H.RB r).erase rb2).card)
          rw [mem_erase] at hbr'; exact hbr'.1 (H.R1B or_ ox2 hrx2 er hbr'.2 hrb2)) (hnoG_rX r hr x2 hx2)
        have hb1B := (mem_nb.1 hb1).1
        exact H.cyc H.Bl
          (L1F.nd5 (H.neOB ox1 hb1B).symm (H.neOB ow0 hb1B).symm (H.neOB or_ hb1B).symm (H.neOB ox2 hb1B).symm
            ebw1.ne.symm hrx1.symm h21.symm hrw0.symm ebw2.ne hrx2)
          (mem_nb.1 hb1).2.symm ebw1.symm ebrw0.symm ebr2 (hb12 ▸ (mem_nb.1 hb2).2)
  have hwa_x1 : wa ≠ x1 := fun h => (mem_sdiff.1 (mem_inter.1 hwa).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hx1).1).1))
  have hwa_x2 : wa ≠ x2 := fun h => (mem_sdiff.1 (mem_inter.1 hwa).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hx2).1).1))
  have hw0_x1 : w0 ≠ x1 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hx1).1).1))
  have hw0_x2 : w0 ≠ x2 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_inter.1 hx2).1).1))
  have egwax1 : (c H.G).Adj wa x1 := by
    refine H.isG hwa_x1 (fun er1 => ?_) (hnoB_wa x1 hx1)
    have er2 : (c H.R).Adj wa x2 := H.isR hwa_x2 (hnoB_wa x2 hx2)
      (fun eg2 => H.WA_not_R_and_G_XB hwa ha0wa (by omega) hx1 hx2 h21.symm er1 eg2)
    obtain ⟨r, hr⟩ := card_pos.1 (by omega : 0 < (H.GA' \ H.UB).card)
    obtain ⟨a1, ha1wa⟩ := card_pos.1 (by have := hR2A.2; omega : 0 < (H.RA wa).card)
    have ha1w0 : a1 ∈ H.RA w0 := hR2A.1 ▸ ha1wa; have ha1A := (mem_nb.1 ha1wa).1
    have ebw1 : (c H.Bl).Adj w0 x1 := H.isBl hw0_x1 (fun er =>
      H.cyc H.R
        (L1F.nd5 (H.neOA owa ha1A).symm (H.neOA ox2 ha1A).symm (H.neOA ox1 ha1A).symm (H.neOA ow0 ha1A).symm
          hwa_x2 hwa_x1 hwa0 h21 hw0_x2.symm hw0_x1.symm)
        (mem_nb.1 ha1wa).2.symm er2 er12.symm er.symm (mem_nb.1 ha1w0).2)
      (fun eg => H.XR_GA'_HB_not_green hr (mem_inter.1 hx1).1 (fun h => (mem_sdiff.1 hr).2 (h.symm ▸ (mem_inter.1 hx1).2))
        (mem_inter.1 hw0).1 hw0_notB eg.symm)
    have ebw2 : (c H.Bl).Adj w0 x2 := H.isBl hw0_x2 (fun er =>
      H.cyc H.R
        (L1F.nd5 (H.neOA owa ha1A).symm (H.neOA ox1 ha1A).symm (H.neOA ox2 ha1A).symm (H.neOA ow0 ha1A).symm
          hwa_x1 hwa_x2 hwa0 h21.symm hw0_x1.symm hw0_x2.symm)
        (mem_nb.1 ha1wa).2.symm er1 er12 er.symm (mem_nb.1 ha1w0).2)
      (fun eg => H.XR_GA'_HB_not_green hr (mem_inter.1 hx2).1 (fun h => (mem_sdiff.1 hr).2 (h.symm ▸ (mem_inter.1 hx2).2))
        (mem_inter.1 hw0).1 hw0_notB eg.symm)
    have egrw0 := hGr_w0_of ebw1 ebw2 r hr
    have hRAx1 : H.RA x1 = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro a ha
      obtain ⟨a', ha'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RA wa) (a := a); omega : 0 < ((H.RA wa).erase a).card)
      rw [mem_erase] at ha'; exact ha'.1 (H.R1A owa ox1 hwa_x1 er1 ha'.2 ha)
    have hGAx1 : ∀ a ∈ H.A, a ∈ H.GA x1 := fun a haA => mem_nb.2 ⟨haA, H.isG (H.neOA ox1 haA)
      (fun er => (eq_empty_iff_forall_notMem.1 hRAx1 a) (mem_nb.2 ⟨haA, er⟩))
      (fun eb => (eq_empty_iff_forall_notMem.1 (H.UB_BA_empty (mem_inter.1 hx1).2) a) (mem_nb.2 ⟨haA, eb⟩))⟩
    have hGr2 : 2 ≤ (H.GA r).card := (mem_filter.1 (mem_sdiff.1 (mem_sdiff.1 hr).1).1).2
    obtain ⟨a', ha'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA r) (a := a0); omega : 0 < ((H.GA r).erase a0).card)
    rw [mem_erase] at ha'; obtain ⟨ha'0, ha'r⟩ := ha'
    have ha'A := (mem_nb.1 ha'r).1; have or_ := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hr).1).1
    have hrx1 : r ≠ x1 := fun h => (mem_sdiff.1 hr).2 (h ▸ (mem_inter.1 hx1).2)
    exact H.cyc H.G
      (L1F.nd5 (H.neOA ox1 ha0A).symm ha'0.symm (H.neOA or_ ha0A).symm (H.neOA ow0 ha0A).symm
        (H.neOA ox1 ha'A) hrx1.symm hw0_x1.symm (H.neOA or_ ha'A).symm (H.neOA ow0 ha'A).symm egrw0.ne)
      (mem_nb.1 (hGAx1 a0 ha0A)).2.symm (mem_nb.1 (hGAx1 a' ha'A)).2 (mem_nb.1 ha'r).2.symm egrw0 (mem_nb.1 ha0w0).2
  have egwax2 : (c H.G).Adj wa x2 := H.isG hwa_x2
    (fun er2 => H.WA_not_R_and_G_XB hwa ha0wa (by omega) hx2 hx1 h21 er2 egwax1) (hnoB_wa x2 hx2)
  have hnotGa0 : a0 ∉ H.GA x1 ∧ a0 ∉ H.GA x2 := by
    have hsub : ∀ p q, p ∈ H.GA' ∩ H.UB → q ∈ H.GA' ∩ H.UB → p ≠ q → (c H.R).Adj p q →
        (c H.G).Adj wa p → (c H.G).Adj wa q → a0 ∉ H.GA p := by
      intro p q hp hq hpq erpq egp egq ha0p
      have op := H.GA2_O (mem_sdiff.1 (mem_inter.1 hp).1).1
      have oq := H.GA2_O (mem_sdiff.1 (mem_inter.1 hq).1).1
      have hGp2 : 2 ≤ (H.GA p).card := (mem_filter.1 (mem_sdiff.1 (mem_inter.1 hp).1).1).2
      obtain ⟨a1, ha1'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA p) (a := a0); omega : 0 < ((H.GA p).erase a0).card)
      rw [mem_erase] at ha1'; obtain ⟨ha10, ha1p⟩ := ha1'
      have ha1A := (mem_nb.1 ha1p).1
      by_cases h1q : a1 ∈ H.GA q
      · exact H.cyc H.G
          (L1F.nd5 (H.neOA op ha0A).symm ha10.symm (H.neOA oq ha0A).symm (H.neOA owa ha0A).symm
            (H.neOA op ha1A) hpq egp.ne.symm (H.neOA oq ha1A).symm (H.neOA owa ha1A).symm egq.ne.symm)
          (mem_nb.1 ha0p).2.symm (mem_nb.1 ha1p).2 (mem_nb.1 h1q).2.symm egq.symm (mem_nb.1 ha0wa).2
      ·
        obtain ⟨a2, ha2A, ha20, ha21⟩ := third3 H.cA (a := a0) (a' := a1)
        have ha1Rq : a1 ∈ H.RA q := H.mem_RA_of_not_UA oq ha1A h1q
          (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hq).2)
        have h2p : a2 ∉ H.GA p := fun h2p => by
          have ha2q : a2 ∈ H.GA q := by
            have hGq2 : 2 ≤ (H.GA q).card := (mem_filter.1 (mem_sdiff.1 (mem_inter.1 hq).1).1).2
            by_contra h2q
            have hsub1 : H.GA q ⊆ {a0} := fun a ha => by
              have haA := (mem_nb.1 ha).1
              have h1 : a ≠ a1 := fun h => h1q (h ▸ ha); have h2 : a ≠ a2 := fun h => h2q (h ▸ ha)
              by_contra h0; rw [mem_singleton] at h0
              have hc4 := card_le_card (show ({a0, a1, a2, a} : Finset (Fin 17)) ⊆ H.A by
                intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
              rw [card_insert_of_notMem (by simp [ha10.symm, ha20.symm, Ne.symm h0]),
                  card_insert_of_notMem (by simp [ha21.symm, Ne.symm h1]),
                  card_insert_of_notMem (by simp [Ne.symm h2]), card_singleton, H.cA] at hc4; omega
            have hc := card_le_card hsub1; rw [card_singleton] at hc; omega
          exact H.cyc H.G
            (L1F.nd5 (H.neOA op ha0A).symm ha20.symm (H.neOA oq ha0A).symm (H.neOA owa ha0A).symm
              (H.neOA op ha2A) hpq egp.ne.symm (H.neOA oq ha2A).symm (H.neOA owa ha2A).symm egq.ne.symm)
            (mem_nb.1 ha0p).2.symm (mem_nb.1 h2p).2 (mem_nb.1 ha2q).2.symm egq.symm (mem_nb.1 ha0wa).2
        have ha2Rp : a2 ∈ H.RA p := H.mem_RA_of_not_UA op ha2A h2p
          (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hp).2)
        exact ha21 (H.R1A op oq hpq erpq ha2Rp ha1Rq)
    exact ⟨hsub x1 x2 hx1 hx2 h21.symm er12 egwax1 egwax2, hsub x2 x1 hx2 hx1 h21 er12.symm egwax2 egwax1⟩
  have ha0Rx1 : a0 ∈ H.RA x1 := H.mem_RA_of_not_UA ox1 ha0A hnotGa0.1 (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hx1).2)
  have ha0Rx2 : a0 ∈ H.RA x2 := H.mem_RA_of_not_UA ox2 ha0A hnotGa0.2 (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 hx2).2)
  obtain ⟨r0, hr0⟩ := card_pos.1 (by omega : 0 < (H.GA' \ H.UB).card)
  have hRAw02 : 2 ≤ (H.RA w0).card := H.HA_card hw0HA
  have ebw1 : (c H.Bl).Adj w0 x1 := H.isBl hw0_x1 (fun er => by
    obtain ⟨a', ha'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RA w0) (a := a0); omega : 0 < ((H.RA w0).erase a0).card)
    rw [mem_erase] at ha'; exact ha'.1 (H.R1A ow0 ox1 hw0_x1 er ha'.2 ha0Rx1))
    (fun eg => H.XR_GA'_HB_not_green hr0 (mem_inter.1 hx1).1 (fun h => (mem_sdiff.1 hr0).2 (h.symm ▸ (mem_inter.1 hx1).2))
      (mem_inter.1 hw0).1 hw0_notB eg.symm)
  have ebw2 : (c H.Bl).Adj w0 x2 := H.isBl hw0_x2 (fun er => by
    obtain ⟨a', ha'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RA w0) (a := a0); omega : 0 < ((H.RA w0).erase a0).card)
    rw [mem_erase] at ha'; exact ha'.1 (H.R1A ow0 ox2 hw0_x2 er ha'.2 ha0Rx2))
    (fun eg => H.XR_GA'_HB_not_green hr0 (mem_inter.1 hx2).1 (fun h => (mem_sdiff.1 hr0).2 (h.symm ▸ (mem_inter.1 hx2).2))
      (mem_inter.1 hw0).1 hw0_notB eg.symm)
  have hGr_w0 : ∀ r ∈ H.GA' \ H.UB, (c H.G).Adj r w0 := hGr_w0_of ebw1 ebw2
  have ebwaw0 : (c H.Bl).Adj wa w0 := H.isBl hwa0 (H.indR_HA wa hwaHA w0 hw0HA) (fun eg => by
    have hinter : (H.GA x1 ∩ H.GA r0).Nonempty := card_pos.1 (by
      have h1 := card_union_add_card_inter (H.GA x1) (H.GA r0)
      have h2 : (H.GA x1 ∪ H.GA r0).card ≤ 3 := by
        have := card_le_card (union_subset (nb_sub c H.G x1 H.A) (nb_sub c H.G r0 H.A)); rwa [H.cA] at this
      have c1 := (mem_filter.1 (mem_sdiff.1 (mem_inter.1 hx1).1).1).2
      have c2 := (mem_filter.1 (mem_sdiff.1 (mem_sdiff.1 hr0).1).1).2; omega)
    obtain ⟨a1, ha1⟩ := hinter; rw [mem_inter] at ha1; have ha1A := (mem_nb.1 ha1.1).1
    have or0 := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hr0).1).1
    have hr0x1 : r0 ≠ x1 := fun h => (mem_sdiff.1 hr0).2 (h ▸ (mem_inter.1 hx1).2)
    have hr0wa : r0 ≠ wa := (hBr_wa r0 hr0).ne
    have hr0w0 : r0 ≠ w0 := (hGr_w0 r0 hr0).ne
    exact H.cyc H.G
      (L1F.nd5 (H.neOA ox1 ha1A).symm (H.neOA owa ha1A).symm (H.neOA ow0 ha1A).symm (H.neOA or0 ha1A).symm
        hwa_x1.symm hw0_x1.symm hr0x1.symm hwa0 hr0wa.symm hr0w0.symm)
      (mem_nb.1 ha1.1).2.symm egwax1.symm eg (hGr_w0 r0 hr0).symm (mem_nb.1 ha1.2).2)
  exact ⟨ebwaw0, fun r hr => ⟨hBr_wa r hr, hGr_w0 r hr⟩⟩

theorem GA4_1R3B_WA_WB_W0_G (hR1 : 1 ≤ (H.GA' \ H.UB).card) (hB3 : 3 ≤ (H.GA' ∩ H.UB).card)
    {wa wb w0 : Fin 17} (hwa : wa ∈ H.WA) (hwb : wb ∈ H.WB) (hw0 : w0 ∈ H.W0) :
    (c H.G).Adj wb w0 ∧ ∀ r ∈ H.GA' \ H.UB, (c H.G).Adj r wb := by
  obtain ⟨ebwaw0, hXr⟩ := H.GA4_1R3B_WA_W0_struct hR1 hB3 hwa hw0
  obtain ⟨a0, ha0⟩ := (mem_filter.1 (mem_inter.1 hwb).2).2
  obtain ⟨bw, hbw⟩ := (mem_filter.1 (mem_inter.1 hwa).2).2
  have ha0A := (mem_nb.1 ha0).1; have hbwB := (mem_nb.1 hbw).1
  have owa := H.W_O (mem_inter.1 hwa).1; have owb := H.W_O (mem_inter.1 hwb).1; have ow0 := H.W_O (mem_inter.1 hw0).1
  have hwbHB := H.WB_sub_HB hwb; have hw0HB := H.W0_sub_HB hw0
  have hbw0 : wb ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_left _ (h ▸ (mem_inter.1 hwb).2))
  have hab : wa ≠ wb := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 hwb).2) (h ▸ (mem_inter.1 hwa).2)
  have egwbw0 : (c H.G).Adj wb w0 := H.isG hbw0 (H.indR_HB wb hwbHB w0 hw0HB) (fun eb =>
    H.cyc H.Bl
      (L1F.nd5 (H.neAB ha0A hbwB) (H.neOA owa ha0A).symm (H.neOA ow0 ha0A).symm (H.neOA owb ha0A).symm
        (H.neOB owa hbwB).symm (H.neOB ow0 hbwB).symm (H.neOB owb hbwB).symm ebwaw0.ne hab hbw0.symm)
      (H.bAB a0 ha0A bw hbwB) (mem_nb.1 hbw).2.symm ebwaw0 eb.symm (mem_nb.1 ha0).2)
  refine ⟨egwbw0, fun r hr => ?_⟩
  have or_ := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hr).1).1
  have hrwb : r ≠ wb := fun h => (mem_sdiff.1 (mem_inter.1 hwb).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_sdiff.1 hr).1).1))
  have ebrwa := (hXr r hr).1
  exact H.isG hrwb (H.indR_HB r (H.GA'_not_UB_sub_HB hr) wb hwbHB) (fun eb =>
    H.cyc H.Bl
      (L1F.nd5 (H.neAB ha0A hbwB) (H.neOA owa ha0A).symm (H.neOA or_ ha0A).symm (H.neOA owb ha0A).symm
        (H.neOB owa hbwB).symm (H.neOB or_ hbwB).symm (H.neOB owb hbwB).symm ebrwa.ne.symm hab hrwb)
      (H.bAB a0 ha0A bw hbwB) (mem_nb.1 hbw).2.symm ebrwa.symm eb (mem_nb.1 ha0).2)

theorem not_GA4_W4 (h4 : 4 ≤ H.GA'.card) (hW4 : 4 ≤ H.W.card) : False := by
  have hsplit := card_sdiff_add_card_inter H.GA' H.UB
  have hRle4 := H.card_GA'_not_UB_le4
  have hBle4 := H.card_GA'_UB_le4
  have hWA1 : H.WA.card ≤ 1 := H.GA4_WA_le1 h4
  have hW01 : H.W0.card ≤ 1 := H.card_W0_le1
  have hWsum : H.W.card ≤ H.WA.card + H.WB.card + H.W0.card := by
    rw [H.W_eq_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hWB2 : 2 ≤ H.WB.card := by omega
  by_cases hR4 : 4 ≤ (H.GA' \ H.UB).card
  · exact H.not_4R0B_WB hR4 (by omega)
  · by_cases hR2 : 2 ≤ (H.GA' \ H.UB).card
    ·
      exact H.not_2R1B_WB hR2 (by omega) (by omega)
    · by_cases hR1 : 1 ≤ (H.GA' \ H.UB).card
      ·
        have hB3 : 3 ≤ (H.GA' ∩ H.UB).card := by omega
        by_cases hWB3 : 3 ≤ H.WB.card
        · exact H.GA4_1R3B_WB3_not_W4 hR1 hB3 hWB3 hW4
        ·
          obtain ⟨r, hr⟩ := card_pos.1 (by omega : 0 < (H.GA' \ H.UB).card)
          obtain ⟨wa, hwa⟩ := card_pos.1 (by omega : 0 < H.WA.card)
          obtain ⟨w0, hw0⟩ := card_pos.1 (by omega : 0 < H.W0.card)
          obtain ⟨w1, hw1⟩ := card_pos.1 (by omega : 0 < H.WB.card)
          obtain ⟨w2, hw2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.WB) (a := w1); omega : 0 < (H.WB.erase w1).card)
          rw [mem_erase] at hw2'; obtain ⟨h21, hw2⟩ := hw2'
          have egrw0 := ((H.GA4_1R3B_WA_W0_struct hR1 hB3 hwa hw0).2 r hr).2
          have egrw2 := (H.GA4_1R3B_WA_WB_W0_G hR1 hB3 hwa hw2 hw0).2 r hr
          obtain ⟨b3, hb3B, hRB1, _, hb3w1, _⟩ := H.swap.WA_pair_struct (H.swap_WA.symm ▸ hw1) (H.swap_WA.symm ▸ hw2) h21.symm
          change b3 ∈ H.B at hb3B; change H.RB w1 = H.B.erase b3 at hRB1
          have ow1 := H.W_O (mem_inter.1 hw1).1; have ow2 := H.W_O (mem_inter.1 hw2).1
          have ow0 := H.W_O (mem_inter.1 hw0).1; have or_ := H.GA2_O (mem_sdiff.1 (mem_sdiff.1 hr).1).1
          have h10 : w1 ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_left _ (h ▸ (mem_inter.1 hw1).2))
          have h20 : w2 ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_left _ (h ▸ (mem_inter.1 hw2).2))
          have h1r : w1 ≠ r := fun h => (mem_sdiff.1 (mem_inter.1 hw1).1).2 (mem_union_left _ (h ▸ (mem_sdiff.1 (mem_sdiff.1 hr).1).1))
          have hRB0 : H.RB w0 = H.B.erase b3 :=
            (H.R2B ow1 ow0 h10 (by rw [hRB1, card_erase_of_mem hb3B, H.cB]) (H.HB_card (H.W0_sub_HB hw0))).1.symm.trans hRB1
          have hBBw0 : H.BB w0 = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro b hb
            exact (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_right _ (mem_filter.2 ⟨ow0, ⟨b, hb⟩⟩))
          have hb3w0 : b3 ∈ H.GB w0 := mem_nb.2 ⟨hb3B, H.isG (H.neOB ow0 hb3B)
            (fun er => by have h : b3 ∈ H.RB w0 := mem_nb.2 ⟨hb3B, er⟩; rw [hRB0] at h; exact (mem_erase.1 h).1 rfl)
            (fun eb => (eq_empty_iff_forall_notMem.1 hBBw0 b3) (mem_nb.2 ⟨hb3B, eb⟩))⟩
          exact H.cyc H.G
            (L1F.nd5 (H.neOB ow1 hb3B).symm (H.neOB ow2 hb3B).symm (H.neOB or_ hb3B).symm (H.neOB ow0 hb3B).symm
              h21.symm h1r h10 egrw2.ne.symm h20 egrw0.ne)
            (mem_nb.1 (show b3 ∈ H.GB w1 by change H.GB w1 = {b3} at hb3w1; rw [hb3w1]; exact mem_singleton_self b3)).2.symm (H.WB_green_clique hw1 hw2 h21.symm) egrw2.symm egrw0 (mem_nb.1 hb3w0).2
      ·
        have hB4 : 4 ≤ (H.GA' ∩ H.UB).card := by omega
        have hK4 := H.XB4_WB2_red_K4 hB4 hWB2
        by_cases hWA1' : 1 ≤ H.WA.card
        · obtain ⟨wa, hwa⟩ := card_pos.1 (by omega : 0 < H.WA.card)
          obtain ⟨wb, hwb⟩ := card_pos.1 (by omega : 0 < H.WB.card)
          exact H.XB_K4_not_WA_WB hB4 hK4 hwa hwb
        ·
          have hWB_le3 := H.card_WB_le3
          have hWB3 : 3 ≤ H.WB.card := by omega
          obtain ⟨w0, hw0⟩ := card_pos.1 (by omega : 0 < H.W0.card)
          have ow0 := H.W_O (mem_inter.1 hw0).1
          have hw0nXB : w0 ∉ H.GA' ∩ H.UB := fun h =>
            (mem_sdiff.1 (mem_inter.1 hw0).1).2 (mem_union_left _ (mem_sdiff.1 (mem_inter.1 h).1).1)
          have hBAw0 : H.BA w0 = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro a ha
            exact (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union_left _ (mem_filter.2 ⟨ow0, ⟨a, ha⟩⟩))
          have hI5 := H.alphaB_TA (I := insert w0 (H.GA' ∩ H.UB))
            (fun u hu => by rcases mem_insert.1 hu with rfl | huB; exacts [ow0, H.GA2_O (mem_sdiff.1 (mem_inter.1 huB).1).1])
            (fun u hu => by rcases mem_insert.1 hu with rfl | huB; exacts [hBAw0, H.UB_BA_empty (mem_inter.1 huB).2])
            (fun u hu v hv eb => by
              rcases mem_insert.1 hu with rfl | huB <;> rcases mem_insert.1 hv with rfl | hvB
              · exact eb.ne rfl
              · exact H.WB3_W0_no_blue_XB hWB3 hw0 hvB eb
              · exact H.WB3_W0_no_blue_XB hWB3 hw0 huB eb.symm
              · exact H.dRB _ _ ⟨hK4 u huB v hvB eb.ne, eb⟩)
          rw [card_insert_of_notMem hw0nXB] at hI5; omega

theorem GA4_AB0 (h4 : 4 ≤ H.GA'.card) {wa wb w0 : Fin 17}
    (hwa : wa ∈ H.WA) (hwb : wb ∈ H.WB) (hw0 : w0 ∈ H.W0) :
    (c H.Bl).Adj wa w0 ∧ (c H.G).Adj wb w0 := by
  have hsplit := card_sdiff_add_card_inter H.GA' H.UB
  by_cases hR4 : 4 ≤ (H.GA' \ H.UB).card
  · exact absurd (H.not_4R0B_WB hR4 (card_pos.2 ⟨wb, hwb⟩)) False.elim
  · by_cases hR2 : 2 ≤ (H.GA' \ H.UB).card
    · exact absurd (H.not_2R1B_WB hR2 (by omega) (card_pos.2 ⟨wb, hwb⟩)) False.elim
    · by_cases hR1 : 1 ≤ (H.GA' \ H.UB).card
      · exact ⟨(H.GA4_1R3B_WA_W0_struct hR1 (by omega) hwa hw0).1,
               (H.GA4_1R3B_WA_WB_W0_G hR1 (by omega) hwa hwb hw0).1⟩
      · exact absurd (H.not_0R4B_WA_W0 (by omega) (card_pos.2 ⟨wa, hwa⟩) (card_pos.2 ⟨w0, hw0⟩)) False.elim

theorem not_443 (hA4 : H.GA'.card = 4) (hB4 : H.GB'.card = 4) (hW3 : H.W.card = 3) : False := by
  have hWA1 : H.WA.card ≤ 1 := H.GA4_WA_le1 (by omega)
  have hWB1 : H.WB.card ≤ 1 := by
    have := H.swap.GA4_WA_le1 (by rw [H.swap_GA']; omega)
    rwa [H.swap_WA] at this
  have hW01 : H.W0.card ≤ 1 := H.card_W0_le1
  have hWsum : H.W.card ≤ H.WA.card + H.WB.card + H.W0.card := by
    rw [H.W_eq_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  obtain ⟨wa, hwa⟩ := card_pos.1 (by omega : 0 < H.WA.card)
  obtain ⟨wb, hwb⟩ := card_pos.1 (by omega : 0 < H.WB.card)
  obtain ⟨w0, hw0⟩ := card_pos.1 (by omega : 0 < H.W0.card)
  have eb : (c H.Bl).Adj wa w0 := (H.GA4_AB0 (by omega) hwa hwb hw0).1
  have eg : (c H.G).Adj wa w0 := (H.swap.GA4_AB0 (by rw [H.swap_GA']; omega)
    (H.swap_WA.symm ▸ hwb) (H.swap_WB.symm ▸ hwa) (H.swap_W0.symm ▸ hw0)).2
  exact H.dBG _ _ ⟨eb, eg⟩

end Hyp
end C16
end Erdos556N5

open Classical in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H2_R1_H1_R1.H3 := by
  intro c R Bl G A B hcfg
  let H : Erdos556N5.C16.Hyp c :=
    { R := R, Bl := Bl, G := G, A := A, B := B
      cA := hcfg.1, cB := hcfg.2.1, dAB := hcfg.2.2.1
      rA := hcfg.2.2.2.1, rB := hcfg.2.2.2.2.1, bAB := hcfg.2.2.2.2.2.1
      gS := hcfg.2.2.2.2.2.2.1, free := hcfg.2.2.2.2.2.2.2.1
      cov := hcfg.2.2.2.2.2.2.2.2.1, dRB := hcfg.2.2.2.2.2.2.2.2.2.1
      dRG := hcfg.2.2.2.2.2.2.2.2.2.2.1, dBG := hcfg.2.2.2.2.2.2.2.2.2.2.2.1
      k8 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2 }
  exact ⟨H.not_GA4_W4, H.not_443⟩
