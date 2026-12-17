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

theorem mem_RB_of_not_UB {x b : Fin 17} (hx : x ∈ H.O) (hb : b ∈ H.B)
    (hng : b ∉ H.GB x) (hnb : x ∉ H.UB) : b ∈ H.RB x :=
  H.swap.mem_RA_of_not_UA (H.swap_O.symm ▸ hx) hb hng (by rwa [swap_UA])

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

theorem GB_eq_erase {x : Fin 17} (h2 : (H.GB x).card = 2) :
    ∃ b ∈ H.B, b ∉ H.GB x ∧ H.GB x = H.B.erase b :=
  H.swap.GA_eq_erase h2

theorem HB_disj_RA {x y : Fin 17} (hx : x ∈ H.HB) (hy : y ∈ H.HB) (hxy : x ≠ y) :
    Disjoint (H.RA x) (H.RA y) :=
  H.swap.HA_disj_RB (H.swap_HA.symm ▸ hx) (H.swap_HA.symm ▸ hy) hxy

theorem indR_HB : ∀ x ∈ H.HB, ∀ y ∈ H.HB, ¬ (c H.R).Adj x y :=
  fun x hx y hy => H.swap.indR_HA x (H.swap_HA.symm ▸ hx) y (H.swap_HA.symm ▸ hy)

theorem not_UB_pair_diff_GA {u v : Fin 17} (hu : u ∈ H.GA2) (hv : v ∈ H.GA2)
    (huB : u ∈ H.UB) (hvB : v ∈ H.UB) (hgu2 : (H.GA u).card = 2) (hgv2 : (H.GA v).card = 2)
    (hne : H.GA u ≠ H.GA v) (hng : ¬ (c H.G).Adj u v)
    (hemU : H.GB u = ∅) (hleV : (H.GB v).card ≤ 1) : False := by
  have huv : u ≠ v := fun h => hne (h ▸ rfl)
  have huO := H.GA2_O hu; have hvO := H.GA2_O hv
  obtain ⟨au, hauA, hauG, hequ⟩ := H.GA_eq_erase hgu2
  obtain ⟨av, havA, havG, heqv⟩ := H.GA_eq_erase hgv2
  have hauv : au ≠ av := fun h => hne (by rw [hequ, heqv, h])
  have huNotUA : u ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) huB
  have hvNotUA : v ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hvB
  have hrau : au ∈ H.RA u := H.mem_RA_of_not_UA huO hauA hauG huNotUA
  have hrav : av ∈ H.RA v := H.mem_RA_of_not_UA hvO havA havG hvNotUA
  have hnr : ¬ (c H.R).Adj u v := fun e => hauv (H.R1A huO hvO huv e hrau hrav)
  have hb : (c H.Bl).Adj u v := H.isBl huv hnr hng
  obtain ⟨b0, hb0⟩ := (mem_filter.1 huB).2
  have hbu_eq : H.BB u = {b0} := by
    ext b; simp only [mem_singleton]
    constructor
    · intro hbu
      obtain ⟨b1, hb1⟩ := (mem_filter.1 hvB).2
      exact (H.F2B huO hvO huv hb hbu hb1).trans (H.F2B huO hvO huv hb hb0 hb1).symm
    · intro h; exact h ▸ hb0
  have hbv_eq : H.BB v = {b0} := by
    ext b; simp only [mem_singleton]
    constructor
    · intro hbv; exact (H.F2B huO hvO huv hb hb0 hbv).symm
    · intro h; subst h
      obtain ⟨b1, hb1⟩ := (mem_filter.1 hvB).2
      exact (H.F2B huO hvO huv hb hb0 hb1) ▸ hb1
  have hbu1 : (H.BB u).card = 1 := by rw [hbu_eq, card_singleton]
  have hbv1 : (H.BB v).card = 1 := by rw [hbv_eq, card_singleton]
  have hru : (H.RB u).card = 2 := by
    have := H.sumB huO; rw [hemU, card_empty, hbu1] at this; omega
  have hrv : 1 ≤ (H.RB v).card := by
    have := H.sumB hvO; rw [hbv1] at this; omega
  have hru_sub : H.RB u ⊆ H.B.erase b0 := by
    intro b hb'
    exact mem_erase.2 ⟨fun h => H.dRB u b0 ⟨h ▸ (mem_nb.1 hb').2, (mem_nb.1 hb0).2⟩, (mem_nb.1 hb').1⟩
  have hrv_sub : H.RB v ⊆ H.B.erase b0 := by
    intro b hb'
    have hb0v : b0 ∈ H.BB v := by rw [hbv_eq]; exact mem_singleton_self b0
    exact mem_erase.2 ⟨fun h => H.dRB v b0 ⟨h ▸ (mem_nb.1 hb').2, (mem_nb.1 hb0v).2⟩, (mem_nb.1 hb').1⟩
  have hru_eq : H.RB u = H.B.erase b0 :=
    eq_of_subset_of_card_le hru_sub (by rw [card_erase_of_mem (mem_nb.1 hb0).1, H.cB, hru])
  obtain ⟨b, hbv⟩ := card_pos.1 (show 0 < (H.RB v).card by omega)
  have hbu : b ∈ H.RB u := by rw [hru_eq]; exact hrv_sub hbv
  exact hauv (H.R2_cross huO hvO huv hrau hrav hbu hbv)

theorem not_two_RB3 {u v : Fin 17} (hu : u ∈ H.O) (hv : v ∈ H.O) (huv : u ≠ v)
    (hru : (H.RB u).card = 3) (hrv : (H.RB v).card = 3) : False := by
  have := (H.R2B hu hv huv (by omega) (by omega)).2; omega

theorem Q1 {z x1 y1 x2 y2 : Fin 17} (hz : z ∈ H.G2)
    (hx1 : x1 ∈ H.GA2) (hy1 : y1 ∈ H.GA2) (hx2 : x2 ∈ H.GA2) (hy2 : y2 ∈ H.GA2)
    (h1z : x1 ≠ z) (h2z : y1 ≠ z) (h3z : x2 ≠ z) (h4z : y2 ≠ z)
    (h13 : x1 ≠ x2) (h14 : x1 ≠ y2) (h23 : y1 ≠ x2) (h24 : y1 ≠ y2)
    (e1 : (c H.G).Adj x1 y1) (e2 : (c H.G).Adj x2 y2) : False := by
  have hzA := (mem_inter.1 hz).1; have hzB := (mem_inter.1 hz).2
  have g1 := H.gEdge_GA hx1 hy1 hzA e1.ne h1z h2z e1
  have g2 := H.gEdge_GA hx2 hy2 hzA e2.ne h3z h4z e2
  have g12 := H.gEdge_GA hx1 hy1 hx2 e1.ne h13 h23 e1
  have n1z := H.nuclear_GA hx1 hy1 hzA e1.ne h1z h2z e1
  have n2z := H.nuclear_GA hx2 hy2 hzA e2.ne h3z h4z e2
  have n12x := H.nuclear_GA hx1 hy1 hx2 e1.ne h13 h23 e1
  have n12y := H.nuclear_GA hx1 hy1 hy2 e1.ne h14 h24 e1
  set S1 := H.GB x1 ∪ H.GB y1
  set S2 := H.GB x2 ∪ H.GB y2
  have hd1z : Disjoint S1 (H.GB z) := disjoint_union_left.2 n1z
  have hd2z : Disjoint S2 (H.GB z) := disjoint_union_left.2 n2z
  have hd12 : Disjoint S1 S2 := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨n12x.1, n12y.1⟩, ⟨n12x.2, n12y.2⟩⟩
  have hsubB : S1 ∪ S2 ∪ H.GB z ⊆ H.B :=
    union_subset (union_subset (union_subset (nb_sub c H.G x1 H.B) (nb_sub c H.G y1 H.B))
      (union_subset (nb_sub c H.G x2 H.B) (nb_sub c H.G y2 H.B))) (nb_sub c H.G z H.B)
  have hsumB : S1.card + S2.card + (H.GB z).card ≤ 3 := by
    have h1 := card_le_card hsubB
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hd1z, hd2z⟩),
      card_union_of_disjoint hd12, H.cB] at h1
    exact h1
  have hczB := H.GB2_card hzB
  have core : ∀ (a1 b1 a2 b2 : Fin 17), a1 ∈ H.GA2 → b1 ∈ H.GA2 → a2 ∈ H.GA2 → b2 ∈ H.GA2 →
      a1 ≠ z → b1 ≠ z → a2 ≠ z → b2 ≠ z →
      a1 ≠ a2 → a1 ≠ b2 → b1 ≠ a2 → b1 ≠ b2 →
      (c H.G).Adj a1 b1 → (c H.G).Adj a2 b2 →
      H.GB a1 = ∅ → H.GB b1 = ∅ → (H.GB a2 ∪ H.GB b2).card ≤ 1 → False := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 h1z' h2z' h3z' h4z' h13' h14' h23' h24' e1' e2' hem1 hem2 hle2
    have ga1 := H.gEdge_GA ha1 hb1 hzA e1'.ne h1z' h2z' e1'
    have ga2 := H.gEdge_GA ha2 hb2 hzA e2'.ne h3z' h4z' e2'
    have ga12 := H.gEdge_GA ha1 hb1 ha2 e1'.ne h13' h23' e1'
    have hgb_a2 : (H.GB a2).card ≤ 1 := le_trans (card_le_card subset_union_left) hle2
    have hgb_b2 : (H.GB b2).card ≤ 1 := le_trans (card_le_card subset_union_right) hle2
    have hng_12 : ∀ u ∈ ({a1, b1} : Finset (Fin 17)), ∀ v ∈ ({a2, b2} : Finset (Fin 17)),
        ¬ (c H.G).Adj u v := by
      intro u hu v hv e
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact h23' (H.GA2_deg_le1 ha1 hb1 ha2 e1' e)
      · exact h24' (H.GA2_deg_le1 ha1 hb1 hb2 e1' e)
      · exact h13' (H.GA2_deg_le1 hb1 ha1 ha2 e1'.symm e)
      · exact h14' (H.GA2_deg_le1 hb1 ha1 hb2 e1'.symm e)
    have hng_z1 : ¬ (c H.G).Adj z a1 := fun e => h2z' (H.GA2_deg_le1 ha1 hb1 hzA e1' e.symm)
    have hng_z2 : ¬ (c H.G).Adj z b1 := fun e => h1z' (H.GA2_deg_le1 hb1 ha1 hzA e1'.symm e.symm)
    have hng_z3 : ¬ (c H.G).Adj z a2 := fun e => h4z' (H.GA2_deg_le1 ha2 hb2 hzA e2' e.symm)
    have hng_z4 : ¬ (c H.G).Adj z b2 := fun e => h3z' (H.GA2_deg_le1 hb2 ha2 hzA e2'.symm e.symm)
    have hab1_UB : a1 ∈ H.UB ∨ b1 ∈ H.UB := by
      by_contra hno; push Not at hno
      have ha1O := H.GA2_O ha1; have hb1O := H.GA2_O hb1
      have hba1 : (H.BB a1).card = 0 := by
        by_contra h0; exact hno.1 (mem_filter.2 ⟨ha1O, card_pos.1 (by omega)⟩)
      have hbb1 : (H.BB b1).card = 0 := by
        by_contra h0; exact hno.2 (mem_filter.2 ⟨hb1O, card_pos.1 (by omega)⟩)
      have s1 := H.sumB ha1O; have s2 := H.sumB hb1O
      rw [hem1, card_empty, hba1] at s1; rw [hem2, card_empty, hbb1] at s2
      exact H.not_two_RB3 ha1O hb1O e1'.ne (by omega) (by omega)
    have ha2_nUB : a2 ∉ H.UB := by
      intro ha2B
      rcases hab1_UB with ha1B | hb1B
      · exact H.not_UB_pair_diff_GA ha1 ha2 ha1B ha2B ga1.1 ga2.1 ga12.2.2.2.symm
          (hng_12 a1 (mem_insert_self _ _) a2 (mem_insert_self _ _)) hem1 hgb_a2
      · exact H.not_UB_pair_diff_GA hb1 ha2 hb1B ha2B (ga1.2.1 ▸ ga1.1) ga2.1
          (by rw [← ga1.2.1]; exact ga12.2.2.2.symm)
          (hng_12 b1 (mem_insert_of_mem (mem_singleton_self _)) a2 (mem_insert_self _ _)) hem2 hgb_a2
    have hb2_nUB : b2 ∉ H.UB := by
      intro hb2B
      rcases hab1_UB with ha1B | hb1B
      · exact H.not_UB_pair_diff_GA ha1 hb2 ha1B hb2B ga1.1 (ga2.2.1 ▸ ga2.1)
          (by rw [← ga2.2.1]; exact ga12.2.2.2.symm)
          (hng_12 a1 (mem_insert_self _ _) b2 (mem_insert_of_mem (mem_singleton_self _))) hem1 hgb_b2
      · exact H.not_UB_pair_diff_GA hb1 hb2 hb1B hb2B (ga1.2.1 ▸ ga1.1) (ga2.2.1 ▸ ga2.1)
          (by rw [← ga1.2.1, ← ga2.2.1]; exact ga12.2.2.2.symm)
          (hng_12 b1 (mem_insert_of_mem (mem_singleton_self _)) b2 (mem_insert_of_mem (mem_singleton_self _))) hem2 hgb_b2
    have ha2H : a2 ∈ H.HB := by
      have hO := H.GA2_O ha2
      have hb0 : (H.BB a2).card = 0 := by
        by_contra h0; exact ha2_nUB (mem_filter.2 ⟨hO, card_pos.1 (by omega)⟩)
      have := H.sumB hO; exact mem_filter.2 ⟨hO, by omega⟩
    have hb2H : b2 ∈ H.HB := by
      have hO := H.GA2_O hb2
      have hb0 : (H.BB b2).card = 0 := by
        by_contra h0; exact hb2_nUB (mem_filter.2 ⟨hO, card_pos.1 (by omega)⟩)
      have := H.sumB hO; exact mem_filter.2 ⟨hO, by omega⟩
    have ha1B : a1 ∈ H.UB := by
      by_contra hno
      have hO := H.GA2_O ha1
      have hb0 : (H.BB a1).card = 0 := by
        by_contra h0; exact hno (mem_filter.2 ⟨hO, card_pos.1 (by omega)⟩)
      have s1 := H.sumB hO; rw [hem1, card_empty, hb0] at s1
      have := (H.R2B hO (H.GA2_O ha2) h13' (by omega) (H.HB_card ha2H)).2; omega
    have hb1B : b1 ∈ H.UB := by
      by_contra hno
      have hO := H.GA2_O hb1
      have hb0 : (H.BB b1).card = 0 := by
        by_contra h0; exact hno (mem_filter.2 ⟨hO, card_pos.1 (by omega)⟩)
      have s1 := H.sumB hO; rw [hem2, card_empty, hb0] at s1
      have := (H.R2B hO (H.GA2_O ha2) h23' (by omega) (H.HB_card ha2H)).2; omega
    obtain ⟨m1, hm1A, hm1G, hGA1⟩ := H.GA_eq_erase ga1.1
    obtain ⟨m2, hm2A, hm2G, hGA2⟩ := H.GA_eq_erase ga2.1
    obtain ⟨m0, hm0A, hm0G, hGA0⟩ := H.GA_eq_erase ga1.2.2.1
    have hm12 : m1 ≠ m2 := fun h => ga12.2.2.2 (by rw [hGA2, hGA1, h])
    have hm01 : m0 ≠ m1 := fun h => ga1.2.2.2 (by rw [hGA0, hGA1, h])
    have hm02 : m0 ≠ m2 := fun h => ga2.2.2.2 (by rw [hGA0, hGA2, h])
    have hrm1_a1 : m1 ∈ H.RA a1 := H.mem_RA_of_not_UA (H.GA2_O ha1) hm1A hm1G
      (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) ha1B)
    have hrm1_b1 : m1 ∈ H.RA b1 := H.mem_RA_of_not_UA (H.GA2_O hb1) hm1A (ga1.2.1 ▸ hm1G)
      (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hb1B)
    have ha2b2_UA : a2 ∈ H.UA ∨ b2 ∈ H.UA := by
      by_contra hno; push Not at hno
      have h1 := H.mem_RA_of_not_UA (H.GA2_O ha2) hm2A hm2G hno.1
      have h2 := H.mem_RA_of_not_UA (H.GA2_O hb2) hm2A (ga2.2.1 ▸ hm2G) hno.2
      exact (Finset.disjoint_left.1 (H.HB_disj_RA ha2H hb2H e2'.ne) h1) h2
    have kill_u2 : ∀ u2, u2 ∈ H.GA2 → u2 ∈ H.HB → u2 ∈ H.UA → u2 ≠ z →
        H.GA u2 = H.A.erase m2 → ¬ (c H.G).Adj z u2 →
        (H.GB u2).card ≤ 1 → Disjoint (H.GB u2) (H.GB z) → False := by
      intro u2 hu2 hu2H hu2UA hu2z hGAu2 hngzu2 hgb_u2 hdu2z
      have hu2O := H.GA2_O hu2; have hzO := H.GA2_O hzA
      have hm2B_u2 : m2 ∈ H.BA u2 := by
        obtain ⟨a, ha⟩ := (mem_filter.1 hu2UA).2
        have haG : a ∉ H.GA u2 := fun hg => H.dBG u2 a ⟨(mem_nb.1 ha).2, (mem_nb.1 hg).2⟩
        have haeq : a = m2 := by
          by_contra hne; exact haG (by rw [hGAu2]; exact mem_erase.2 ⟨hne, (mem_nb.1 ha).1⟩)
        exact haeq ▸ ha
      have hr2_u2 : (H.RB u2).card = 2 := by
        have h1 := (H.R2B (H.GA2_O ha2) (H.GA2_O hb2) e2'.ne (H.HB_card ha2H) (H.HB_card hb2H))
        by_cases he : u2 = a2
        · rw [he]; exact h1.2
        · exact (H.R2B hu2O (H.GA2_O ha2) he (H.HB_card hu2H) (H.HB_card ha2H)).2
      have hgb1_u2 : (H.GB u2).card = 1 := by
        have hbb : (H.BB u2).card = 0 := by
          by_contra h0
          exact (Finset.disjoint_left.1 H.disj_UA_UB hu2UA) (mem_filter.2 ⟨hu2O, card_pos.1 (by omega)⟩)
        have := H.sumB hu2O; omega
      have hgb2_z : (H.GB z).card = 2 := by
        have hsub : H.GB u2 ∪ H.GB z ⊆ H.B := union_subset (nb_sub c H.G u2 H.B) (nb_sub c H.G z H.B)
        have := card_le_card hsub; rw [card_union_of_disjoint hdu2z, H.cB] at this; omega
      obtain ⟨b0, hb0B, hb0G, hGBz⟩ := H.GB_eq_erase hgb2_z
      by_cases hzUA : z ∈ H.UA
      · have hm0B_z : m0 ∈ H.BA z := by
          obtain ⟨a, ha⟩ := (mem_filter.1 hzUA).2
          have haG : a ∉ H.GA z := fun hg => H.dBG z a ⟨(mem_nb.1 ha).2, (mem_nb.1 hg).2⟩
          have haeq : a = m0 := by
            by_contra hne; exact haG (by rw [hGA0]; exact mem_erase.2 ⟨hne, (mem_nb.1 ha).1⟩)
          exact haeq ▸ ha
        have hnb_zu2 : ¬ (c H.Bl).Adj z u2 := fun e => hm02 (H.F2A hzO hu2O hu2z.symm e hm0B_z hm2B_u2)
        have hr_zu2 : (c H.R).Adj z u2 := H.isR hu2z.symm hnb_zu2 hngzu2
        have hrbz : H.RB z = ∅ := by
          ext b; simp only [notMem_empty, iff_false]; intro hbz
          have h2 : 0 < ((H.RB u2).erase b).card := by
            have := pred_card_le_card_erase (s := H.RB u2) (a := b); omega
          obtain ⟨b', hb'⟩ := card_pos.1 h2; rw [mem_erase] at hb'
          exact hb'.1 (H.R1B hzO hu2O hu2z.symm hr_zu2 hbz hb'.2).symm
        have hbbz : (H.BB z).card = 0 := by
          by_contra h0
          exact (Finset.disjoint_left.1 H.disj_UA_UB hzUA) (mem_filter.2 ⟨hzO, card_pos.1 (by omega)⟩)
        have := H.sumB hzO; rw [hrbz, card_empty, hbbz, hgb2_z] at this; omega
      ·
        have hrm0_z : m0 ∈ H.RA z := H.mem_RA_of_not_UA hzO hm0A hm0G hzUA
        have hb_za1 : (c H.Bl).Adj z a1 := H.isBl h1z'.symm
          (fun e => hm01 (H.R1A hzO (H.GA2_O ha1) h1z'.symm e hrm0_z hrm1_a1)) hng_z1
        have hb_zb1 : (c H.Bl).Adj z b1 := H.isBl h2z'.symm
          (fun e => hm01 (H.R1A hzO (H.GA2_O hb1) h2z'.symm e hrm0_z hrm1_b1)) hng_z2
        have hnb_zu2 : ¬ (c H.Bl).Adj z u2 := fun e =>
          let ⟨b1', hb1'⟩ := (mem_filter.1 ha1B).2
          H.F3 hu2O hzO (H.GA2_O ha1) hu2z h1z'.symm
            (fun h => (Finset.disjoint_left.1 H.disj_UA_UB hu2UA) (h ▸ ha1B))
            e.symm hb_za1 hm2B_u2 hb1'
        have hr_zu2 : (c H.R).Adj z u2 := H.isR hu2z.symm hnb_zu2 hngzu2
        have hrbz : H.RB z = ∅ := by
          ext b; simp only [notMem_empty, iff_false]; intro hbz
          have h2 : 0 < ((H.RB u2).erase b).card := by
            have := pred_card_le_card_erase (s := H.RB u2) (a := b); omega
          obtain ⟨b', hb'⟩ := card_pos.1 h2; rw [mem_erase] at hb'
          exact hb'.1 (H.R1B hzO hu2O hu2z.symm hr_zu2 hbz hb'.2).symm
        have hbbz_pos : 0 < (H.BB z).card := by
          have := H.sumB hzO; rw [hrbz, card_empty, hgb2_z] at this; omega
        obtain ⟨bz, hbz⟩ := card_pos.1 hbbz_pos
        have hba1_eq : H.BB a1 = {bz} := by
          ext b; simp only [mem_singleton]
          constructor
          · intro hb; exact (H.F2B hzO (H.GA2_O ha1) h1z'.symm hb_za1 hbz hb).symm
          · intro h; subst h
            obtain ⟨b', hb'⟩ := (mem_filter.1 ha1B).2
            exact (H.F2B hzO (H.GA2_O ha1) h1z'.symm hb_za1 hbz hb') ▸ hb'
        have hbb1_eq : H.BB b1 = {bz} := by
          ext b; simp only [mem_singleton]
          constructor
          · intro hb; exact (H.F2B hzO (H.GA2_O hb1) h2z'.symm hb_zb1 hbz hb).symm
          · intro h; subst h
            obtain ⟨b', hb'⟩ := (mem_filter.1 hb1B).2
            exact (H.F2B hzO (H.GA2_O hb1) h2z'.symm hb_zb1 hbz hb') ▸ hb'
        have hra1_2 : (H.RB a1).card = 2 := by
          have := H.sumB (H.GA2_O ha1); rw [hem1, card_empty, hba1_eq, card_singleton] at this; omega
        have hrb1_2 : (H.RB b1).card = 2 := by
          have := H.sumB (H.GA2_O hb1); rw [hem2, card_empty, hbb1_eq, card_singleton] at this; omega
        have ha1H : a1 ∈ H.HB := mem_filter.2 ⟨H.GA2_O ha1, by omega⟩
        have hb1H : b1 ∈ H.HB := mem_filter.2 ⟨H.GA2_O hb1, by omega⟩
        exact (Finset.disjoint_left.1 (H.HB_disj_RA ha1H hb1H e1'.ne) hrm1_a1) hrm1_b1
    rcases ha2b2_UA with ha2UA | hb2UA
    · exact kill_u2 a2 ha2 ha2H ha2UA h3z' hGA2 hng_z3 hgb_a2
        (H.nuclear_GA ha2 hb2 hzA e2'.ne h3z' h4z' e2').1
    · exact kill_u2 b2 hb2 hb2H hb2UA h4z' (ga2.2.1 ▸ hGA2) hng_z4 hgb_b2
        (H.nuclear_GA ha2 hb2 hzA e2'.ne h3z' h4z' e2').2
  have h0 : S1.card = 0 ∨ S2.card = 0 := by omega
  rcases h0 with h10 | h20
  · have he := card_eq_zero.1 h10
    have he1 : H.GB x1 = ∅ := subset_empty.1 (he ▸ subset_union_left)
    have he2 : H.GB y1 = ∅ := subset_empty.1 (he ▸ subset_union_right)
    exact core x1 y1 x2 y2 hx1 hy1 hx2 hy2 h1z h2z h3z h4z h13 h14 h23 h24 e1 e2 he1 he2 (show S2.card ≤ 1 by omega)
  · have he := card_eq_zero.1 h20
    have he1 : H.GB x2 = ∅ := subset_empty.1 (he ▸ subset_union_left)
    have he2 : H.GB y2 = ∅ := subset_empty.1 (he ▸ subset_union_right)
    exact core x2 y2 x1 y1 hx2 hy2 hx1 hy1 h3z h4z h1z h2z h13.symm h23.symm h14.symm h24.symm
      e2 e1 he1 he2 (show S1.card ≤ 1 by omega)

theorem Q3 {z x1 y1 x2 y2 : Fin 17} (hz : z ∈ H.G2)
    (hx1 : x1 ∈ H.GA') (hy1 : y1 ∈ H.GA') (hx2 : x2 ∈ H.GB') (hy2 : y2 ∈ H.GB')
    (e1 : (c H.G).Adj x1 y1) (e2 : (c H.G).Adj x2 y2) : False := by
  have hzA := (mem_inter.1 hz).1; have hzB := (mem_inter.1 hz).2
  have hx1A := (mem_sdiff.1 hx1).1; have hy1A := (mem_sdiff.1 hy1).1
  have hx2B := (mem_sdiff.1 hx2).1; have hy2B := (mem_sdiff.1 hy2).1
  have h1z : x1 ≠ z := fun h => (mem_sdiff.1 hx1).2 (h ▸ hzB)
  have h2z : y1 ≠ z := fun h => (mem_sdiff.1 hy1).2 (h ▸ hzB)
  have h3z : x2 ≠ z := fun h => (mem_sdiff.1 hx2).2 (h ▸ hzA)
  have h4z : y2 ≠ z := fun h => (mem_sdiff.1 hy2).2 (h ▸ hzA)
  have h13 : x1 ≠ x2 := fun h => (mem_sdiff.1 hx2).2 (h ▸ hx1A)
  have h14 : x1 ≠ y2 := fun h => (mem_sdiff.1 hy2).2 (h ▸ hx1A)
  have h23 : y1 ≠ x2 := fun h => (mem_sdiff.1 hx2).2 (h ▸ hy1A)
  have h24 : y1 ≠ y2 := fun h => (mem_sdiff.1 hy2).2 (h ▸ hy1A)
  have gA := H.gEdge_GA hx1A hy1A hzA e1.ne h1z h2z e1
  have gB := H.gEdge_GB hx2B hy2B hzB e2.ne h3z h4z e2
  have nA := H.nuclear_GA hx1A hy1A hzA e1.ne h1z h2z e1
  have nB := H.nuclear_GB hx2B hy2B hzB e2.ne h3z h4z e2
  obtain ⟨a1, ha1A, ha1G, hGA1⟩ := H.GA_eq_erase gA.1
  obtain ⟨a0, ha0A, ha0G, hGA0⟩ := H.GA_eq_erase gA.2.2.1
  obtain ⟨b2, hb2B, hb2G, hGB2⟩ := H.GB_eq_erase gB.1
  obtain ⟨b0, hb0B, hb0G, hGB0⟩ := H.GB_eq_erase gB.2.2.1
  have ha01 : a0 ≠ a1 := fun h => gA.2.2.2 (by rw [hGA0, hGA1, h])
  have hb02 : b0 ≠ b2 := fun h => gB.2.2.2 (by rw [hGB0, hGB2, h])
  have hsubB1 : ∀ u ∈ ({x1, y1} : Finset (Fin 17)), H.GB u ⊆ {b0} := by
    intro u hu b hb
    simp only [mem_insert, mem_singleton] at hu
    have hnbz : b ∉ H.GB z := by
      rcases hu with rfl | rfl
      · exact Finset.disjoint_left.1 nA.1 hb
      · exact Finset.disjoint_left.1 nA.2 hb
    rw [mem_singleton]; by_contra hne
    exact hnbz (by rw [hGB0]; exact mem_erase.2 ⟨hne, (mem_nb.1 hb).1⟩)
  have hsubA2 : ∀ u ∈ ({x2, y2} : Finset (Fin 17)), H.GA u ⊆ {a0} := by
    intro u hu a ha
    simp only [mem_insert, mem_singleton] at hu
    have hnaz : a ∉ H.GA z := by
      rcases hu with rfl | rfl
      · exact Finset.disjoint_left.1 nB.1 ha
      · exact Finset.disjoint_left.1 nB.2 ha
    rw [mem_singleton]; by_contra hne
    exact hnaz (by rw [hGA0]; exact mem_erase.2 ⟨hne, (mem_nb.1 ha).1⟩)
  have hkill_ab : ∀ u ∈ ({x1, y1} : Finset (Fin 17)), ∀ v ∈ ({x2, y2} : Finset (Fin 17)),
      b0 ∈ H.GB u → a0 ∈ H.GA v → False := by
    intro u hu v hv hbu hav
    have huO : u ∈ H.O := by
      simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
      exacts [H.GA2_O hx1A, H.GA2_O hy1A]
    have ha0u : a0 ∈ H.GA u := by
      simp only [mem_insert, mem_singleton] at hu
      have : H.GA u = H.A.erase a1 := by
        rcases hu with rfl | rfl; exacts [hGA1, gA.2.1 ▸ hGA1]
      rw [this]; exact mem_erase.2 ⟨ha01, ha0A⟩
    have hb0x2 : b0 ∈ H.GB x2 := by rw [hGB2]; exact mem_erase.2 ⟨hb02, hb0B⟩
    have hb0y2 : b0 ∈ H.GB y2 := by rw [← gB.2.1, hGB2]; exact mem_erase.2 ⟨hb02, hb0B⟩
    have hux2 : x2 ≠ u := by
      simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
      exacts [h13.symm, h23.symm]
    have huy2 : y2 ≠ u := by
      simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
      exacts [h14.symm, h24.symm]
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · have := H.GR_G (H.GB2_O hx2B) (H.GB2_O hy2B) huO e2.ne hux2 huy2 e2
        (by rw [GS_eq_union]; exact mem_union.2 (Or.inl hav))
        (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha0u))
        (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hbu))
        (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb0y2))
      exact H.neAB ha0A hb0B this
    · have := H.GR_G (H.GB2_O hx2B) (H.GB2_O hy2B) huO e2.ne hux2 huy2 e2
        (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb0x2))
        (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hbu))
        (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha0u))
        (by rw [GS_eq_union]; exact mem_union.2 (Or.inl hav))
      exact H.neAB ha0A hb0B this.symm
  have asymmetric : ∀ (H' : Hyp c), ∀ z' x1' y1' x2' y2' : Fin 17,
      z' ∈ H'.G2 → x1' ∈ H'.GA' → y1' ∈ H'.GA' → x2' ∈ H'.GB' → y2' ∈ H'.GB' →
      (c H'.G).Adj x1' y1' → (c H'.G).Adj x2' y2' → z' ∉ H'.UB → False := by
    intro H' z' x1' y1' x2' y2' hz' hx1' hy1' hx2' hy2' e1' e2' hz'nUB
    have hzA' := (mem_inter.1 hz').1; have hzB' := (mem_inter.1 hz').2
    have hx1A' := (mem_sdiff.1 hx1').1; have hy1A' := (mem_sdiff.1 hy1').1
    have hx2B' := (mem_sdiff.1 hx2').1; have hy2B' := (mem_sdiff.1 hy2').1
    have h1z' : x1' ≠ z' := fun h => (mem_sdiff.1 hx1').2 (h ▸ hzB')
    have h2z' : y1' ≠ z' := fun h => (mem_sdiff.1 hy1').2 (h ▸ hzB')
    have h3z' : x2' ≠ z' := fun h => (mem_sdiff.1 hx2').2 (h ▸ hzA')
    have h4z' : y2' ≠ z' := fun h => (mem_sdiff.1 hy2').2 (h ▸ hzA')
    have h13' : x1' ≠ x2' := fun h => (mem_sdiff.1 hx2').2 (h ▸ hx1A')
    have h14' : x1' ≠ y2' := fun h => (mem_sdiff.1 hy2').2 (h ▸ hx1A')
    have h23' : y1' ≠ x2' := fun h => (mem_sdiff.1 hx2').2 (h ▸ hy1A')
    have h24' : y1' ≠ y2' := fun h => (mem_sdiff.1 hy2').2 (h ▸ hy1A')
    have gA' := H'.gEdge_GA hx1A' hy1A' hzA' e1'.ne h1z' h2z' e1'
    have gB' := H'.gEdge_GB hx2B' hy2B' hzB' e2'.ne h3z' h4z' e2'
    have nA' := H'.nuclear_GA hx1A' hy1A' hzA' e1'.ne h1z' h2z' e1'
    have nB' := H'.nuclear_GB hx2B' hy2B' hzB' e2'.ne h3z' h4z' e2'
    obtain ⟨a1', ha1A', ha1G', hGA1'⟩ := H'.GA_eq_erase gA'.1
    obtain ⟨a0', ha0A', ha0G', hGA0'⟩ := H'.GA_eq_erase gA'.2.2.1
    obtain ⟨b2', hb2B', hb2G', hGB2'⟩ := H'.GB_eq_erase gB'.1
    obtain ⟨b0', hb0B', hb0G', hGB0'⟩ := H'.GB_eq_erase gB'.2.2.1
    have ha01' : a0' ≠ a1' := fun h => gA'.2.2.2 (by rw [hGA0', hGA1', h])
    have hb02' : b0' ≠ b2' := fun h => gB'.2.2.2 (by rw [hGB0', hGB2', h])
    have hzO' := H'.GA2_O hzA'
    have hrb0_z' : b0' ∈ H'.RB z' := H'.mem_RB_of_not_UB hzO' hb0B' hb0G' hz'nUB
    have hng_z1' : ¬ (c H'.G).Adj z' x1' := fun e => h2z' (H'.GA2_deg_le1 hx1A' hy1A' hzA' e1' e.symm)
    have hng_z2' : ¬ (c H'.G).Adj z' y1' := fun e => h1z' (H'.GA2_deg_le1 hy1A' hx1A' hzA' e1'.symm e.symm)
    have hng_z3' : ¬ (c H'.G).Adj z' x2' := fun e => h4z' (H'.swap.GA2_deg_le1 (H'.swap_GA2.symm ▸ hx2B') (H'.swap_GA2.symm ▸ hy2B') (H'.swap_GA2.symm ▸ hzB') e2' e.symm)
    have hng_z4' : ¬ (c H'.G).Adj z' y2' := fun e => h3z' (H'.swap.GA2_deg_le1 (H'.swap_GA2.symm ▸ hy2B') (H'.swap_GA2.symm ▸ hx2B') (H'.swap_GA2.symm ▸ hzB') e2'.symm e.symm)
    have hsubB1' : ∀ u ∈ ({x1', y1'} : Finset (Fin 17)), H'.GB u ⊆ {b0'} := by
      intro u hu b hb
      simp only [mem_insert, mem_singleton] at hu
      have hnbz : b ∉ H'.GB z' := by
        rcases hu with rfl | rfl; exacts [Finset.disjoint_left.1 nA'.1 hb, Finset.disjoint_left.1 nA'.2 hb]
      rw [mem_singleton]; by_contra hne
      exact hnbz (by rw [hGB0']; exact mem_erase.2 ⟨hne, (mem_nb.1 hb).1⟩)
    have hsubA2' : ∀ u ∈ ({x2', y2'} : Finset (Fin 17)), H'.GA u ⊆ {a0'} := by
      intro u hu a ha
      simp only [mem_insert, mem_singleton] at hu
      have hnaz : a ∉ H'.GA z' := by
        rcases hu with rfl | rfl; exacts [Finset.disjoint_left.1 nB'.1 ha, Finset.disjoint_left.1 nB'.2 ha]
      rw [mem_singleton]; by_contra hne
      exact hnaz (by rw [hGA0']; exact mem_erase.2 ⟨hne, (mem_nb.1 ha).1⟩)
    have mkHA : ∀ u2 ∈ ({x2', y2'} : Finset (Fin 17)), u2 ∉ H'.UA → u2 ∈ H'.HA := by
      intro u2 hu2 hnUA
      have hu2O : u2 ∈ H'.O := by
        simp only [mem_insert, mem_singleton] at hu2; rcases hu2 with rfl | rfl
        exacts [H'.GB2_O hx2B', H'.GB2_O hy2B']
      have hba : (H'.BA u2).card = 0 := by
        by_contra h0; exact hnUA (mem_filter.2 ⟨hu2O, card_pos.1 (by omega)⟩)
      have hga : (H'.GA u2).card ≤ 1 := by simpa using card_le_card (hsubA2' u2 hu2)
      have := H'.sumA hu2O; exact mem_filter.2 ⟨hu2O, by omega⟩
    have mkHB : ∀ u1 ∈ ({x1', y1'} : Finset (Fin 17)), u1 ∉ H'.UB → u1 ∈ H'.HB := by
      intro u1 hu1 hnUB
      have hu1O : u1 ∈ H'.O := by
        simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl
        exacts [H'.GA2_O hx1A', H'.GA2_O hy1A']
      have hbb : (H'.BB u1).card = 0 := by
        by_contra h0; exact hnUB (mem_filter.2 ⟨hu1O, card_pos.1 (by omega)⟩)
      have hgb : (H'.GB u1).card ≤ 1 := by simpa using card_le_card (hsubB1' u1 hu1)
      have := H'.sumB hu1O; exact mem_filter.2 ⟨hu1O, by omega⟩
    by_cases hzUA' : z' ∈ H'.UA
    · have ha0B_z' : a0' ∈ H'.BA z' := by
        obtain ⟨a, ha⟩ := (mem_filter.1 hzUA').2
        have haG : a ∉ H'.GA z' := fun hg => H'.dBG z' a ⟨(mem_nb.1 ha).2, (mem_nb.1 hg).2⟩
        have haeq : a = a0' := by
          by_contra hne; exact haG (by rw [hGA0']; exact mem_erase.2 ⟨hne, (mem_nb.1 ha).1⟩)
        exact haeq ▸ ha
      have hx2HA : x2' ∈ H'.HA := by
        by_cases h : x2' ∈ H'.UA
        · have hx2O := H'.GB2_O hx2B'
          have hrb2 : b2' ∈ H'.RB x2' := H'.mem_RB_of_not_UB hx2O hb2B' hb2G'
            (fun hB => (Finset.disjoint_left.1 H'.disj_UA_UB h) hB)
          have hbzx2 : (c H'.Bl).Adj z' x2' := H'.isBl h3z'.symm
            (fun e => hb02' (H'.R1B hzO' hx2O h3z'.symm e hrb0_z' hrb2)) hng_z3'
          have hba_eq : H'.BA x2' = {a0'} := by
            ext a; simp only [mem_singleton]
            constructor
            · intro ha; exact (H'.F2A hzO' hx2O h3z'.symm hbzx2 ha0B_z' ha).symm
            · intro ha; subst ha
              obtain ⟨a', ha'⟩ := (mem_filter.1 h).2
              exact (H'.F2A hzO' hx2O h3z'.symm hbzx2 ha0B_z' ha') ▸ ha'
          have hga0 : H'.GA x2' = ∅ := by
            ext a; simp only [notMem_empty, iff_false]; intro ha
            have ha0 : a = a0' := mem_singleton.1 (hsubA2' x2' (mem_insert_self _ _) ha)
            subst ha0
            have : a ∈ H'.BA x2' := by rw [hba_eq]; exact mem_singleton_self _
            exact H'.dBG x2' a ⟨(mem_nb.1 this).2, (mem_nb.1 ha).2⟩
          have := H'.sumA hx2O; rw [hba_eq, card_singleton, hga0, card_empty] at this
          exact mem_filter.2 ⟨hx2O, by omega⟩
        · exact mkHA x2' (mem_insert_self _ _) h
      have hy2HA : y2' ∈ H'.HA := by
        by_cases h : y2' ∈ H'.UA
        · have hy2O := H'.GB2_O hy2B'
          have hrb2 : b2' ∈ H'.RB y2' := H'.mem_RB_of_not_UB hy2O hb2B' (gB'.2.1 ▸ hb2G')
            (fun hB => (Finset.disjoint_left.1 H'.disj_UA_UB h) hB)
          have hbzy2 : (c H'.Bl).Adj z' y2' := H'.isBl h4z'.symm
            (fun e => hb02' (H'.R1B hzO' hy2O h4z'.symm e hrb0_z' hrb2)) hng_z4'
          have hba_eq : H'.BA y2' = {a0'} := by
            ext a; simp only [mem_singleton]
            constructor
            · intro ha; exact (H'.F2A hzO' hy2O h4z'.symm hbzy2 ha0B_z' ha).symm
            · intro ha; subst ha
              obtain ⟨a', ha'⟩ := (mem_filter.1 h).2
              exact (H'.F2A hzO' hy2O h4z'.symm hbzy2 ha0B_z' ha') ▸ ha'
          have hga0 : H'.GA y2' = ∅ := by
            ext a; simp only [notMem_empty, iff_false]; intro ha
            have ha0 : a = a0' := mem_singleton.1 (hsubA2' y2' (mem_insert_of_mem (mem_singleton_self _)) ha)
            subst ha0
            have : a ∈ H'.BA y2' := by rw [hba_eq]; exact mem_singleton_self _
            exact H'.dBG y2' a ⟨(mem_nb.1 this).2, (mem_nb.1 ha).2⟩
          have := H'.sumA hy2O; rw [hba_eq, card_singleton, hga0, card_empty] at this
          exact mem_filter.2 ⟨hy2O, by omega⟩
        · exact mkHA y2' (mem_insert_of_mem (mem_singleton_self _)) h
      have h2_UB : x2' ∈ H'.UB ∨ y2' ∈ H'.UB := by
        by_contra hno; push Not at hno
        have h1 := H'.mem_RB_of_not_UB (H'.GB2_O hx2B') hb2B' hb2G' hno.1
        have h2 := H'.mem_RB_of_not_UB (H'.GB2_O hy2B') hb2B' (gB'.2.1 ▸ hb2G') hno.2
        exact (Finset.disjoint_left.1 (H'.HA_disj_RB hx2HA hy2HA e2'.ne) h1) h2
      have no_u1_UB : ∀ u1 ∈ ({x1', y1'} : Finset (Fin 17)), u1 ∈ H'.UB → False := by
        intro u1 hu1 hu1B
        have hu1O : u1 ∈ H'.O := by
          simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl
          exacts [H'.GA2_O hx1A', H'.GA2_O hy1A']
        have hu1_GA : H'.GA u1 = H'.A.erase a1' := by
          simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl
          exacts [hGA1', gA'.2.1 ▸ hGA1']
        have hra1 : a1' ∈ H'.RA u1 := H'.mem_RA_of_not_UA hu1O ha1A'
          (by rw [hu1_GA]; exact notMem_erase _ _)
          (fun h => (Finset.disjoint_left.1 H'.disj_UA_UB h) hu1B)
        have h1z_u : u1 ≠ z' := by
          simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl; exacts [h1z', h2z']
        have hng_zu : ¬ (c H'.G).Adj z' u1 := by
          simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl; exacts [hng_z1', hng_z2']
        have kill_v2 : ∀ v2 ∈ ({x2', y2'} : Finset (Fin 17)), v2 ∈ H'.HA → v2 ∈ H'.UB → False := by
          intro v2 hv2 hv2H hv2B
          have hv2O := H'.HA_O hv2H
          have huv : u1 ≠ v2 := by
            simp only [mem_insert, mem_singleton] at hu1 hv2
            rcases hu1 with rfl | rfl <;> rcases hv2 with rfl | rfl
            exacts [h13', h14', h23', h24']
          have hng_uv : ¬ (c H'.G).Adj u1 v2 := by
            simp only [mem_insert, mem_singleton] at hu1 hv2
            rcases hu1 with rfl | rfl <;> rcases hv2 with rfl | rfl
            exacts [H'.no_cross_of_G2 hz' hx1' hx2', H'.no_cross_of_G2 hz' hx1' hy2',
              H'.no_cross_of_G2 hz' hy1' hx2', H'.no_cross_of_G2 hz' hy1' hy2']
          have hnr_uv : ¬ (c H'.R).Adj u1 v2 := by
            intro e
            have h2 : 0 < ((H'.RA v2).erase a1').card := by
              have := pred_card_le_card_erase (s := H'.RA v2) (a := a1'); have := H'.HA_card hv2H; omega
            obtain ⟨a', ha'⟩ := card_pos.1 h2; rw [mem_erase] at ha'
            exact ha'.1 (H'.R1A hu1O hv2O huv e hra1 ha'.2).symm
          have hbuv : (c H'.Bl).Adj u1 v2 := H'.isBl huv hnr_uv hng_uv
          have hv2_GB : H'.GB v2 = H'.B.erase b2' := by
            simp only [mem_insert, mem_singleton] at hv2; rcases hv2 with rfl | rfl
            exacts [hGB2', gB'.2.1 ▸ hGB2']
          have hb2_v2 : b2' ∈ H'.BB v2 := by
            obtain ⟨b, hb⟩ := (mem_filter.1 hv2B).2
            have hng : b ∉ H'.GB v2 := fun hg => H'.dBG v2 b ⟨(mem_nb.1 hb).2, (mem_nb.1 hg).2⟩
            have hbeq : b = b2' := by
              by_contra hne; exact hng (by rw [hv2_GB]; exact mem_erase.2 ⟨hne, (mem_nb.1 hb).1⟩)
            exact hbeq ▸ hb
          have hbu1_eq : H'.BB u1 = {b2'} := by
            ext b; simp only [mem_singleton]
            constructor
            · intro hb; exact H'.F2B hu1O hv2O huv hbuv hb hb2_v2
            · intro h; subst h
              obtain ⟨b', hb'⟩ := (mem_filter.1 hu1B).2
              exact (H'.F2B hu1O hv2O huv hbuv hb' hb2_v2) ▸ hb'
          obtain ⟨b1', hb1B', hb1_0, hb1_2⟩ := third3 H'.cB (a := b0') (a' := b2')
          have hrb1_u1 : b1' ∈ H'.RB u1 := by
            have hnb : ¬ (c H'.Bl).Adj u1 b1' := fun e => by
              have : b1' ∈ H'.BB u1 := mem_nb.2 ⟨hb1B', e⟩
              rw [hbu1_eq, mem_singleton] at this; exact hb1_2 this
            have hng : ¬ (c H'.G).Adj u1 b1' := fun e => by
              have : b1' ∈ H'.GB u1 := mem_nb.2 ⟨hb1B', e⟩
              have := mem_singleton.1 (hsubB1' u1 hu1 this); exact hb1_0 this
            exact mem_nb.2 ⟨hb1B', H'.isR (H'.neOB hu1O hb1B') hnb hng⟩
          have hnb_zu : ¬ (c H'.Bl).Adj z' u1 := fun e =>
            H'.F3 hzO' hu1O hv2O h1z_u.symm huv (fun h => (Finset.disjoint_left.1 H'.disj_UA_UB hzUA') (h ▸ hv2B))
              e hbuv ha0B_z' hb2_v2
          have hr_zu : (c H'.R).Adj z' u1 := H'.isR h1z_u.symm hnb_zu hng_zu
          exact hb1_0.symm (H'.R1B hzO' hu1O h1z_u.symm hr_zu hrb0_z' hrb1_u1)
        rcases h2_UB with hx2B | hy2B
        · exact kill_v2 x2' (mem_insert_self _ _) hx2HA hx2B
        · exact kill_v2 y2' (mem_insert_of_mem (mem_singleton_self _)) hy2HA hy2B
      have hx1HB := mkHB x1' (mem_insert_self _ _) (no_u1_UB x1' (mem_insert_self _ _))
      have hy1HB := mkHB y1' (mem_insert_of_mem (mem_singleton_self _)) (no_u1_UB y1' (mem_insert_of_mem (mem_singleton_self _)))
      have h1_UA : x1' ∈ H'.UA ∨ y1' ∈ H'.UA := by
        by_contra hno; push Not at hno
        have h1 := H'.mem_RA_of_not_UA (H'.GA2_O hx1A') ha1A' ha1G' hno.1
        have h2 := H'.mem_RA_of_not_UA (H'.GA2_O hy1A') ha1A' (gA'.2.1 ▸ ha1G') hno.2
        exact (Finset.disjoint_left.1 (H'.HB_disj_RA hx1HB hy1HB e1'.ne) h1) h2
      have kill_u1_UA : ∀ u1 ∈ ({x1', y1'} : Finset (Fin 17)), u1 ∈ H'.HB → u1 ∈ H'.UA → False := by
        intro u1 hu1 hu1H hu1UA
        have hu1O := H'.HB_O hu1H
        have hu1_GA : H'.GA u1 = H'.A.erase a1' := by
          simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl
          exacts [hGA1', gA'.2.1 ▸ hGA1']
        have ha1B_u1 : a1' ∈ H'.BA u1 := by
          obtain ⟨a, ha⟩ := (mem_filter.1 hu1UA).2
          have haG : a ∉ H'.GA u1 := fun hg => H'.dBG u1 a ⟨(mem_nb.1 ha).2, (mem_nb.1 hg).2⟩
          have haeq : a = a1' := by
            by_contra hne; exact haG (by rw [hu1_GA]; exact mem_erase.2 ⟨hne, (mem_nb.1 ha).1⟩)
          exact haeq ▸ ha
        have h1z_u : u1 ≠ z' := by
          simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl; exacts [h1z', h2z']
        have hng_zu : ¬ (c H'.G).Adj z' u1 := by
          simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl; exacts [hng_z1', hng_z2']
        have hnb_zu : ¬ (c H'.Bl).Adj z' u1 := fun e => ha01' (H'.F2A hzO' hu1O h1z_u.symm e ha0B_z' ha1B_u1)
        have hnr_zu : ¬ (c H'.R).Adj z' u1 := by
          intro e
          have h2 : 0 < ((H'.RB u1).erase b0').card := by
            have := pred_card_le_card_erase (s := H'.RB u1) (a := b0'); have := H'.HB_card hu1H; omega
          obtain ⟨b', hb'⟩ := card_pos.1 h2; rw [mem_erase] at hb'
          exact hb'.1 (H'.R1B hzO' hu1O h1z_u.symm e hrb0_z' hb'.2).symm
        exact hng_zu (H'.isG h1z_u.symm hnr_zu hnb_zu)
      rcases h1_UA with hx1UA | hy1UA
      · exact kill_u1_UA x1' (mem_insert_self _ _) hx1HB hx1UA
      · exact kill_u1_UA y1' (mem_insert_of_mem (mem_singleton_self _)) hy1HB hy1UA
    ·
      have hra0_z' : a0' ∈ H'.RA z' := H'.mem_RA_of_not_UA hzO' ha0A' ha0G' hzUA'
      have hb_z_u1 : ∀ u1 ∈ ({x1', y1'} : Finset (Fin 17)), (c H'.Bl).Adj z' u1 := by
        intro u1 hu1
        have hu1O : u1 ∈ H'.O := by
          simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl
          exacts [H'.GA2_O hx1A', H'.GA2_O hy1A']
        have h1z_u : u1 ≠ z' := by
          simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl; exacts [h1z', h2z']
        have hng_zu : ¬ (c H'.G).Adj z' u1 := by
          simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl; exacts [hng_z1', hng_z2']
        have hnr : ¬ (c H'.R).Adj z' u1 := by
          intro e
          by_cases hU : u1 ∈ H'.UA
          · have hH := mkHB u1 hu1 (fun hB => (Finset.disjoint_left.1 H'.disj_UA_UB hU) hB)
            have h2 : 0 < ((H'.RB u1).erase b0').card := by
              have := pred_card_le_card_erase (s := H'.RB u1) (a := b0'); have := H'.HB_card hH; omega
            obtain ⟨b', hb'⟩ := card_pos.1 h2; rw [mem_erase] at hb'
            exact hb'.1 (H'.R1B hzO' hu1O h1z_u.symm e hrb0_z' hb'.2).symm
          · have hu1_GA : H'.GA u1 = H'.A.erase a1' := by
              simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl
              exacts [hGA1', gA'.2.1 ▸ hGA1']
            have hr1 := H'.mem_RA_of_not_UA hu1O ha1A' (by rw [hu1_GA]; exact notMem_erase _ _) hU
            exact ha01' (H'.R1A hzO' hu1O h1z_u.symm e hra0_z' hr1)
        exact H'.isBl h1z_u.symm hnr hng_zu
      have hb_z_u2 : ∀ u2 ∈ ({x2', y2'} : Finset (Fin 17)), (c H'.Bl).Adj z' u2 := by
        intro u2 hu2
        have hu2O : u2 ∈ H'.O := by
          simp only [mem_insert, mem_singleton] at hu2; rcases hu2 with rfl | rfl
          exacts [H'.GB2_O hx2B', H'.GB2_O hy2B']
        have h2z_u : u2 ≠ z' := by
          simp only [mem_insert, mem_singleton] at hu2; rcases hu2 with rfl | rfl; exacts [h3z', h4z']
        have hng_zu : ¬ (c H'.G).Adj z' u2 := by
          simp only [mem_insert, mem_singleton] at hu2; rcases hu2 with rfl | rfl; exacts [hng_z3', hng_z4']
        have hnr : ¬ (c H'.R).Adj z' u2 := by
          intro e
          by_cases hU : u2 ∈ H'.UB
          · have hH := mkHA u2 hu2 (fun hA => (Finset.disjoint_left.1 H'.disj_UA_UB hA) hU)
            have h2 : 0 < ((H'.RA u2).erase a0').card := by
              have := pred_card_le_card_erase (s := H'.RA u2) (a := a0'); have := H'.HA_card hH; omega
            obtain ⟨a', ha'⟩ := card_pos.1 h2; rw [mem_erase] at ha'
            exact ha'.1 (H'.R1A hzO' hu2O h2z_u.symm e hra0_z' ha'.2).symm
          · have hu2_GB : H'.GB u2 = H'.B.erase b2' := by
              simp only [mem_insert, mem_singleton] at hu2; rcases hu2 with rfl | rfl
              exacts [hGB2', gB'.2.1 ▸ hGB2']
            have hr2 := H'.mem_RB_of_not_UB hu2O hb2B' (by rw [hu2_GB]; exact notMem_erase _ _) hU
            exact hb02' (H'.R1B hzO' hu2O h2z_u.symm e hrb0_z' hr2)
        exact H'.isBl h2z_u.symm hnr hng_zu
      have hnoAB : (∀ u ∈ ({x1', y1', x2', y2'} : Finset (Fin 17)), u ∉ H'.UA) ∨
                   (∀ u ∈ ({x1', y1', x2', y2'} : Finset (Fin 17)), u ∉ H'.UB) := by
        by_contra hno; push Not at hno
        obtain ⟨⟨u, hu, huA⟩, ⟨v, hv, hvB⟩⟩ := hno
        have hbu : (c H'.Bl).Adj z' u := by
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact hb_z_u1 u (mem_insert_self _ _)
          · exact hb_z_u1 u (mem_insert_of_mem (mem_singleton_self _))
          · exact hb_z_u2 u (mem_insert_self _ _)
          · exact hb_z_u2 u (mem_insert_of_mem (mem_singleton_self _))
        have hbv : (c H'.Bl).Adj z' v := by
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact hb_z_u1 v (mem_insert_self _ _)
          · exact hb_z_u1 v (mem_insert_of_mem (mem_singleton_self _))
          · exact hb_z_u2 v (mem_insert_self _ _)
          · exact hb_z_u2 v (mem_insert_of_mem (mem_singleton_self _))
        obtain ⟨au, hau⟩ := (mem_filter.1 huA).2
        obtain ⟨bv, hbv'⟩ := (mem_filter.1 hvB).2
        have huv : u ≠ v := fun h => (Finset.disjoint_left.1 H'.disj_UA_UB huA) (h ▸ hvB)
        exact H'.F3 (mem_filter.1 huA).1 hzO' (mem_filter.1 hvB).1 hbu.ne.symm hbv.ne huv
          hbu.symm hbv hau hbv'
      have case2_noUA : ∀ (K : Hyp c), ∀ z0 p1 q1 p2 q2 : Fin 17,
          z0 ∈ K.G2 → p1 ∈ K.GA' → q1 ∈ K.GA' → p2 ∈ K.GB' → q2 ∈ K.GB' →
          (c K.G).Adj p1 q1 → (c K.G).Adj p2 q2 →
          p1 ∉ K.UA → q1 ∉ K.UA → p2 ∉ K.UA → q2 ∉ K.UA → False := by
        intro K z0 p1 q1 p2 q2 hz0 hp1 hq1 hp2 hq2 ep1 ep2 n1 n2 n3 n4
        have hz0A := (mem_inter.1 hz0).1; have hz0B := (mem_inter.1 hz0).2
        have hp1A := (mem_sdiff.1 hp1).1; have hq1A := (mem_sdiff.1 hq1).1
        have hp2B := (mem_sdiff.1 hp2).1; have hq2B := (mem_sdiff.1 hq2).1
        have k1z : p1 ≠ z0 := fun h => (mem_sdiff.1 hp1).2 (h ▸ hz0B)
        have k2z : q1 ≠ z0 := fun h => (mem_sdiff.1 hq1).2 (h ▸ hz0B)
        have k3z : p2 ≠ z0 := fun h => (mem_sdiff.1 hp2).2 (h ▸ hz0A)
        have k4z : q2 ≠ z0 := fun h => (mem_sdiff.1 hq2).2 (h ▸ hz0A)
        have k13 : p1 ≠ p2 := fun h => (mem_sdiff.1 hp2).2 (h ▸ hp1A)
        have k14 : p1 ≠ q2 := fun h => (mem_sdiff.1 hq2).2 (h ▸ hp1A)
        have k23 : q1 ≠ p2 := fun h => (mem_sdiff.1 hp2).2 (h ▸ hq1A)
        have k24 : q1 ≠ q2 := fun h => (mem_sdiff.1 hq2).2 (h ▸ hq1A)
        have kgA := K.gEdge_GA hp1A hq1A hz0A ep1.ne k1z k2z ep1
        have kgB := K.gEdge_GB hp2B hq2B hz0B ep2.ne k3z k4z ep2
        have knA := K.nuclear_GA hp1A hq1A hz0A ep1.ne k1z k2z ep1
        have knB := K.nuclear_GB hp2B hq2B hz0B ep2.ne k3z k4z ep2
        obtain ⟨ca1, hca1A, hca1G, hcGA1⟩ := K.GA_eq_erase kgA.1
        obtain ⟨ca0, hca0A, hca0G, hcGA0⟩ := K.GA_eq_erase kgA.2.2.1
        obtain ⟨cb2, hcb2B, hcb2G, hcGB2⟩ := K.GB_eq_erase kgB.1
        obtain ⟨cb0, hcb0B, hcb0G, hcGB0⟩ := K.GB_eq_erase kgB.2.2.1
        have hca01 : ca0 ≠ ca1 := fun h => kgA.2.2.2 (by rw [hcGA0, hcGA1, h])
        have hcb02 : cb0 ≠ cb2 := fun h => kgB.2.2.2 (by rw [hcGB0, hcGB2, h])
        have subA2 : ∀ u ∈ ({p2, q2} : Finset (Fin 17)), K.GA u ⊆ {ca0} := by
          intro u hu a ha; simp only [mem_insert, mem_singleton] at hu
          have hnaz : a ∉ K.GA z0 := by
            rcases hu with rfl | rfl; exacts [Finset.disjoint_left.1 knB.1 ha, Finset.disjoint_left.1 knB.2 ha]
          rw [mem_singleton]; by_contra hne
          exact hnaz (by rw [hcGA0]; exact mem_erase.2 ⟨hne, (mem_nb.1 ha).1⟩)
        have subB1 : ∀ u ∈ ({p1, q1} : Finset (Fin 17)), K.GB u ⊆ {cb0} := by
          intro u hu b hb; simp only [mem_insert, mem_singleton] at hu
          have hnbz : b ∉ K.GB z0 := by
            rcases hu with rfl | rfl; exacts [Finset.disjoint_left.1 knA.1 hb, Finset.disjoint_left.1 knA.2 hb]
          rw [mem_singleton]; by_contra hne
          exact hnbz (by rw [hcGB0]; exact mem_erase.2 ⟨hne, (mem_nb.1 hb).1⟩)
        have hp2HA : p2 ∈ K.HA := by
          have hO := K.GB2_O hp2B
          have hba : (K.BA p2).card = 0 := by by_contra h0; exact n3 (mem_filter.2 ⟨hO, card_pos.1 (by omega)⟩)
          have hga : (K.GA p2).card ≤ 1 := by simpa using card_le_card (subA2 p2 (mem_insert_self _ _))
          have := K.sumA hO; exact mem_filter.2 ⟨hO, by omega⟩
        have hq2HA : q2 ∈ K.HA := by
          have hO := K.GB2_O hq2B
          have hba : (K.BA q2).card = 0 := by by_contra h0; exact n4 (mem_filter.2 ⟨hO, card_pos.1 (by omega)⟩)
          have hga : (K.GA q2).card ≤ 1 := by simpa using card_le_card (subA2 q2 (mem_insert_of_mem (mem_singleton_self _)))
          have := K.sumA hO; exact mem_filter.2 ⟨hO, by omega⟩
        have hca0_p2 : ca0 ∈ K.GA p2 := by
          have h2 := (K.R2A (K.GB2_O hp2B) (K.GB2_O hq2B) ep2.ne (K.HA_card hp2HA) (K.HA_card hq2HA)).2
          have hba : (K.BA p2).card = 0 := by
            by_contra h0; exact n3 (mem_filter.2 ⟨K.GB2_O hp2B, card_pos.1 (by omega)⟩)
          have hga1 : (K.GA p2).card = 1 := by have := K.sumA (K.GB2_O hp2B); omega
          obtain ⟨a, ha⟩ := card_pos.1 (show 0 < (K.GA p2).card by omega)
          exact (mem_singleton.1 (subA2 p2 (mem_insert_self _ _) ha)) ▸ ha
        have hem_p1 : K.GB p1 = ∅ := by
          ext b; simp only [notMem_empty, iff_false]; intro hb
          have hb0 : b = cb0 := mem_singleton.1 (subB1 p1 (mem_insert_self _ _) hb)
          subst hb0
          have hca0_p1 : ca0 ∈ K.GA p1 := by rw [hcGA1]; exact mem_erase.2 ⟨hca01, hca0A⟩
          have hcb0_q2 : b ∈ K.GB q2 := by rw [← kgB.2.1, hcGB2]; exact mem_erase.2 ⟨hcb02, hcb0B⟩
          exact K.neAB hca0A hcb0B (K.GR_G (K.GB2_O hp2B) (K.GB2_O hq2B) (K.GA2_O hp1A)
            ep2.ne k13.symm k14.symm ep2
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inl hca0_p2))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inl hca0_p1))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hcb0_q2)))
        have hem_q1 : K.GB q1 = ∅ := by
          ext b; simp only [notMem_empty, iff_false]; intro hb
          have hb0 : b = cb0 := mem_singleton.1 (subB1 q1 (mem_insert_of_mem (mem_singleton_self _)) hb)
          subst hb0
          have hca0_q1 : ca0 ∈ K.GA q1 := by rw [← kgA.2.1, hcGA1]; exact mem_erase.2 ⟨hca01, hca0A⟩
          have hcb0_q2 : b ∈ K.GB q2 := by rw [← kgB.2.1, hcGB2]; exact mem_erase.2 ⟨hcb02, hcb0B⟩
          exact K.neAB hca0A hcb0B (K.GR_G (K.GB2_O hp2B) (K.GB2_O hq2B) (K.GA2_O hq1A)
            ep2.ne k23.symm k24.symm ep2
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inl hca0_p2))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inl hca0_q1))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hcb0_q2)))
        have h2B : p2 ∈ K.UB ∨ q2 ∈ K.UB := by
          by_contra hno; push Not at hno
          have h1 := K.mem_RB_of_not_UB (K.GB2_O hp2B) hcb2B hcb2G hno.1
          have h2 := K.mem_RB_of_not_UB (K.GB2_O hq2B) hcb2B (kgB.2.1 ▸ hcb2G) hno.2
          exact (Finset.disjoint_left.1 (K.HA_disj_RB hp2HA hq2HA ep2.ne) h1) h2
        have hra1_p1 : ca1 ∈ K.RA p1 := K.mem_RA_of_not_UA (K.GA2_O hp1A) hca1A hca1G n1
        have hra1_q1 : ca1 ∈ K.RA q1 := K.mem_RA_of_not_UA (K.GA2_O hq1A) hca1A (kgA.2.1 ▸ hca1G) n2
        have mkHB1 : ∀ u1 ∈ ({p1, q1} : Finset (Fin 17)), u1 ∈ K.HB := by
          intro u1 hu1
          have hu1O : u1 ∈ K.O := by
            simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl
            exacts [K.GA2_O hp1A, K.GA2_O hq1A]
          have hemU : K.GB u1 = ∅ := by
            simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl
            exacts [hem_p1, hem_q1]
          by_cases hu1B : u1 ∈ K.UB
          · have hbb1 : (K.BB u1).card = 1 := by
              have get_bb : ∀ v2 ∈ ({p2, q2} : Finset (Fin 17)), v2 ∈ K.HA → v2 ∈ K.UB → (K.BB u1).card = 1 := by
                intro v2 hv2 hv2H hv2B
                have hv2O := K.HA_O hv2H
                have huv : u1 ≠ v2 := by
                  simp only [mem_insert, mem_singleton] at hu1 hv2
                  rcases hu1 with rfl | rfl <;> rcases hv2 with rfl | rfl
                  exacts [k13, k14, k23, k24]
                have hng : ¬ (c K.G).Adj u1 v2 := by
                  simp only [mem_insert, mem_singleton] at hu1 hv2
                  rcases hu1 with rfl | rfl <;> rcases hv2 with rfl | rfl
                  exacts [K.no_cross_of_G2 hz0 hp1 hp2, K.no_cross_of_G2 hz0 hp1 hq2,
                    K.no_cross_of_G2 hz0 hq1 hp2, K.no_cross_of_G2 hz0 hq1 hq2]
                have hra_u1 : ca1 ∈ K.RA u1 := by
                  simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl
                  exacts [hra1_p1, hra1_q1]
                have hnr : ¬ (c K.R).Adj u1 v2 := by
                  intro e
                  have h2 : 0 < ((K.RA v2).erase ca1).card := by
                    have := pred_card_le_card_erase (s := K.RA v2) (a := ca1); have := K.HA_card hv2H; omega
                  obtain ⟨a', ha'⟩ := card_pos.1 h2; rw [mem_erase] at ha'
                  exact ha'.1 (K.R1A hu1O hv2O huv e hra_u1 ha'.2).symm
                have hbuv : (c K.Bl).Adj u1 v2 := K.isBl huv hnr hng
                obtain ⟨bv, hbv⟩ := (mem_filter.1 hv2B).2
                have heq : K.BB u1 = {bv} := by
                  ext b; simp only [mem_singleton]
                  constructor
                  · intro hb; exact K.F2B hu1O hv2O huv hbuv hb hbv
                  · intro h; subst h
                    obtain ⟨b', hb'⟩ := (mem_filter.1 hu1B).2
                    exact (K.F2B hu1O hv2O huv hbuv hb' hbv) ▸ hb'
                rw [heq, card_singleton]
              rcases h2B with hp2B' | hq2B'
              · exact get_bb p2 (mem_insert_self _ _) hp2HA hp2B'
              · exact get_bb q2 (mem_insert_of_mem (mem_singleton_self _)) hq2HA hq2B'
            have := K.sumB hu1O; rw [hemU, card_empty, hbb1] at this
            exact mem_filter.2 ⟨hu1O, by omega⟩
          · have hbb0 : (K.BB u1).card = 0 := by
              by_contra h0; exact hu1B (mem_filter.2 ⟨hu1O, card_pos.1 (by omega)⟩)
            have := K.sumB hu1O; rw [hemU, card_empty, hbb0] at this
            exact mem_filter.2 ⟨hu1O, by omega⟩
        have hp1HB := mkHB1 p1 (mem_insert_self _ _)
        have hq1HB := mkHB1 q1 (mem_insert_of_mem (mem_singleton_self _))
        exact (Finset.disjoint_left.1 (K.HB_disj_RA hp1HB hq1HB ep1.ne) hra1_p1) hra1_q1
      rcases hnoAB with hnoA | hnoB
      · exact case2_noUA H' z' x1' y1' x2' y2' hz' hx1' hy1' hx2' hy2' e1' e2'
          (hnoA x1' (by simp)) (hnoA y1' (by simp)) (hnoA x2' (by simp)) (hnoA y2' (by simp))
      · exact case2_noUA H'.swap z' x2' y2' x1' y1' (H'.swap_G2.symm ▸ hz')
          (H'.swap_GA'.symm ▸ hx2') (H'.swap_GA'.symm ▸ hy2')
          (H'.swap_GB'.symm ▸ hx1') (H'.swap_GB'.symm ▸ hy1') e2' e1'
          (by rw [swap_UA]; exact hnoB x2' (by simp))
          (by rw [swap_UA]; exact hnoB y2' (by simp))
          (by rw [swap_UA]; exact hnoB x1' (by simp))
          (by rw [swap_UA]; exact hnoB y1' (by simp))
  by_cases hzUB : z ∈ H.UB
  · have hzNotUA : z ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hzUB
    exact asymmetric H.swap z x2 y2 x1 y1 (H.swap_G2.symm ▸ hz)
      (H.swap_GA'.symm ▸ hx2) (H.swap_GA'.symm ▸ hy2)
      (H.swap_GB'.symm ▸ hx1) (H.swap_GB'.symm ▸ hy1) e2 e1 (by rwa [swap_UB])
  · exact asymmetric H z x1 y1 x2 y2 hz hx1 hy1 hx2 hy2 e1 e2 hzUB

theorem WA_killer_tri {I : Finset (Fin 17)} (hI : I ⊆ H.GA2 ∪ H.GB2) (hcI : I.card = 7)
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ (c H.G).Adj u v)
    (hWA3 : H.WA.card = 3) (hnoB : ∀ x ∈ H.WA, ∀ y ∈ H.WA, ¬ (c H.Bl).Adj x y) : False := by
  obtain ⟨x1, hx1⟩ := card_pos.1 (show 0 < H.WA.card by omega)
  have c1 := pred_card_le_card_erase (s := H.WA) (a := x1)
  obtain ⟨x2, hx2⟩ := card_pos.1 (show 0 < (H.WA.erase x1).card by omega)
  have c2 := pred_card_le_card_erase (s := H.WA.erase x1) (a := x2)
  obtain ⟨x3, hx3⟩ := card_pos.1 (show 0 < ((H.WA.erase x1).erase x2).card by omega)
  simp only [mem_erase] at hx2 hx3
  have m1 := hx1; have m2 := hx2.2; have m3 := hx3.2.2
  have n12 : x1 ≠ x2 := Ne.symm hx2.1
  have n13 : x1 ≠ x3 := Ne.symm hx3.2.1
  have n23 : x2 ≠ x3 := Ne.symm hx3.1
  have e12 : (c H.G).Adj x1 x2 := H.isG n12 (H.indR_HA x1 (H.WA_sub_HA m1) x2 (H.WA_sub_HA m2)) (hnoB x1 m1 x2 m2)
  have e13 : (c H.G).Adj x1 x3 := H.isG n13 (H.indR_HA x1 (H.WA_sub_HA m1) x3 (H.WA_sub_HA m3)) (hnoB x1 m1 x3 m3)
  have e23 : (c H.G).Adj x2 x3 := H.isG n23 (H.indR_HA x2 (H.WA_sub_HA m2) x3 (H.WA_sub_HA m3)) (hnoB x2 m2 x3 m3)
  obtain ⟨a3, ha3A, ha3_1, ha3_2⟩ := H.WA_shared_GA m1 m2 n12
  have ha3_3 : a3 ∈ H.GA x3 := by
    obtain ⟨a3', _, ha3'_1, ha3'_3⟩ := H.WA_shared_GA m1 m3 n13
    have h1g : (H.GA x1).card ≤ 1 := H.W_gA_le1 (mem_inter.1 m1).1
    have heq : a3' = a3 := by
      by_contra hne
      have hsub : ({a3, a3'} : Finset (Fin 17)) ⊆ H.GA x1 := by
        intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
      have := card_le_card hsub; rw [card_pair (Ne.symm hne)] at this; omega
    exact heq ▸ ha3'_3
  have ha3S : ∀ x ∈ ({x1, x2, x3} : Finset (Fin 17)), a3 ∈ H.GS x := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rw [GS_eq_union]; rcases hx with rfl | rfl | rfl
    exacts [mem_union.2 (Or.inl ha3_1), mem_union.2 (Or.inl ha3_2), mem_union.2 (Or.inl ha3_3)]
  have hIO : I ⊆ H.O := fun u hu => by
    rcases mem_union.1 (hI hu) with hA | hB; exacts [H.GA2_O hA, H.GB2_O hB]
  have hitI : ∀ x ∈ ({x1, x2, x3} : Finset (Fin 17)), ∃ u ∈ I, (c H.G).Adj x u := by
    intro x hx
    have hxW : x ∈ H.W := by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl
      exacts [(mem_inter.1 m1).1, (mem_inter.1 m2).1, (mem_inter.1 m3).1]
    have hxnotI : x ∉ I := fun hxI => (mem_sdiff.1 hxW).2 (hI hxI)
    by_contra hno; push Not at hno
    apply H.k8 H.G (insert x I) (by rw [card_insert_of_notMem hxnotI, hcI])
    intro u hu v hv e
    rcases mem_insert.1 hu with rfl | huI <;> rcases mem_insert.1 hv with rfl | hvI
    · exact e.ne rfl
    · exact hno v hvI e
    · exact hno u huI e.symm
    · exact hind u huI v hvI e
  have hu0_ex : ∃ u0 ∈ I, a3 ∈ H.GA u0 := by
    by_contra hno; push Not at hno
    have hsub : I.biUnion H.GS ⊆ H.S.erase a3 := by
      rw [biUnion_subset]; intro u hu s hs
      refine mem_erase.2 ⟨fun h => hno u hu ?_, (mem_nb.1 hs).1⟩
      rw [h] at hs; exact mem_nb.2 ⟨ha3A, (mem_nb.1 hs).2⟩
    have hle := H.hallG hIO hind
    have hc := card_le_card hsub
    have ha3S' : a3 ∈ H.S := mem_union.2 (Or.inl ha3A)
    rw [card_erase_of_mem ha3S', H.card_S] at hc
    omega
  obtain ⟨u0, hu0I, ha3_u0⟩ := hu0_ex
  have no_hit_a3 : ∀ u ∈ I, a3 ∈ H.GA u → ∀ x ∈ ({x1, x2, x3} : Finset (Fin 17)), ¬ (c H.G).Adj x u := by
    intro u hu hau x hx e
    have huO := hIO hu
    have hne_W : ∀ w ∈ ({x1, x2, x3} : Finset (Fin 17)), w ≠ u := by
      intro w hw hwu; subst hwu
      have hwW : w ∈ H.W := by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
        exacts [(mem_inter.1 m1).1, (mem_inter.1 m2).1, (mem_inter.1 m3).1]
      exact (mem_sdiff.1 hwW).2 (hI hu)
    have hauS : a3 ∈ H.GS u := by rw [GS_eq_union]; exact mem_union.2 (Or.inl hau)
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact H.P4_G huO (H.W_O (mem_inter.1 m1).1) (H.W_O (mem_inter.1 m2).1) (H.W_O (mem_inter.1 m3).1)
        (hne_W x (by simp)).symm (hne_W x2 (by simp)).symm (hne_W x3 (by simp)).symm
        n12 n13 n23 e.symm e12 e23 hauS (ha3S x3 (by simp))
    · exact H.P4_G huO (H.W_O (mem_inter.1 m2).1) (H.W_O (mem_inter.1 m1).1) (H.W_O (mem_inter.1 m3).1)
        (hne_W x (by simp)).symm (hne_W x1 (by simp)).symm (hne_W x3 (by simp)).symm
        n12.symm n23 n13 e.symm e12.symm e13 hauS (ha3S x3 (by simp))
    · exact H.P4_G huO (H.W_O (mem_inter.1 m3).1) (H.W_O (mem_inter.1 m1).1) (H.W_O (mem_inter.1 m2).1)
        (hne_W x (by simp)).symm (hne_W x1 (by simp)).symm (hne_W x2 (by simp)).symm
        n13.symm n23.symm n12 e.symm e13.symm e12 hauS (ha3S x2 (by simp))
  have ex_J : ∃ J : Finset (Fin 17), J ⊆ I ∧
      (∀ v1 ∈ J, ∀ v2 ∈ J, (H.GS v1 ∩ H.GS v2).Nonempty) ∧
      (∀ x ∈ ({x1, x2, x3} : Finset (Fin 17)), ∀ u ∈ I, (c H.G).Adj x u → u ∈ J) := by
    rcases mem_union.1 (hI hu0I) with hu0A | hu0B
    · refine ⟨I \ H.GA2, sdiff_subset, ?_, ?_⟩
      · intro v1 hv1 v2 hv2
        have hv1B : v1 ∈ H.GB2 := by
          rcases mem_union.1 (hI (mem_sdiff.1 hv1).1) with hA | hB
          · exact absurd hA (mem_sdiff.1 hv1).2
          · exact hB
        have hv2B : v2 ∈ H.GB2 := by
          rcases mem_union.1 (hI (mem_sdiff.1 hv2).1) with hA | hB
          · exact absurd hA (mem_sdiff.1 hv2).2
          · exact hB
        obtain ⟨b, hb⟩ := H.GB_inter_nonempty hv1B hv2B; rw [mem_inter] at hb
        exact ⟨b, mem_inter.2 ⟨by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb.1),
          by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb.2)⟩⟩
      · intro x hx u hu e
        refine mem_sdiff.2 ⟨hu, fun huA => ?_⟩
        by_cases ha3u : a3 ∈ H.GA u
        · exact no_hit_a3 u hu ha3u x hx e
        ·
          have huu0 : u ≠ u0 := fun h => ha3u (h ▸ ha3_u0)
          have hsub : (H.GA u0).erase a3 ⊆ H.A.erase a3 :=
            fun a ha => mem_erase.2 ⟨(mem_erase.1 ha).1, (mem_nb.1 (mem_erase.1 ha).2).1⟩
          have hu_sub : H.GA u ⊆ H.A.erase a3 :=
            fun a ha => mem_erase.2 ⟨fun h => ha3u (h ▸ ha), (mem_nb.1 ha).1⟩
          have hc_er : (H.A.erase a3).card = 2 := by rw [card_erase_of_mem ha3A, H.cA]
          have hc_u0 : 1 ≤ ((H.GA u0).erase a3).card := by
            have := pred_card_le_card_erase (s := H.GA u0) (a := a3); have := H.GA2_card hu0A; omega
          have hint := inter2 hsub hu_sub
          have hc_u := H.GA2_card huA
          rw [hc_er] at hint
          obtain ⟨a, ha⟩ := card_pos.1 (show 0 < (((H.GA u0).erase a3) ∩ H.GA u).card by omega)
          rw [mem_inter, mem_erase] at ha
          have hxO : x ∈ H.O := by
            simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl
            exacts [H.W_O (mem_inter.1 m1).1, H.W_O (mem_inter.1 m2).1, H.W_O (mem_inter.1 m3).1]
          have hxu0 : x ≠ u0 := fun h => by
            subst h
            have hxW : x ∈ H.W := by
              simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl
              exacts [(mem_inter.1 m1).1, (mem_inter.1 m2).1, (mem_inter.1 m3).1]
            exact (mem_sdiff.1 hxW).2 (hI hu0I)
          exact ha.1.1 (H.GR_G hxO (hIO hu) (hIO hu0I) e.ne hxu0 huu0 e
            (ha3S x hx) (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha3_u0))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.1.2))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.2))).symm
    · refine ⟨I \ H.GB2, sdiff_subset, ?_, ?_⟩
      · intro v1 hv1 v2 hv2
        have hv1A : v1 ∈ H.GA2 := by
          rcases mem_union.1 (hI (mem_sdiff.1 hv1).1) with hA | hB
          · exact hA
          · exact absurd hB (mem_sdiff.1 hv1).2
        have hv2A : v2 ∈ H.GA2 := by
          rcases mem_union.1 (hI (mem_sdiff.1 hv2).1) with hA | hB
          · exact hA
          · exact absurd hB (mem_sdiff.1 hv2).2
        obtain ⟨a, ha⟩ := H.GA_inter_nonempty hv1A hv2A; rw [mem_inter] at ha
        exact ⟨a, mem_inter.2 ⟨by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.1),
          by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.2)⟩⟩
      · intro x hx u hu e
        refine mem_sdiff.2 ⟨hu, fun huB => ?_⟩
        by_cases huu0 : u = u0
        · exact no_hit_a3 u hu (huu0 ▸ ha3_u0) x hx e
        · obtain ⟨b, hb⟩ := H.GB_inter_nonempty hu0B huB; rw [mem_inter] at hb
          have hxO : x ∈ H.O := by
            simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl
            exacts [H.W_O (mem_inter.1 m1).1, H.W_O (mem_inter.1 m2).1, H.W_O (mem_inter.1 m3).1]
          have hxu0 : x ≠ u0 := fun h => by
            subst h
            have hxW : x ∈ H.W := by
              simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl
              exacts [(mem_inter.1 m1).1, (mem_inter.1 m2).1, (mem_inter.1 m3).1]
            exact (mem_sdiff.1 hxW).2 (hI hu0I)
          exact H.neAB ha3A (mem_nb.1 hb.1).1 (H.GR_G hxO (hIO hu) (hIO hu0I) e.ne hxu0 huu0 e
            (ha3S x hx) (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha3_u0))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb.1))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb.2)))
  obtain ⟨J, hJI, hJsh, hJonly⟩ := ex_J
  obtain ⟨v1, hv1I, ev1⟩ := hitI x1 (by simp)
  obtain ⟨v2, hv2I, ev2⟩ := hitI x2 (by simp)
  have hv1J := hJonly x1 (by simp) v1 hv1I ev1
  have hv2J := hJonly x2 (by simp) v2 hv2I ev2
  have hv12 : v1 = v2 := by
    by_contra hne
    obtain ⟨s, hs⟩ := hJsh v1 hv1J v2 hv2J; rw [mem_inter] at hs
    exact H.P4_G (hIO hv1I) (H.W_O (mem_inter.1 m1).1) (H.W_O (mem_inter.1 m2).1) (hIO hv2I)
      ev1.ne.symm (fun h => (mem_sdiff.1 (mem_inter.1 m2).1).2 (hI (h ▸ hv1I))) hne
      n12 (fun h => (mem_sdiff.1 (mem_inter.1 m1).1).2 (hI (h ▸ hv2I))) ev2.ne
      ev1.symm e12 ev2 hs.1 hs.2
  subst hv12
  exact H.P4_G (H.W_O (mem_inter.1 m1).1) (hIO hv1I) (H.W_O (mem_inter.1 m2).1) (H.W_O (mem_inter.1 m3).1)
    ev1.ne n12 n13 ev2.ne.symm (fun h => (mem_sdiff.1 (mem_inter.1 m3).1).2 (hI (h ▸ hv1I))) n23
    ev1 ev2.symm e23 (ha3S x1 (by simp)) (ha3S x3 (by simp))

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

theorem card_GB'_le5 : H.GB'.card ≤ 5 := by
  rw [← H.swap_GA']; exact H.swap.card_GA'_le5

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

theorem HB_RA_le1 {x y : Fin 17} (hx : x ∈ H.HB) (hy : y ∈ H.HB) (hxy : x ≠ y)
    (h1 : (H.RA x).Nonempty) (h2 : (H.RA y).Nonempty) : False :=
  H.swap.HA_RB_le1 (H.swap_HA.symm ▸ hx) (H.swap_HA.symm ▸ hy) hxy h1 h2

theorem WA_no_blue {x y : Fin 17} (hx : x ∈ H.WA) (hy : y ∈ H.WA) (eb : (c H.Bl).Adj x y) : False := by
  have hrb := H.WA_blue_RB_nonempty hx hy eb
  exact H.HA_RB_le1 (H.WA_sub_HA hx) (H.WA_sub_HA hy) eb.ne hrb.1 hrb.2

theorem WA_green_clique {x y : Fin 17} (hx : x ∈ H.WA) (hy : y ∈ H.WA) (hxy : x ≠ y) :
    (c H.G).Adj x y :=
  H.isG hxy (H.indR_HA _ (H.WA_sub_HA hx) _ (H.WA_sub_HA hy)) (fun e => H.WA_no_blue hx hy e)

theorem WB_green_clique {x y : Fin 17} (hx : x ∈ H.WB) (hy : y ∈ H.WB) (hxy : x ≠ y) :
    (c H.G).Adj x y :=
  H.swap.WA_green_clique (H.swap_WA.symm ▸ hx) (H.swap_WA.symm ▸ hy) hxy

theorem WA_killer_3 {I : Finset (Fin 17)} (hI : I ⊆ H.GA2 ∪ H.GB2)
    (hcI : I.card = 7) (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ (c H.G).Adj u v)
    (hWA3 : H.WA.card = 3) : False :=
  H.WA_killer_tri hI hcI hind hWA3 (fun _ hx _ hy e => H.WA_no_blue hx hy e)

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

theorem WA2_WB2_UB_no_blue_WA {x1 x2 y1 y2 z : Fin 17}
    (hx1 : x1 ∈ H.WA) (hx2 : x2 ∈ H.WA) (h12 : x1 ≠ x2)
    (hy1 : y1 ∈ H.WB) (hy2 : y2 ∈ H.WB) (hy12 : y1 ≠ y2)
    (hz : z ∈ H.UB) (hz1 : z ≠ x1) (hz2 : z ≠ x2)
    (eb : (c H.Bl).Adj z x1) : False := by
  have o1 := H.W_O (mem_inter.1 hx1).1; have o2 := H.W_O (mem_inter.1 hx2).1
  have oy1 := H.W_O (mem_inter.1 hy1).1; have oy2 := H.W_O (mem_inter.1 hy2).1
  have oz := (mem_filter.1 hz).1
  have ex12 := H.WA_green_clique hx1 hx2 h12
  have ey12 := H.WB_green_clique hy1 hy2 hy12
  have hnotUA_z : z ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hz
  have hz_y1 : z ≠ y1 := fun h => hnotUA_z (h ▸ (mem_inter.1 hy1).2)
  have hz_y2 : z ≠ y2 := fun h => hnotUA_z (h ▸ (mem_inter.1 hy2).2)
  have hx1_y1 : x1 ≠ y1 := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 hy1).2) (h ▸ (mem_inter.1 hx1).2)
  have hx1_y2 : x1 ≠ y2 := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 hy2).2) (h ▸ (mem_inter.1 hx1).2)
  have hx2_y1 : x2 ≠ y1 := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 hy1).2) (h ▸ (mem_inter.1 hx2).2)
  have hx2_y2 : x2 ≠ y2 := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 hy2).2) (h ▸ (mem_inter.1 hx2).2)
  obtain ⟨b0, hb0z⟩ := (mem_filter.1 hz).2
  obtain ⟨b1, hb1x⟩ := (mem_filter.1 (mem_inter.1 hx1).2).2
  have hbb := H.F2B oz o1 hz1 eb hb0z hb1x
  subst hbb
  have hBBx1 : H.BB x1 = {b0} := by
    ext b; simp only [mem_singleton]
    exact ⟨fun hb => (H.F2B oz o1 hz1 eb hb0z hb).symm, fun hb => hb ▸ hb1x⟩
  have hgx1 : (H.GB x1).card ≤ 1 := by
    by_contra h; exact (mem_sdiff.1 (mem_inter.1 hx1).1).2 (mem_union.2 (Or.inr (mem_filter.2 ⟨o1, by omega⟩)))
  have sx1 := H.sumB o1; rw [hBBx1, card_singleton] at sx1
  obtain ⟨rx1, hrx1⟩ := card_pos.1 (show 0 < (H.RB x1).card by omega)
  have hRBx2 : H.RB x2 = ∅ := by
    by_contra hne
    exact H.HA_RB_le1 (H.WA_sub_HA hx1) (H.WA_sub_HA hx2) h12 ⟨rx1, hrx1⟩ (nonempty_iff_ne_empty.2 hne)
  have hgx2 : (H.GB x2).card ≤ 1 := by
    by_contra h; exact (mem_sdiff.1 (mem_inter.1 hx2).1).2 (mem_union.2 (Or.inr (mem_filter.2 ⟨o2, by omega⟩)))
  have sx2 := H.sumB o2; rw [hRBx2, card_empty] at sx2
  have hnb_zx2 : ¬ (c H.Bl).Adj z x2 := by
    intro e
    obtain ⟨b', hb'⟩ := card_pos.1 (show 0 < (H.BB x2).card by omega)
    have hcb := pred_card_le_card_erase (s := H.BB x2) (a := b')
    obtain ⟨b'', hb''⟩ := card_pos.1 (show 0 < ((H.BB x2).erase b').card by omega)
    rw [mem_erase] at hb''
    exact hb''.1 ((H.F2B oz o2 hz2 e hb0z hb''.2).symm.trans (H.F2B oz o2 hz2 e hb0z hb'))
  have hnb_y : ∀ y ∈ ({y1, y2} : Finset (Fin 17)), ¬ (c H.Bl).Adj z y ∧ ¬ (c H.Bl).Adj x1 y := by
    intro y hy
    have hyW : y ∈ H.WB := by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl; exacts [hy1, hy2]
    have oy := H.W_O (mem_inter.1 hyW).1
    obtain ⟨ay, hay⟩ := (mem_filter.1 (mem_inter.1 hyW).2).2
    have hzy : z ≠ y := by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl; exacts [hz_y1, hz_y2]
    have hx1y : x1 ≠ y := by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl; exacts [hx1_y1, hx1_y2]
    exact ⟨fun e => H.F3 oy oz o1 hzy.symm hz1 hx1y.symm e.symm eb hay hb1x,
           fun e => H.F3 oy o1 oz hx1y.symm hz1.symm hzy.symm e.symm eb.symm hay hb0z⟩
  have hg_x1y : ∀ y ∈ ({y1, y2} : Finset (Fin 17)), (c H.G).Adj x1 y := by
    intro y hy
    have hyW : y ∈ H.WB := by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl; exacts [hy1, hy2]
    have hyH := H.WB_sub_HB hyW
    have hx1y : x1 ≠ y := by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl; exacts [hx1_y1, hx1_y2]
    refine H.isG hx1y ?_ (hnb_y y hy).2
    intro er
    obtain ⟨b1', hb1'⟩ := card_pos.1 (show 0 < (H.RB y).card by have := (mem_filter.1 hyH).2; omega)
    have hcb := pred_card_le_card_erase (s := H.RB y) (a := b1')
    obtain ⟨b2', hb2'⟩ := card_pos.1 (show 0 < ((H.RB y).erase b1').card by have := (mem_filter.1 hyH).2; omega)
    rw [mem_erase] at hb2'
    exact hb2'.1 ((H.R1B o1 (mem_filter.1 hyH).1 hx1y er hrx1 hb2'.2).symm.trans
      (H.R1B o1 (mem_filter.1 hyH).1 hx1y er hrx1 hb1'))
  have hz_gy : (c H.G).Adj z y1 ∨ (c H.G).Adj z y2 := by
    by_contra hno; push Not at hno
    have hr1 : (c H.R).Adj z y1 := H.isR hz_y1 (hnb_y y1 (by simp)).1 hno.1
    have hr2 : (c H.R).Adj z y2 := H.isR hz_y2 (hnb_y y2 (by simp)).1 hno.2
    have hRy := H.R2B oy1 oy2 hy12 (mem_filter.1 (H.WB_sub_HB hy1)).2 (mem_filter.1 (H.WB_sub_HB hy2)).2
    obtain ⟨b1', hb1'⟩ := card_pos.1 (by omega : 0 < (H.RB y1).card)
    have hcb := pred_card_le_card_erase (s := H.RB y1) (a := b1')
    obtain ⟨b2', hb2'⟩ := card_pos.1 (show 0 < ((H.RB y1).erase b1').card by omega)
    rw [mem_erase] at hb2'
    exact hb2'.1.symm (H.REB oy1 oz oy2 hz_y1.symm hz_y2 hy12 hr1.symm hr2 hb1' (hRy.1 ▸ hb2'.2))
  obtain ⟨a3, ha3A, hRA1, hRA2, hGA1, hGA2⟩ := H.WA_pair_struct hx1 hx2 h12
  have ha3_1 : a3 ∈ H.GA x1 := by rw [hGA1]; exact mem_singleton_self _
  have ha3_2 : a3 ∈ H.GA x2 := by rw [hGA2]; exact mem_singleton_self _
  have kill_y : ∀ ya yb : Fin 17, ya ∈ ({y1, y2} : Finset (Fin 17)) → yb ∈ ({y1, y2} : Finset (Fin 17)) →
      ya ≠ yb → (c H.G).Adj z ya → False := by
    intro ya yb hya hyb hab egza
    have hyaW : ya ∈ H.WB := by simp only [mem_insert, mem_singleton] at hya; rcases hya with rfl | rfl; exacts [hy1, hy2]
    have hybW : yb ∈ H.WB := by simp only [mem_insert, mem_singleton] at hyb; rcases hyb with rfl | rfl; exacts [hy1, hy2]
    have oya := H.W_O (mem_inter.1 hyaW).1; have oyb := H.W_O (mem_inter.1 hybW).1
    have hza : z ≠ ya := egza.ne
    have hzb : z ≠ yb := by simp only [mem_insert, mem_singleton] at hyb; rcases hyb with rfl | rfl; exacts [hz_y1, hz_y2]
    have hx1a : x1 ≠ ya := by simp only [mem_insert, mem_singleton] at hya; rcases hya with rfl | rfl; exacts [hx1_y1, hx1_y2]
    have hx1b : x1 ≠ yb := by simp only [mem_insert, mem_singleton] at hyb; rcases hyb with rfl | rfl; exacts [hx1_y1, hx1_y2]
    have hx2a : x2 ≠ ya := by simp only [mem_insert, mem_singleton] at hya; rcases hya with rfl | rfl; exacts [hx2_y1, hx2_y2]
    by_cases egzx2 : (c H.G).Adj z x2
    · exact H.cyc H.G
        (L1F.nd5 (H.neOA o2 ha3A).symm (H.neOA oz ha3A).symm (H.neOA oya ha3A).symm (H.neOA o1 ha3A).symm
          hz2.symm hx2a h12.symm hza hz1 hx1a.symm)
        ((mem_nb.1 ha3_2).2.symm) egzx2.symm egza (hg_x1y ya hya).symm (mem_nb.1 ha3_1).2
    · have hrzx2 : (c H.R).Adj z x2 := H.isR hz2 hnb_zx2 egzx2
      have ha3z : a3 ∈ H.GA z := by
        by_contra hno
        have hra3 := H.mem_RA_of_not_UA oz ha3A hno hnotUA_z
        have hce : (H.A.erase a3).card = 2 := by rw [card_erase_of_mem ha3A, H.cA]
        obtain ⟨a1, ha1⟩ := card_pos.1 (by omega : 0 < (H.A.erase a3).card)
        have ha1_2 : a1 ∈ H.RA x2 := hRA2.symm ▸ ha1
        exact (mem_erase.1 ha1).1.symm (H.R1A oz o2 hz2 hrzx2 hra3 ha1_2)
      exact H.cyc H.G
        (L1F.nd5 (H.neOA oz ha3A).symm (H.neOA oya ha3A).symm (H.neOA oyb ha3A).symm (H.neOA o1 ha3A).symm
          hza hzb hz1 hab hx1a.symm hx1b.symm)
        ((mem_nb.1 ha3z).2.symm) egza (H.WB_green_clique hyaW hybW hab) (hg_x1y yb hyb).symm (mem_nb.1 ha3_1).2
  rcases hz_gy with g1 | g2
  · exact kill_y y1 y2 (by simp) (by simp) hy12 g1
  · exact kill_y y2 y1 (by simp) (by simp) hy12.symm g2

theorem not_WA2_WB2 (hA : 2 ≤ H.WA.card) (hB : 2 ≤ H.WB.card) : False := by
  obtain ⟨x1, hx1⟩ := card_pos.1 (by omega : 0 < H.WA.card)
  have cA := pred_card_le_card_erase (s := H.WA) (a := x1)
  obtain ⟨x2, hx2⟩ := card_pos.1 (show 0 < (H.WA.erase x1).card by omega)
  rw [mem_erase] at hx2
  obtain ⟨y1, hy1⟩ := card_pos.1 (by omega : 0 < H.WB.card)
  have cB := pred_card_le_card_erase (s := H.WB) (a := y1)
  obtain ⟨y2, hy2⟩ := card_pos.1 (show 0 < (H.WB.erase y1).card by omega)
  rw [mem_erase] at hy2
  have mx1 := hx1; have mx2 := hx2.2; have h12 := hx2.1.symm
  have my1 := hy1; have my2 := hy2.2; have hy12 := hy2.1.symm
  let F4 : Finset (Fin 17) := {x1, x2, y1, y2}
  let Rest := H.O \ F4
  have hF4_sub : F4 ⊆ H.O := by
    intro u hu; simp only [F4, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    exacts [H.W_O (mem_inter.1 mx1).1, H.W_O (mem_inter.1 mx2).1,
            H.W_O (mem_inter.1 my1).1, H.W_O (mem_inter.1 my2).1]
  have hF4_le : F4.card ≤ 4 := by
    simp only [F4]
    exact le_trans (card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (card_insert_le _ _) (Nat.succ_le_succ (by rw [card_singleton]))))))
  have hcRest : 7 ≤ Rest.card := by
    have hsd := card_sdiff_of_subset hF4_sub
    change Rest.card = H.O.card - F4.card at hsd
    have hO := H.card_O; omega
  let S1 := Rest.filter (fun z => z ∉ H.UA ∧ ¬ (c H.Bl).Adj z x1 ∧ ¬ (c H.Bl).Adj z x2)
  let S2 := Rest.filter (fun z => z ∉ H.UB ∧ ¬ (c H.Bl).Adj z y1 ∧ ¬ (c H.Bl).Adj z y2)
  have hcS1 : S1.card ≤ 1 := card_le_one.2 (fun z1 hz1 z2 hz2 => by
    by_contra hne
    have h1 := mem_filter.1 hz1; have h2 := mem_filter.1 hz2
    have r1 := mem_sdiff.1 h1.1; have r2 := mem_sdiff.1 h2.1
    simp only [F4, mem_insert, mem_singleton, not_or] at r1 r2
    exact H.WA2_R1_not_UA_le1 mx1 mx2 h12 r1.1 r2.1 h1.2.1 h2.2.1
      r1.2.1 r1.2.2.1 r2.2.1 r2.2.2.1 hne h1.2.2.1 h1.2.2.2 h2.2.2.1 h2.2.2.2)
  have hcS2 : S2.card ≤ 1 := card_le_one.2 (fun z1 hz1 z2 hz2 => by
    by_contra hne
    have h1 := mem_filter.1 hz1; have h2 := mem_filter.1 hz2
    have r1 := mem_sdiff.1 h1.1; have r2 := mem_sdiff.1 h2.1
    simp only [F4, mem_insert, mem_singleton, not_or] at r1 r2
    exact H.swap.WA2_R1_not_UA_le1 (H.swap_WA.symm ▸ my1) (H.swap_WA.symm ▸ my2) hy12
      (H.swap_O.symm ▸ r1.1) (H.swap_O.symm ▸ r2.1)
      (fun h => h1.2.1 (H.swap_UA ▸ h)) (fun h => h2.2.1 (H.swap_UA ▸ h))
      r1.2.2.2.1 r1.2.2.2.2 r2.2.2.2.1 r2.2.2.2.2 hne h1.2.2.1 h1.2.2.2 h2.2.2.1 h2.2.2.2)
  have hcov : Rest ⊆ S1 ∪ S2 := by
    intro z hz
    have hr := mem_sdiff.1 hz
    simp only [F4, mem_insert, mem_singleton, not_or] at hr
    by_cases hzB : z ∈ H.UB
    · exact mem_union.2 (Or.inl (mem_filter.2 ⟨hz,
        fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hzB,
        fun e => H.WA2_WB2_UB_no_blue_WA mx1 mx2 h12 my1 my2 hy12 hzB hr.2.1 hr.2.2.1 e,
        fun e => H.WA2_WB2_UB_no_blue_WA mx2 mx1 h12.symm my1 my2 hy12 hzB hr.2.2.1 hr.2.1 e⟩))
    · by_cases hzA : z ∈ H.UA
      · exact mem_union.2 (Or.inr (mem_filter.2 ⟨hz, hzB,
          fun e => H.swap.WA2_WB2_UB_no_blue_WA (H.swap_WA.symm ▸ my1) (H.swap_WA.symm ▸ my2) hy12
            (H.swap_WB.symm ▸ mx1) (H.swap_WB.symm ▸ mx2) h12 (H.swap_UB.symm ▸ hzA) hr.2.2.2.1 hr.2.2.2.2 e,
          fun e => H.swap.WA2_WB2_UB_no_blue_WA (H.swap_WA.symm ▸ my2) (H.swap_WA.symm ▸ my1) hy12.symm
            (H.swap_WB.symm ▸ mx1) (H.swap_WB.symm ▸ mx2) h12 (H.swap_UB.symm ▸ hzA) hr.2.2.2.2 hr.2.2.2.1 e⟩))
      ·
        by_cases hb1 : (c H.Bl).Adj z x1 ∨ (c H.Bl).Adj z x2
        · refine mem_union.2 (Or.inr (mem_filter.2 ⟨hz, hzB, ?_, ?_⟩))
          · intro ey1
            obtain ⟨ay, hay⟩ := (mem_filter.1 (mem_inter.1 my1).2).2
            rcases hb1 with ex1 | ex2
            · obtain ⟨bx, hbx⟩ := (mem_filter.1 (mem_inter.1 mx1).2).2
              have hxy : y1 ≠ x1 := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 my1).2) (h ▸ (mem_inter.1 mx1).2)
              exact H.F3 (H.W_O (mem_inter.1 my1).1) hr.1 (H.W_O (mem_inter.1 mx1).1) (Ne.symm hr.2.2.2.1) hr.2.1 hxy ey1.symm ex1 hay hbx
            · obtain ⟨bx, hbx⟩ := (mem_filter.1 (mem_inter.1 mx2).2).2
              have hxy : y1 ≠ x2 := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 my1).2) (h ▸ (mem_inter.1 mx2).2)
              exact H.F3 (H.W_O (mem_inter.1 my1).1) hr.1 (H.W_O (mem_inter.1 mx2).1) (Ne.symm hr.2.2.2.1) hr.2.2.1 hxy ey1.symm ex2 hay hbx
          · intro ey2
            obtain ⟨ay, hay⟩ := (mem_filter.1 (mem_inter.1 my2).2).2
            rcases hb1 with ex1 | ex2
            · obtain ⟨bx, hbx⟩ := (mem_filter.1 (mem_inter.1 mx1).2).2
              have hxy : y2 ≠ x1 := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 my2).2) (h ▸ (mem_inter.1 mx1).2)
              exact H.F3 (H.W_O (mem_inter.1 my2).1) hr.1 (H.W_O (mem_inter.1 mx1).1) (Ne.symm hr.2.2.2.2) hr.2.1 hxy ey2.symm ex1 hay hbx
            · obtain ⟨bx, hbx⟩ := (mem_filter.1 (mem_inter.1 mx2).2).2
              have hxy : y2 ≠ x2 := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 my2).2) (h ▸ (mem_inter.1 mx2).2)
              exact H.F3 (H.W_O (mem_inter.1 my2).1) hr.1 (H.W_O (mem_inter.1 mx2).1) (Ne.symm hr.2.2.2.2) hr.2.2.1 hxy ey2.symm ex2 hay hbx
        · push Not at hb1
          exact mem_union.2 (Or.inl (mem_filter.2 ⟨hz, hzA, hb1.1, hb1.2⟩))
  have h1 := card_le_card hcov
  have h2 := card_union_le S1 S2
  omega

theorem W5_311_false (hWA : H.WA.card = 3) (hWB : H.WB.card = 1) (hW0 : H.W0.card = 1) : False := by
  obtain ⟨x1, hx1⟩ := card_pos.1 (by omega : 0 < H.WA.card)
  have c1 := pred_card_le_card_erase (s := H.WA) (a := x1)
  obtain ⟨x2, hx2⟩ := card_pos.1 (show 0 < (H.WA.erase x1).card by omega)
  have c2 := pred_card_le_card_erase (s := H.WA.erase x1) (a := x2)
  obtain ⟨x3, hx3⟩ := card_pos.1 (show 0 < ((H.WA.erase x1).erase x2).card by omega)
  simp only [mem_erase] at hx2 hx3
  have m1 := hx1; have m2 := hx2.2; have m3 := hx3.2.2
  have n12 := hx2.1.symm; have n13 := hx3.2.1.symm; have n23 := hx3.1.symm
  obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < H.WB.card)
  obtain ⟨w0, hw0⟩ := card_pos.1 (by omega : 0 < H.W0.card)
  have o1 := H.W_O (mem_inter.1 m1).1; have o2 := H.W_O (mem_inter.1 m2).1; have o3 := H.W_O (mem_inter.1 m3).1
  have oy := H.W_O (mem_inter.1 hy).1; have ow := H.W_O (mem_inter.1 hw0).1
  have e12 := H.WA_green_clique m1 m2 n12
  have e13 := H.WA_green_clique m1 m3 n13
  have e23 := H.WA_green_clique m2 m3 n23
  have hw0HA := (mem_inter.1 (H.W0_sub_HA_HB hw0)).1
  have hw0HB := (mem_inter.1 (H.W0_sub_HA_HB hw0)).2
  have hyHB := H.WB_sub_HB hy
  have hw0_notUA : w0 ∉ H.UA := fun hA => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union.2 (Or.inl hA))
  have hw0_notUB : w0 ∉ H.UB := fun hB => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union.2 (Or.inr hB))
  have hy_notUB : y ∉ H.UB := fun hB => (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 hy).2) hB
  have hne_w0 : ∀ x ∈ H.WA, w0 ≠ x := fun x hx h => hw0_notUB (h ▸ (mem_inter.1 hx).2)
  have hne_y : ∀ x ∈ H.WA, y ≠ x := fun x hx h => hy_notUB (h ▸ (mem_inter.1 hx).2)
  have hwy : w0 ≠ y := fun h => hw0_notUA (h ▸ (mem_inter.1 hy).2)
  have hBB2_WA : ∀ x ∈ H.WA, 2 ≤ (H.BB x).card := by
    intro x hx
    have hRB0 : H.RB x = ∅ := by
      by_contra hne
      exact H.HA_RB_le1 (H.WA_sub_HA hx) hw0HA (hne_w0 x hx).symm (nonempty_iff_ne_empty.2 hne)
        (card_pos.1 (show 0 < (H.RB w0).card by have := (mem_filter.1 hw0HB).2; omega))
    have hxO := H.W_O (mem_inter.1 hx).1
    have hgb : (H.GB x).card ≤ 1 := by
      by_contra h; exact (mem_sdiff.1 (mem_inter.1 hx).1).2 (mem_union.2 (Or.inr (mem_filter.2 ⟨hxO, by omega⟩)))
    have sx := H.sumB hxO; rw [hRB0, card_empty] at sx; omega
  have hBA2_y : 2 ≤ (H.BA y).card := by
    have hRA0 : H.RA y = ∅ := by
      by_contra hne
      exact H.HB_RA_le1 hyHB hw0HB hwy.symm (nonempty_iff_ne_empty.2 hne)
        (card_pos.1 (show 0 < (H.RA w0).card by have := (mem_filter.1 hw0HA).2; omega))
    have hga : (H.GA y).card ≤ 1 := by
      by_contra h; exact (mem_sdiff.1 (mem_inter.1 hy).1).2 (mem_union.2 (Or.inl (mem_filter.2 ⟨oy, by omega⟩)))
    have sy := H.sumA oy; rw [hRA0, card_empty] at sy; omega
  have hblue2_WA : ∀ u ∈ H.O, u ∉ H.UA → u ≠ x1 → u ≠ x2 → u ≠ x3 →
      ((c H.Bl).Adj u x1 ∧ (c H.Bl).Adj u x2) ∨
      ((c H.Bl).Adj u x1 ∧ (c H.Bl).Adj u x3) ∨
      ((c H.Bl).Adj u x2 ∧ (c H.Bl).Adj u x3) := by
    intro u huO huA hu1 hu2 hu3
    have h12_or : (c H.Bl).Adj u x1 ∨ (c H.Bl).Adj u x2 := by
      by_contra hno; push Not at hno
      have hx3A : x3 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 m3).2
      exact H.WA2_R1_not_UA_le1 m1 m2 n12 huO o3 huA hx3A hu1 hu2 n13.symm n23.symm hu3
        hno.1 hno.2 (fun e => H.WA_no_blue m3 m1 e) (fun e => H.WA_no_blue m3 m2 e)
    have h13_or : (c H.Bl).Adj u x1 ∨ (c H.Bl).Adj u x3 := by
      by_contra hno; push Not at hno
      have hx2A : x2 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 m2).2
      exact H.WA2_R1_not_UA_le1 m1 m3 n13 huO o2 huA hx2A hu1 hu3 n12.symm n23 hu2
        hno.1 hno.2 (fun e => H.WA_no_blue m2 m1 e) (fun e => H.WA_no_blue m2 m3 e)
    have h23_or : (c H.Bl).Adj u x2 ∨ (c H.Bl).Adj u x3 := by
      by_contra hno; push Not at hno
      have hx1A : x1 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 m1).2
      exact H.WA2_R1_not_UA_le1 m2 m3 n23 huO o1 huA hx1A hu2 hu3 n12 n13 hu1
        hno.1 hno.2 (fun e => H.WA_no_blue m1 m2 e) (fun e => H.WA_no_blue m1 m3 e)
    rcases h12_or with h1 | h2
    · rcases h13_or with _ | h3
      · rcases h23_or with h2 | h3
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, h3⟩)
      · exact Or.inr (Or.inl ⟨h1, h3⟩)
    · rcases h13_or with h1 | h3
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h2, h3⟩)
  have hnotUB_rest : ∀ u ∈ H.O, u ≠ x1 → u ≠ x2 → u ≠ x3 → u ∉ H.UB := by
    intro u huO hu1 hu2 hu3 huB
    have huA : u ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) huB
    obtain ⟨bu, hbu⟩ := (mem_filter.1 huB).2
    have kill_x : ∀ x ∈ H.WA, u ≠ x → (c H.Bl).Adj u x → False := by
      intro x hx hux eb
      have hBB2 := hBB2_WA x hx
      obtain ⟨b1, hb1⟩ := card_pos.1 (by omega : 0 < (H.BB x).card)
      have hcb := pred_card_le_card_erase (s := H.BB x) (a := b1)
      obtain ⟨b2, hb2⟩ := card_pos.1 (show 0 < ((H.BB x).erase b1).card by omega)
      rw [mem_erase] at hb2
      exact hb2.1 ((H.F2B huO (H.W_O (mem_inter.1 hx).1) hux eb hbu hb2.2).symm.trans
        (H.F2B huO (H.W_O (mem_inter.1 hx).1) hux eb hbu hb1))
    rcases hblue2_WA u huO huA hu1 hu2 hu3 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact kill_x x1 m1 hu1 e
    · exact kill_x x1 m1 hu1 e
    · exact kill_x x2 m2 hu2 e
  obtain ⟨a3, ha3A, hRA1, hRA2, hGA1, hGA2⟩ := H.WA_pair_struct m1 m2 n12
  have ha3_w0 : a3 ∈ H.GA w0 := by
    have hRw := (H.R2A ow o1 (hne_w0 x1 m1) (mem_filter.1 hw0HA).2 (mem_filter.1 (H.WA_sub_HA m1)).2).1
    refine mem_nb.2 ⟨ha3A, H.isG (H.neOA ow ha3A)
      (fun e => by have : a3 ∈ H.RA w0 := mem_nb.2 ⟨ha3A, e⟩; rw [hRw, hRA1] at this; exact (mem_erase.1 this).1 rfl)
      (fun e => hw0_notUA (mem_filter.2 ⟨ow, ⟨a3, mem_nb.2 ⟨ha3A, e⟩⟩⟩))⟩
  have ha3_3 : a3 ∈ H.GA x3 := by
    have hR3 := (H.R2A o3 o1 n13.symm (mem_filter.1 (H.WA_sub_HA m3)).2 (mem_filter.1 (H.WA_sub_HA m1)).2).1
    have hx3A : x3 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_inter.1 m3).2
    refine mem_nb.2 ⟨ha3A, H.isG (H.neOA o3 ha3A)
      (fun e => by have : a3 ∈ H.RA x3 := mem_nb.2 ⟨ha3A, e⟩; rw [hR3, hRA1] at this; exact (mem_erase.1 this).1 rfl)
      (fun e => hx3A (mem_filter.2 ⟨o3, ⟨a3, mem_nb.2 ⟨ha3A, e⟩⟩⟩))⟩
  have ha3_1 : a3 ∈ H.GA x1 := by rw [hGA1]; exact mem_singleton_self _
  have ha3_2 : a3 ∈ H.GA x2 := by rw [hGA2]; exact mem_singleton_self _
  have ha3S : ∀ u ∈ ({x1, x2, x3, w0} : Finset (Fin 17)), a3 ∈ H.GS u := by
    intro u hu; rw [GS_eq_union]; apply mem_union.2; left
    simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl | rfl
    exacts [ha3_1, ha3_2, ha3_3, ha3_w0]
  have hb_w0_1 : (c H.Bl).Adj w0 x1 := H.isBl (hne_w0 x1 m1) (H.indR_HA _ hw0HA _ (H.WA_sub_HA m1))
    (fun e => H.P4_G ow o1 o2 o3 (hne_w0 x1 m1) (hne_w0 x2 m2) (hne_w0 x3 m3) n12 n13 n23 e e12 e23
      (ha3S w0 (by simp)) (ha3S x3 (by simp)))
  have hb_w0_2 : (c H.Bl).Adj w0 x2 := H.isBl (hne_w0 x2 m2) (H.indR_HA _ hw0HA _ (H.WA_sub_HA m2))
    (fun e => H.P4_G ow o2 o1 o3 (hne_w0 x2 m2) (hne_w0 x1 m1) (hne_w0 x3 m3) n12.symm n23 n13 e e12.symm e13
      (ha3S w0 (by simp)) (ha3S x3 (by simp)))
  have hb_w0_3 : (c H.Bl).Adj w0 x3 := H.isBl (hne_w0 x3 m3) (H.indR_HA _ hw0HA _ (H.WA_sub_HA m3))
    (fun e => H.P4_G ow o3 o1 o2 (hne_w0 x3 m3) (hne_w0 x1 m1) (hne_w0 x2 m2) n13.symm n23.symm n12 e e13.symm e12
      (ha3S w0 (by simp)) (ha3S x2 (by simp)))
  have eg_wy : (c H.G).Adj w0 y := by
    refine H.isG hwy (H.indR_HB _ hw0HB _ hyHB) ?_
    intro eb
    obtain ⟨ay, hay⟩ := (mem_filter.1 (mem_inter.1 hy).2).2
    obtain ⟨bx, hbx⟩ := (mem_filter.1 (mem_inter.1 m1).2).2
    exact H.F3 oy ow o1 hwy.symm (hne_w0 x1 m1) (hne_y x1 m1) eb.symm hb_w0_1 hay hbx
  have hng_y : ∀ x ∈ ({x1, x2, x3} : Finset (Fin 17)), ¬ (c H.G).Adj y x := by
    intro x hx e
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl
    · exact H.P4_G ow oy o1 o2 hwy (hne_w0 x m1) (hne_w0 x2 m2) (hne_y x m1) (hne_y x2 m2) n12
        eg_wy e e12 (ha3S w0 (by simp)) (ha3S x2 (by simp))
    · exact H.P4_G ow oy o2 o1 hwy (hne_w0 x m2) (hne_w0 x1 m1) (hne_y x m2) (hne_y x1 m1) n12.symm
        eg_wy e e12.symm (ha3S w0 (by simp)) (ha3S x1 (by simp))
    · exact H.P4_G ow oy o3 o1 hwy (hne_w0 x m3) (hne_w0 x1 m1) (hne_y x m3) (hne_y x1 m1) n13.symm
        eg_wy e e13.symm (ha3S w0 (by simp)) (ha3S x1 (by simp))
  have hy_blue2 : ((c H.Bl).Adj y x1 ∧ (c H.Bl).Adj y x2) ∨
      ((c H.Bl).Adj y x1 ∧ (c H.Bl).Adj y x3) ∨
      ((c H.Bl).Adj y x2 ∧ (c H.Bl).Adj y x3) := by
    have hce : (H.A.erase a3).card = 2 := by rw [card_erase_of_mem ha3A, H.cA]
    obtain ⟨a1, ha1⟩ := card_pos.1 (by omega : 0 < (H.A.erase a3).card)
    have hce2 := pred_card_le_card_erase (s := H.A.erase a3) (a := a1)
    obtain ⟨a2, ha2⟩ := card_pos.1 (show 0 < ((H.A.erase a3).erase a1).card by omega)
    rw [mem_erase] at ha1 ha2
    have hRA3 : H.RA x3 = H.A.erase a3 :=
      (H.R2A o3 o1 n13.symm (mem_filter.1 (H.WA_sub_HA m3)).2 (mem_filter.1 (H.WA_sub_HA m1)).2).1.trans hRA1
    have hnr_pair : ∀ p q : Fin 17, p ∈ ({x1, x2, x3} : Finset (Fin 17)) → q ∈ ({x1, x2, x3} : Finset (Fin 17)) →
        p ≠ q → ¬ ((c H.R).Adj y p ∧ (c H.R).Adj y q) := by
      intro p q hp hq hpq ⟨erp, erq⟩
      have hpW : p ∈ H.WA := by simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl; exacts [m1, m2, m3]
      have hqW : q ∈ H.WA := by simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl | rfl; exacts [m1, m2, m3]
      have ha1p : a1 ∈ H.RA p := by
        simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl
        · rw [hRA1]; exact mem_erase.2 ha1
        · rw [hRA2]; exact mem_erase.2 ha1
        · rw [hRA3]; exact mem_erase.2 ha1
      have ha2q : a2 ∈ H.RA q := by
        simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl | rfl
        · rw [hRA1]; exact ha2.2
        · rw [hRA2]; exact ha2.2
        · rw [hRA3]; exact ha2.2
      exact ha2.1.symm (H.REA (H.W_O (mem_inter.1 hpW).1) oy (H.W_O (mem_inter.1 hqW).1)
        (hne_y p hpW).symm (hne_y q hqW) hpq erp.symm erq ha1p ha2q)
    by_cases b1 : (c H.Bl).Adj y x1
    · by_cases b2 : (c H.Bl).Adj y x2
      · exact Or.inl ⟨b1, b2⟩
      · have r2 := H.isR (hne_y x2 m2) b2 (hng_y x2 (by simp))
        have b3 : (c H.Bl).Adj y x3 := by
          by_contra nb3
          exact hnr_pair x2 x3 (by simp) (by simp) n23 ⟨r2, H.isR (hne_y x3 m3) nb3 (hng_y x3 (by simp))⟩
        exact Or.inr (Or.inl ⟨b1, b3⟩)
    · have r1 := H.isR (hne_y x1 m1) b1 (hng_y x1 (by simp))
      have b2 : (c H.Bl).Adj y x2 := by
        by_contra nb2
        exact hnr_pair x1 x2 (by simp) (by simp) n12 ⟨r1, H.isR (hne_y x2 m2) nb2 (hng_y x2 (by simp))⟩
      have b3 : (c H.Bl).Adj y x3 := by
        by_contra nb3
        exact hnr_pair x1 x3 (by simp) (by simp) n13 ⟨r1, H.isR (hne_y x3 m3) nb3 (hng_y x3 (by simp))⟩
      exact Or.inr (Or.inr ⟨b2, b3⟩)
  let F5 : Finset (Fin 17) := {x1, x2, x3, y, w0}
  let Rest := H.O \ F5
  have hF5_sub : F5 ⊆ H.O := by
    intro u hu; simp only [F5, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hF5_le : F5.card ≤ 5 := by
    simp only [F5]
    exact le_trans (card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (card_insert_le _ _) (Nat.succ_le_succ (by rw [card_singleton]))))))))
  have hcRest : 6 ≤ Rest.card := by
    have hsd := card_sdiff_of_subset hF5_sub
    change Rest.card = H.O.card - F5.card at hsd
    have hO := H.card_O; omega
  have hprop : ∀ u ∈ Rest, u ∉ H.UB ∧ ¬ (c H.Bl).Adj u y ∧ ¬ (c H.Bl).Adj u w0 := by
    intro u hu
    have hr := mem_sdiff.1 hu
    simp only [F5, mem_insert, mem_singleton, not_or] at hr
    refine ⟨hnotUB_rest u hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1, ?_, ?_⟩
    · intro euy
      by_cases huA : u ∈ H.UA
      · obtain ⟨au, hau⟩ := (mem_filter.1 huA).2
        obtain ⟨a1', ha1'⟩ := card_pos.1 (by omega : 0 < (H.BA y).card)
        have hca := pred_card_le_card_erase (s := H.BA y) (a := a1')
        obtain ⟨a2', ha2'⟩ := card_pos.1 (show 0 < ((H.BA y).erase a1').card by omega)
        rw [mem_erase] at ha2'
        exact ha2'.1 ((H.F2A hr.1 oy hr.2.2.2.2.1 euy hau ha2'.2).symm.trans
          (H.F2A hr.1 oy hr.2.2.2.2.1 euy hau ha1'))
      · obtain ⟨ay, hay⟩ := (mem_filter.1 (mem_inter.1 hy).2).2
        have kill_F3 : ∀ x ∈ H.WA, u ≠ x → (c H.Bl).Adj u x → False := by
          intro x hx hux eux
          obtain ⟨bx, hbx⟩ := (mem_filter.1 (mem_inter.1 hx).2).2
          exact H.F3 oy hr.1 (H.W_O (mem_inter.1 hx).1) (Ne.symm hr.2.2.2.2.1) hux (hne_y x hx) euy.symm eux hay hbx
        rcases hblue2_WA u hr.1 huA hr.2.1 hr.2.2.1 hr.2.2.2.1 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
        · exact kill_F3 x1 m1 hr.2.1 e
        · exact kill_F3 x1 m1 hr.2.1 e
        · exact kill_F3 x2 m2 hr.2.2.1 e
    · intro euw
      by_cases huA : u ∈ H.UA
      · obtain ⟨au, hau⟩ := (mem_filter.1 huA).2
        obtain ⟨bx, hbx⟩ := (mem_filter.1 (mem_inter.1 m1).2).2
        exact H.F3 hr.1 ow o1 hr.2.2.2.2.2 (hne_w0 x1 m1) hr.2.1 euw hb_w0_1 hau hbx
      ·
        have kill_C5 : ∀ xa xb : Fin 17, xa ∈ ({x1, x2, x3} : Finset (Fin 17)) → xb ∈ ({x1, x2, x3} : Finset (Fin 17)) →
            xa ≠ xb → (c H.Bl).Adj u xa → (c H.Bl).Adj y xa → (c H.Bl).Adj y xb → False := by
          intro xa xb hxa hxb hab euxa eyxa eyxb
          have hxaW : xa ∈ H.WA := by simp only [mem_insert, mem_singleton] at hxa; rcases hxa with rfl | rfl | rfl; exacts [m1, m2, m3]
          have hxbW : xb ∈ H.WA := by simp only [mem_insert, mem_singleton] at hxb; rcases hxb with rfl | rfl | rfl; exacts [m1, m2, m3]
          have hwxb : (c H.Bl).Adj w0 xb := by
            simp only [mem_insert, mem_singleton] at hxb; rcases hxb with rfl | rfl | rfl; exacts [hb_w0_1, hb_w0_2, hb_w0_3]
          have huxb : u ≠ xb := by
            simp only [mem_insert, mem_singleton] at hxb; rcases hxb with rfl | rfl | rfl; exacts [hr.2.1, hr.2.2.1, hr.2.2.2.1]
          exact H.cyc H.Bl
            (L1F.nd5 (Ne.symm hr.2.2.2.2.2) (hne_w0 xa hxaW) hwy (hne_w0 xb hxbW)
              euxa.ne hr.2.2.2.2.1 huxb (hne_y xa hxaW).symm hab (hne_y xb hxbW))
            euw.symm euxa eyxa.symm eyxb hwxb.symm
        rcases hblue2_WA u hr.1 huA hr.2.1 hr.2.2.1 hr.2.2.2.1 with ⟨eu1, eu2⟩ | ⟨eu1, eu3⟩ | ⟨eu2, eu3⟩ <;>
        rcases hy_blue2 with ⟨ey1, ey2⟩ | ⟨ey1, ey3⟩ | ⟨ey2, ey3⟩
        · exact kill_C5 x1 x2 (by simp) (by simp) n12 eu1 ey1 ey2
        · exact kill_C5 x1 x3 (by simp) (by simp) n13 eu1 ey1 ey3
        · exact kill_C5 x2 x3 (by simp) (by simp) n23 eu2 ey2 ey3
        · exact kill_C5 x1 x2 (by simp) (by simp) n12 eu1 ey1 ey2
        · exact kill_C5 x1 x3 (by simp) (by simp) n13 eu1 ey1 ey3
        · exact kill_C5 x3 x2 (by simp) (by simp) n23.symm eu3 ey3 ey2
        · exact kill_C5 x2 x1 (by simp) (by simp) n12.symm eu2 ey2 ey1
        · exact kill_C5 x3 x1 (by simp) (by simp) n13.symm eu3 ey3 ey1
        · exact kill_C5 x2 x3 (by simp) (by simp) n23 eu2 ey2 ey3
  obtain ⟨z1, hz1⟩ := card_pos.1 (by omega : 0 < Rest.card)
  have cr1 := pred_card_le_card_erase (s := Rest) (a := z1)
  obtain ⟨z2, hz2⟩ := card_pos.1 (show 0 < (Rest.erase z1).card by omega)
  rw [mem_erase] at hz2
  have p1 := hprop z1 hz1; have p2 := hprop z2 hz2.2
  have r1 := mem_sdiff.1 hz1; have r2 := mem_sdiff.1 hz2.2
  simp only [F5, mem_insert, mem_singleton, not_or] at r1 r2
  have hRb := H.R2B oy ow hwy.symm (mem_filter.1 hyHB).2 (mem_filter.1 hw0HB).2
  have hsubB : H.RB y ⊆ H.B := nb_sub _ _ _ _
  have hcB := card_sdiff_of_subset hsubB; rw [H.cB, hRb.2] at hcB
  obtain ⟨b3, hb3⟩ := card_pos.1 (show 0 < (H.B \ H.RB y).card by omega)
  rw [mem_sdiff] at hb3
  have hRBy : H.RB y = H.B.erase b3 := by
    apply eq_of_subset_of_card_le
    · intro b hb; exact mem_erase.2 ⟨fun h => hb3.2 (h ▸ hb), (mem_nb.1 hb).1⟩
    · rw [card_erase_of_mem hb3.1, H.cB, hRb.2]
  have hRBw : H.RB w0 = H.B.erase b3 := hRb.1.symm.trans hRBy
  have hGB_eq : ∀ u ∈ H.O, u ∉ H.UB → H.RB u = H.B.erase b3 → H.GB u = {b3} := by
    intro u huO huB hRBu
    ext b; simp only [mem_singleton]
    constructor
    · intro hb
      by_contra hne
      have : b ∈ H.RB u := by rw [hRBu]; exact mem_erase.2 ⟨hne, (mem_nb.1 hb).1⟩
      exact H.dRG u b ⟨(mem_nb.1 this).2, (mem_nb.1 hb).2⟩
    · intro hb; subst hb
      refine mem_nb.2 ⟨hb3.1, H.isG (H.neOB huO hb3.1)
        (fun e => by have : b ∈ H.RB u := mem_nb.2 ⟨hb3.1, e⟩; rw [hRBu] at this; exact (mem_erase.1 this).1 rfl)
        (fun e => huB (mem_filter.2 ⟨huO, ⟨b, mem_nb.2 ⟨hb3.1, e⟩⟩⟩))⟩
  exact H.swap.pair_R1_not_UA_le1 (H.swap_O.symm ▸ oy) (H.swap_O.symm ▸ ow) hwy.symm eg_wy.symm
    hb3.1 hRBy hRBw (hGB_eq y oy hy_notUB hRBy) (hGB_eq w0 ow hw0_notUB hRBw)
    (H.swap_O.symm ▸ r1.1) (H.swap_O.symm ▸ r2.1)
    (fun h => p1.1 (H.swap_UA ▸ h)) (fun h => p2.1 (H.swap_UA ▸ h))
    r1.2.2.2.2.1 r1.2.2.2.2.2 r2.2.2.2.2.1 r2.2.2.2.2.2 hz2.1.symm
    p1.2.1 p1.2.2 p2.2.1 p2.2.2

theorem card_W_le4 : H.W.card ≤ 4 := by
  have hA := H.card_WA_le3
  have hB := H.card_WB_le3
  have h0 := H.card_W0_le1
  have hsum : H.W.card = H.WA.card + H.WB.card + H.W0.card := by
    have hdAB : Disjoint H.WA H.WB := Finset.disjoint_left.2 (fun x hx hy =>
      (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 hy).2) (mem_inter.1 hx).2)
    have hdA0 : Disjoint H.WA H.W0 := Finset.disjoint_left.2 (fun x hx h0x =>
      (mem_sdiff.1 (mem_inter.1 h0x).2).2 (mem_union.2 (Or.inr (mem_inter.1 hx).2)))
    have hdB0 : Disjoint H.WB H.W0 := Finset.disjoint_left.2 (fun x hx h0x =>
      (mem_sdiff.1 (mem_inter.1 h0x).2).2 (mem_union.2 (Or.inl (mem_inter.1 hx).2)))
    rw [H.W_eq_union, card_union_of_disjoint (disjoint_union_left.2 ⟨hdA0, hdB0⟩),
        card_union_of_disjoint hdAB]
  by_contra h
  by_cases hA2 : 2 ≤ H.WA.card
  · have hB1 : H.WB.card ≤ 1 := by
      by_contra hB2; exact H.not_WA2_WB2 hA2 (by omega)
    exact H.W5_311_false (by omega) (by omega) (by omega)
  · exact H.swap.W5_311_false (by rw [H.swap_WA]; omega) (by rw [H.swap_WB]; omega) (by rw [H.swap_W0]; omega)

theorem green_tri_killer {I : Finset (Fin 17)} {x1 x2 x3 a3 : Fin 17}
    (hI : I ⊆ H.GA2 ∪ H.GB2) (hcI : I.card = 7)
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ (c H.G).Adj u v)
    (o1 : x1 ∈ H.O) (o2 : x2 ∈ H.O) (o3 : x3 ∈ H.O)
    (n12 : x1 ≠ x2) (n13 : x1 ≠ x3) (n23 : x2 ≠ x3)
    (ni1 : x1 ∉ I) (ni2 : x2 ∉ I) (ni3 : x3 ∉ I)
    (e12 : (c H.G).Adj x1 x2) (e13 : (c H.G).Adj x1 x3) (e23 : (c H.G).Adj x2 x3)
    (ha3A : a3 ∈ H.A) (ha3_1 : a3 ∈ H.GA x1) (ha3_2 : a3 ∈ H.GA x2) (ha3_3 : a3 ∈ H.GA x3) : False := by
  have ha3S : ∀ x ∈ ({x1, x2, x3} : Finset (Fin 17)), a3 ∈ H.GS x := by
    intro x hx; rw [GS_eq_union]; apply mem_union.2; left
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hIO : I ⊆ H.O := fun u hu => by
    rcases mem_union.1 (hI hu) with hA | hB
    exacts [H.GA2_O hA, H.GB2_O hB]
  have hitI : ∀ x ∈ ({x1, x2, x3} : Finset (Fin 17)), ∃ u ∈ I, (c H.G).Adj x u := by
    intro x hx
    have hxni : x ∉ I := by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    by_contra hno; push Not at hno
    have hle := H.ind_le7 H.G (I := insert x I) (by
      intro u hu v hv e
      rw [mem_insert] at hu hv
      rcases hu with rfl | huI <;> rcases hv with rfl | hvI
      · exact e.ne rfl
      · exact hno v hvI e
      · exact hno u huI e.symm
      · exact hind u huI v hvI e)
    rw [card_insert_of_notMem hxni, hcI] at hle; omega
  have hu0_ex : ∃ u0 ∈ I, a3 ∈ H.GA u0 := by
    by_contra hno; push Not at hno
    have hsub : I.biUnion H.GS ⊆ H.S.erase a3 := by
      rw [biUnion_subset]; intro u hu s hs
      refine mem_erase.2 ⟨fun h => hno u hu ?_, (mem_nb.1 hs).1⟩
      rw [h] at hs; exact mem_nb.2 ⟨ha3A, (mem_nb.1 hs).2⟩
    have hle := H.hallG hIO hind
    have hc := card_le_card hsub
    have ha3S' : a3 ∈ H.S := mem_union.2 (Or.inl ha3A)
    rw [card_erase_of_mem ha3S', H.card_S] at hc
    omega
  obtain ⟨u0, hu0I, ha3_u0⟩ := hu0_ex
  have no_hit_a3 : ∀ u ∈ I, a3 ∈ H.GA u → ∀ x ∈ ({x1, x2, x3} : Finset (Fin 17)), ¬ (c H.G).Adj x u := by
    intro u hu hau x hx e
    have huO := hIO hu
    have hne_W : ∀ w ∈ ({x1, x2, x3} : Finset (Fin 17)), w ≠ u := by
      intro w hw hwu; subst hwu
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [ni1 hu, ni2 hu, ni3 hu]
    have hauS : a3 ∈ H.GS u := by rw [GS_eq_union]; exact mem_union.2 (Or.inl hau)
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact H.P4_G huO o1 o2 o3 (hne_W x (by simp)).symm (hne_W x2 (by simp)).symm (hne_W x3 (by simp)).symm
        n12 n13 n23 e.symm e12 e23 hauS (ha3S x3 (by simp))
    · exact H.P4_G huO o2 o1 o3 (hne_W x (by simp)).symm (hne_W x1 (by simp)).symm (hne_W x3 (by simp)).symm
        n12.symm n23 n13 e.symm e12.symm e13 hauS (ha3S x3 (by simp))
    · exact H.P4_G huO o3 o1 o2 (hne_W x (by simp)).symm (hne_W x1 (by simp)).symm (hne_W x2 (by simp)).symm
        n13.symm n23.symm n12 e.symm e13.symm e12 hauS (ha3S x2 (by simp))
  have ex_J : ∃ J : Finset (Fin 17), J ⊆ I ∧
      (∀ v1 ∈ J, ∀ v2 ∈ J, (H.GS v1 ∩ H.GS v2).Nonempty) ∧
      (∀ x ∈ ({x1, x2, x3} : Finset (Fin 17)), ∀ u ∈ I, (c H.G).Adj x u → u ∈ J) := by
    rcases mem_union.1 (hI hu0I) with hu0A | hu0B
    · refine ⟨I \ H.GA2, sdiff_subset, ?_, ?_⟩
      · intro v1 hv1 v2 hv2
        have hv1B : v1 ∈ H.GB2 := by
          rcases mem_union.1 (hI (mem_sdiff.1 hv1).1) with hA | hB
          · exact False.elim ((mem_sdiff.1 hv1).2 hA)
          · exact hB
        have hv2B : v2 ∈ H.GB2 := by
          rcases mem_union.1 (hI (mem_sdiff.1 hv2).1) with hA | hB
          · exact False.elim ((mem_sdiff.1 hv2).2 hA)
          · exact hB
        obtain ⟨b, hb⟩ := H.GB_inter_nonempty hv1B hv2B
        rw [mem_inter] at hb
        exact ⟨b, mem_inter.2 ⟨by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb.1),
                               by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb.2)⟩⟩
      · intro x hx u hu e
        refine mem_sdiff.2 ⟨hu, fun huA => ?_⟩
        by_cases ha3_u : a3 ∈ H.GA u
        · exact no_hit_a3 u hu ha3_u x hx e
        · have hu1 : u ≠ u0 := fun h => ha3_u (h ▸ ha3_u0)
          obtain ⟨a, ha⟩ := H.GA_inter_nonempty huA hu0A; rw [mem_inter] at ha
          have ha_ne : a ≠ a3 := fun h => ha3_u (h ▸ ha.1)
          have hxO : x ∈ H.O := by
            simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
          have hxu0 : x ≠ u0 := fun h => by
            subst h; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl; exacts [ni1 hu0I, ni2 hu0I, ni3 hu0I]
          exact ha_ne (H.GR_G hxO (hIO hu) (hIO hu0I) e.ne hxu0 hu1 e
            (ha3S x hx) (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha3_u0))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.2))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.1))).symm
    · refine ⟨I \ H.GB2, sdiff_subset, ?_, ?_⟩
      · intro v1 hv1 v2 hv2
        have hv1A : v1 ∈ H.GA2 := by
          rcases mem_union.1 (hI (mem_sdiff.1 hv1).1) with hA | hB
          · exact hA
          · exact False.elim ((mem_sdiff.1 hv1).2 hB)
        have hv2A : v2 ∈ H.GA2 := by
          rcases mem_union.1 (hI (mem_sdiff.1 hv2).1) with hA | hB
          · exact hA
          · exact False.elim ((mem_sdiff.1 hv2).2 hB)
        obtain ⟨a, ha⟩ := H.GA_inter_nonempty hv1A hv2A
        rw [mem_inter] at ha
        exact ⟨a, mem_inter.2 ⟨by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.1),
                               by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha.2)⟩⟩
      · intro x hx u hu e
        refine mem_sdiff.2 ⟨hu, fun huB => ?_⟩
        by_cases ha3_u : a3 ∈ H.GA u
        · exact no_hit_a3 u hu ha3_u x hx e
        · have hu1 : u ≠ u0 := fun h => ha3_u (h ▸ ha3_u0)
          obtain ⟨b, hb⟩ := H.GB_inter_nonempty huB hu0B; rw [mem_inter] at hb
          have hb_ne : b ≠ a3 := (H.neAB ha3A (mem_nb.1 hb.1).1).symm
          have hxO : x ∈ H.O := by
            simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
          have hxu0 : x ≠ u0 := fun h => by
            subst h; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl; exacts [ni1 hu0I, ni2 hu0I, ni3 hu0I]
          exact hb_ne (H.GR_G hxO (hIO hu) (hIO hu0I) e.ne hxu0 hu1 e
            (ha3S x hx) (by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha3_u0))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb.2))
            (by rw [GS_eq_union]; exact mem_union.2 (Or.inr hb.1))).symm
  obtain ⟨J, hJI, hJsh, hJhit⟩ := ex_J
  obtain ⟨v1, hv1I, ev1⟩ := hitI x1 (by simp)
  obtain ⟨v2, hv2I, ev2⟩ := hitI x2 (by simp)
  have hv1J := hJhit x1 (by simp) v1 hv1I ev1
  have hv2J := hJhit x2 (by simp) v2 hv2I ev2
  have hv12 : v1 = v2 := by
    by_contra hne
    obtain ⟨s, hs⟩ := hJsh v1 hv1J v2 hv2J; rw [mem_inter] at hs
    exact H.P4_G (hIO hv1I) o1 o2 (hIO hv2I)
      ev1.ne.symm (fun h => ni2 (h ▸ hv1I)) hne
      n12 (fun h => ni1 (h ▸ hv2I)) ev2.ne
      ev1.symm e12 ev2 hs.1 hs.2
  subst hv12
  exact H.P4_G o1 (hIO hv1I) o2 o3
    ev1.ne n12 n13 ev2.ne.symm (fun h => ni3 (h ▸ hv1I)) n23
    ev1 ev2.symm e23 (ha3S x1 (by simp)) (ha3S x3 (by simp))

theorem WA_WB_no_red_of_W0 {x y w0 : Fin 17}
    (hx : x ∈ H.WA) (hy : y ∈ H.WB) (hw0 : w0 ∈ H.W0) : ¬ (c H.R).Adj x y := by
  intro er
  have hxHA := H.WA_sub_HA hx; have hyHB := H.WB_sub_HB hy
  have hw0HA := (mem_inter.1 (H.W0_sub_HA_HB hw0)).1
  have hw0HB := (mem_inter.1 (H.W0_sub_HA_HB hw0)).2
  have ox := (mem_filter.1 hxHA).1; have oy := (mem_filter.1 hyHB).1; have ow := (mem_filter.1 hw0HA).1
  have hxw : x ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union.2 (Or.inr (h ▸ (mem_inter.1 hx).2)))
  have hyw : y ≠ w0 := fun h => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union.2 (Or.inl (h ▸ (mem_inter.1 hy).2)))
  have hRa := H.R2A ox ow hxw (mem_filter.1 hxHA).2 (mem_filter.1 hw0HA).2
  have hRb := H.R2B oy ow hyw (mem_filter.1 hyHB).2 (mem_filter.1 hw0HB).2
  obtain ⟨a0, ha0⟩ := card_pos.1 (by omega : 0 < (H.RA x).card)
  obtain ⟨b0, hb0⟩ := card_pos.1 (by omega : 0 < (H.RB y).card)
  have ha0w : a0 ∈ H.RA w0 := hRa.1 ▸ ha0
  have hb0w : b0 ∈ H.RB w0 := hRb.1 ▸ hb0
  have ha0A := (mem_nb.1 ha0).1; have hb0B := (mem_nb.1 hb0).1
  exact H.cyc H.R
    (L1F.nd5 er.ne (H.neOB ox hb0B) hxw (H.neOA ox ha0A)
      (H.neOB oy hb0B) hyw (H.neOA oy ha0A) (H.neOB ow hb0B).symm (H.neAB ha0A hb0B).symm (H.neOA ow ha0A))
    er (mem_nb.1 hb0).2 ((mem_nb.1 hb0w).2.symm) (mem_nb.1 ha0w).2 ((mem_nb.1 ha0).2.symm)

theorem WA_killer_211 {I : Finset (Fin 17)} (hI : I ⊆ H.GA2 ∪ H.GB2)
    (hcI : I.card = 7) (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ (c H.G).Adj u v)
    (hWA : H.WA.card = 2) (hWB : H.WB.card = 1) (hW0 : H.W0.card = 1) : False := by
  obtain ⟨x1, hx1⟩ := card_pos.1 (by omega : 0 < H.WA.card)
  have c1 := pred_card_le_card_erase (s := H.WA) (a := x1)
  obtain ⟨x2, hx2⟩ := card_pos.1 (show 0 < (H.WA.erase x1).card by omega)
  rw [mem_erase] at hx2
  have m1 := hx1; have m2 := hx2.2; have n12 := hx2.1.symm
  obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < H.WB.card)
  obtain ⟨w0, hw0⟩ := card_pos.1 (by omega : 0 < H.W0.card)
  have o1 := H.W_O (mem_inter.1 m1).1; have o2 := H.W_O (mem_inter.1 m2).1
  have oy := H.W_O (mem_inter.1 hy).1; have ow := H.W_O (mem_inter.1 hw0).1
  have e12 := H.WA_green_clique m1 m2 n12
  have hw0HA := (mem_inter.1 (H.W0_sub_HA_HB hw0)).1
  have hw0HB := (mem_inter.1 (H.W0_sub_HA_HB hw0)).2
  have hyHB := H.WB_sub_HB hy
  have hw0_notUA : w0 ∉ H.UA := fun hA => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union.2 (Or.inl hA))
  have hw0_notUB : w0 ∉ H.UB := fun hB => (mem_sdiff.1 (mem_inter.1 hw0).2).2 (mem_union.2 (Or.inr hB))
  have hy_notUB : y ∉ H.UB := fun hB => (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 hy).2) hB
  have hne_w0 : ∀ x ∈ H.WA, w0 ≠ x := fun x hx h => hw0_notUB (h ▸ (mem_inter.1 hx).2)
  have hne_y : ∀ x ∈ H.WA, y ≠ x := fun x hx h => hy_notUB (h ▸ (mem_inter.1 hx).2)
  have hwy : w0 ≠ y := fun h => hw0_notUA (h ▸ (mem_inter.1 hy).2)
  have hni : ∀ w ∈ H.W, w ∉ I := fun w hw hwi => (mem_sdiff.1 hw).2 (hI hwi)
  have ni1 := hni x1 (mem_inter.1 m1).1; have ni2 := hni x2 (mem_inter.1 m2).1
  have niy := hni y (mem_inter.1 hy).1; have niw := hni w0 (mem_inter.1 hw0).1
  obtain ⟨a3, ha3A, hRA1, hRA2, hGA1, hGA2⟩ := H.WA_pair_struct m1 m2 n12
  have ha3_1 : a3 ∈ H.GA x1 := by rw [hGA1]; exact mem_singleton_self _
  have ha3_2 : a3 ∈ H.GA x2 := by rw [hGA2]; exact mem_singleton_self _
  have ha3_w0 : a3 ∈ H.GA w0 := by
    have hRw := (H.R2A ow o1 (hne_w0 x1 m1) (mem_filter.1 hw0HA).2 (mem_filter.1 (H.WA_sub_HA m1)).2).1
    refine mem_nb.2 ⟨ha3A, H.isG (H.neOA ow ha3A)
      (fun e => by have : a3 ∈ H.RA w0 := mem_nb.2 ⟨ha3A, e⟩; rw [hRw, hRA1] at this; exact (mem_erase.1 this).1 rfl)
      (fun e => hw0_notUA (mem_filter.2 ⟨ow, ⟨a3, mem_nb.2 ⟨ha3A, e⟩⟩⟩))⟩
  have hBB2_WA : ∀ x ∈ H.WA, 2 ≤ (H.BB x).card := by
    intro x hx
    have hRB0 : H.RB x = ∅ := by
      by_contra hne
      exact H.HA_RB_le1 (H.WA_sub_HA hx) hw0HA (hne_w0 x hx).symm (nonempty_iff_ne_empty.2 hne)
        (card_pos.1 (show 0 < (H.RB w0).card by have := (mem_filter.1 hw0HB).2; omega))
    have hxO := H.W_O (mem_inter.1 hx).1
    have hgb : (H.GB x).card ≤ 1 := by
      by_contra h; exact (mem_sdiff.1 (mem_inter.1 hx).1).2 (mem_union.2 (Or.inr (mem_filter.2 ⟨hxO, by omega⟩)))
    have sx := H.sumB hxO; rw [hRB0, card_empty] at sx; omega
  have hBA2_y : 2 ≤ (H.BA y).card := by
    have hRA0 : H.RA y = ∅ := by
      by_contra hne
      exact H.HB_RA_le1 hyHB hw0HB hwy.symm (nonempty_iff_ne_empty.2 hne)
        (card_pos.1 (show 0 < (H.RA w0).card by have := (mem_filter.1 hw0HA).2; omega))
    have hga : (H.GA y).card ≤ 1 := by
      by_contra h; exact (mem_sdiff.1 (mem_inter.1 hy).1).2 (mem_union.2 (Or.inl (mem_filter.2 ⟨oy, by omega⟩)))
    have sy := H.sumA oy; rw [hRA0, card_empty] at sy; omega
  by_cases eb_wy : (c H.Bl).Adj w0 y
  · obtain ⟨ay, hay⟩ := (mem_filter.1 (mem_inter.1 hy).2).2
    have eg_w1 : (c H.G).Adj w0 x1 := H.isG (hne_w0 x1 m1) (H.indR_HA _ hw0HA _ (H.WA_sub_HA m1)) (fun e => by
      obtain ⟨bx, hbx⟩ := (mem_filter.1 (mem_inter.1 m1).2).2
      exact H.F3 oy ow o1 hwy.symm (hne_w0 x1 m1) (hne_y x1 m1) eb_wy.symm e hay hbx)
    have eg_w2 : (c H.G).Adj w0 x2 := H.isG (hne_w0 x2 m2) (H.indR_HA _ hw0HA _ (H.WA_sub_HA m2)) (fun e => by
      obtain ⟨bx, hbx⟩ := (mem_filter.1 (mem_inter.1 m2).2).2
      exact H.F3 oy ow o2 hwy.symm (hne_w0 x2 m2) (hne_y x2 m2) eb_wy.symm e hay hbx)
    exact H.green_tri_killer hI hcI hind o1 o2 ow n12 (hne_w0 x1 m1).symm (hne_w0 x2 m2).symm
      ni1 ni2 niw e12 eg_w1.symm eg_w2.symm ha3A ha3_1 ha3_2 ha3_w0
  ·
    have eg_wy : (c H.G).Adj w0 y := H.isG hwy (H.indR_HB _ hw0HB _ hyHB) eb_wy
    have ha3S_1 : a3 ∈ H.GS x1 := by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha3_1)
    have ha3S_2 : a3 ∈ H.GS x2 := by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha3_2)
    have ha3S_w : a3 ∈ H.GS w0 := by rw [GS_eq_union]; exact mem_union.2 (Or.inl ha3_w0)
    have eb_y1 : (c H.Bl).Adj y x1 := H.isBl (hne_y x1 m1)
      (fun e => H.WA_WB_no_red_of_W0 m1 hy hw0 e.symm)
      (fun e => H.P4_G ow oy o1 o2 hwy (hne_w0 x1 m1) (hne_w0 x2 m2) (hne_y x1 m1) (hne_y x2 m2) n12
        eg_wy e e12 ha3S_w ha3S_2)
    have eb_y2 : (c H.Bl).Adj y x2 := H.isBl (hne_y x2 m2)
      (fun e => H.WA_WB_no_red_of_W0 m2 hy hw0 e.symm)
      (fun e => H.P4_G ow oy o2 o1 hwy (hne_w0 x2 m2) (hne_w0 x1 m1) (hne_y x2 m2) (hne_y x1 m1) n12.symm
        eg_wy e e12.symm ha3S_w ha3S_1)
    have kill_w0_blue : ∀ xa xb : Fin 17,
        xa ∈ H.WA → xb ∈ H.WA → xa ≠ xb →
        (c H.Bl).Adj w0 xa → (c H.Bl).Adj y xa → (c H.Bl).Adj y xb → False := by
      intro xa xb hxa hxb hab eb_wa eb_ya eb_yb
      have oxa := H.W_O (mem_inter.1 hxa).1; have oxb := H.W_O (mem_inter.1 hxb).1
      have hIO : I ⊆ H.O := fun u hu => by rcases mem_union.1 (hI hu) with hA | hB; exacts [H.GA2_O hA, H.GB2_O hB]
      have hRb := H.R2B oy ow hwy.symm (mem_filter.1 hyHB).2 (mem_filter.1 hw0HB).2
      have hsubB : H.RB y ⊆ H.B := nb_sub _ _ _ _
      have hcB := card_sdiff_of_subset hsubB; rw [H.cB, hRb.2] at hcB
      obtain ⟨b3, hb3⟩ := card_pos.1 (show 0 < (H.B \ H.RB y).card by omega)
      rw [mem_sdiff] at hb3
      have hRBy : H.RB y = H.B.erase b3 := by
        apply eq_of_subset_of_card_le
        · intro b hb; exact mem_erase.2 ⟨fun h => hb3.2 (h ▸ hb), (mem_nb.1 hb).1⟩
        · rw [card_erase_of_mem hb3.1, H.cB, hRb.2]
      have hRBw : H.RB w0 = H.B.erase b3 := hRb.1.symm.trans hRBy
      have hGB_eq : ∀ u ∈ H.O, u ∉ H.UB → H.RB u = H.B.erase b3 → H.GB u = {b3} := by
        intro u huO huB hRBu
        ext b; simp only [mem_singleton]
        constructor
        · intro hb; by_contra hne
          have : b ∈ H.RB u := by rw [hRBu]; exact mem_erase.2 ⟨hne, (mem_nb.1 hb).1⟩
          exact H.dRG u b ⟨(mem_nb.1 this).2, (mem_nb.1 hb).2⟩
        · intro hb; subst hb
          refine mem_nb.2 ⟨hb3.1, H.isG (H.neOB huO hb3.1)
            (fun e => by have : b ∈ H.RB u := mem_nb.2 ⟨hb3.1, e⟩; rw [hRBu] at this; exact (mem_erase.1 this).1 rfl)
            (fun e => huB (mem_filter.2 ⟨huO, ⟨b, mem_nb.2 ⟨hb3.1, e⟩⟩⟩))⟩
      let S1 := I.filter (fun u => u ∉ H.UA ∧ ¬ (c H.Bl).Adj u xa ∧ ¬ (c H.Bl).Adj u xb)
      let S2 := I.filter (fun u => u ∉ H.UB ∧ ¬ (c H.Bl).Adj u y ∧ ¬ (c H.Bl).Adj u w0)
      have hcS1 : S1.card ≤ 1 := card_le_one.2 (fun u1 hu1 u2 hu2 => by
        by_contra hne
        have f1 := mem_filter.1 hu1; have f2 := mem_filter.1 hu2
        exact H.WA2_R1_not_UA_le1 hxa hxb hab (hIO f1.1) (hIO f2.1) f1.2.1 f2.2.1
          (fun h => hni xa (mem_inter.1 hxa).1 (h ▸ f1.1))
          (fun h => hni xb (mem_inter.1 hxb).1 (h ▸ f1.1))
          (fun h => hni xa (mem_inter.1 hxa).1 (h ▸ f2.1))
          (fun h => hni xb (mem_inter.1 hxb).1 (h ▸ f2.1)) hne
          f1.2.2.1 f1.2.2.2 f2.2.2.1 f2.2.2.2)
      have hcS2 : S2.card ≤ 1 := card_le_one.2 (fun u1 hu1 u2 hu2 => by
        by_contra hne
        have f1 := mem_filter.1 hu1; have f2 := mem_filter.1 hu2
        exact H.swap.pair_R1_not_UA_le1 (H.swap_O.symm ▸ oy) (H.swap_O.symm ▸ ow) hwy.symm eg_wy.symm
          hb3.1 hRBy hRBw (hGB_eq y oy hy_notUB hRBy) (hGB_eq w0 ow hw0_notUB hRBw)
          (H.swap_O.symm ▸ hIO f1.1) (H.swap_O.symm ▸ hIO f2.1)
          (fun h => f1.2.1 (H.swap_UA ▸ h)) (fun h => f2.2.1 (H.swap_UA ▸ h))
          (fun h => niy (h ▸ f1.1)) (fun h => niw (h ▸ f1.1))
          (fun h => niy (h ▸ f2.1)) (fun h => niw (h ▸ f2.1)) hne
          f1.2.2.1 f1.2.2.2 f2.2.2.1 f2.2.2.2)
      let M := I \ (S1 ∪ S2)
      have hcM : 5 ≤ M.card := by
        have hsub : S1 ∪ S2 ⊆ I := union_subset (filter_subset _ _) (filter_subset _ _)
        have hsd := card_sdiff_of_subset hsub
        change M.card = I.card - (S1 ∪ S2).card at hsd
        have hu := card_union_le S1 S2
        omega
      have hM_blue : ∀ u ∈ M, (c H.Bl).Adj u w0 ∧ (c H.Bl).Adj u xa := by
        intro u hu
        have hm := mem_sdiff.1 hu
        have huI := hm.1; have huO := hIO huI
        have hns1 : u ∉ S1 := fun h => hm.2 (mem_union.2 (Or.inl h))
        have hns2 : u ∉ S2 := fun h => hm.2 (mem_union.2 (Or.inr h))
        have hu_xa : u ≠ xa := fun h => hni xa (mem_inter.1 hxa).1 (h ▸ huI)
        have hu_xb : u ≠ xb := fun h => hni xb (mem_inter.1 hxb).1 (h ▸ huI)
        have hu_y : u ≠ y := fun h => niy (h ▸ huI)
        have hu_w : u ≠ w0 := fun h => niw (h ▸ huI)
        have huB : u ∉ H.UB := by
          intro hB
          have hA : u ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hB
          obtain ⟨bu, hbu⟩ := (mem_filter.1 hB).2
          have hnb : ∀ x ∈ H.WA, u ≠ x → ¬ (c H.Bl).Adj u x := by
            intro x hx hux eb
            have h2 := hBB2_WA x hx
            obtain ⟨b1, hb1⟩ := card_pos.1 (by omega : 0 < (H.BB x).card)
            have hcb := pred_card_le_card_erase (s := H.BB x) (a := b1)
            obtain ⟨b2, hb2⟩ := card_pos.1 (show 0 < ((H.BB x).erase b1).card by omega)
            rw [mem_erase] at hb2
            exact hb2.1 ((H.F2B huO (H.W_O (mem_inter.1 hx).1) hux eb hbu hb2.2).symm.trans
              (H.F2B huO (H.W_O (mem_inter.1 hx).1) hux eb hbu hb1))
          exact hns1 (mem_filter.2 ⟨huI, hA, hnb xa hxa hu_xa, hnb xb hxb hu_xb⟩)
        have huA : u ∉ H.UA := by
          intro hA
          obtain ⟨au, hau⟩ := (mem_filter.1 hA).2
          have hnby : ¬ (c H.Bl).Adj u y := by
            intro eb
            obtain ⟨a1', ha1'⟩ := card_pos.1 (by omega : 0 < (H.BA y).card)
            have hca := pred_card_le_card_erase (s := H.BA y) (a := a1')
            obtain ⟨a2', ha2'⟩ := card_pos.1 (show 0 < ((H.BA y).erase a1').card by omega)
            rw [mem_erase] at ha2'
            exact ha2'.1 ((H.F2A huO oy hu_y eb hau ha2'.2).symm.trans (H.F2A huO oy hu_y eb hau ha1'))
          have hnbw : ¬ (c H.Bl).Adj u w0 := by
            intro eb
            obtain ⟨bx, hbx⟩ := (mem_filter.1 (mem_inter.1 hxa).2).2
            exact H.F3 huO ow oxa hu_w (hne_w0 xa hxa) hu_xa eb eb_wa hau hbx
          exact hns2 (mem_filter.2 ⟨huI, huB, hnby, hnbw⟩)
        have hba_or : (c H.Bl).Adj u xa ∨ (c H.Bl).Adj u xb := by
          by_contra hno; push Not at hno
          exact hns1 (mem_filter.2 ⟨huI, huA, hno.1, hno.2⟩)
        have hnby : ¬ (c H.Bl).Adj u y := by
          intro eb
          obtain ⟨ay, hay⟩ := (mem_filter.1 (mem_inter.1 hy).2).2
          rcases hba_or with ea | eb'
          · obtain ⟨bx, hbx⟩ := (mem_filter.1 (mem_inter.1 hxa).2).2
            exact H.F3 oy huO oxa hu_y.symm hu_xa (hne_y xa hxa) eb.symm ea hay hbx
          · obtain ⟨bx, hbx⟩ := (mem_filter.1 (mem_inter.1 hxb).2).2
            exact H.F3 oy huO oxb hu_y.symm hu_xb (hne_y xb hxb) eb.symm eb' hay hbx
        have euw : (c H.Bl).Adj u w0 := by
          by_contra hno; exact hns2 (mem_filter.2 ⟨huI, huB, hnby, hno⟩)
        have hnb_xb : ¬ (c H.Bl).Adj u xb := fun euxb =>
          H.cyc H.Bl
            (L1F.nd5 hu_w.symm (hne_w0 xb hxb) hwy (hne_w0 xa hxa)
              hu_xb hu_y hu_xa (hne_y xb hxb).symm hab.symm (hne_y xa hxa))
            euw.symm euxb eb_yb.symm eb_ya eb_wa.symm
        exact ⟨euw, hba_or.resolve_right hnb_xb⟩
      have hno_bP3 : ∀ u1 ∈ M, ∀ u2 ∈ M, ∀ u3 ∈ M,
          u1 ≠ u2 → u2 ≠ u3 → u1 ≠ u3 → (c H.Bl).Adj u1 u2 → (c H.Bl).Adj u2 u3 → False := by
        intro u1 hu1 u2 hu2 u3 hu3 n12' n23' n13' b12 b23
        have i1 := (mem_sdiff.1 hu1).1; have i2 := (mem_sdiff.1 hu2).1; have i3 := (mem_sdiff.1 hu3).1
        have h1 := hM_blue u1 hu1; have h3 := hM_blue u3 hu3
        exact H.cyc H.Bl
          (L1F.nd5 (fun (h : xa = u1) => hni xa (mem_inter.1 hxa).1 (h ▸ i1))
            (fun (h : xa = u2) => hni xa (mem_inter.1 hxa).1 (h ▸ i2))
            (fun (h : xa = u3) => hni xa (mem_inter.1 hxa).1 (h ▸ i3))
            (hne_w0 xa hxa).symm n12' n13' (fun (h : u1 = w0) => niw (h ▸ i1))
            n23' (fun (h : u2 = w0) => niw (h ▸ i2)) (fun (h : u3 = w0) => niw (h ▸ i3)))
          h1.2.symm b12 b23 h3.1 eb_wa
      obtain ⟨p1, hp1⟩ := card_pos.1 (by omega : 0 < M.card)
      have cm1 := pred_card_le_card_erase (s := M) (a := p1)
      obtain ⟨p2, hp2⟩ := card_pos.1 (show 0 < (M.erase p1).card by omega)
      have cm2 := pred_card_le_card_erase (s := M.erase p1) (a := p2)
      obtain ⟨p3, hp3⟩ := card_pos.1 (show 0 < ((M.erase p1).erase p2).card by omega)
      have cm3 := pred_card_le_card_erase (s := (M.erase p1).erase p2) (a := p3)
      obtain ⟨p4, hp4⟩ := card_pos.1 (show 0 < (((M.erase p1).erase p2).erase p3).card by omega)
      have cm4 := pred_card_le_card_erase (s := ((M.erase p1).erase p2).erase p3) (a := p4)
      obtain ⟨p5, hp5⟩ := card_pos.1 (show 0 < ((((M.erase p1).erase p2).erase p3).erase p4).card by omega)
      simp only [mem_erase] at hp2 hp3 hp4 hp5
      let P5 : Finset (Fin 17) := {p1, p2, p3, p4, p5}
      have hP5M : P5 ⊆ M := by
        intro u hu; simp only [P5, mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        exacts [hp1, hp2.2, hp3.2.2, hp4.2.2.2, hp5.2.2.2.2]
      have hcP5 : P5.card = 5 := by
        simp only [P5]
        rw [card_insert_of_notMem (by simp [hp2.1.symm, hp3.2.1.symm, hp4.2.2.1.symm, hp5.2.2.2.1.symm]),
            card_insert_of_notMem (by simp [hp3.1.symm, hp4.2.1.symm, hp5.2.2.1.symm]),
            card_insert_of_notMem (by simp [hp4.1.symm, hp5.2.1.symm]),
            card_insert_of_notMem (by simp [hp5.1.symm]), card_singleton]
      by_cases hexB : ∃ q1 ∈ P5, ∃ q2 ∈ P5, (c H.Bl).Adj q1 q2
      · obtain ⟨q1, hq1, q2, hq2, eb12⟩ := hexB
        have hq12 := eb12.ne
        have cq1 := pred_card_le_card_erase (s := P5) (a := q1)
        have cq2 := pred_card_le_card_erase (s := P5.erase q1) (a := q2)
        obtain ⟨q3, hq3⟩ := card_pos.1 (show 0 < ((P5.erase q1).erase q2).card by omega)
        have cq3 := pred_card_le_card_erase (s := (P5.erase q1).erase q2) (a := q3)
        obtain ⟨q4, hq4⟩ := card_pos.1 (show 0 < (((P5.erase q1).erase q2).erase q3).card by omega)
        have cq4 := pred_card_le_card_erase (s := ((P5.erase q1).erase q2).erase q3) (a := q4)
        obtain ⟨q5, hq5⟩ := card_pos.1 (show 0 < ((((P5.erase q1).erase q2).erase q3).erase q4).card by omega)
        simp only [mem_erase] at hq3 hq4 hq5
        have mq1 := hP5M hq1; have mq2 := hP5M hq2
        have mq3 := hP5M hq3.2.2; have mq4 := hP5M hq4.2.2.2; have mq5 := hP5M hq5.2.2.2.2
        have n13' := hq3.2.1.symm; have n23' := hq3.1.symm
        have n14' := hq4.2.2.1.symm; have n24' := hq4.2.1.symm; have n34' := hq4.1.symm
        have n15' := hq5.2.2.2.1.symm; have n25' := hq5.2.2.1.symm; have n35' := hq5.2.1.symm; have n45' := hq5.1.symm
        have hred_cross : ∀ u ∈ ({q1, q2} : Finset (Fin 17)), ∀ v ∈ ({q3, q4, q5} : Finset (Fin 17)),
            u ≠ v → (c H.R).Adj u v := by
          intro u hu v hv huv
          have huM : u ∈ M := by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exacts [mq1, mq2]
          have hvM : v ∈ M := by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl; exacts [mq3, mq4, mq5]
          refine H.isR huv ?_ (hind u (mem_sdiff.1 huM).1 v (mem_sdiff.1 hvM).1)
          intro eb
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · have hv2 : q2 ≠ v := by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl; exacts [n23', n24', n25']
            exact hno_bP3 q2 mq2 u mq1 v hvM hq12.symm huv hv2 eb12.symm eb
          · have hv1 : q1 ≠ v := by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl; exacts [n13', n14', n15']
            exact hno_bP3 q1 mq1 u mq2 v hvM hq12 huv hv1 eb12 eb
        by_cases b34 : (c H.Bl).Adj q3 q4
        · have r35 : (c H.R).Adj q3 q5 := H.isR n35' (fun e => hno_bP3 q4 mq4 q3 mq3 q5 mq5 n34'.symm n35' n45' b34.symm e) (hind q3 (mem_sdiff.1 mq3).1 q5 (mem_sdiff.1 mq5).1)
          exact H.cyc H.R
            (L1F.nd5 n13' n15' hq12 n14' n35' n23'.symm n34' n25'.symm n45'.symm n24')
            (hred_cross q1 (by simp) q3 (by simp) n13') r35
            (hred_cross q2 (by simp) q5 (by simp) n25').symm
            (hred_cross q2 (by simp) q4 (by simp) n24')
            (hred_cross q1 (by simp) q4 (by simp) n14').symm
        · have r34 : (c H.R).Adj q3 q4 := H.isR n34' b34 (hind q3 (mem_sdiff.1 mq3).1 q4 (mem_sdiff.1 mq4).1)
          exact H.cyc H.R
            (L1F.nd5 n13' n14' hq12 n15' n34' n23'.symm n35' n24'.symm n45' n25')
            (hred_cross q1 (by simp) q3 (by simp) n13') r34
            (hred_cross q2 (by simp) q4 (by simp) n24').symm
            (hred_cross q2 (by simp) q5 (by simp) n25')
            (hred_cross q1 (by simp) q5 (by simp) n15').symm
      · push Not at hexB
        have := H.clique_le4 H.R (T := P5) (fun u hu v hv huv =>
          H.isR huv (hexB u hu v hv) (hind u (mem_sdiff.1 (hP5M hu)).1 v (mem_sdiff.1 (hP5M hv)).1))
        omega
    by_cases eb_w1 : (c H.Bl).Adj w0 x1
    · exact kill_w0_blue x1 x2 m1 m2 n12 eb_w1 eb_y1 eb_y2
    · by_cases eb_w2 : (c H.Bl).Adj w0 x2
      · exact kill_w0_blue x2 x1 m2 m1 n12.symm eb_w2 eb_y2 eb_y1
      · exact H.green_tri_killer hI hcI hind o1 o2 ow n12 (hne_w0 x1 m1).symm (hne_w0 x2 m2).symm
          ni1 ni2 niw e12
          (H.isG (hne_w0 x1 m1).symm (H.indR_HA _ (H.WA_sub_HA m1) _ hw0HA) (fun e => eb_w1 e.symm))
          (H.isG (hne_w0 x2 m2).symm (H.indR_HA _ (H.WA_sub_HA m2) _ hw0HA) (fun e => eb_w2 e.symm))
          ha3A ha3_1 ha3_2 ha3_w0

theorem W4_killer {I : Finset (Fin 17)} (hI : I ⊆ H.GA2 ∪ H.GB2)
    (hcI : I.card = 7) (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ (c H.G).Adj u v)
    (hW4 : H.W.card = 4) : False := by
  have hA := H.card_WA_le3; have hB := H.card_WB_le3; have h0 := H.card_W0_le1
  have hsum : H.W.card = H.WA.card + H.WB.card + H.W0.card := by
    have hdAB : Disjoint H.WA H.WB := Finset.disjoint_left.2 (fun x hx hy =>
      (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 hy).2) (mem_inter.1 hx).2)
    have hdA0 : Disjoint H.WA H.W0 := Finset.disjoint_left.2 (fun x hx h0x =>
      (mem_sdiff.1 (mem_inter.1 h0x).2).2 (mem_union.2 (Or.inr (mem_inter.1 hx).2)))
    have hdB0 : Disjoint H.WB H.W0 := Finset.disjoint_left.2 (fun x hx h0x =>
      (mem_sdiff.1 (mem_inter.1 h0x).2).2 (mem_union.2 (Or.inl (mem_inter.1 hx).2)))
    rw [H.W_eq_union, card_union_of_disjoint (disjoint_union_left.2 ⟨hdA0, hdB0⟩),
        card_union_of_disjoint hdAB]
  by_cases hA3 : H.WA.card = 3
  · exact H.WA_killer_3 hI hcI hind hA3
  · by_cases hB3 : H.WB.card = 3
    · exact H.swap.WA_killer_3 (by rw [H.swap_GA2, H.swap_GB2, union_comm]; exact hI) hcI hind
        (by rw [H.swap_WA]; exact hB3)
    · by_cases hA2 : 2 ≤ H.WA.card
      · have hB1 : H.WB.card ≤ 1 := by by_contra h; exact H.not_WA2_WB2 hA2 (by omega)
        exact H.WA_killer_211 hI hcI hind (by omega) (by omega) (by omega)
      · exact H.swap.WA_killer_211 (by rw [H.swap_GA2, H.swap_GB2, union_comm]; exact hI) hcI hind
          (by rw [H.swap_WA]; omega) (by rw [H.swap_WB]; omega) (by rw [H.swap_W0]; omega)

theorem G2_edge_blue_left {z1 z2 x y : Fin 17}
    (hz1 : z1 ∈ H.G2) (hz2 : z2 ∈ H.G2) (hx : x ∈ H.GA') (hy : y ∈ H.GB')
    (eg : (c H.G).Adj z1 z2) :
    (c H.Bl).Adj z1 x ∧ (c H.Bl).Adj z2 x := by
  have hz12 := eg.ne
  have hz1A := (mem_inter.1 hz1).1; have hz1B := (mem_inter.1 hz1).2
  have hz2A := (mem_inter.1 hz2).1; have hz2B := (mem_inter.1 hz2).2
  have hxA := (mem_sdiff.1 hx).1; have hyB := (mem_sdiff.1 hy).1
  have oz1 := H.GA2_O hz1A; have oz2 := H.GA2_O hz2A
  have ox := H.GA2_O hxA; have oy := H.GB2_O hyB
  have h1x : z1 ≠ x := fun h => (mem_sdiff.1 hx).2 (h ▸ hz1B)
  have h2x : z2 ≠ x := fun h => (mem_sdiff.1 hx).2 (h ▸ hz2B)
  have h1y : z1 ≠ y := fun h => (mem_sdiff.1 hy).2 (h ▸ hz1A)
  have h2y : z2 ≠ y := fun h => (mem_sdiff.1 hy).2 (h ▸ hz2A)
  have hxy : x ≠ y := fun h => (mem_sdiff.1 hy).2 (h ▸ hxA)
  have hng1x : ¬ (c H.G).Adj z1 x := fun e => h2x (H.GA2_deg_le1 hz1A hz2A hxA eg e)
  have hng2x : ¬ (c H.G).Adj z2 x := fun e => h1x (H.GA2_deg_le1 hz2A hz1A hxA eg.symm e)
  have hng1y : ¬ (c H.G).Adj z1 y := fun e => h2y (H.swap.GA2_deg_le1 (H.swap_GA2.symm ▸ hz1B) (H.swap_GA2.symm ▸ hz2B) (H.swap_GA2.symm ▸ hyB) eg e)
  have hng2y : ¬ (c H.G).Adj z2 y := fun e => h1y (H.swap.GA2_deg_le1 (H.swap_GA2.symm ▸ hz2B) (H.swap_GA2.symm ▸ hz1B) (H.swap_GA2.symm ▸ hyB) eg.symm e)
  have hngxy : ¬ (c H.G).Adj x y := H.no_cross_of_G2 hz1 hx hy
  have gA := H.gEdge_GA hz1A hz2A hxA hz12 h1x h2x eg
  have gB := H.gEdge_GB hz1B hz2B hyB hz12 h1y h2y eg
  obtain ⟨a0, ha0A, ha0G, hGAz1⟩ := H.GA_eq_erase gA.1
  obtain ⟨a1, ha1A, ha1G, hGAx⟩ := H.GA_eq_erase gA.2.2.1
  have ha01 : a0 ≠ a1 := fun h => gA.2.2.2 (by rw [hGAx, hGAz1, h])
  obtain ⟨a2, ha2A, ha20, ha21⟩ := third3 H.cA (a := a0) (a' := a1)
  obtain ⟨b0, hb0B, hb0G, hGBz1⟩ := H.GB_eq_erase gB.1
  obtain ⟨b1, hb1B, hb1G, hGBy⟩ := H.GB_eq_erase gB.2.2.1
  have hb01 : b0 ≠ b1 := fun h => gB.2.2.2 (by rw [hGBy, hGBz1, h])
  obtain ⟨b2, hb2B, hb20, hb21⟩ := third3 H.cB (a := b0) (a' := b1)
  have hGBx_sub : H.GB x ⊆ {b0} := by
    intro b hb; rw [mem_singleton]; by_contra hne
    have hbz1 : b ∈ H.GB z1 := by rw [hGBz1]; exact mem_erase.2 ⟨hne, (mem_nb.1 hb).1⟩
    exact (Finset.disjoint_left.1 (H.nuclear_GA hz1A hz2A hxA hz12 h1x h2x eg).1 hbz1) hb
  have hGAy_sub : H.GA y ⊆ {a0} := by
    intro a ha; rw [mem_singleton]; by_contra hne
    have haz1 : a ∈ H.GA z1 := by rw [hGAz1]; exact mem_erase.2 ⟨hne, (mem_nb.1 ha).1⟩
    exact (Finset.disjoint_left.1 (H.nuclear_GB hz1B hz2B hyB hz12 h1y h2y eg).1 haz1) ha
  have blue_zx : ∀ z : Fin 17, z ∈ H.O → z ≠ x → z ≠ y →
      H.GA z = H.A.erase a0 → H.GB z = H.B.erase b0 →
      ¬ (c H.G).Adj z x → ¬ (c H.G).Adj z y → (c H.Bl).Adj z x := by
    intro z oz hzx hzy hGAz hGBz hngzx hngzy
    refine H.isBl hzx ?_ hngzx
    intro erzx
    have ha0Gz : a0 ∉ H.GA z := by rw [hGAz]; exact notMem_erase _ _
    have hb0Gz : b0 ∉ H.GB z := by rw [hGBz]; exact notMem_erase _ _
    by_cases hzA : z ∈ H.UA
    · have ha0Bz : a0 ∈ H.BA z := by
        obtain ⟨a, ha⟩ := (mem_filter.1 hzA).2
        by_cases h : a = a0
        · exact h ▸ ha
        · exfalso; have : a ∈ H.GA z := by rw [hGAz]; exact mem_erase.2 ⟨h, (mem_nb.1 ha).1⟩
          exact H.dBG z a ⟨(mem_nb.1 ha).2, (mem_nb.1 this).2⟩
      have hznotB : z ∉ H.UB := fun h => (Finset.disjoint_left.1 H.disj_UA_UB hzA) h
      have hb0Rz : b0 ∈ H.RB z := H.mem_RB_of_not_UB oz hb0B hb0Gz hznotB
      have hb1Bx : b1 ∈ H.BB x := mem_nb.2 ⟨hb1B, H.isBl (H.neOB ox hb1B)
        (fun er => hb01 (H.R1B oz ox hzx erzx hb0Rz (mem_nb.2 ⟨hb1B, er⟩)))
        (fun eg' => hb01.symm (mem_singleton.1 (hGBx_sub (mem_nb.2 ⟨hb1B, eg'⟩))))⟩
      have hb2Bx : b2 ∈ H.BB x := mem_nb.2 ⟨hb2B, H.isBl (H.neOB ox hb2B)
        (fun er => hb20.symm (H.R1B oz ox hzx erzx hb0Rz (mem_nb.2 ⟨hb2B, er⟩)))
        (fun eg' => hb20 (mem_singleton.1 (hGBx_sub (mem_nb.2 ⟨hb2B, eg'⟩))))⟩
      have hxB : x ∈ H.UB := mem_filter.2 ⟨ox, ⟨b1, hb1Bx⟩⟩
      have hxnotA : x ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hxB
      have ha1Rx : a1 ∈ H.RA x := H.mem_RA_of_not_UA ox ha1A ha1G hxnotA
      have hrxy : (c H.R).Adj x y := H.isR hxy (fun ebxy => by
        have hnbzy : ¬ (c H.Bl).Adj z y := fun ebzy =>
          H.F3 oz oy ox hzy hxy.symm hzx ebzy ebxy.symm ha0Bz hb1Bx
        have hrzy : (c H.R).Adj z y := H.isR hzy hnbzy hngzy
        have hb1By : b1 ∈ H.BB y := mem_nb.2 ⟨hb1B, H.isBl (H.neOB oy hb1B)
          (fun er => hb01 (H.R1B oz oy hzy hrzy hb0Rz (mem_nb.2 ⟨hb1B, er⟩)))
          (fun eg' => hb1G (mem_nb.2 ⟨hb1B, eg'⟩))⟩
        exact hb21 ((H.F2B ox oy hxy ebxy hb2Bx hb1By).trans (H.F2B ox oy hxy ebxy hb1Bx hb1By).symm)) hngxy
      have ha2By : a2 ∈ H.BA y := mem_nb.2 ⟨ha2A, H.isBl (H.neOA oy ha2A)
        (fun er => ha21 (H.R1A ox oy hxy hrxy ha1Rx (mem_nb.2 ⟨ha2A, er⟩)).symm)
        (fun eg' => ha20 (mem_singleton.1 (hGAy_sub (mem_nb.2 ⟨ha2A, eg'⟩))))⟩
      have hyA : y ∈ H.UA := mem_filter.2 ⟨oy, ⟨a2, ha2By⟩⟩
      have hb1Ry : b1 ∈ H.RB y := H.mem_RB_of_not_UB oy hb1B hb1G (fun h => (Finset.disjoint_left.1 H.disj_UA_UB hyA) h)
      rcases H.cov _ _ hzy with er | eb | eg'
      · exact hb01 (H.R1B oz oy hzy er hb0Rz hb1Ry)
      · exact ha20.symm (H.F2A oz oy hzy eb ha0Bz ha2By)
      · exact hngzy eg'
    · have ha0Rz : a0 ∈ H.RA z := H.mem_RA_of_not_UA oz ha0A ha0Gz hzA
      have ha1Bx : a1 ∈ H.BA x := mem_nb.2 ⟨ha1A, H.isBl (H.neOA ox ha1A)
        (fun er => ha01 (H.R1A oz ox hzx erzx ha0Rz (mem_nb.2 ⟨ha1A, er⟩)))
        (fun eg' => ha1G (mem_nb.2 ⟨ha1A, eg'⟩))⟩
      have hxA : x ∈ H.UA := mem_filter.2 ⟨ox, ⟨a1, ha1Bx⟩⟩
      have hxnotB : x ∉ H.UB := fun h => (Finset.disjoint_left.1 H.disj_UA_UB hxA) h
      have hb1Rx : b1 ∈ H.RB x := H.mem_RB_of_not_UB ox hb1B
        (fun h => hb01.symm (mem_singleton.1 (hGBx_sub h))) hxnotB
      have hb2Rx : b2 ∈ H.RB x := H.mem_RB_of_not_UB ox hb2B
        (fun h => hb20 (mem_singleton.1 (hGBx_sub h))) hxnotB
      have hb0Bz : b0 ∈ H.BB z := mem_nb.2 ⟨hb0B, H.isBl (H.neOB oz hb0B)
        (fun er => hb01 (H.R1B oz ox hzx erzx (mem_nb.2 ⟨hb0B, er⟩) hb1Rx))
        (fun eg' => hb0Gz (mem_nb.2 ⟨hb0B, eg'⟩))⟩
      have hbxy : (c H.Bl).Adj x y := H.isBl hxy (fun erxy => by
        have hb1By : b1 ∈ H.BB y := mem_nb.2 ⟨hb1B, H.isBl (H.neOB oy hb1B)
          (fun er => hb21 (H.R1B ox oy hxy erxy hb2Rx (mem_nb.2 ⟨hb1B, er⟩)))
          (fun eg' => hb1G (mem_nb.2 ⟨hb1B, eg'⟩))⟩
        have hyB : y ∈ H.UB := mem_filter.2 ⟨oy, ⟨b1, hb1By⟩⟩
        have ha1Ry : a1 ∈ H.RA y := H.mem_RA_of_not_UA oy ha1A
          (fun h => ha01.symm (mem_singleton.1 (hGAy_sub h)))
          (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hyB)
        have hrzy : (c H.R).Adj z y := H.isR hzy
          (fun eb => hb01 (H.F2B oz oy hzy eb hb0Bz hb1By)) hngzy
        exact ha01 (H.R1A oz oy hzy hrzy ha0Rz ha1Ry)) hngxy
      have hrzy : (c H.R).Adj z y := H.isR hzy
        (fun eb => H.F3 ox oy oz hxy hzy.symm hzx.symm hbxy eb.symm ha1Bx hb0Bz) hngzy
      have ha1By : a1 ∈ H.BA y := mem_nb.2 ⟨ha1A, H.isBl (H.neOA oy ha1A)
        (fun er => ha01 (H.R1A oz oy hzy hrzy ha0Rz (mem_nb.2 ⟨ha1A, er⟩)))
        (fun eg' => ha01.symm (mem_singleton.1 (hGAy_sub (mem_nb.2 ⟨ha1A, eg'⟩))))⟩
      have ha2By : a2 ∈ H.BA y := mem_nb.2 ⟨ha2A, H.isBl (H.neOA oy ha2A)
        (fun er => ha20.symm (H.R1A oz oy hzy hrzy ha0Rz (mem_nb.2 ⟨ha2A, er⟩)))
        (fun eg' => ha20 (mem_singleton.1 (hGAy_sub (mem_nb.2 ⟨ha2A, eg'⟩))))⟩
      exact ha21 ((H.F2A ox oy hxy hbxy ha1Bx ha2By).symm.trans (H.F2A ox oy hxy hbxy ha1Bx ha1By))
  exact ⟨blue_zx z1 oz1 h1x h1y hGAz1 hGBz1 hng1x hng1y,
         blue_zx z2 oz2 h2x h2y (gA.2.1.symm.trans hGAz1) (gB.2.1.symm.trans hGBz1) hng2x hng2y⟩

theorem G2_edge_GA'_GB'_blue {z1 z2 x y : Fin 17}
    (hz1 : z1 ∈ H.G2) (hz2 : z2 ∈ H.G2) (hx : x ∈ H.GA') (hy : y ∈ H.GB')
    (eg : (c H.G).Adj z1 z2) :
    (c H.Bl).Adj z1 x ∧ (c H.Bl).Adj z2 x ∧ (c H.Bl).Adj z1 y ∧ (c H.Bl).Adj z2 y ∧ (c H.Bl).Adj x y := by
  obtain ⟨hb1x, hb2x⟩ := H.G2_edge_blue_left hz1 hz2 hx hy eg
  obtain ⟨hb1y, hb2y⟩ := H.swap.G2_edge_blue_left (H.swap_G2.symm ▸ hz1) (H.swap_G2.symm ▸ hz2)
    (H.swap_GA'.symm ▸ hy) (H.swap_GB'.symm ▸ hx) eg
  have hz12 := eg.ne
  have hz1A := (mem_inter.1 hz1).1; have hz1B := (mem_inter.1 hz1).2
  have hz2A := (mem_inter.1 hz2).1; have hz2B := (mem_inter.1 hz2).2
  have hxA := (mem_sdiff.1 hx).1; have hyB := (mem_sdiff.1 hy).1
  have oz1 := H.GA2_O hz1A; have ox := H.GA2_O hxA; have oy := H.GB2_O hyB
  have h1x : z1 ≠ x := fun h => (mem_sdiff.1 hx).2 (h ▸ hz1B)
  have h2x : z2 ≠ x := fun h => (mem_sdiff.1 hx).2 (h ▸ hz2B)
  have h1y : z1 ≠ y := fun h => (mem_sdiff.1 hy).2 (h ▸ hz1A)
  have h2y : z2 ≠ y := fun h => (mem_sdiff.1 hy).2 (h ▸ hz2A)
  have hxy : x ≠ y := fun h => (mem_sdiff.1 hy).2 (h ▸ hxA)
  have gA := H.gEdge_GA hz1A hz2A hxA hz12 h1x h2x eg
  have gB := H.gEdge_GB hz1B hz2B hyB hz12 h1y h2y eg
  obtain ⟨a0, ha0A, _, hGAz1⟩ := H.GA_eq_erase gA.1
  obtain ⟨a1, ha1A, ha1G, hGAx⟩ := H.GA_eq_erase gA.2.2.1
  have ha01 : a0 ≠ a1 := fun h => gA.2.2.2 (by rw [hGAx, hGAz1, h])
  obtain ⟨a2, ha2A, ha20, ha21⟩ := third3 H.cA (a := a0) (a' := a1)
  obtain ⟨b0, hb0B, _, hGBz1⟩ := H.GB_eq_erase gB.1
  obtain ⟨b1, hb1B, hb1G, hGBy⟩ := H.GB_eq_erase gB.2.2.1
  have hb01 : b0 ≠ b1 := fun h => gB.2.2.2 (by rw [hGBy, hGBz1, h])
  obtain ⟨b2, hb2B, hb20, hb21⟩ := third3 H.cB (a := b0) (a' := b1)
  have hGBx_sub : H.GB x ⊆ {b0} := by
    intro b hb; rw [mem_singleton]; by_contra hne
    have hbz1 : b ∈ H.GB z1 := by rw [hGBz1]; exact mem_erase.2 ⟨hne, (mem_nb.1 hb).1⟩
    exact (Finset.disjoint_left.1 (H.nuclear_GA hz1A hz2A hxA hz12 h1x h2x eg).1 hbz1) hb
  have hGAy_sub : H.GA y ⊆ {a0} := by
    intro a ha; rw [mem_singleton]; by_contra hne
    have haz1 : a ∈ H.GA z1 := by rw [hGAz1]; exact mem_erase.2 ⟨hne, (mem_nb.1 ha).1⟩
    exact (Finset.disjoint_left.1 (H.nuclear_GB hz1B hz2B hyB hz12 h1y h2y eg).1 haz1) ha
  have hbxy : (c H.Bl).Adj x y := H.isBl hxy (fun erxy => by
    have hno_AB : ¬ (x ∈ H.UA ∧ y ∈ H.UB) := fun ⟨hA, hB⟩ => by
      obtain ⟨ax, hax⟩ := (mem_filter.1 hA).2; obtain ⟨by', hby'⟩ := (mem_filter.1 hB).2
      exact H.F3 ox oz1 oy h1x.symm h1y hxy hb1x.symm hb1y hax hby'
    have hno_BA : ¬ (x ∈ H.UB ∧ y ∈ H.UA) := fun ⟨hB, hA⟩ => by
      obtain ⟨ay, hay⟩ := (mem_filter.1 hA).2; obtain ⟨bx, hbx⟩ := (mem_filter.1 hB).2
      exact H.F3 oy oz1 ox h1y.symm h1x hxy.symm hb1y.symm hb1x hay hbx
    have hxnotA : x ∉ H.UA := by
      intro hxA'
      have hxnotB : x ∉ H.UB := fun h => (Finset.disjoint_left.1 H.disj_UA_UB hxA') h
      have hb1Rx : b1 ∈ H.RB x := H.mem_RB_of_not_UB ox hb1B (fun h => hb01.symm (mem_singleton.1 (hGBx_sub h))) hxnotB
      have hb2Rx : b2 ∈ H.RB x := H.mem_RB_of_not_UB ox hb2B (fun h => hb20 (mem_singleton.1 (hGBx_sub h))) hxnotB
      have hb1By : b1 ∈ H.BB y := mem_nb.2 ⟨hb1B, H.isBl (H.neOB oy hb1B)
        (fun er => hb21 (H.R1B ox oy hxy erxy hb2Rx (mem_nb.2 ⟨hb1B, er⟩)))
        (fun eg' => hb1G (mem_nb.2 ⟨hb1B, eg'⟩))⟩
      exact hno_AB ⟨hxA', mem_filter.2 ⟨oy, ⟨b1, hb1By⟩⟩⟩
    have hynotB : y ∉ H.UB := by
      intro hyB'
      have hynotA : y ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hyB'
      have ha1Ry : a1 ∈ H.RA y := H.mem_RA_of_not_UA oy ha1A (fun h => ha01.symm (mem_singleton.1 (hGAy_sub h))) hynotA
      have ha2Ry : a2 ∈ H.RA y := H.mem_RA_of_not_UA oy ha2A (fun h => ha20 (mem_singleton.1 (hGAy_sub h))) hynotA
      have ha1Bx : a1 ∈ H.BA x := mem_nb.2 ⟨ha1A, H.isBl (H.neOA ox ha1A)
        (fun er => ha21 (H.R1A ox oy hxy erxy (mem_nb.2 ⟨ha1A, er⟩) ha2Ry).symm)
        (fun eg' => ha1G (mem_nb.2 ⟨ha1A, eg'⟩))⟩
      exact hno_AB ⟨mem_filter.2 ⟨ox, ⟨a1, ha1Bx⟩⟩, hyB'⟩
    have ha1Rx : a1 ∈ H.RA x := H.mem_RA_of_not_UA ox ha1A ha1G hxnotA
    have hb1Ry : b1 ∈ H.RB y := H.mem_RB_of_not_UB oy hb1B hb1G hynotB
    have ha2By : a2 ∈ H.BA y := mem_nb.2 ⟨ha2A, H.isBl (H.neOA oy ha2A)
      (fun er => ha21 (H.R1A ox oy hxy erxy ha1Rx (mem_nb.2 ⟨ha2A, er⟩)).symm)
      (fun eg' => ha20 (mem_singleton.1 (hGAy_sub (mem_nb.2 ⟨ha2A, eg'⟩))))⟩
    have hb2Bx : b2 ∈ H.BB x := mem_nb.2 ⟨hb2B, H.isBl (H.neOB ox hb2B)
      (fun er => hb21 (H.R1B ox oy hxy erxy (mem_nb.2 ⟨hb2B, er⟩) hb1Ry))
      (fun eg' => hb20 (mem_singleton.1 (hGBx_sub (mem_nb.2 ⟨hb2B, eg'⟩))))⟩
    exact hno_BA ⟨mem_filter.2 ⟨ox, ⟨b2, hb2Bx⟩⟩, mem_filter.2 ⟨oy, ⟨a2, ha2By⟩⟩⟩) (H.no_cross_of_G2 hz1 hx hy)
  exact ⟨hb1x, hb2x, hb1y, hb2y, hbxy⟩

theorem not_G2_edge_GA2_GB1 {z1 z2 : Fin 17}
    (hz1 : z1 ∈ H.G2) (hz2 : z2 ∈ H.G2) (eg : (c H.G).Adj z1 z2)
    (hA2 : 2 ≤ H.GA'.card) (hB1 : 1 ≤ H.GB'.card) : False := by
  obtain ⟨x1, hx1⟩ := card_pos.1 (by omega : 0 < H.GA'.card)
  have cA := pred_card_le_card_erase (s := H.GA') (a := x1)
  obtain ⟨x2, hx2⟩ := card_pos.1 (show 0 < (H.GA'.erase x1).card by omega)
  rw [mem_erase] at hx2
  obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < H.GB'.card)
  have b1 := H.G2_edge_GA'_GB'_blue hz1 hz2 hx1 hy eg
  have b2 := H.G2_edge_GA'_GB'_blue hz1 hz2 hx2.2 hy eg
  exact H.cyc H.Bl
    (L1F.nd5 b1.1.ne eg.ne b2.1.ne b1.2.2.1.ne
      b1.2.1.ne.symm hx2.1.symm b1.2.2.2.2.ne b2.2.1.ne b1.2.2.2.1.ne b2.2.2.2.2.ne)
    b1.1 b1.2.1.symm b2.2.1 b2.2.2.2.2 b1.2.2.1.symm

theorem cross_red_C5 {x y a b1 b2 : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O) (hxy : x ≠ y)
    (ha1 : a ∈ H.RA x) (ha2 : a ∈ H.RA y) (hb1 : b1 ∈ H.RB x) (hb2 : b2 ∈ H.RB y) :
    b1 = b2 :=
  H.swap.R2_cross (H.swap_O.symm ▸ hx) (H.swap_O.symm ▸ hy) hxy hb1 hb2 ha1 ha2

theorem GA_sub_GS {x a : Fin 17} (h : a ∈ H.GA x) : a ∈ H.GS x :=
  mem_nb.2 ⟨mem_union_left _ (mem_nb.1 h).1, (mem_nb.1 h).2⟩

theorem GB_sub_GS {x b : Fin 17} (h : b ∈ H.GB x) : b ∈ H.GS x :=
  mem_nb.2 ⟨mem_union_right _ (mem_nb.1 h).1, (mem_nb.1 h).2⟩

theorem blue_UB_same_BB {x y b1 b2 : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O)
    (eb : (c H.Bl).Adj x y) (hb1 : b1 ∈ H.BB x) (hb2 : b2 ∈ H.BB y) : b1 = b2 :=
  H.F2B hx hy eb.ne eb hb1 hb2

theorem blue_UA_same_BA {x y a1 a2 : Fin 17} (hx : x ∈ H.O) (hy : y ∈ H.O)
    (eb : (c H.Bl).Adj x y) (ha1 : a1 ∈ H.BA x) (ha2 : a2 ∈ H.BA y) : a1 = a2 :=
  H.F2A hx hy eb.ne eb ha1 ha2

theorem GA2_edge_coords {z x1 y1 : Fin 17}
    (hz : z ∈ H.G2) (hx1 : x1 ∈ H.GA') (hy1 : y1 ∈ H.GA') (eg : (c H.G).Adj x1 y1) :
    ∃ a0 a1 a2 : Fin 17,
      a0 ∈ H.A ∧ a1 ∈ H.A ∧ a2 ∈ H.A ∧ a0 ≠ a1 ∧ a1 ≠ a2 ∧ a0 ≠ a2 ∧
      H.GA z = H.A.erase a2 ∧ H.GA x1 = H.A.erase a0 ∧ H.GA y1 = H.A.erase a0 ∧
      a0 ∈ H.GA z ∧ a1 ∈ H.GA z ∧ a2 ∉ H.GA z ∧
      a1 ∈ H.GA x1 ∧ a2 ∈ H.GA x1 ∧ a0 ∉ H.GA x1 ∧
      a1 ∈ H.GA y1 ∧ a2 ∈ H.GA y1 ∧ a0 ∉ H.GA y1 := by
  have hzA : z ∈ H.GA2 := (mem_inter.1 hz).1
  have hx1A : x1 ∈ H.GA2 := (mem_sdiff.1 hx1).1
  have hy1A : y1 ∈ H.GA2 := (mem_sdiff.1 hy1).1
  have hzx1 : z ≠ x1 := fun h => (mem_sdiff.1 hx1).2 (h ▸ (mem_inter.1 hz).2)
  have hzy1 : z ≠ y1 := fun h => (mem_sdiff.1 hy1).2 (h ▸ (mem_inter.1 hz).2)
  have hge := H.gEdge_GA hx1A hy1A hzA eg.ne hzx1.symm hzy1.symm eg
  obtain ⟨a2, ha2A, _, hGAz⟩ := H.GA_eq_erase hge.2.2.1
  obtain ⟨a0, ha0A, _, hGAx1⟩ := H.GA_eq_erase hge.1
  have hGAy1 : H.GA y1 = H.A.erase a0 := hge.2.1.symm.trans hGAx1
  have ha02 : a0 ≠ a2 := fun h => hge.2.2.2 (by rw [hGAz, hGAx1, h])
  obtain ⟨a1, ha1A, ha10, ha12⟩ := third3 H.cA (a := a0) (a' := a2)
  refine ⟨a0, a1, a2, ha0A, ha1A, ha2A, ha10.symm, ha12, ha02, hGAz, hGAx1, hGAy1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGAz]; exact mem_erase.2 ⟨ha02, ha0A⟩
  · rw [hGAz]; exact mem_erase.2 ⟨ha12, ha1A⟩
  · rw [hGAz]; exact notMem_erase _ _
  · rw [hGAx1]; exact mem_erase.2 ⟨ha10, ha1A⟩
  · rw [hGAx1]; exact mem_erase.2 ⟨ha02.symm, ha2A⟩
  · rw [hGAx1]; exact notMem_erase _ _
  · rw [hGAy1]; exact mem_erase.2 ⟨ha10, ha1A⟩
  · rw [hGAy1]; exact mem_erase.2 ⟨ha02.symm, ha2A⟩
  · rw [hGAy1]; exact notMem_erase _ _

theorem G2_not_UB_of_GA'_edge_UB {z x1 y1 : Fin 17}
    (hz : z ∈ H.G2) (hx1 : x1 ∈ H.GA') (hy1 : y1 ∈ H.GA') (eg : (c H.G).Adj x1 y1)
    (hB1 : x1 ∈ H.UB) (hB2 : y1 ∈ H.UB) : z ∉ H.UB := by
  intro hzB
  have hzA : z ∈ H.GA2 := (mem_inter.1 hz).1
  have hzB2 : z ∈ H.GB2 := (mem_inter.1 hz).2
  have hx1A : x1 ∈ H.GA2 := (mem_sdiff.1 hx1).1
  have hy1A : y1 ∈ H.GA2 := (mem_sdiff.1 hy1).1
  have oz := H.GA2_O hzA; have ox1 := H.GA2_O hx1A; have oy1 := H.GA2_O hy1A
  have hzx1 : z ≠ x1 := fun h => (mem_sdiff.1 hx1).2 (h ▸ hzB2)
  have hzy1 : z ≠ y1 := fun h => (mem_sdiff.1 hy1).2 (h ▸ hzB2)
  obtain ⟨a0, a1, a2, ha0A, ha1A, ha2A, ha01, ha12, ha02, _, _, _,
    _, ha1Gz, ha2Gz, ha1Gx1, _, ha0Gx1, ha1Gy1, _, ha0Gy1⟩ := H.GA2_edge_coords hz hx1 hy1 eg
  have hz_notA : z ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hzB
  have hx1_notA : x1 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hB1
  have hy1_notA : y1 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hB2
  have ha2Rz : a2 ∈ H.RA z := H.mem_RA_of_not_UA oz ha2A ha2Gz hz_notA
  have ha0Rx1 : a0 ∈ H.RA x1 := H.mem_RA_of_not_UA ox1 ha0A ha0Gx1 hx1_notA
  have ha0Ry1 : a0 ∈ H.RA y1 := H.mem_RA_of_not_UA oy1 ha0A ha0Gy1 hy1_notA
  have hng1 : ¬ (c H.G).Adj z x1 := fun e => hzy1 (H.GA2_deg_le1 hx1A hzA hy1A e.symm eg)
  have hng2 : ¬ (c H.G).Adj z y1 := fun e => hzx1 (H.GA2_deg_le1 hy1A hzA hx1A e.symm eg.symm)
  have hb1 : (c H.Bl).Adj z x1 := H.isBl hzx1
    (fun er => ha02.symm (H.R1A oz ox1 hzx1 er ha2Rz ha0Rx1)) hng1
  have hb2 : (c H.Bl).Adj z y1 := H.isBl hzy1
    (fun er => ha02.symm (H.R1A oz oy1 hzy1 er ha2Rz ha0Ry1)) hng2
  obtain ⟨b0, hb0Bz⟩ := (mem_filter.1 hzB).2
  have hb0B : b0 ∈ H.B := (mem_nb.1 hb0Bz).1
  have hb0Gz : b0 ∉ H.GB z := fun h => H.dBG _ _ ⟨(mem_nb.1 hb0Bz).2, (mem_nb.1 h).2⟩
  have hGBz_card : (H.GB z).card = 2 := by
    have hc1 := (mem_filter.1 hzB2).2
    have hsub : H.GB z ⊆ H.B.erase b0 := fun b hb =>
      mem_erase.2 ⟨fun h => hb0Gz (h ▸ hb), (mem_nb.1 hb).1⟩
    have hc2 := card_le_card hsub
    rw [card_erase_of_mem hb0B, H.cB] at hc2; omega
  obtain ⟨b1, hb1B, hb10⟩ := other3 H.cB (a := b0)
  obtain ⟨b2, hb2B, hb20, hb21⟩ := third3 H.cB (a := b0) (a' := b1)
  have hGBz_eq : H.GB z = H.B.erase b0 := by
    apply eq_of_subset_of_card_le
    · intro b hb; exact mem_erase.2 ⟨fun h => hb0Gz (h ▸ hb), (mem_nb.1 hb).1⟩
    · rw [card_erase_of_mem hb0B, H.cB, hGBz_card]
  have hb1Gz : b1 ∈ H.GB z := by rw [hGBz_eq]; exact mem_erase.2 ⟨hb10, hb1B⟩
  have hb2Gz : b2 ∈ H.GB z := by rw [hGBz_eq]; exact mem_erase.2 ⟨hb20, hb2B⟩
  have hBBx1_sub : ∀ b ∈ H.BB x1, b = b0 := fun b hb => (H.blue_UB_same_BB oz ox1 hb1 hb0Bz hb).symm
  have hBBy1_sub : ∀ b ∈ H.BB y1, b = b0 := fun b hb => (H.blue_UB_same_BB oz oy1 hb2 hb0Bz hb).symm
  have hno_GBx1 : ∀ b ∈ H.GB z, b ∉ H.GB x1 := fun b hbz hbx1 => by
    have hneq : a1 ≠ b := H.neAB ha1A (mem_nb.1 hbz).1
    exact hneq (H.GR_G oy1 ox1 oz eg.ne.symm hzy1.symm hzx1.symm eg.symm
      (H.GA_sub_GS ha1Gy1) (H.GA_sub_GS ha1Gz) (H.GB_sub_GS hbz) (H.GB_sub_GS hbx1))
  have hno_GBy1 : ∀ b ∈ H.GB z, b ∉ H.GB y1 := fun b hbz hby1 => by
    have hneq : a1 ≠ b := H.neAB ha1A (mem_nb.1 hbz).1
    exact hneq (H.GR_G ox1 oy1 oz eg.ne hzx1.symm hzy1.symm eg
      (H.GA_sub_GS ha1Gx1) (H.GA_sub_GS ha1Gz) (H.GB_sub_GS hbz) (H.GB_sub_GS hby1))
  have hb1Rx1 : b1 ∈ H.RB x1 := mem_nb.2 ⟨hb1B, H.isR (H.neOB ox1 hb1B)
    (fun eb => hb10 (hBBx1_sub b1 (mem_nb.2 ⟨hb1B, eb⟩)))
    (fun eg' => hno_GBx1 b1 hb1Gz (mem_nb.2 ⟨hb1B, eg'⟩))⟩
  have hb2Ry1 : b2 ∈ H.RB y1 := mem_nb.2 ⟨hb2B, H.isR (H.neOB oy1 hb2B)
    (fun eb => hb20 (hBBy1_sub b2 (mem_nb.2 ⟨hb2B, eb⟩)))
    (fun eg' => hno_GBy1 b2 hb2Gz (mem_nb.2 ⟨hb2B, eg'⟩))⟩
  exact hb21.symm (H.cross_red_C5 ox1 oy1 eg.ne ha0Rx1 ha0Ry1 hb1Rx1 hb2Ry1)

theorem Q2_not_UB_HB_aux {z x1 y1 u a0 a1 a2 b0 b1 b2 : Fin 17}
    (hz : z ∈ H.G2) (hx1 : x1 ∈ H.GA') (hy1 : y1 ∈ H.GA') (eg : (c H.G).Adj x1 y1)
    (hu : u ∈ H.HB) (hux1 : u ≠ x1) (huy1 : u ≠ y1)
    (ha0A : a0 ∈ H.A) (ha1A : a1 ∈ H.A) (ha2A : a2 ∈ H.A)
    (ha01 : a0 ≠ a1) (_ha12 : a1 ≠ a2) (ha02 : a0 ≠ a2)
    (hb0B : b0 ∈ H.B) (_hb1B : b1 ∈ H.B) (hb2B : b2 ∈ H.B)
    (hb01 : b0 ≠ b1) (_hb12 : b1 ≠ b2) (hb02 : b0 ≠ b2)
    (ha0Gz : a0 ∈ H.GA z) (ha1Gz : a1 ∈ H.GA z) (ha2Gz : a2 ∉ H.GA z)
    (ha1Gx1 : a1 ∈ H.GA x1) (_ha2Gx1 : a2 ∈ H.GA x1) (_ha0Gx1 : a0 ∉ H.GA x1)
    (ha1Gy1 : a1 ∈ H.GA y1) (_ha2Gy1 : a2 ∈ H.GA y1) (ha0Gy1 : a0 ∉ H.GA y1)
    (hb0Gz : b0 ∈ H.GB z) (_hb1Gz : b1 ∈ H.GB z) (hb2Gz : b2 ∉ H.GB z)
    (hb0Rx1 : b0 ∈ H.RB x1) (_hb1Rx1 : b1 ∈ H.RB x1) (hb2Gx1 : b2 ∈ H.GB x1)
    (_hb0Ru : b0 ∈ H.RB u) (hb1Ru : b1 ∈ H.RB u) (hb2Gu : b2 ∈ H.GB u)
    (ha1Bu : a1 ∈ H.BA u) (_ha2Bu : a2 ∈ H.BA u) (ha0Bx1 : a0 ∈ H.BA x1)
    (hRAu_em : H.RA u = ∅) : False := by
  have hzA := (mem_inter.1 hz).1; have hzB2 := (mem_inter.1 hz).2
  have hx1A := (mem_sdiff.1 hx1).1; have hy1A := (mem_sdiff.1 hy1).1
  have oz := H.GA2_O hzA; have ox1 := H.GA2_O hx1A; have oy1 := H.GA2_O hy1A
  have ou := (mem_filter.1 hu).1
  have hzx1 : z ≠ x1 := fun h => (mem_sdiff.1 hx1).2 (h ▸ hzB2)
  have hzy1 : z ≠ y1 := fun h => (mem_sdiff.1 hy1).2 (h ▸ hzB2)
  have huz : u ≠ z := fun h => hb2Gz (h ▸ hb2Gu)
  have eg_x1u : (c H.G).Adj x1 u := H.isG hux1.symm
    (fun er => hb01 (H.R1B ox1 ou hux1.symm er hb0Rx1 hb1Ru))
    (fun eb => ha01 (H.F2A ox1 ou hux1.symm eb ha0Bx1 ha1Bu))
  have ha0_notGu : a0 ∉ H.GA u := fun h =>
    ha01 (H.GR_G ox1 ou oz hux1.symm hzx1.symm huz eg_x1u
      (H.GA_sub_GS ha1Gx1) (H.GA_sub_GS ha1Gz) (H.GA_sub_GS ha0Gz) (H.GA_sub_GS h)).symm
  have ha0Bu : a0 ∈ H.BA u := mem_nb.2 ⟨ha0A, H.isBl (H.neOA ou ha0A)
    (fun er => by have : a0 ∈ H.RA u := mem_nb.2 ⟨ha0A, er⟩; rw [hRAu_em] at this; exact notMem_empty _ this)
    (fun eg' => ha0_notGu (mem_nb.2 ⟨ha0A, eg'⟩))⟩
  have hng_zx1 : ¬ (c H.G).Adj z x1 := fun e => hzy1 (H.GA2_deg_le1 hx1A hzA hy1A e.symm eg)
  have hng_zy1 : ¬ (c H.G).Adj z y1 := fun e => hzx1 (H.GA2_deg_le1 hy1A hzA hx1A e.symm eg.symm)
  have hng_y1u : ¬ (c H.G).Adj y1 u := fun e =>
    H.cyc H.G
      (L1F.nd5 (H.neOB ou hb2B).symm (H.neOB oy1 hb2B).symm (H.neAB ha1A hb2B).symm (H.neOB ox1 hb2B).symm
        huy1 (H.neOA ou ha1A) hux1 (H.neOA oy1 ha1A) eg.ne.symm (H.neOA ox1 ha1A).symm)
      (mem_nb.1 hb2Gu).2.symm e.symm (mem_nb.1 ha1Gy1).2 (mem_nb.1 ha1Gx1).2.symm (mem_nb.1 hb2Gx1).2
  have hb0_notGy1 : b0 ∉ H.GB y1 := fun h =>
    (H.neAB ha1A hb0B) (H.GR_G ox1 oy1 oz eg.ne hzx1.symm hzy1.symm eg
      (H.GA_sub_GS ha1Gx1) (H.GA_sub_GS ha1Gz) (H.GB_sub_GS hb0Gz) (H.GB_sub_GS h))
  have ha2Rz : a2 ∈ H.RA z := by
    by_contra hnr
    have ha2Bz : a2 ∈ H.BA z := mem_nb.2 ⟨ha2A, H.isBl (H.neOA oz ha2A)
      (fun er => hnr (mem_nb.2 ⟨ha2A, er⟩)) (fun eg' => ha2Gz (mem_nb.2 ⟨ha2A, eg'⟩))⟩
    have hz_notB : z ∉ H.UB := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_filter.2 ⟨oz, ⟨a2, ha2Bz⟩⟩)) h
    have hb2Rz : b2 ∈ H.RB z := H.mem_RB_of_not_UB oz hb2B hb2Gz hz_notB
    have hb_zx1 : (c H.Bl).Adj z x1 := H.isBl hzx1
      (fun er => hb02.symm (H.R1B oz ox1 hzx1 er hb2Rz hb0Rx1)) hng_zx1
    exact ha02.symm (H.F2A oz ox1 hzx1 hb_zx1 ha2Bz ha0Bx1)
  rcases H.cov y1 u huy1.symm with er_y1u | eb_y1u | eg_y1u
  · have hb0By1 : b0 ∈ H.BB y1 := mem_nb.2 ⟨hb0B, H.isBl (H.neOB oy1 hb0B)
      (fun er => hb01 (H.R1B oy1 ou huy1.symm er_y1u (mem_nb.2 ⟨hb0B, er⟩) hb1Ru))
      (fun eg' => hb0_notGy1 (mem_nb.2 ⟨hb0B, eg'⟩))⟩
    have hy1_notA : y1 ∉ H.UA := fun h =>
      (Finset.disjoint_left.1 H.disj_UA_UB h) (mem_filter.2 ⟨oy1, ⟨b0, hb0By1⟩⟩)
    have ha0Ry1 : a0 ∈ H.RA y1 := H.mem_RA_of_not_UA oy1 ha0A ha0Gy1 hy1_notA
    have hb_zy1 : (c H.Bl).Adj z y1 := H.isBl hzy1
      (fun er => ha02.symm (H.R1A oz oy1 hzy1 er ha2Rz ha0Ry1)) hng_zy1
    have hr_zx1 : (c H.R).Adj z x1 := H.isR hzx1
      (fun eb => H.cyc H.Bl
        (L1F.nd5 (H.neAB ha0A hb0B) (H.neOA oy1 ha0A).symm (H.neOA oz ha0A).symm (H.neOA ox1 ha0A).symm
          (H.neOB oy1 hb0B).symm (H.neOB oz hb0B).symm (H.neOB ox1 hb0B).symm hzy1.symm eg.ne.symm hzx1)
        (H.bAB a0 ha0A b0 hb0B) (mem_nb.1 hb0By1).2.symm hb_zy1.symm eb (mem_nb.1 ha0Bx1).2) hng_zx1
    have hb2Bz : b2 ∈ H.BB z := mem_nb.2 ⟨hb2B, H.isBl (H.neOB oz hb2B)
      (fun er => hb02.symm (H.R1B oz ox1 hzx1 hr_zx1 (mem_nb.2 ⟨hb2B, er⟩) hb0Rx1))
      (fun eg' => hb2Gz (mem_nb.2 ⟨hb2B, eg'⟩))⟩
    exact hb02.symm (H.F2B oz oy1 hzy1 hb_zy1 hb2Bz hb0By1)
  · have hy1_notA : y1 ∉ H.UA := fun h => by
      obtain ⟨ay, hay⟩ := (mem_filter.1 h).2
      by_cases h0 : ay = a0
      · exact ha01 (H.F2A oy1 ou huy1.symm eb_y1u (h0 ▸ hay) ha1Bu)
      · exact h0 (H.F2A oy1 ou huy1.symm eb_y1u hay ha0Bu)
    have ha0Ry1 : a0 ∈ H.RA y1 := H.mem_RA_of_not_UA oy1 ha0A ha0Gy1 hy1_notA
    have hb_zy1 : (c H.Bl).Adj z y1 := H.isBl hzy1
      (fun er => ha02.symm (H.R1A oz oy1 hzy1 er ha2Rz ha0Ry1)) hng_zy1
    rcases H.cov z x1 hzx1 with hr_zx1 | hb_zx1 | hg_zx1
    · have hb2Bz : b2 ∈ H.BB z := mem_nb.2 ⟨hb2B, H.isBl (H.neOB oz hb2B)
        (fun er => hb02.symm (H.R1B oz ox1 hzx1 hr_zx1 (mem_nb.2 ⟨hb2B, er⟩) hb0Rx1))
        (fun eg' => hb2Gz (mem_nb.2 ⟨hb2B, eg'⟩))⟩
      exact H.cyc H.Bl
        (L1F.nd5 (H.neAB ha0A hb2B) (H.neOA oz ha0A).symm (H.neOA oy1 ha0A).symm (H.neOA ou ha0A).symm
          (H.neOB oz hb2B).symm (H.neOB oy1 hb2B).symm (H.neOB ou hb2B).symm hzy1 huz.symm huy1.symm)
        (H.bAB a0 ha0A b2 hb2B) (mem_nb.1 hb2Bz).2.symm hb_zy1 eb_y1u (mem_nb.1 ha0Bu).2
    · exact H.cyc H.Bl
        (L1F.nd5 (H.neOA ox1 ha0A).symm (H.neOA oz ha0A).symm (H.neOA oy1 ha0A).symm (H.neOA ou ha0A).symm
          hzx1.symm eg.ne hux1.symm hzy1 huz.symm huy1.symm)
        (mem_nb.1 ha0Bx1).2.symm hb_zx1.symm hb_zy1 eb_y1u (mem_nb.1 ha0Bu).2
    · exact hng_zx1 hg_zx1
  · exact hng_y1u eg_y1u

theorem Q2_not_UB_no_HB {z x1 y1 u : Fin 17}
    (hz : z ∈ H.G2) (hx1 : x1 ∈ H.GA') (hy1 : y1 ∈ H.GA') (eg : (c H.G).Adj x1 y1)
    (hx1_notB : x1 ∉ H.UB) (hu : u ∈ H.HB) (hu_notB : u ∉ H.UB)
    (hux1 : u ≠ x1) (huy1 : u ≠ y1) : False := by
  have hzA := (mem_inter.1 hz).1; have hzB2 := (mem_inter.1 hz).2
  have hx1A := (mem_sdiff.1 hx1).1; have hy1A := (mem_sdiff.1 hy1).1
  have oz := H.GA2_O hzA; have ox1 := H.GA2_O hx1A; have oy1 := H.GA2_O hy1A
  have ou := (mem_filter.1 hu).1
  have hzx1 : z ≠ x1 := fun h => (mem_sdiff.1 hx1).2 (h ▸ hzB2)
  have hzy1 : z ≠ y1 := fun h => (mem_sdiff.1 hy1).2 (h ▸ hzB2)
  have hx1HB : x1 ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hx1, hx1_notB⟩)
  obtain ⟨a0, a1, a2, ha0A, ha1A, ha2A, ha01, ha12, ha02, _, _, _,
    ha0Gz, ha1Gz, ha2Gz, ha1Gx1, ha2Gx1, ha0Gx1, ha1Gy1, ha2Gy1, ha0Gy1⟩ := H.GA2_edge_coords hz hx1 hy1 eg
  have hR2B := H.R2B ox1 ou hux1.symm (mem_filter.1 hx1HB).2 (mem_filter.1 hu).2
  have hb2_ex : ∃ b2 ∈ H.B, H.RB x1 = H.B.erase b2 := by
    have hlt : (H.RB x1).card < H.B.card := by rw [hR2B.2, H.cB]; omega
    obtain ⟨b2, hb2⟩ := card_pos.1 (show 0 < (H.B \ H.RB x1).card by
      have hsub : H.RB x1 ⊆ H.B := nb_sub c H.R x1 H.B; rw [card_sdiff, inter_eq_left.2 hsub]; omega)
    rw [mem_sdiff] at hb2
    refine ⟨b2, hb2.1, eq_of_subset_of_card_le ?_ ?_⟩
    · intro b hb; exact mem_erase.2 ⟨fun h => hb2.2 (h ▸ hb), (mem_nb.1 hb).1⟩
    · rw [card_erase_of_mem hb2.1, H.cB, hR2B.2]
  obtain ⟨b2, hb2B, hRBx1⟩ := hb2_ex
  have hRBu : H.RB u = H.B.erase b2 := hR2B.1.symm.trans hRBx1
  obtain ⟨b0, hb0B, hb02⟩ := other3 H.cB (a := b2)
  obtain ⟨b1, hb1B, hb12, hb10⟩ := third3 H.cB (a := b2) (a' := b0)
  have hb0Rx1 : b0 ∈ H.RB x1 := by rw [hRBx1]; exact mem_erase.2 ⟨hb02, hb0B⟩
  have hb1Rx1 : b1 ∈ H.RB x1 := by rw [hRBx1]; exact mem_erase.2 ⟨hb12, hb1B⟩
  have hb0Ru : b0 ∈ H.RB u := by rw [hRBu]; exact mem_erase.2 ⟨hb02, hb0B⟩
  have hb1Ru : b1 ∈ H.RB u := by rw [hRBu]; exact mem_erase.2 ⟨hb12, hb1B⟩
  have hb2Gx1 : b2 ∈ H.GB x1 := mem_nb.2 ⟨hb2B, H.isG (H.neOB ox1 hb2B)
    (fun er => (notMem_erase b2 H.B) (hRBx1 ▸ mem_nb.2 ⟨hb2B, er⟩))
    (fun eb => hx1_notB (mem_filter.2 ⟨ox1, ⟨b2, mem_nb.2 ⟨hb2B, eb⟩⟩⟩))⟩
  have hb2Gu : b2 ∈ H.GB u := mem_nb.2 ⟨hb2B, H.isG (H.neOB ou hb2B)
    (fun er => (notMem_erase b2 H.B) (hRBu ▸ mem_nb.2 ⟨hb2B, er⟩))
    (fun eb => hu_notB (mem_filter.2 ⟨ou, ⟨b2, mem_nb.2 ⟨hb2B, eb⟩⟩⟩))⟩
  have hb2Gz : b2 ∉ H.GB z := fun h =>
    (H.neAB ha1A hb2B) (H.GR_G oy1 ox1 oz eg.ne.symm hzy1.symm hzx1.symm eg.symm
      (H.GA_sub_GS ha1Gy1) (H.GA_sub_GS ha1Gz) (H.GB_sub_GS h) (H.GB_sub_GS hb2Gx1))
  have hGBz_eq : H.GB z = H.B.erase b2 := by
    apply eq_of_subset_of_card_le
    · intro b hb; exact mem_erase.2 ⟨fun h => hb2Gz (h ▸ hb), (mem_nb.1 hb).1⟩
    · rw [card_erase_of_mem hb2B, H.cB]; exact (mem_filter.1 hzB2).2
  have hb0Gz : b0 ∈ H.GB z := by rw [hGBz_eq]; exact mem_erase.2 ⟨hb02, hb0B⟩
  have hb1Gz : b1 ∈ H.GB z := by rw [hGBz_eq]; exact mem_erase.2 ⟨hb12, hb1B⟩
  have huz : u ≠ z := fun h => hb2Gz (h ▸ hb2Gu)
  have hng_zx1 : ¬ (c H.G).Adj z x1 := fun e => hzy1 (H.GA2_deg_le1 hx1A hzA hy1A e.symm eg)
  have hng_zy1 : ¬ (c H.G).Adj z y1 := fun e => hzx1 (H.GA2_deg_le1 hy1A hzA hx1A e.symm eg.symm)
  have hng_zu : ¬ (c H.G).Adj z u := fun e =>
    H.cyc H.G
      (L1F.nd5 (H.neOA oz ha1A).symm (H.neOA ou ha1A).symm (H.neAB ha1A hb2B) (H.neOA ox1 ha1A).symm
        huz.symm (H.neOB oz hb2B) hzx1 (H.neOB ou hb2B) hux1 (H.neOB ox1 hb2B).symm)
      (mem_nb.1 ha1Gz).2.symm e (mem_nb.1 hb2Gu).2 (mem_nb.1 hb2Gx1).2.symm (mem_nb.1 ha1Gx1).2
  have hng_y1u : ¬ (c H.G).Adj y1 u := fun e =>
    H.cyc H.G
      (L1F.nd5 (H.neOB ou hb2B).symm (H.neOB oy1 hb2B).symm (H.neAB ha1A hb2B).symm (H.neOB ox1 hb2B).symm
        huy1 (H.neOA ou ha1A) hux1 (H.neOA oy1 ha1A) eg.ne.symm (H.neOA ox1 ha1A).symm)
      (mem_nb.1 hb2Gu).2.symm e.symm (mem_nb.1 ha1Gy1).2 (mem_nb.1 ha1Gx1).2.symm (mem_nb.1 hb2Gx1).2
  have ha1_notGu : a1 ∉ H.GA u := fun h =>
    H.cyc H.G
      (L1F.nd5 (H.neOA oy1 ha1A).symm (H.neOA ox1 ha1A).symm (H.neAB ha1A hb2B) (H.neOA ou ha1A).symm
        eg.ne.symm (H.neOB oy1 hb2B) huy1.symm (H.neOB ox1 hb2B) hux1.symm (H.neOB ou hb2B).symm)
      (mem_nb.1 ha1Gy1).2.symm eg.symm (mem_nb.1 hb2Gx1).2 (mem_nb.1 hb2Gu).2.symm (mem_nb.1 h).2
  have ha2_notGu : a2 ∉ H.GA u := fun h =>
    H.cyc H.G
      (L1F.nd5 (H.neOA oy1 ha2A).symm (H.neOA ox1 ha2A).symm (H.neAB ha2A hb2B) (H.neOA ou ha2A).symm
        eg.ne.symm (H.neOB oy1 hb2B) huy1.symm (H.neOB ox1 hb2B) hux1.symm (H.neOB ou hb2B).symm)
      (mem_nb.1 ha2Gy1).2.symm eg.symm (mem_nb.1 hb2Gx1).2 (mem_nb.1 hb2Gu).2.symm (mem_nb.1 h).2
  have hb0_notGy1 : b0 ∉ H.GB y1 := fun h =>
    (H.neAB ha1A hb0B) (H.GR_G ox1 oy1 oz eg.ne hzx1.symm hzy1.symm eg
      (H.GA_sub_GS ha1Gx1) (H.GA_sub_GS ha1Gz) (H.GB_sub_GS hb0Gz) (H.GB_sub_GS h))
  have hb1_notGy1 : b1 ∉ H.GB y1 := fun h =>
    (H.neAB ha1A hb1B) (H.GR_G ox1 oy1 oz eg.ne hzx1.symm hzy1.symm eg
      (H.GA_sub_GS ha1Gx1) (H.GA_sub_GS ha1Gz) (H.GB_sub_GS hb1Gz) (H.GB_sub_GS h))
  by_cases hRAu : (H.RA u).Nonempty
  · have ha0Bx1 : a0 ∈ H.BA x1 := mem_nb.2 ⟨ha0A, H.isBl (H.neOA ox1 ha0A)
      (fun er => H.HB_RA_le1 hx1HB hu hux1.symm ⟨a0, mem_nb.2 ⟨ha0A, er⟩⟩ hRAu)
      (fun eg' => ha0Gx1 (mem_nb.2 ⟨ha0A, eg'⟩))⟩
    have ha2Rz : a2 ∈ H.RA z := by
      by_contra hnr
      have ha2Bz : a2 ∈ H.BA z := mem_nb.2 ⟨ha2A, H.isBl (H.neOA oz ha2A)
        (fun er => hnr (mem_nb.2 ⟨ha2A, er⟩)) (fun eg' => ha2Gz (mem_nb.2 ⟨ha2A, eg'⟩))⟩
      have hz_notB : z ∉ H.UB := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_filter.2 ⟨oz, ⟨a2, ha2Bz⟩⟩)) h
      have hb2Rz : b2 ∈ H.RB z := H.mem_RB_of_not_UB oz hb2B hb2Gz hz_notB
      have hb_zx1 : (c H.Bl).Adj z x1 := H.isBl hzx1
        (fun er => hb02.symm (H.R1B oz ox1 hzx1 er hb2Rz hb0Rx1)) hng_zx1
      exact ha02.symm (H.F2A oz ox1 hzx1 hb_zx1 ha2Bz ha0Bx1)
    by_cases hy1B : y1 ∈ H.UB
    · have hy1_notA : y1 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hy1B
      have ha0Ry1 : a0 ∈ H.RA y1 := H.mem_RA_of_not_UA oy1 ha0A ha0Gy1 hy1_notA
      have hb_zy1 : (c H.Bl).Adj z y1 := H.isBl hzy1
        (fun er => ha02.symm (H.R1A oz oy1 hzy1 er ha2Rz ha0Ry1)) hng_zy1
      have hy1_notHB : y1 ∉ H.HB := fun hy1HB => H.HB_RA_le1 hy1HB hu huy1.symm ⟨a0, ha0Ry1⟩ hRAu
      have hb'_ex : ∃ b' ∈ ({b0, b1} : Finset _), b' ∈ H.BB y1 := by
        by_contra hno; push Not at hno
        have hb0Ry1 : b0 ∈ H.RB y1 := mem_nb.2 ⟨hb0B, H.isR (H.neOB oy1 hb0B)
          (fun eb => hno b0 (mem_insert_self _ _) (mem_nb.2 ⟨hb0B, eb⟩))
          (fun eg' => hb0_notGy1 (mem_nb.2 ⟨hb0B, eg'⟩))⟩
        have hb1Ry1 : b1 ∈ H.RB y1 := mem_nb.2 ⟨hb1B, H.isR (H.neOB oy1 hb1B)
          (fun eb => hno b1 (mem_insert_of_mem (mem_singleton_self _)) (mem_nb.2 ⟨hb1B, eb⟩))
          (fun eg' => hb1_notGy1 (mem_nb.2 ⟨hb1B, eg'⟩))⟩
        have h2 : 2 ≤ (H.RB y1).card := by
          have := card_le_card (show ({b0, b1} : Finset _) ⊆ H.RB y1 from fun u hu => by
            rcases mem_insert.1 hu with rfl | hu; exact hb0Ry1; rw [mem_singleton.1 hu]; exact hb1Ry1)
          rw [card_pair hb10.symm] at this; exact this
        exact hy1_notHB (mem_filter.2 ⟨oy1, h2⟩)
      obtain ⟨b', hb'mem, hb'By1⟩ := hb'_ex
      have hb'B : b' ∈ H.B := (mem_nb.1 hb'By1).1
      have hb'ne2 : b' ≠ b2 := by
        rcases mem_insert.1 hb'mem with rfl | h1
        · exact hb02
        · rw [mem_singleton.1 h1]; exact hb12
      have hb2Rz : b2 ∈ H.RB z := mem_nb.2 ⟨hb2B, H.isR (H.neOB oz hb2B)
        (fun eb => hb'ne2.symm (H.F2B oz oy1 hzy1 hb_zy1 (mem_nb.2 ⟨hb2B, eb⟩) hb'By1))
        (fun eg' => hb2Gz (mem_nb.2 ⟨hb2B, eg'⟩))⟩
      have hb_zx1 : (c H.Bl).Adj z x1 := H.isBl hzx1
        (fun er => hb02.symm (H.R1B oz ox1 hzx1 er hb2Rz hb0Rx1)) hng_zx1
      exact H.cyc H.Bl
        (L1F.nd5 (H.neAB ha0A hb'B) (H.neOA oy1 ha0A).symm (H.neOA oz ha0A).symm (H.neOA ox1 ha0A).symm
          (H.neOB oy1 hb'B).symm (H.neOB oz hb'B).symm (H.neOB ox1 hb'B).symm hzy1.symm eg.ne.symm hzx1)
        (H.bAB a0 ha0A b' hb'B) (mem_nb.1 hb'By1).2.symm hb_zy1.symm hb_zx1 (mem_nb.1 ha0Bx1).2
    · have hy1HB : y1 ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hy1, hy1B⟩)
      have ha0By1 : a0 ∈ H.BA y1 := mem_nb.2 ⟨ha0A, H.isBl (H.neOA oy1 ha0A)
        (fun er => H.HB_RA_le1 hy1HB hu huy1.symm ⟨a0, mem_nb.2 ⟨ha0A, er⟩⟩ hRAu)
        (fun eg' => ha0Gy1 (mem_nb.2 ⟨ha0A, eg'⟩))⟩
      have hR2y := H.R2B oy1 ou huy1.symm (mem_filter.1 hy1HB).2 (mem_filter.1 hu).2
      have hb0Ry1 : b0 ∈ H.RB y1 := hR2y.1.symm ▸ hb0Ru
      have eb_y1u : (c H.Bl).Adj y1 u := H.isBl huy1.symm
        (fun er => hb10.symm (H.R1B oy1 ou huy1.symm er hb0Ry1 hb1Ru)) hng_y1u
      have ha1Ru : a1 ∈ H.RA u := mem_nb.2 ⟨ha1A, H.isR (H.neOA ou ha1A)
        (fun eb => ha01 (H.F2A oy1 ou huy1.symm eb_y1u ha0By1 (mem_nb.2 ⟨ha1A, eb⟩)))
        (fun eg' => ha1_notGu (mem_nb.2 ⟨ha1A, eg'⟩))⟩
      have ha2Ru : a2 ∈ H.RA u := mem_nb.2 ⟨ha2A, H.isR (H.neOA ou ha2A)
        (fun eb => ha02 (H.F2A oy1 ou huy1.symm eb_y1u ha0By1 (mem_nb.2 ⟨ha2A, eb⟩)))
        (fun eg' => ha2_notGu (mem_nb.2 ⟨ha2A, eg'⟩))⟩
      have hb2Bz : b2 ∈ H.BB z := mem_nb.2 ⟨hb2B, H.isBl (H.neOB oz hb2B)
        (fun er => hb02.symm (H.cross_red_C5 oz ou huz.symm ha2Rz ha2Ru (mem_nb.2 ⟨hb2B, er⟩) hb0Ru))
        (fun eg' => hb2Gz (mem_nb.2 ⟨hb2B, eg'⟩))⟩
      have hb_zu : (c H.Bl).Adj z u := H.isBl huz.symm
        (fun er => ha12.symm (H.R1A oz ou huz.symm er ha2Rz ha1Ru)) hng_zu
      have hb_zy1 : (c H.Bl).Adj z y1 := H.isBl hzy1
        (fun er => H.cyc H.R
          (L1F.nd5 (H.neOA oz ha2A).symm (H.neOA oy1 ha2A).symm (H.neAB ha2A hb0B) (H.neOA ou ha2A).symm
            hzy1 (H.neOB oz hb0B) huz.symm (H.neOB oy1 hb0B) huy1.symm (H.neOB ou hb0B).symm)
          (mem_nb.1 ha2Rz).2.symm er (mem_nb.1 hb0Ry1).2 (mem_nb.1 hb0Ru).2.symm (mem_nb.1 ha2Ru).2) hng_zy1
      exact H.cyc H.Bl
        (L1F.nd5 (H.neAB ha0A hb2B) (H.neOA oz ha0A).symm (H.neOA ou ha0A).symm (H.neOA oy1 ha0A).symm
          (H.neOB oz hb2B).symm (H.neOB ou hb2B).symm (H.neOB oy1 hb2B).symm huz.symm hzy1 huy1)
        (H.bAB a0 ha0A b2 hb2B) (mem_nb.1 hb2Bz).2.symm hb_zu eb_y1u.symm (mem_nb.1 ha0By1).2
  · rw [not_nonempty_iff_eq_empty] at hRAu
    have ha1Bu : a1 ∈ H.BA u := mem_nb.2 ⟨ha1A, H.isBl (H.neOA ou ha1A)
      (fun er => by have : a1 ∈ H.RA u := mem_nb.2 ⟨ha1A, er⟩; rw [hRAu] at this; exact notMem_empty _ this)
      (fun eg' => ha1_notGu (mem_nb.2 ⟨ha1A, eg'⟩))⟩
    have ha2Bu : a2 ∈ H.BA u := mem_nb.2 ⟨ha2A, H.isBl (H.neOA ou ha2A)
      (fun er => by have : a2 ∈ H.RA u := mem_nb.2 ⟨ha2A, er⟩; rw [hRAu] at this; exact notMem_empty _ this)
      (fun eg' => ha2_notGu (mem_nb.2 ⟨ha2A, eg'⟩))⟩
    by_cases ha0Bx1 : a0 ∈ H.BA x1
    · exact H.Q2_not_UB_HB_aux hz hx1 hy1 eg hu hux1 huy1
        ha0A ha1A ha2A ha01 ha12 ha02 hb0B hb1B hb2B hb10.symm hb12 hb02
        ha0Gz ha1Gz ha2Gz ha1Gx1 ha2Gx1 ha0Gx1 ha1Gy1 ha2Gy1 ha0Gy1
        hb0Gz hb1Gz hb2Gz hb0Rx1 hb1Rx1 hb2Gx1 hb0Ru hb1Ru hb2Gu ha1Bu ha2Bu ha0Bx1 hRAu
    · have ha0Rx1 : a0 ∈ H.RA x1 := mem_nb.2 ⟨ha0A, H.isR (H.neOA ox1 ha0A)
        (fun eb => ha0Bx1 (mem_nb.2 ⟨ha0A, eb⟩)) (fun eg' => ha0Gx1 (mem_nb.2 ⟨ha0A, eg'⟩))⟩
      by_cases hy1B : y1 ∈ H.UB
      · have hy1_notA : y1 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hy1B
        have ha0Ry1 : a0 ∈ H.RA y1 := H.mem_RA_of_not_UA oy1 ha0A ha0Gy1 hy1_notA
        have eb_y1u : (c H.Bl).Adj y1 u := H.isBl huy1.symm
          (fun er => H.cyc H.R
            (L1F.nd5 (H.neOA oy1 ha0A).symm (H.neOA ou ha0A).symm (H.neAB ha0A hb0B) (H.neOA ox1 ha0A).symm
              huy1.symm (H.neOB oy1 hb0B) eg.ne.symm (H.neOB ou hb0B) hux1 (H.neOB ox1 hb0B).symm)
            (mem_nb.1 ha0Ry1).2.symm er (mem_nb.1 hb0Ru).2 (mem_nb.1 hb0Rx1).2.symm (mem_nb.1 ha0Rx1).2) hng_y1u
        by_cases ha2Rz : a2 ∈ H.RA z
        · have hb_zy1 : (c H.Bl).Adj z y1 := H.isBl hzy1
            (fun er => ha02.symm (H.R1A oz oy1 hzy1 er ha2Rz ha0Ry1)) hng_zy1
          obtain ⟨by1, hby1By1⟩ := (mem_filter.1 hy1B).2
          have hby1B : by1 ∈ H.B := (mem_nb.1 hby1By1).1
          have hr_zu : (c H.R).Adj z u := H.isR huz.symm
            (fun eb => H.cyc H.Bl
              (L1F.nd5 (H.neAB ha1A hby1B) (H.neOA oy1 ha1A).symm (H.neOA oz ha1A).symm (H.neOA ou ha1A).symm
                (H.neOB oy1 hby1B).symm (H.neOB oz hby1B).symm (H.neOB ou hby1B).symm hzy1.symm huy1.symm huz.symm)
              (H.bAB a1 ha1A by1 hby1B) (mem_nb.1 hby1By1).2.symm hb_zy1.symm eb (mem_nb.1 ha1Bu).2) hng_zu
          have hb2Bz : b2 ∈ H.BB z := mem_nb.2 ⟨hb2B, H.isBl (H.neOB oz hb2B)
            (fun er => hb02.symm (H.R1B oz ou huz.symm hr_zu (mem_nb.2 ⟨hb2B, er⟩) hb0Ru))
            (fun eg' => hb2Gz (mem_nb.2 ⟨hb2B, eg'⟩))⟩
          have hb0Ry1 : b0 ∈ H.RB y1 := mem_nb.2 ⟨hb0B, H.isR (H.neOB oy1 hb0B)
            (fun eb => hb02.symm (H.F2B oz oy1 hzy1 hb_zy1 hb2Bz (mem_nb.2 ⟨hb0B, eb⟩)))
            (fun eg' => hb0_notGy1 (mem_nb.2 ⟨hb0B, eg'⟩))⟩
          have hb1Ry1 : b1 ∈ H.RB y1 := mem_nb.2 ⟨hb1B, H.isR (H.neOB oy1 hb1B)
            (fun eb => hb12.symm (H.F2B oz oy1 hzy1 hb_zy1 hb2Bz (mem_nb.2 ⟨hb1B, eb⟩)))
            (fun eg' => hb1_notGy1 (mem_nb.2 ⟨hb1B, eg'⟩))⟩
          have hy1HB : y1 ∈ H.HB := mem_filter.2 ⟨oy1, by
            have := card_le_card (show ({b0, b1} : Finset _) ⊆ H.RB y1 from fun v hv => by
              rcases mem_insert.1 hv with rfl | hv; exact hb0Ry1; rw [mem_singleton.1 hv]; exact hb1Ry1)
            rw [card_pair hb10.symm] at this; exact this⟩
          exact H.HB_RA_le1 hx1HB hy1HB eg.ne ⟨a0, ha0Rx1⟩ ⟨a0, ha0Ry1⟩
        · have ha2Bz : a2 ∈ H.BA z := mem_nb.2 ⟨ha2A, H.isBl (H.neOA oz ha2A)
            (fun er => ha2Rz (mem_nb.2 ⟨ha2A, er⟩)) (fun eg' => ha2Gz (mem_nb.2 ⟨ha2A, eg'⟩))⟩
          have hz_notB : z ∉ H.UB := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_filter.2 ⟨oz, ⟨a2, ha2Bz⟩⟩)) h
          have hb2Rz : b2 ∈ H.RB z := H.mem_RB_of_not_UB oz hb2B hb2Gz hz_notB
          have hb_zu : (c H.Bl).Adj z u := H.isBl huz.symm
            (fun er => hb02.symm (H.R1B oz ou huz.symm er hb2Rz hb0Ru)) hng_zu
          exact ha12.symm (H.F2A oz ou huz.symm hb_zu ha2Bz ha1Bu)
      · have hy1HB : y1 ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hy1, hy1B⟩)
        have ha0By1 : a0 ∈ H.BA y1 := mem_nb.2 ⟨ha0A, H.isBl (H.neOA oy1 ha0A)
          (fun er => H.HB_RA_le1 hx1HB hy1HB eg.ne ⟨a0, ha0Rx1⟩ ⟨a0, mem_nb.2 ⟨ha0A, er⟩⟩)
          (fun eg' => ha0Gy1 (mem_nb.2 ⟨ha0A, eg'⟩))⟩
        have hR2y := H.R2B ox1 oy1 eg.ne (mem_filter.1 hx1HB).2 (mem_filter.1 hy1HB).2
        have hb0Ry1 : b0 ∈ H.RB y1 := hR2y.1 ▸ hb0Rx1
        have hb1Ry1 : b1 ∈ H.RB y1 := hR2y.1 ▸ hb1Rx1
        have hb2Gy1 : b2 ∈ H.GB y1 := mem_nb.2 ⟨hb2B, H.isG (H.neOB oy1 hb2B)
          (fun er => (notMem_erase b2 H.B) (hRBx1 ▸ hR2y.1 ▸ mem_nb.2 ⟨hb2B, er⟩))
          (fun eb => hy1B (mem_filter.2 ⟨oy1, ⟨b2, mem_nb.2 ⟨hb2B, eb⟩⟩⟩))⟩
        exact H.Q2_not_UB_HB_aux hz hy1 hx1 eg.symm hu huy1 hux1
          ha0A ha1A ha2A ha01 ha12 ha02 hb0B hb1B hb2B hb10.symm hb12 hb02
          ha0Gz ha1Gz ha2Gz ha1Gy1 ha2Gy1 ha0Gy1 ha1Gx1 ha2Gx1 ha0Gx1
          hb0Gz hb1Gz hb2Gz hb0Ry1 hb1Ry1 hb2Gy1 hb0Ru hb1Ru hb2Gu ha1Bu ha2Bu ha0By1 hRAu

theorem G2_edge_GA'_not_UB {z u x : Fin 17}
    (hz : z ∈ H.G2) (hu : u ∈ H.GA') (hx : x ∈ H.GA') (eg : (c H.G).Adj z u)
    (hxu : x ≠ u) (hxB : x ∈ H.UB) : z ∉ H.UB := by
  intro hzB
  have hzA := (mem_inter.1 hz).1; have hzB2 := (mem_inter.1 hz).2
  have huA := (mem_sdiff.1 hu).1; have hxA := (mem_sdiff.1 hx).1
  have oz := H.GA2_O hzA; have ou := H.GA2_O huA; have ox := H.GA2_O hxA
  have hzu : z ≠ u := eg.ne
  have hzx : z ≠ x := fun h => (mem_sdiff.1 hx).2 (h ▸ hzB2)
  have hge := H.gEdge_GA hzA huA hxA hzu hzx hxu.symm eg
  obtain ⟨a2, ha2A, ha2Gz, hGAz⟩ := H.GA_eq_erase hge.1
  have hGAu : H.GA u = H.A.erase a2 := hge.2.1.symm.trans hGAz
  have ha2Gu : a2 ∉ H.GA u := by rw [hGAu]; exact notMem_erase _ _
  obtain ⟨a0, ha0A, ha0Gx, hGAx⟩ := H.GA_eq_erase hge.2.2.1
  have ha02 : a0 ≠ a2 := fun h => hge.2.2.2 (by rw [hGAx, hGAz, h])
  have hz_notA : z ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hzB
  have hx_notA : x ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hxB
  have ha2Rz : a2 ∈ H.RA z := H.mem_RA_of_not_UA oz ha2A ha2Gz hz_notA
  have ha0Rx : a0 ∈ H.RA x := H.mem_RA_of_not_UA ox ha0A ha0Gx hx_notA
  have hng_zx : ¬ (c H.G).Adj z x := fun e => hxu (H.GA2_deg_le1 hzA huA hxA eg e).symm
  have hng_ux : ¬ (c H.G).Adj u x := fun e => hzx (H.GA2_deg_le1 huA hzA hxA eg.symm e)
  have eb_zx : (c H.Bl).Adj z x := H.isBl hzx
    (fun er => ha02.symm (H.R1A oz ox hzx er ha2Rz ha0Rx)) hng_zx
  obtain ⟨b0, hb0Bz⟩ := (mem_filter.1 hzB).2; have hb0B := (mem_nb.1 hb0Bz).1
  have hb0Gz : b0 ∉ H.GB z := fun h => H.dBG _ _ ⟨(mem_nb.1 hb0Bz).2, (mem_nb.1 h).2⟩
  have hGBz_eq : H.GB z = H.B.erase b0 := by
    apply eq_of_subset_of_card_le
    · intro b hb; exact mem_erase.2 ⟨fun h => hb0Gz (h ▸ hb), (mem_nb.1 hb).1⟩
    · rw [card_erase_of_mem hb0B, H.cB]; exact (mem_filter.1 hzB2).2
  obtain ⟨b1, hb1B, hb10⟩ := other3 H.cB (a := b0)
  obtain ⟨b2, hb2B, hb20, hb21⟩ := third3 H.cB (a := b0) (a' := b1)
  have hb1Gz : b1 ∈ H.GB z := by rw [hGBz_eq]; exact mem_erase.2 ⟨hb10, hb1B⟩
  have hb2Gz : b2 ∈ H.GB z := by rw [hGBz_eq]; exact mem_erase.2 ⟨hb20, hb2B⟩
  have hnuc := (H.nuclear_GA hzA huA hxA hzu hzx hxu.symm eg).1
  have hb1Rx : b1 ∈ H.RB x := mem_nb.2 ⟨hb1B, H.isR (H.neOB ox hb1B)
    (fun eb => hb10 (H.F2B oz ox hzx eb_zx hb0Bz (mem_nb.2 ⟨hb1B, eb⟩)).symm)
    (fun eg' => (Finset.disjoint_left.1 hnuc hb1Gz) (mem_nb.2 ⟨hb1B, eg'⟩))⟩
  have hb2Rx : b2 ∈ H.RB x := mem_nb.2 ⟨hb2B, H.isR (H.neOB ox hb2B)
    (fun eb => hb20 (H.F2B oz ox hzx eb_zx hb0Bz (mem_nb.2 ⟨hb2B, eb⟩)).symm)
    (fun eg' => (Finset.disjoint_left.1 hnuc hb2Gz) (mem_nb.2 ⟨hb2B, eg'⟩))⟩
  have hxHB : x ∈ H.HB := mem_filter.2 ⟨ox, by
    have := card_le_card (show ({b1, b2} : Finset _) ⊆ H.RB x from fun v hv => by
      rcases mem_insert.1 hv with rfl | hv; exact hb1Rx; rw [mem_singleton.1 hv]; exact hb2Rx)
    rw [card_pair hb21.symm] at this; exact this⟩
  by_cases huB : u ∈ H.UB
  · have hu_notA : u ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) huB
    have ha2Ru : a2 ∈ H.RA u := H.mem_RA_of_not_UA ou ha2A ha2Gu hu_notA
    have eb_ux : (c H.Bl).Adj u x := H.isBl hxu.symm
      (fun er => ha02.symm (H.R1A ou ox hxu.symm er ha2Ru ha0Rx)) hng_ux
    obtain ⟨bx, hbxBx⟩ := (mem_filter.1 hxB).2
    have hbx0 : bx = b0 := (H.F2B oz ox hzx eb_zx hb0Bz hbxBx).symm
    have hb0Bx : b0 ∈ H.BB x := hbx0 ▸ hbxBx
    have hBBu_sub : ∀ b ∈ H.BB u, b = b0 := fun b hb => H.F2B ou ox hxu.symm eb_ux hb hb0Bx
    have hRBu_ne : (H.RB u).Nonempty := by
      by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
      have h1 : b1 ∈ H.GB u := mem_nb.2 ⟨hb1B, H.isG (H.neOB ou hb1B)
        (fun er => by have : b1 ∈ H.RB u := mem_nb.2 ⟨hb1B, er⟩; rw [hem] at this; exact notMem_empty _ this)
        (fun eb => hb10 (hBBu_sub b1 (mem_nb.2 ⟨hb1B, eb⟩)))⟩
      have h2 : b2 ∈ H.GB u := mem_nb.2 ⟨hb2B, H.isG (H.neOB ou hb2B)
        (fun er => by have : b2 ∈ H.RB u := mem_nb.2 ⟨hb2B, er⟩; rw [hem] at this; exact notMem_empty _ this)
        (fun eb => hb20 (hBBu_sub b2 (mem_nb.2 ⟨hb2B, eb⟩)))⟩
      have hc2 : 2 ≤ (H.GB u).card := by
        have := card_le_card (show ({b1, b2} : Finset _) ⊆ H.GB u from fun v hv => by
          rcases mem_insert.1 hv with rfl | hv; exact h1; rw [mem_singleton.1 hv]; exact h2)
        rw [card_pair hb21.symm] at this; exact this
      exact (mem_sdiff.1 hu).2 (mem_filter.2 ⟨ou, hc2⟩)
    obtain ⟨bu, hbuRu⟩ := hRBu_ne
    have hbu_ne0 : bu ≠ b0 := by
      intro h
      obtain ⟨bu', hbu'Bu⟩ := (mem_filter.1 huB).2
      have hbu'0 : bu' = b0 := hBBu_sub bu' hbu'Bu
      exact H.dRB _ _ ⟨h ▸ (mem_nb.1 hbuRu).2, hbu'0 ▸ (mem_nb.1 hbu'Bu).2⟩
    have hbuB := (mem_nb.1 hbuRu).1
    have hbuRx : bu ∈ H.RB x := by
      have hBeq : ({b0, b1, b2} : Finset _) = H.B := by
        apply eq_of_subset_of_card_le
        · intro v hv; rcases mem_insert.1 hv with rfl | hv; exact hb0B
          rcases mem_insert.1 hv with rfl | hv; exact hb1B; rw [mem_singleton.1 hv]; exact hb2B
        · rw [H.cB, card_insert_of_notMem (by simp [hb10.symm, hb20.symm]), card_pair hb21.symm]
      have hmem : bu ∈ ({b0, b1, b2} : Finset _) := by rw [hBeq]; exact hbuB
      rcases mem_insert.1 hmem with rfl | h12; exact absurd rfl hbu_ne0
      rcases mem_insert.1 h12 with rfl | h2; exact hb1Rx; rw [mem_singleton.1 h2]; exact hb2Rx
    exact ha02.symm (H.R2_cross ou ox hxu.symm ha2Ru ha0Rx hbuRu hbuRx)
  · have huHB : u ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hu, huB⟩)
    have ha2Bu : a2 ∈ H.BA u := mem_nb.2 ⟨ha2A, H.isBl (H.neOA ou ha2A)
      (fun er => H.HB_RA_le1 huHB hxHB hxu.symm ⟨a2, mem_nb.2 ⟨ha2A, er⟩⟩ ⟨a0, ha0Rx⟩)
      (fun eg' => ha2Gu (mem_nb.2 ⟨ha2A, eg'⟩))⟩
    have hR2 := (H.R2B ou ox hxu.symm (mem_filter.1 huHB).2 (mem_filter.1 hxHB).2).1
    have hb1Ru : b1 ∈ H.RB u := hR2.symm ▸ hb1Rx
    have eb_ux : (c H.Bl).Adj u x := H.isBl hxu.symm
      (fun er => hb21.symm (H.R1B ou ox hxu.symm er hb1Ru hb2Rx)) hng_ux
    exact H.cyc H.Bl
      (L1F.nd5 (H.neAB ha2A hb0B) (H.neOA oz ha2A).symm (H.neOA ox ha2A).symm (H.neOA ou ha2A).symm
        (H.neOB oz hb0B).symm (H.neOB ox hb0B).symm (H.neOB ou hb0B).symm hzx hzu hxu)
      (H.bAB a2 ha2A b0 hb0B) (mem_nb.1 hb0Bz).2.symm eb_zx eb_ux.symm (mem_nb.1 ha2Bu).2

theorem L_II1b_GB2 {z x1 y1 v1 v2 : Fin 17}
    (hz : z ∈ H.G2) (hx1 : x1 ∈ H.GA') (hy1 : y1 ∈ H.GA') (egA : (c H.G).Adj x1 y1)
    (hv1 : v1 ∈ H.GB') (hv2 : v2 ∈ H.GB') (hv12 : v1 ≠ v2) (egB : (c H.G).Adj z v1) : False := by
  have hzA := (mem_inter.1 hz).1; have hzB2 := (mem_inter.1 hz).2
  have hx1A := (mem_sdiff.1 hx1).1; have hy1A := (mem_sdiff.1 hy1).1
  have hv1B := (mem_sdiff.1 hv1).1; have hv2B := (mem_sdiff.1 hv2).1
  have oz := H.GA2_O hzA; have ox1 := H.GA2_O hx1A; have oy1 := H.GA2_O hy1A
  have ov2 := H.GB2_O hv2B
  have hzx1 : z ≠ x1 := fun h => (mem_sdiff.1 hx1).2 (h ▸ hzB2)
  have hzy1 : z ≠ y1 := fun h => (mem_sdiff.1 hy1).2 (h ▸ hzB2)
  have hzv1 : z ≠ v1 := egB.ne
  have hzv2 : z ≠ v2 := fun h => (mem_sdiff.1 hv2).2 (h ▸ hzA)
  have hv2x1 : v2 ≠ x1 := fun h => (mem_sdiff.1 hv2).2 (h ▸ hx1A)
  have hv2y1 : v2 ≠ y1 := fun h => (mem_sdiff.1 hv2).2 (h ▸ hy1A)
  obtain ⟨a0, a1, a2, ha0A, ha1A, ha2A, ha01, ha12, ha02, _, _, _,
    ha0Gz, ha1Gz, ha2Gz, ha1Gx1, ha2Gx1, ha0Gx1, ha1Gy1, ha2Gy1, ha0Gy1⟩ := H.GA2_edge_coords hz hx1 hy1 egA
  have hgeB := H.gEdge_GB hzB2 hv1B hv2B hzv1 hzv2 hv12 egB
  obtain ⟨b2, hb2B, hb2Gz, hGBz⟩ := H.GB_eq_erase hgeB.1
  obtain ⟨b0, hb0B, hb0Gv2, hGBv2⟩ := H.GB_eq_erase hgeB.2.2.1
  have hb02 : b0 ≠ b2 := fun h => hgeB.2.2.2 (by rw [hGBv2, hGBz, h])
  obtain ⟨b1, hb1B, hb10, hb12⟩ := third3 H.cB (a := b0) (a' := b2)
  have hb0Gz : b0 ∈ H.GB z := by rw [hGBz]; exact mem_erase.2 ⟨hb02, hb0B⟩
  have hb1Gz : b1 ∈ H.GB z := by rw [hGBz]; exact mem_erase.2 ⟨hb12, hb1B⟩
  have hb1Gv2 : b1 ∈ H.GB v2 := by rw [hGBv2]; exact mem_erase.2 ⟨hb10, hb1B⟩
  have hb2Gv2 : b2 ∈ H.GB v2 := by rw [hGBv2]; exact mem_erase.2 ⟨hb02.symm, hb2B⟩
  have hnucB := (H.nuclear_GB hzB2 hv1B hv2B hzv1 hzv2 hv12 egB).1
  have ha0_notGv2 : a0 ∉ H.GA v2 := fun h => (Finset.disjoint_left.1 hnucB ha0Gz) h
  have ha1_notGv2 : a1 ∉ H.GA v2 := fun h => (Finset.disjoint_left.1 hnucB ha1Gz) h
  have hnucA := H.nuclear_GA hx1A hy1A hzA egA.ne hzx1.symm hzy1.symm egA
  have hb0_notGx1 : b0 ∉ H.GB x1 := fun h => (Finset.disjoint_left.1 hnucA.1 h) hb0Gz
  have hb1_notGx1 : b1 ∉ H.GB x1 := fun h => (Finset.disjoint_left.1 hnucA.1 h) hb1Gz
  have hb0_notGy1 : b0 ∉ H.GB y1 := fun h => (Finset.disjoint_left.1 hnucA.2 h) hb0Gz
  have hb1_notGy1 : b1 ∉ H.GB y1 := fun h => (Finset.disjoint_left.1 hnucA.2 h) hb1Gz
  have hng_zx1 : ¬ (c H.G).Adj z x1 := fun e => hzy1 (H.GA2_deg_le1 hx1A hzA hy1A e.symm egA)
  have hng_zy1 : ¬ (c H.G).Adj z y1 := fun e => hzx1 (H.GA2_deg_le1 hy1A hzA hx1A e.symm egA.symm)
  have hng_zv2 : ¬ (c H.G).Adj z v2 := fun e => hv12 (H.swap.GA2_deg_le1 (H.swap_GA2.symm ▸ hzB2)
    (H.swap_GA2.symm ▸ hv1B) (H.swap_GA2.symm ▸ hv2B) egB e)
  have hng_x1v2 : ¬ (c H.G).Adj x1 v2 := H.no_cross_of_G2 hz hx1 hv2
  have hng_y1v2 : ¬ (c H.G).Adj y1 v2 := H.no_cross_of_G2 hz hy1 hv2
  by_cases h12B : x1 ∈ H.UB ∧ y1 ∈ H.UB
  · obtain ⟨hx1B, hy1B⟩ := h12B
    have hz_notB : z ∉ H.UB := H.G2_not_UB_of_GA'_edge_UB hz hx1 hy1 egA hx1B hy1B
    have hb2Rz : b2 ∈ H.RB z := H.mem_RB_of_not_UB oz hb2B hb2Gz hz_notB
    have hx1_notA : x1 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hx1B
    have hy1_notA : y1 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hy1B
    have ha0Rx1 : a0 ∈ H.RA x1 := H.mem_RA_of_not_UA ox1 ha0A ha0Gx1 hx1_notA
    have ha0Ry1 : a0 ∈ H.RA y1 := H.mem_RA_of_not_UA oy1 ha0A ha0Gy1 hy1_notA
    by_cases hv2B' : v2 ∈ H.UB
    ·
      have hv2_notA : v2 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hv2B'
      have ha1Rv2 : a1 ∈ H.RA v2 := H.mem_RA_of_not_UA ov2 ha1A ha1_notGv2 hv2_notA
      have hb0Bv2 : b0 ∈ H.BB v2 := by
        obtain ⟨bv, hbv⟩ := (mem_filter.1 hv2B').2
        have hbv0 : bv = b0 := by
          by_contra hne
          have : bv ∈ H.GB v2 := by rw [hGBv2]; exact mem_erase.2 ⟨hne, (mem_nb.1 hbv).1⟩
          exact H.dBG _ _ ⟨(mem_nb.1 hbv).2, (mem_nb.1 this).2⟩
        exact hbv0 ▸ hbv
      have eb_x1v2 : (c H.Bl).Adj x1 v2 := H.isBl hv2x1.symm
        (fun er => ha01 (H.R1A ox1 ov2 hv2x1.symm er ha0Rx1 ha1Rv2)) hng_x1v2
      have eb_y1v2 : (c H.Bl).Adj y1 v2 := H.isBl hv2y1.symm
        (fun er => ha01 (H.R1A oy1 ov2 hv2y1.symm er ha0Ry1 ha1Rv2)) hng_y1v2
      have hBBx1 : ∀ b ∈ H.BB x1, b = b0 := fun b hb => H.F2B ox1 ov2 hv2x1.symm eb_x1v2 hb hb0Bv2
      have hb0Bx1 : b0 ∈ H.BB x1 := by
        obtain ⟨bx, hbx⟩ := (mem_filter.1 hx1B).2; exact (hBBx1 bx hbx) ▸ hbx
      by_cases ha2Rz : a2 ∈ H.RA z
      · have eb_zx1 : (c H.Bl).Adj z x1 := H.isBl hzx1
          (fun er => ha02.symm (H.R1A oz ox1 hzx1 er ha2Rz ha0Rx1)) hng_zx1
        have eb_zy1 : (c H.Bl).Adj z y1 := H.isBl hzy1
          (fun er => ha02.symm (H.R1A oz oy1 hzy1 er ha2Rz ha0Ry1)) hng_zy1
        exact H.cyc H.Bl
          (L1F.nd5 (H.neOB ox1 hb0B).symm (H.neOB oz hb0B).symm (H.neOB oy1 hb0B).symm (H.neOB ov2 hb0B).symm
            hzx1.symm egA.ne hv2x1.symm hzy1 hzv2 hv2y1.symm)
          (mem_nb.1 hb0Bx1).2.symm eb_zx1.symm eb_zy1 eb_y1v2 (mem_nb.1 hb0Bv2).2
      · have ha2Bz : a2 ∈ H.BA z := mem_nb.2 ⟨ha2A, H.isBl (H.neOA oz ha2A)
          (fun er => ha2Rz (mem_nb.2 ⟨ha2A, er⟩)) (fun eg' => ha2Gz (mem_nb.2 ⟨ha2A, eg'⟩))⟩
        have hb1Rx1 : b1 ∈ H.RB x1 := mem_nb.2 ⟨hb1B, H.isR (H.neOB ox1 hb1B)
          (fun eb => hb10 (hBBx1 b1 (mem_nb.2 ⟨hb1B, eb⟩)))
          (fun eg' => hb1_notGx1 (mem_nb.2 ⟨hb1B, eg'⟩))⟩
        have eb_zx1 : (c H.Bl).Adj z x1 := H.isBl hzx1
          (fun er => hb12.symm (H.R1B oz ox1 hzx1 er hb2Rz hb1Rx1)) hng_zx1
        exact H.cyc H.Bl
          (L1F.nd5 (H.neAB ha2A hb0B) (H.neOA ov2 ha2A).symm (H.neOA ox1 ha2A).symm (H.neOA oz ha2A).symm
            (H.neOB ov2 hb0B).symm (H.neOB ox1 hb0B).symm (H.neOB oz hb0B).symm hv2x1 hzv2.symm hzx1.symm)
          (H.bAB a2 ha2A b0 hb0B) (mem_nb.1 hb0Bv2).2.symm eb_x1v2.symm eb_zx1.symm (mem_nb.1 ha2Bz).2
    ·
      have hb0Rv2 : b0 ∈ H.RB v2 := H.mem_RB_of_not_UB ov2 hb0B hb0Gv2 hv2B'
      have eb_zv2 : (c H.Bl).Adj z v2 := H.isBl hzv2
        (fun er => hb02.symm (H.R1B oz ov2 hzv2 er hb2Rz hb0Rv2)) hng_zv2
      by_cases hv2A' : v2 ∈ H.UA
      · obtain ⟨av2, hav2⟩ := (mem_filter.1 hv2A').2; have hav2A := (mem_nb.1 hav2).1
        obtain ⟨bx1, hbx1⟩ := (mem_filter.1 hx1B).2; have hbx1B := (mem_nb.1 hbx1).1
        have hr_zx1 : (c H.R).Adj z x1 := H.isR hzx1 (fun eb_zx1 =>
          H.cyc H.Bl
            (L1F.nd5 (H.neAB hav2A hbx1B) (H.neOA ox1 hav2A).symm (H.neOA oz hav2A).symm (H.neOA ov2 hav2A).symm
              (H.neOB ox1 hbx1B).symm (H.neOB oz hbx1B).symm (H.neOB ov2 hbx1B).symm hzx1.symm hv2x1.symm hzv2)
            (H.bAB av2 hav2A bx1 hbx1B) (mem_nb.1 hbx1).2.symm eb_zx1.symm eb_zv2 (mem_nb.1 hav2).2) hng_zx1
        have ha2Bz : a2 ∈ H.BA z := mem_nb.2 ⟨ha2A, H.isBl (H.neOA oz ha2A)
          (fun er => ha02.symm (H.R1A oz ox1 hzx1 hr_zx1 (mem_nb.2 ⟨ha2A, er⟩) ha0Rx1))
          (fun eg' => ha2Gz (mem_nb.2 ⟨ha2A, eg'⟩))⟩
        have hb0Bx1 : b0 ∈ H.BB x1 := mem_nb.2 ⟨hb0B, H.isBl (H.neOB ox1 hb0B)
          (fun er => hb02.symm (H.R1B oz ox1 hzx1 hr_zx1 hb2Rz (mem_nb.2 ⟨hb0B, er⟩)))
          (fun eg' => hb0_notGx1 (mem_nb.2 ⟨hb0B, eg'⟩))⟩
        have ha1Rv2 : a1 ∈ H.RA v2 := mem_nb.2 ⟨ha1A, H.isR (H.neOA ov2 ha1A)
          (fun eb => ha12.symm (H.F2A oz ov2 hzv2 eb_zv2 ha2Bz (mem_nb.2 ⟨ha1A, eb⟩)))
          (fun eg' => ha1_notGv2 (mem_nb.2 ⟨ha1A, eg'⟩))⟩
        have eb_x1v2 : (c H.Bl).Adj x1 v2 := H.isBl hv2x1.symm
          (fun er => ha01 (H.R1A ox1 ov2 hv2x1.symm er ha0Rx1 ha1Rv2)) hng_x1v2
        exact H.cyc H.Bl
          (L1F.nd5 (H.neAB ha2A hb0B) (H.neOA ox1 ha2A).symm (H.neOA ov2 ha2A).symm (H.neOA oz ha2A).symm
            (H.neOB ox1 hb0B).symm (H.neOB ov2 hb0B).symm (H.neOB oz hb0B).symm hv2x1.symm hzx1.symm hzv2.symm)
          (H.bAB a2 ha2A b0 hb0B) (mem_nb.1 hb0Bx1).2.symm eb_x1v2 eb_zv2.symm (mem_nb.1 ha2Bz).2
      ·
        have ha0Rv2 : a0 ∈ H.RA v2 := H.mem_RA_of_not_UA ov2 ha0A ha0_notGv2 hv2A'
        have ha1Rv2 : a1 ∈ H.RA v2 := H.mem_RA_of_not_UA ov2 ha1A ha1_notGv2 hv2A'
        have eb_x1v2 : (c H.Bl).Adj x1 v2 := H.isBl hv2x1.symm
          (fun er => ha01 (H.R1A ox1 ov2 hv2x1.symm er ha0Rx1 ha1Rv2)) hng_x1v2
        have eb_y1v2 : (c H.Bl).Adj y1 v2 := H.isBl hv2y1.symm
          (fun er => ha01 (H.R1A oy1 ov2 hv2y1.symm er ha0Ry1 ha1Rv2)) hng_y1v2
        have hb0Bx1 : b0 ∈ H.BB x1 := mem_nb.2 ⟨hb0B, H.isBl (H.neOB ox1 hb0B)
          (fun er => ha01 (H.R2_cross ox1 ov2 hv2x1.symm ha0Rx1 ha1Rv2 (mem_nb.2 ⟨hb0B, er⟩) hb0Rv2))
          (fun eg' => hb0_notGx1 (mem_nb.2 ⟨hb0B, eg'⟩))⟩
        have hb0By1 : b0 ∈ H.BB y1 := mem_nb.2 ⟨hb0B, H.isBl (H.neOB oy1 hb0B)
          (fun er => ha01 (H.R2_cross oy1 ov2 hv2y1.symm ha0Ry1 ha1Rv2 (mem_nb.2 ⟨hb0B, er⟩) hb0Rv2))
          (fun eg' => hb0_notGy1 (mem_nb.2 ⟨hb0B, eg'⟩))⟩
        by_cases ha2Rz : a2 ∈ H.RA z
        · have eb_zy1 : (c H.Bl).Adj z y1 := H.isBl hzy1
            (fun er => ha02.symm (H.R1A oz oy1 hzy1 er ha2Rz ha0Ry1)) hng_zy1
          exact H.cyc H.Bl
            (L1F.nd5 (H.neOB ox1 hb0B).symm (H.neOB ov2 hb0B).symm (H.neOB oz hb0B).symm (H.neOB oy1 hb0B).symm
              hv2x1.symm hzx1.symm egA.ne hzv2.symm hv2y1 hzy1)
            (mem_nb.1 hb0Bx1).2.symm eb_x1v2 eb_zv2.symm eb_zy1 (mem_nb.1 hb0By1).2
        · have ha2Bz : a2 ∈ H.BA z := mem_nb.2 ⟨ha2A, H.isBl (H.neOA oz ha2A)
            (fun er => ha2Rz (mem_nb.2 ⟨ha2A, er⟩)) (fun eg' => ha2Gz (mem_nb.2 ⟨ha2A, eg'⟩))⟩
          exact H.cyc H.Bl
            (L1F.nd5 (H.neAB ha2A hb0B) (H.neOA ox1 ha2A).symm (H.neOA ov2 ha2A).symm (H.neOA oz ha2A).symm
              (H.neOB ox1 hb0B).symm (H.neOB ov2 hb0B).symm (H.neOB oz hb0B).symm hv2x1.symm hzx1.symm hzv2.symm)
            (H.bAB a2 ha2A b0 hb0B) (mem_nb.1 hb0Bx1).2.symm eb_x1v2 eb_zv2.symm (mem_nb.1 ha2Bz).2
  ·
    have hu_ex : ∃ u u', u ∈ H.GA' ∧ u' ∈ H.GA' ∧ (c H.G).Adj u u' ∧ u ∉ H.UB ∧
        a1 ∈ H.GA u ∧ a2 ∈ H.GA u ∧ a0 ∉ H.GA u ∧ a1 ∈ H.GA u' ∧ a2 ∈ H.GA u' ∧ a0 ∉ H.GA u' ∧
        b0 ∉ H.GB u ∧ b1 ∉ H.GB u ∧ b0 ∉ H.GB u' ∧ b1 ∉ H.GB u' ∧
        z ≠ u ∧ z ≠ u' ∧ v2 ≠ u ∧ v2 ≠ u' ∧ ¬ (c H.G).Adj z u ∧ ¬ (c H.G).Adj z u' ∧
        ¬ (c H.G).Adj u v2 ∧ ¬ (c H.G).Adj u' v2 := by
      by_cases h1 : x1 ∈ H.UB
      · have h2 : y1 ∉ H.UB := fun h => h12B ⟨h1, h⟩
        exact ⟨y1, x1, hy1, hx1, egA.symm, h2, ha1Gy1, ha2Gy1, ha0Gy1, ha1Gx1, ha2Gx1, ha0Gx1,
          hb0_notGy1, hb1_notGy1, hb0_notGx1, hb1_notGx1, hzy1, hzx1, hv2y1, hv2x1, hng_zy1, hng_zx1, hng_y1v2, hng_x1v2⟩
      · exact ⟨x1, y1, hx1, hy1, egA, h1, ha1Gx1, ha2Gx1, ha0Gx1, ha1Gy1, ha2Gy1, ha0Gy1,
          hb0_notGx1, hb1_notGx1, hb0_notGy1, hb1_notGy1, hzx1, hzy1, hv2x1, hv2y1, hng_zx1, hng_zy1, hng_x1v2, hng_y1v2⟩
    obtain ⟨u, u', hu, hu', eguu', hu_notB, ha1Gu, ha2Gu, ha0Gu, ha1Gu', ha2Gu', ha0Gu',
      hb0_notGu, hb1_notGu, hb0_notGu', hb1_notGu', hzu, hzu', hv2u, hv2u',
      hng_zu, hng_zu', hng_uv2, hng_u'v2⟩ := hu_ex
    have ou := H.GA2_O (mem_sdiff.1 hu).1; have ou' := H.GA2_O (mem_sdiff.1 hu').1
    have huHB : u ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hu, hu_notB⟩)
    have hb0Ru : b0 ∈ H.RB u := H.mem_RB_of_not_UB ou hb0B hb0_notGu hu_notB
    have hb1Ru : b1 ∈ H.RB u := H.mem_RB_of_not_UB ou hb1B hb1_notGu hu_notB
    by_cases hv2B' : v2 ∈ H.UB
    ·
      have hv2_notA : v2 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hv2B'
      have ha0Rv2 : a0 ∈ H.RA v2 := H.mem_RA_of_not_UA ov2 ha0A ha0_notGv2 hv2_notA
      have ha1Rv2 : a1 ∈ H.RA v2 := H.mem_RA_of_not_UA ov2 ha1A ha1_notGv2 hv2_notA
      have hb0Bv2 : b0 ∈ H.BB v2 := by
        obtain ⟨bv, hbv⟩ := (mem_filter.1 hv2B').2
        have hbv0 : bv = b0 := by
          by_contra hne
          have : bv ∈ H.GB v2 := by rw [hGBv2]; exact mem_erase.2 ⟨hne, (mem_nb.1 hbv).1⟩
          exact H.dBG _ _ ⟨(mem_nb.1 hbv).2, (mem_nb.1 this).2⟩
        exact hbv0 ▸ hbv
      have hz_notB : z ∉ H.UB := fun hzB => by
        have hz_notA : z ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hzB
        have ha2Rz : a2 ∈ H.RA z := H.mem_RA_of_not_UA oz ha2A ha2Gz hz_notA
        have eb_zv2 : (c H.Bl).Adj z v2 := H.isBl hzv2
          (fun er => ha02.symm (H.R1A oz ov2 hzv2 er ha2Rz ha0Rv2)) hng_zv2
        obtain ⟨bz, hbz⟩ := (mem_filter.1 hzB).2
        have hbz2 : bz = b2 := by
          by_contra hne
          have : bz ∈ H.GB z := by rw [hGBz]; exact mem_erase.2 ⟨hne, (mem_nb.1 hbz).1⟩
          exact H.dBG _ _ ⟨(mem_nb.1 hbz).2, (mem_nb.1 this).2⟩
        exact hb02.symm (H.F2B oz ov2 hzv2 eb_zv2 (hbz2 ▸ hbz) hb0Bv2)
      have hb2Rz : b2 ∈ H.RB z := H.mem_RB_of_not_UB oz hb2B hb2Gz hz_notB
      have eb_zu : (c H.Bl).Adj z u := H.isBl hzu
        (fun er => hb02.symm (H.R1B oz ou hzu er hb2Rz hb0Ru)) hng_zu
      by_cases ha0Bu : a0 ∈ H.BA u
      ·
        have ha2Rz : a2 ∈ H.RA z := mem_nb.2 ⟨ha2A, H.isR (H.neOA oz ha2A)
          (fun eb => ha02.symm (H.F2A oz ou hzu eb_zu (mem_nb.2 ⟨ha2A, eb⟩) ha0Bu))
          (fun eg' => ha2Gz (mem_nb.2 ⟨ha2A, eg'⟩))⟩
        have eb_zv2 : (c H.Bl).Adj z v2 := H.isBl hzv2
          (fun er => ha02.symm (H.R1A oz ov2 hzv2 er ha2Rz ha0Rv2)) hng_zv2
        exact H.cyc H.Bl
          (L1F.nd5 (H.neAB ha0A hb0B) (H.neOA ov2 ha0A).symm (H.neOA oz ha0A).symm (H.neOA ou ha0A).symm
            (H.neOB ov2 hb0B).symm (H.neOB oz hb0B).symm (H.neOB ou hb0B).symm hzv2.symm hv2u hzu)
          (H.bAB a0 ha0A b0 hb0B) (mem_nb.1 hb0Bv2).2.symm eb_zv2.symm eb_zu (mem_nb.1 ha0Bu).2
      · have ha0Ru : a0 ∈ H.RA u := mem_nb.2 ⟨ha0A, H.isR (H.neOA ou ha0A)
          (fun eb => ha0Bu (mem_nb.2 ⟨ha0A, eb⟩)) (fun eg' => ha0Gu (mem_nb.2 ⟨ha0A, eg'⟩))⟩
        have eb_uv2 : (c H.Bl).Adj u v2 := H.isBl hv2u.symm
          (fun er => ha01 (H.R1A ou ov2 hv2u.symm er ha0Ru ha1Rv2)) hng_uv2
        by_cases ha2Rz : a2 ∈ H.RA z
        · have eb_zv2 : (c H.Bl).Adj z v2 := H.isBl hzv2
            (fun er => ha02.symm (H.R1A oz ov2 hzv2 er ha2Rz ha0Rv2)) hng_zv2
          by_cases hu'B : u' ∈ H.UB
          · have hu'_notA : u' ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hu'B
            have ha0Ru' : a0 ∈ H.RA u' := H.mem_RA_of_not_UA ou' ha0A ha0Gu' hu'_notA
            have eb_zu' : (c H.Bl).Adj z u' := H.isBl hzu'
              (fun er => ha02.symm (H.R1A oz ou' hzu' er ha2Rz ha0Ru')) hng_zu'
            have eb_u'v2 : (c H.Bl).Adj u' v2 := H.isBl hv2u'.symm
              (fun er => ha01 (H.R1A ou' ov2 hv2u'.symm er ha0Ru' ha1Rv2)) hng_u'v2
            obtain ⟨bu', hbu'⟩ := (mem_filter.1 hu'B).2
            have hb0Bu' : b0 ∈ H.BB u' := (H.F2B ou' ov2 hv2u'.symm eb_u'v2 hbu' hb0Bv2) ▸ hbu'
            exact H.cyc H.Bl
              (L1F.nd5 (H.neOB ou' hb0B).symm (H.neOB oz hb0B).symm (H.neOB ou hb0B).symm (H.neOB ov2 hb0B).symm
                hzu'.symm eguu'.ne.symm hv2u'.symm hzu hzv2 hv2u.symm)
              (mem_nb.1 hb0Bu').2.symm eb_zu'.symm eb_zu eb_uv2 (mem_nb.1 hb0Bv2).2
          · have hu'HB : u' ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hu', hu'B⟩)
            have ha0Bu' : a0 ∈ H.BA u' := mem_nb.2 ⟨ha0A, H.isBl (H.neOA ou' ha0A)
              (fun er => H.HB_RA_le1 huHB hu'HB eguu'.ne ⟨a0, ha0Ru⟩ ⟨a0, mem_nb.2 ⟨ha0A, er⟩⟩)
              (fun eg' => ha0Gu' (mem_nb.2 ⟨ha0A, eg'⟩))⟩
            have hb0Ru' : b0 ∈ H.RB u' := H.mem_RB_of_not_UB ou' hb0B hb0_notGu' hu'B
            have eb_zu' : (c H.Bl).Adj z u' := H.isBl hzu'
              (fun er => hb02.symm (H.R1B oz ou' hzu' er hb2Rz hb0Ru')) hng_zu'
            exact H.cyc H.Bl
              (L1F.nd5 (H.neAB ha0A hb0B) (H.neOA ov2 ha0A).symm (H.neOA oz ha0A).symm (H.neOA ou' ha0A).symm
                (H.neOB ov2 hb0B).symm (H.neOB oz hb0B).symm (H.neOB ou' hb0B).symm hzv2.symm hv2u' hzu')
              (H.bAB a0 ha0A b0 hb0B) (mem_nb.1 hb0Bv2).2.symm eb_zv2.symm eb_zu' (mem_nb.1 ha0Bu').2
        · have ha2Bz : a2 ∈ H.BA z := mem_nb.2 ⟨ha2A, H.isBl (H.neOA oz ha2A)
            (fun er => ha2Rz (mem_nb.2 ⟨ha2A, er⟩)) (fun eg' => ha2Gz (mem_nb.2 ⟨ha2A, eg'⟩))⟩
          exact H.cyc H.Bl
            (L1F.nd5 (H.neAB ha2A hb0B) (H.neOA ov2 ha2A).symm (H.neOA ou ha2A).symm (H.neOA oz ha2A).symm
              (H.neOB ov2 hb0B).symm (H.neOB ou hb0B).symm (H.neOB oz hb0B).symm hv2u hzv2.symm hzu.symm)
            (H.bAB a2 ha2A b0 hb0B) (mem_nb.1 hb0Bv2).2.symm eb_uv2.symm eb_zu.symm (mem_nb.1 ha2Bz).2
    ·
      have hb0Rv2 : b0 ∈ H.RB v2 := H.mem_RB_of_not_UB ov2 hb0B hb0Gv2 hv2B'
      have hkill_a0B : ∀ w w', w ∈ H.GA' → w' ∈ H.GA' → (c H.G).Adj w w' → w ∉ H.UB →
          a0 ∈ H.BA w → b0 ∈ H.RB w → b1 ∈ H.RB w → a1 ∈ H.GA w → a2 ∈ H.GA w →
          a0 ∉ H.GA w' → b0 ∉ H.GB w' → b1 ∉ H.GB w' →
          z ≠ w → z ≠ w' → v2 ≠ w → v2 ≠ w' →
          ¬ (c H.G).Adj z w → ¬ (c H.G).Adj z w' → ¬ (c H.G).Adj w v2 → ¬ (c H.G).Adj w' v2 → False := by
        intro w w' hw hw' egww' hw_notB ha0Bw hb0Rw hb1Rw ha1Gw ha2Gw ha0Gw' hb0_notGw' hb1_notGw'
          hzw hzw' hv2w hv2w' hng_zw hng_zw' hng_wv2 hng_w'v2
        have ow := H.GA2_O (mem_sdiff.1 hw).1; have ow' := H.GA2_O (mem_sdiff.1 hw').1
        have hwHB : w ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hw, hw_notB⟩)
        have eb_wv2 : (c H.Bl).Adj w v2 := H.isBl hv2w.symm
          (fun er => hb10 (H.R1B ow ov2 hv2w.symm er hb1Rw hb0Rv2)) hng_wv2
        have ha1Rv2 : a1 ∈ H.RA v2 := mem_nb.2 ⟨ha1A, H.isR (H.neOA ov2 ha1A)
          (fun eb => ha01 (H.F2A ow ov2 hv2w.symm eb_wv2 ha0Bw (mem_nb.2 ⟨ha1A, eb⟩)))
          (fun eg' => ha1_notGv2 (mem_nb.2 ⟨ha1A, eg'⟩))⟩
        have ha2Rz : a2 ∈ H.RA z := by
          by_contra hnr
          have ha2Bz : a2 ∈ H.BA z := mem_nb.2 ⟨ha2A, H.isBl (H.neOA oz ha2A)
            (fun er => hnr (mem_nb.2 ⟨ha2A, er⟩)) (fun eg' => ha2Gz (mem_nb.2 ⟨ha2A, eg'⟩))⟩
          have hz_notB : z ∉ H.UB := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_filter.2 ⟨oz, ⟨a2, ha2Bz⟩⟩)) h
          have hb2Rz : b2 ∈ H.RB z := H.mem_RB_of_not_UB oz hb2B hb2Gz hz_notB
          have eb_zw : (c H.Bl).Adj z w := H.isBl hzw
            (fun er => hb02.symm (H.R1B oz ow hzw er hb2Rz hb0Rw)) hng_zw
          exact ha02.symm (H.F2A oz ow hzw eb_zw ha2Bz ha0Bw)
        have eb_zv2 : (c H.Bl).Adj z v2 := H.isBl hzv2
          (fun er => ha12.symm (H.R1A oz ov2 hzv2 er ha2Rz ha1Rv2)) hng_zv2
        by_cases hw'B : w' ∈ H.UB
        · have hw'_notA : w' ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hw'B
          have ha0Rw' : a0 ∈ H.RA w' := H.mem_RA_of_not_UA ow' ha0A ha0Gw' hw'_notA
          have eb_zw' : (c H.Bl).Adj z w' := H.isBl hzw'
            (fun er => ha02.symm (H.R1A oz ow' hzw' er ha2Rz ha0Rw')) hng_zw'
          obtain ⟨bw', hbw'⟩ := (mem_filter.1 hw'B).2; have hbw'B := (mem_nb.1 hbw').1
          have hr_zw : (c H.R).Adj z w := H.isR hzw (fun eb_zw =>
            H.cyc H.Bl
              (L1F.nd5 (H.neAB ha0A hbw'B) (H.neOA ow' ha0A).symm (H.neOA oz ha0A).symm (H.neOA ow ha0A).symm
                (H.neOB ow' hbw'B).symm (H.neOB oz hbw'B).symm (H.neOB ow hbw'B).symm hzw'.symm egww'.ne.symm hzw)
              (H.bAB a0 ha0A bw' hbw'B) (mem_nb.1 hbw').2.symm eb_zw'.symm eb_zw (mem_nb.1 ha0Bw).2) hng_zw
          have hb2Bz : b2 ∈ H.BB z := mem_nb.2 ⟨hb2B, H.isBl (H.neOB oz hb2B)
            (fun er => hb02.symm (H.R1B oz ow hzw hr_zw (mem_nb.2 ⟨hb2B, er⟩) hb0Rw))
            (fun eg' => hb2Gz (mem_nb.2 ⟨hb2B, eg'⟩))⟩
          have hb0Rw' : b0 ∈ H.RB w' := mem_nb.2 ⟨hb0B, H.isR (H.neOB ow' hb0B)
            (fun eb => hb02.symm (H.F2B oz ow' hzw' eb_zw' hb2Bz (mem_nb.2 ⟨hb0B, eb⟩)))
            (fun eg' => hb0_notGw' (mem_nb.2 ⟨hb0B, eg'⟩))⟩
          exact ha01 (H.R2_cross ow' ov2 hv2w'.symm ha0Rw' ha1Rv2 hb0Rw' hb0Rv2)
        · have hb0Rw' : b0 ∈ H.RB w' := H.mem_RB_of_not_UB ow' hb0B hb0_notGw' hw'B
          have hb1Rw' : b1 ∈ H.RB w' := H.mem_RB_of_not_UB ow' hb1B hb1_notGw' hw'B
          have eb_w'v2 : (c H.Bl).Adj w' v2 := H.isBl hv2w'.symm
            (fun er => hb10 (H.R1B ow' ov2 hv2w'.symm er hb1Rw' hb0Rv2)) hng_w'v2
          have ha0Bw' : a0 ∈ H.BA w' := mem_nb.2 ⟨ha0A, H.isBl (H.neOA ow' ha0A)
            (fun er => ha01 (H.R2_cross ow' ov2 hv2w'.symm (mem_nb.2 ⟨ha0A, er⟩) ha1Rv2 hb0Rw' hb0Rv2))
            (fun eg' => ha0Gw' (mem_nb.2 ⟨ha0A, eg'⟩))⟩
          have hz_notB : z ∉ H.UB := fun hzB => by
            obtain ⟨bz, hbz⟩ := (mem_filter.1 hzB).2; have hbzB := (mem_nb.1 hbz).1
            exact H.cyc H.Bl
              (L1F.nd5 (H.neAB ha0A hbzB) (H.neOA oz ha0A).symm (H.neOA ov2 ha0A).symm (H.neOA ow ha0A).symm
                (H.neOB oz hbzB).symm (H.neOB ov2 hbzB).symm (H.neOB ow hbzB).symm hzv2 hzw hv2w)
              (H.bAB a0 ha0A bz hbzB) (mem_nb.1 hbz).2.symm eb_zv2 eb_wv2.symm (mem_nb.1 ha0Bw).2
          have hb2Rz : b2 ∈ H.RB z := H.mem_RB_of_not_UB oz hb2B hb2Gz hz_notB
          have eb_zw : (c H.Bl).Adj z w := H.isBl hzw
            (fun er => hb02.symm (H.R1B oz ow hzw er hb2Rz hb0Rw)) hng_zw
          have eb_zw' : (c H.Bl).Adj z w' := H.isBl hzw'
            (fun er => hb02.symm (H.R1B oz ow' hzw' er hb2Rz hb0Rw')) hng_zw'
          have ha2_notBv2 : a2 ∉ H.BA v2 := fun h => ha02 (H.F2A ow ov2 hv2w.symm eb_wv2 ha0Bw h)
          by_cases ha2Rv2 : a2 ∈ H.RA v2
          · exact hb02.symm (H.cross_red_C5 oz ov2 hzv2 ha2Rz ha2Rv2 hb2Rz hb0Rv2)
          · have ha2Gv2 : a2 ∈ H.GA v2 := mem_nb.2 ⟨ha2A, H.isG (H.neOA ov2 ha2A)
              (fun er => ha2Rv2 (mem_nb.2 ⟨ha2A, er⟩)) (fun eb => ha2_notBv2 (mem_nb.2 ⟨ha2A, eb⟩))⟩
            have hb2Gw : b2 ∈ H.GB w := mem_nb.2 ⟨hb2B, H.isG (H.neOB ow hb2B)
              (fun er => by
                have hR2 := (H.R2B ow ow' egww'.ne (mem_filter.1 hwHB).2
                  (mem_filter.1 (H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hw', hw'B⟩))).2).2
                have h3 : 3 ≤ (H.RB w).card := by
                  have := card_le_card (show ({b0, b1, b2} : Finset _) ⊆ H.RB w from fun v hv => by
                    rcases mem_insert.1 hv with rfl | hv; exact hb0Rw
                    rcases mem_insert.1 hv with rfl | hv; exact hb1Rw; rw [mem_singleton.1 hv]; exact mem_nb.2 ⟨hb2B, er⟩)
                  rw [card_insert_of_notMem (by simp [hb10.symm, hb02]), card_pair hb12] at this; exact this
                omega)
              (fun eb => hw_notB (mem_filter.2 ⟨ow, ⟨b2, mem_nb.2 ⟨hb2B, eb⟩⟩⟩))⟩
            have ha2Gw' : a2 ∈ H.GA w' := by
              have hge := H.gEdge_GA (mem_sdiff.1 hw).1 (mem_sdiff.1 hw').1 hzA egww'.ne hzw.symm hzw'.symm egww'
              exact hge.2.1 ▸ ha2Gw
            exact H.cyc H.G
              (L1F.nd5 (H.neOA ow' ha2A).symm (H.neOA ow ha2A).symm (H.neAB ha2A hb2B) (H.neOA ov2 ha2A).symm
                egww'.ne.symm (H.neOB ow' hb2B) hv2w'.symm (H.neOB ow hb2B) hv2w.symm (H.neOB ov2 hb2B).symm)
              (mem_nb.1 ha2Gw').2.symm egww'.symm (mem_nb.1 hb2Gw).2 (mem_nb.1 hb2Gv2).2.symm (mem_nb.1 ha2Gv2).2
      by_cases ha0Bu : a0 ∈ H.BA u
      · exact hkill_a0B u u' hu hu' eguu' hu_notB ha0Bu hb0Ru hb1Ru ha1Gu ha2Gu ha0Gu' hb0_notGu' hb1_notGu'
          hzu hzu' hv2u hv2u' hng_zu hng_zu' hng_uv2 hng_u'v2
      · have ha0Ru : a0 ∈ H.RA u := mem_nb.2 ⟨ha0A, H.isR (H.neOA ou ha0A)
          (fun eb => ha0Bu (mem_nb.2 ⟨ha0A, eb⟩)) (fun eg' => ha0Gu (mem_nb.2 ⟨ha0A, eg'⟩))⟩
        have ha0Bv2 : a0 ∈ H.BA v2 := mem_nb.2 ⟨ha0A, H.isBl (H.neOA ov2 ha0A)
          (fun er => hb10 (H.cross_red_C5 ou ov2 hv2u.symm ha0Ru (mem_nb.2 ⟨ha0A, er⟩) hb1Ru hb0Rv2))
          (fun eg' => ha0_notGv2 (mem_nb.2 ⟨ha0A, eg'⟩))⟩
        have ha1Bv2 : a1 ∈ H.BA v2 := mem_nb.2 ⟨ha1A, H.isBl (H.neOA ov2 ha1A)
          (fun er => ha01 (H.R2_cross ou ov2 hv2u.symm ha0Ru (mem_nb.2 ⟨ha1A, er⟩) hb0Ru hb0Rv2))
          (fun eg' => ha1_notGv2 (mem_nb.2 ⟨ha1A, eg'⟩))⟩
        by_cases hu'B : u' ∈ H.UB
        · have hu'_notA : u' ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hu'B
          have ha0Ru' : a0 ∈ H.RA u' := H.mem_RA_of_not_UA ou' ha0A ha0Gu' hu'_notA
          have eb_u'v2 : (c H.Bl).Adj u' v2 := H.isBl hv2u'.symm
            (fun er => H.cyc H.R
              (L1F.nd5 (H.neOA ou' ha0A).symm (H.neOA ov2 ha0A).symm (H.neAB ha0A hb0B) (H.neOA ou ha0A).symm
                hv2u'.symm (H.neOB ou' hb0B) eguu'.ne.symm (H.neOB ov2 hb0B) hv2u (H.neOB ou hb0B).symm)
              (mem_nb.1 ha0Ru').2.symm er (mem_nb.1 hb0Rv2).2 (mem_nb.1 hb0Ru).2.symm (mem_nb.1 ha0Ru).2) hng_u'v2
          by_cases ha2Rz : a2 ∈ H.RA z
          · have eb_zu' : (c H.Bl).Adj z u' := H.isBl hzu'
              (fun er => ha02.symm (H.R1A oz ou' hzu' er ha2Rz ha0Ru')) hng_zu'
            obtain ⟨bu', hbu'⟩ := (mem_filter.1 hu'B).2; have hbu'B := (mem_nb.1 hbu').1
            have hr_zv2 : (c H.R).Adj z v2 := H.isR hzv2 (fun eb_zv2 =>
              H.cyc H.Bl
                (L1F.nd5 (H.neAB ha1A hbu'B) (H.neOA ou' ha1A).symm (H.neOA oz ha1A).symm (H.neOA ov2 ha1A).symm
                  (H.neOB ou' hbu'B).symm (H.neOB oz hbu'B).symm (H.neOB ov2 hbu'B).symm hzu'.symm hv2u'.symm hzv2)
                (H.bAB a1 ha1A bu' hbu'B) (mem_nb.1 hbu').2.symm eb_zu'.symm eb_zv2 (mem_nb.1 ha1Bv2).2) hng_zv2
            have hb2Bz : b2 ∈ H.BB z := mem_nb.2 ⟨hb2B, H.isBl (H.neOB oz hb2B)
              (fun er => hb02.symm (H.R1B oz ov2 hzv2 hr_zv2 (mem_nb.2 ⟨hb2B, er⟩) hb0Rv2))
              (fun eg' => hb2Gz (mem_nb.2 ⟨hb2B, eg'⟩))⟩
            have hb0Ru' : b0 ∈ H.RB u' := mem_nb.2 ⟨hb0B, H.isR (H.neOB ou' hb0B)
              (fun eb => hb02.symm (H.F2B oz ou' hzu' eb_zu' hb2Bz (mem_nb.2 ⟨hb0B, eb⟩)))
              (fun eg' => hb0_notGu' (mem_nb.2 ⟨hb0B, eg'⟩))⟩
            have hb1Ru' : b1 ∈ H.RB u' := mem_nb.2 ⟨hb1B, H.isR (H.neOB ou' hb1B)
              (fun eb => hb12.symm (H.F2B oz ou' hzu' eb_zu' hb2Bz (mem_nb.2 ⟨hb1B, eb⟩)))
              (fun eg' => hb1_notGu' (mem_nb.2 ⟨hb1B, eg'⟩))⟩
            have hu'HB : u' ∈ H.HB := mem_filter.2 ⟨ou', by
              have := card_le_card (show ({b0, b1} : Finset _) ⊆ H.RB u' from fun v hv => by
                rcases mem_insert.1 hv with rfl | hv; exact hb0Ru'; rw [mem_singleton.1 hv]; exact hb1Ru')
              rw [card_pair hb10.symm] at this; exact this⟩
            exact H.HB_RA_le1 huHB hu'HB eguu'.ne ⟨a0, ha0Ru⟩ ⟨a0, ha0Ru'⟩
          · have ha2Bz : a2 ∈ H.BA z := mem_nb.2 ⟨ha2A, H.isBl (H.neOA oz ha2A)
              (fun er => ha2Rz (mem_nb.2 ⟨ha2A, er⟩)) (fun eg' => ha2Gz (mem_nb.2 ⟨ha2A, eg'⟩))⟩
            have hz_notB : z ∉ H.UB := fun h => (Finset.disjoint_left.1 H.disj_UA_UB (mem_filter.2 ⟨oz, ⟨a2, ha2Bz⟩⟩)) h
            have hb2Rz : b2 ∈ H.RB z := H.mem_RB_of_not_UB oz hb2B hb2Gz hz_notB
            have eb_zv2 : (c H.Bl).Adj z v2 := H.isBl hzv2
              (fun er => hb02.symm (H.R1B oz ov2 hzv2 er hb2Rz hb0Rv2)) hng_zv2
            exact ha12.symm (H.F2A oz ov2 hzv2 eb_zv2 ha2Bz ha1Bv2)
        · have hu'HB : u' ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hu', hu'B⟩)
          have ha0Bu' : a0 ∈ H.BA u' := mem_nb.2 ⟨ha0A, H.isBl (H.neOA ou' ha0A)
            (fun er => H.HB_RA_le1 huHB hu'HB eguu'.ne ⟨a0, ha0Ru⟩ ⟨a0, mem_nb.2 ⟨ha0A, er⟩⟩)
            (fun eg' => ha0Gu' (mem_nb.2 ⟨ha0A, eg'⟩))⟩
          have hb0Ru' : b0 ∈ H.RB u' := H.mem_RB_of_not_UB ou' hb0B hb0_notGu' hu'B
          have hb1Ru' : b1 ∈ H.RB u' := H.mem_RB_of_not_UB ou' hb1B hb1_notGu' hu'B
          exact hkill_a0B u' u hu' hu eguu'.symm hu'B ha0Bu' hb0Ru' hb1Ru' ha1Gu' ha2Gu' ha0Gu hb0_notGu hb1_notGu
            hzu' hzu hv2u' hv2u hng_zu' hng_zu hng_u'v2 hng_uv2

theorem L_II2a_base {z u x1 x2 : Fin 17}
    (hz : z ∈ H.G2) (hu : u ∈ H.GA') (hx1 : x1 ∈ H.GA') (hx2 : x2 ∈ H.GA')
    (eg : (c H.G).Adj z u) (hx1u : x1 ≠ u) (hx2u : x2 ≠ u) (hx12 : x1 ≠ x2)
    (hng12 : ¬ (c H.G).Adj x1 x2) :
    x1 ∈ H.UB ∧ x2 ∈ H.UB ∧ z ∉ H.UB ∧ u ∉ H.UB ∧ (c H.R).Adj x1 x2 ∧ H.GA x1 = H.GA x2 := by
  have hzA := (mem_inter.1 hz).1; have hzB2 := (mem_inter.1 hz).2
  have huA := (mem_sdiff.1 hu).1; have hx1A := (mem_sdiff.1 hx1).1; have hx2A := (mem_sdiff.1 hx2).1
  have oz := H.GA2_O hzA; have ou := H.GA2_O huA; have ox1 := H.GA2_O hx1A; have ox2 := H.GA2_O hx2A
  have hzu : z ≠ u := eg.ne
  have hzx1 : z ≠ x1 := fun h => (mem_sdiff.1 hx1).2 (h ▸ hzB2)
  have hzx2 : z ≠ x2 := fun h => (mem_sdiff.1 hx2).2 (h ▸ hzB2)
  have hng_zx1 : ¬ (c H.G).Adj z x1 := fun e => hx1u (H.GA2_deg_le1 hzA huA hx1A eg e).symm
  have hng_zx2 : ¬ (c H.G).Adj z x2 := fun e => hx2u (H.GA2_deg_le1 hzA huA hx2A eg e).symm
  have hng_ux1 : ¬ (c H.G).Adj u x1 := fun e => hzx1 (H.GA2_deg_le1 huA hzA hx1A eg.symm e)
  have hng_ux2 : ¬ (c H.G).Adj u x2 := fun e => hzx2 (H.GA2_deg_le1 huA hzA hx2A eg.symm e)
  have hge1 := H.gEdge_GA hzA huA hx1A hzu hzx1 hx1u.symm eg
  have hge2 := H.gEdge_GA hzA huA hx2A hzu hzx2 hx2u.symm eg
  obtain ⟨a2, ha2A, ha2Gz, hGAz⟩ := H.GA_eq_erase hge1.1
  have hGAu : H.GA u = H.A.erase a2 := hge1.2.1.symm.trans hGAz
  have ha2Gu : a2 ∉ H.GA u := by rw [hGAu]; exact notMem_erase _ _
  obtain ⟨ax1, hax1A, hax1Gx1, hGAx1⟩ := H.GA_eq_erase hge1.2.2.1
  obtain ⟨ax2, hax2A, hax2Gx2, hGAx2⟩ := H.GA_eq_erase hge2.2.2.1
  have hax1_ne2 : ax1 ≠ a2 := fun h => hge1.2.2.2 (by rw [hGAx1, hGAz, h])
  have hax2_ne2 : ax2 ≠ a2 := fun h => hge2.2.2.2 (by rw [hGAx2, hGAz, h])
  have hnuc1 := H.nuclear_GA hzA huA hx1A hzu hzx1 hx1u.symm eg
  have hnuc2 := H.nuclear_GA hzA huA hx2A hzu hzx2 hx2u.symm eg
  have hu_UB_of_notUB : ∀ w, w ∈ H.GA' → w ≠ u → Disjoint (H.GB u) (H.GB w) → w ∉ H.UB → u ∈ H.UB := by
    intro w hw hwu hdisj hw_notB
    by_contra hu_notB
    have huHB : u ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hu, hu_notB⟩)
    have hwHB : w ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hw, hw_notB⟩)
    have ow := H.GA2_O (mem_sdiff.1 hw).1
    have hR2 := H.R2B ou ow hwu.symm (mem_filter.1 huHB).2 (mem_filter.1 hwHB).2
    have hlt : (H.RB u).card < H.B.card := by rw [hR2.2, H.cB]; omega
    obtain ⟨b, hb⟩ := card_pos.1 (show 0 < (H.B \ H.RB u).card by
      have hsub : H.RB u ⊆ H.B := nb_sub c H.R u H.B
      rw [card_sdiff, inter_eq_left.2 hsub]; omega)
    rw [mem_sdiff] at hb
    have hbGu : b ∈ H.GB u := mem_nb.2 ⟨hb.1, H.isG (H.neOB ou hb.1)
      (fun er => hb.2 (mem_nb.2 ⟨hb.1, er⟩)) (fun eb => hu_notB (mem_filter.2 ⟨ou, ⟨b, mem_nb.2 ⟨hb.1, eb⟩⟩⟩))⟩
    have hbGw : b ∈ H.GB w := mem_nb.2 ⟨hb.1, H.isG (H.neOB ow hb.1)
      (fun er => hb.2 (hR2.1 ▸ mem_nb.2 ⟨hb.1, er⟩)) (fun eb => hw_notB (mem_filter.2 ⟨ow, ⟨b, mem_nb.2 ⟨hb.1, eb⟩⟩⟩))⟩
    exact (Finset.disjoint_left.1 hdisj hbGu) hbGw
  have hnot_both_notUB : ¬ (x1 ∉ H.UB ∧ x2 ∉ H.UB) := fun ⟨h1, h2⟩ => by
    have huB : u ∈ H.UB := hu_UB_of_notUB x1 hx1 hx1u hnuc1.2 h1
    have hu_notA : u ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) huB
    have ha2Ru : a2 ∈ H.RA u := H.mem_RA_of_not_UA ou ha2A ha2Gu hu_notA
    have hx1HB : x1 ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hx1, h1⟩)
    have hx2HB : x2 ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hx2, h2⟩)
    have hR2 := H.R2B ox1 ox2 hx12 (mem_filter.1 hx1HB).2 (mem_filter.1 hx2HB).2
    obtain ⟨b0, hb0Rx1⟩ := card_pos.1 (by omega : 0 < (H.RB x1).card)
    have : 0 < ((H.RB x1).erase b0).card := by
      have := pred_card_le_card_erase (s := H.RB x1) (a := b0); omega
    obtain ⟨b1, hb1⟩ := card_pos.1 this; rw [mem_erase] at hb1
    have hb0Rx2 : b0 ∈ H.RB x2 := hR2.1 ▸ hb0Rx1
    have hb1Rx2 : b1 ∈ H.RB x2 := hR2.1 ▸ hb1.2
    have eb_12 : (c H.Bl).Adj x1 x2 := H.isBl hx12
      (fun er => hb1.1.symm (H.R1B ox1 ox2 hx12 er hb0Rx1 hb1Rx2)) hng12
    obtain ⟨bu, hbuBu⟩ := (mem_filter.1 huB).2; have hbuB := (mem_nb.1 hbuBu).1
    have hkill_one : ∀ w w' aw aw', w ∈ H.GA' → w' ∈ H.GA' → w ≠ w' → w ≠ u → w' ≠ u →
        (c H.Bl).Adj w w' → aw ∈ H.A → aw ≠ a2 → aw ∈ H.BA w →
        aw' ∈ H.A → aw' ≠ a2 → aw' ∉ H.GA w' →
        b0 ∈ H.RB w → b1 ∈ H.RB w → b0 ∈ H.RB w' → b1 ∈ H.RB w' →
        ¬ (c H.G).Adj u w → ¬ (c H.G).Adj u w' → False := by
      intro w w' aw aw' hw hw' hww' hwu hw'u eb_ww' hawA haw2 hawBw haw'A haw'2 haw'Gw'
        hb0Rw hb1Rw hb0Rw' hb1Rw' hng_uw hng_uw'
      have ow := H.GA2_O (mem_sdiff.1 hw).1; have ow' := H.GA2_O (mem_sdiff.1 hw').1
      have hr_uw' : (c H.R).Adj u w' := H.isR hw'u.symm (fun eb_uw' =>
        H.cyc H.Bl
          (L1F.nd5 (H.neAB hawA hbuB) (H.neOA ou hawA).symm (H.neOA ow' hawA).symm (H.neOA ow hawA).symm
            (H.neOB ou hbuB).symm (H.neOB ow' hbuB).symm (H.neOB ow hbuB).symm hw'u.symm hwu.symm hww'.symm)
          (H.bAB aw hawA bu hbuB) (mem_nb.1 hbuBu).2.symm eb_uw' eb_ww'.symm (mem_nb.1 hawBw).2) hng_uw'
      have haw'Bw' : aw' ∈ H.BA w' := mem_nb.2 ⟨haw'A, H.isBl (H.neOA ow' haw'A)
        (fun er => haw'2.symm (H.R1A ou ow' hw'u.symm hr_uw' ha2Ru (mem_nb.2 ⟨haw'A, er⟩)))
        (fun eg' => haw'Gw' (mem_nb.2 ⟨haw'A, eg'⟩))⟩
      have eb_uw : (c H.Bl).Adj u w := H.isBl hwu.symm
        (fun er => hb1.1.symm (H.REB ow' ou ow hw'u hwu.symm hww'.symm hr_uw'.symm er hb0Rw' hb1Rw)) hng_uw
      exact H.cyc H.Bl
        (L1F.nd5 (H.neAB haw'A hbuB) (H.neOA ou haw'A).symm (H.neOA ow haw'A).symm (H.neOA ow' haw'A).symm
          (H.neOB ou hbuB).symm (H.neOB ow hbuB).symm (H.neOB ow' hbuB).symm hwu.symm hw'u.symm hww')
        (H.bAB aw' haw'A bu hbuB) (mem_nb.1 hbuBu).2.symm eb_uw eb_ww' (mem_nb.1 haw'Bw').2
    by_cases h0 : ax1 ∈ H.BA x1
    · exact hkill_one x1 x2 ax1 ax2 hx1 hx2 hx12 hx1u hx2u eb_12 hax1A hax1_ne2 h0 hax2A hax2_ne2 hax2Gx2
        hb0Rx1 hb1.2 hb0Rx2 hb1Rx2 hng_ux1 hng_ux2
    · have hax1Rx1 : ax1 ∈ H.RA x1 := mem_nb.2 ⟨hax1A, H.isR (H.neOA ox1 hax1A)
        (fun eb => h0 (mem_nb.2 ⟨hax1A, eb⟩)) (fun eg' => hax1Gx1 (mem_nb.2 ⟨hax1A, eg'⟩))⟩
      have hax2Bx2 : ax2 ∈ H.BA x2 := mem_nb.2 ⟨hax2A, H.isBl (H.neOA ox2 hax2A)
        (fun er => H.HB_RA_le1 hx1HB hx2HB hx12 ⟨ax1, hax1Rx1⟩ ⟨ax2, mem_nb.2 ⟨hax2A, er⟩⟩)
        (fun eg' => hax2Gx2 (mem_nb.2 ⟨hax2A, eg'⟩))⟩
      exact hkill_one x2 x1 ax2 ax1 hx2 hx1 hx12.symm hx2u hx1u eb_12.symm hax2A hax2_ne2 hax2Bx2 hax1A hax1_ne2 hax1Gx1
        hb0Rx2 hb1Rx2 hb0Rx1 hb1.2 hng_ux2 hng_ux1
  have hnot_mixed : ∀ w1 w2 aw1 aw2, w1 ∈ H.GA' → w2 ∈ H.GA' → w1 ≠ u → w2 ≠ u → w1 ≠ w2 →
      ¬ (c H.G).Adj w1 w2 → ¬ (c H.G).Adj z w1 → ¬ (c H.G).Adj z w2 →
      ¬ (c H.G).Adj u w1 → ¬ (c H.G).Adj u w2 →
      Disjoint (H.GB z) (H.GB w1) → Disjoint (H.GB u) (H.GB w1) →
      Disjoint (H.GB z) (H.GB w2) → Disjoint (H.GB u) (H.GB w2) →
      aw1 ∈ H.A → aw1 ≠ a2 → aw1 ∉ H.GA w1 → aw2 ∈ H.A → aw2 ≠ a2 → aw2 ∉ H.GA w2 →
      w1 ∉ H.UB → w2 ∈ H.UB → False := by
    intro w1 w2 aw1 aw2 hw1 hw2 hw1u hw2u hw12 hng_12 hng_z1 hng_z2 hng_u1 hng_u2
      hd_z1 hd_u1 hd_z2 hd_u2 haw1A haw12 haw1G haw2A haw22 haw2G hw1_notB hw2B
    have ow1 := H.GA2_O (mem_sdiff.1 hw1).1; have ow2 := H.GA2_O (mem_sdiff.1 hw2).1
    have hzw1 : z ≠ w1 := fun h => (mem_sdiff.1 hw1).2 (h ▸ hzB2)
    have hzw2 : z ≠ w2 := fun h => (mem_sdiff.1 hw2).2 (h ▸ hzB2)
    have hz_notB : z ∉ H.UB := H.G2_edge_GA'_not_UB hz hu hw2 eg hw2u hw2B
    have huB : u ∈ H.UB := hu_UB_of_notUB w1 hw1 hw1u hd_u1 hw1_notB
    have hu_notA : u ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) huB
    have hw2_notA : w2 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hw2B
    have ha2Ru : a2 ∈ H.RA u := H.mem_RA_of_not_UA ou ha2A ha2Gu hu_notA
    have haw2Rw2 : aw2 ∈ H.RA w2 := H.mem_RA_of_not_UA ow2 haw2A haw2G hw2_notA
    have eb_uw2 : (c H.Bl).Adj u w2 := H.isBl hw2u.symm
      (fun er => haw22.symm (H.R1A ou ow2 hw2u.symm er ha2Ru haw2Rw2)) hng_u2
    obtain ⟨bs, hbsBu⟩ := (mem_filter.1 huB).2; have hbsB := (mem_nb.1 hbsBu).1
    obtain ⟨bw2, hbw2⟩ := (mem_filter.1 hw2B).2
    have hbsBw2 : bs ∈ H.BB w2 := (H.F2B ou ow2 hw2u.symm eb_uw2 hbsBu hbw2) ▸ hbw2
    have hBBu_sub : ∀ b ∈ H.BB u, b = bs := fun b hb => H.F2B ou ow2 hw2u.symm eb_uw2 hb hbsBw2
    have hBBw2_sub : ∀ b ∈ H.BB w2, b = bs := fun b hb => (H.F2B ou ow2 hw2u.symm eb_uw2 hbsBu hb).symm
    have hbr_ex : ∃ br ∈ H.GB z, br ≠ bs := by
      have h2 := (mem_filter.1 hzB2).2
      have : 0 < ((H.GB z).erase bs).card := by
        have := pred_card_le_card_erase (s := H.GB z) (a := bs); omega
      obtain ⟨br, hbr⟩ := card_pos.1 this
      exact ⟨br, (mem_erase.1 hbr).2, (mem_erase.1 hbr).1⟩
    obtain ⟨br, hbrGz, hbrs⟩ := hbr_ex; have hbrB := (mem_nb.1 hbrGz).1
    obtain ⟨bt, hbtB, hbts, hbtr⟩ := third3 H.cB (a := bs) (a' := br)
    have hbrRw2 : br ∈ H.RB w2 := mem_nb.2 ⟨hbrB, H.isR (H.neOB ow2 hbrB)
      (fun eb => hbrs (hBBw2_sub br (mem_nb.2 ⟨hbrB, eb⟩)))
      (fun eg' => (Finset.disjoint_left.1 hd_z2 hbrGz) (mem_nb.2 ⟨hbrB, eg'⟩))⟩
    have hbrRw1 : br ∈ H.RB w1 := H.mem_RB_of_not_UB ow1 hbrB
      (fun eg' => (Finset.disjoint_left.1 hd_z1 hbrGz) eg') hw1_notB
    have hbr_notRu : br ∉ H.RB u := fun h => haw22.symm (H.R2_cross ou ow2 hw2u.symm ha2Ru haw2Rw2 h hbrRw2)
    have hbrGu : br ∈ H.GB u := mem_nb.2 ⟨hbrB, H.isG (H.neOB ou hbrB)
      (fun er => hbr_notRu (mem_nb.2 ⟨hbrB, er⟩))
      (fun eb => hbrs (hBBu_sub br (mem_nb.2 ⟨hbrB, eb⟩)))⟩
    have hbtRu : bt ∈ H.RB u := mem_nb.2 ⟨hbtB, H.isR (H.neOB ou hbtB)
      (fun eb => hbts (hBBu_sub bt (mem_nb.2 ⟨hbtB, eb⟩)))
      (fun eg' => by
        have hc2 : 2 ≤ (H.GB u).card := by
          have := card_le_card (show ({br, bt} : Finset _) ⊆ H.GB u from fun v hv => by
            rcases mem_insert.1 hv with rfl | hv; exact hbrGu; rw [mem_singleton.1 hv]; exact mem_nb.2 ⟨hbtB, eg'⟩)
          rw [card_pair hbtr.symm] at this; exact this
        exact (mem_sdiff.1 hu).2 (mem_filter.2 ⟨ou, hc2⟩))⟩
    have hw1HB : w1 ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hw1, hw1_notB⟩)
    have eb_12 : (c H.Bl).Adj w1 w2 := H.isBl hw12 (fun er => by
      have h2 := (mem_filter.1 hw1HB).2
      have : 0 < ((H.RB w1).erase br).card := by
        have := pred_card_le_card_erase (s := H.RB w1) (a := br); omega
      obtain ⟨b', hb'⟩ := card_pos.1 this; rw [mem_erase] at hb'
      exact hb'.1 (H.R1B ow1 ow2 hw12 er hb'.2 hbrRw2)) hng_12
    have eb_uw1 : (c H.Bl).Adj u w1 := H.isBl hw1u.symm (fun er => by
      have h2 := (mem_filter.1 hw1HB).2
      have : 0 < ((H.RB w1).erase bt).card := by
        have := pred_card_le_card_erase (s := H.RB w1) (a := bt); omega
      obtain ⟨b', hb'⟩ := card_pos.1 this; rw [mem_erase] at hb'
      exact hb'.1.symm (H.R1B ou ow1 hw1u.symm er hbtRu hb'.2)) hng_u1
    by_cases haw1B : aw1 ∈ H.BA w1
    ·
      exact H.cyc H.Bl
        (L1F.nd5 (H.neAB haw1A hbsB) (H.neOA ou haw1A).symm (H.neOA ow2 haw1A).symm (H.neOA ow1 haw1A).symm
          (H.neOB ou hbsB).symm (H.neOB ow2 hbsB).symm (H.neOB ow1 hbsB).symm hw2u.symm hw1u.symm hw12.symm)
        (H.bAB aw1 haw1A bs hbsB) (mem_nb.1 hbsBu).2.symm eb_uw2 eb_12.symm (mem_nb.1 haw1B).2
    · have haw1Rw1 : aw1 ∈ H.RA w1 := mem_nb.2 ⟨haw1A, H.isR (H.neOA ow1 haw1A)
        (fun eb => haw1B (mem_nb.2 ⟨haw1A, eb⟩)) (fun eg' => haw1G (mem_nb.2 ⟨haw1A, eg'⟩))⟩
      have hbtGw1 : bt ∈ H.GB w1 := mem_nb.2 ⟨hbtB, H.isG (H.neOB ow1 hbtB)
        (fun er => haw12 (H.R2_cross ow1 ou hw1u haw1Rw1 ha2Ru (mem_nb.2 ⟨hbtB, er⟩) hbtRu))
        (fun eb => hw1_notB (mem_filter.2 ⟨ow1, ⟨bt, mem_nb.2 ⟨hbtB, eb⟩⟩⟩))⟩
      have hbtRz : bt ∈ H.RB z := H.mem_RB_of_not_UB oz hbtB
        (fun h => (Finset.disjoint_left.1 hd_z1 h) hbtGw1) hz_notB
      have eb_zw1 : (c H.Bl).Adj z w1 := H.isBl hzw1
        (fun er => hbtr (H.R1B oz ow1 hzw1 er hbtRz hbrRw1)) hng_z1
      have eb_zw2 : (c H.Bl).Adj z w2 := H.isBl hzw2
        (fun er => hbtr (H.R1B oz ow2 hzw2 er hbtRz hbrRw2)) hng_z2
      exact H.cyc H.Bl
        (L1F.nd5 (H.neOB ow2 hbsB).symm (H.neOB oz hbsB).symm (H.neOB ow1 hbsB).symm (H.neOB ou hbsB).symm
          hzw2.symm hw12.symm hw2u hzw1 hzu hw1u)
        (mem_nb.1 hbsBw2).2.symm eb_zw2.symm eb_zw1 eb_uw1.symm (mem_nb.1 hbsBu).2
  have hx1B : x1 ∈ H.UB := by
    by_contra h1
    by_cases h2 : x2 ∈ H.UB
    · exact hnot_mixed x1 x2 ax1 ax2 hx1 hx2 hx1u hx2u hx12 hng12 hng_zx1 hng_zx2 hng_ux1 hng_ux2
        hnuc1.1 hnuc1.2 hnuc2.1 hnuc2.2 hax1A hax1_ne2 hax1Gx1 hax2A hax2_ne2 hax2Gx2 h1 h2
    · exact hnot_both_notUB ⟨h1, h2⟩
  have hx2B : x2 ∈ H.UB := by
    by_contra h2
    exact hnot_mixed x2 x1 ax2 ax1 hx2 hx1 hx2u hx1u hx12.symm (fun e => hng12 e.symm)
      hng_zx2 hng_zx1 hng_ux2 hng_ux1 hnuc2.1 hnuc2.2 hnuc1.1 hnuc1.2
      hax2A hax2_ne2 hax2Gx2 hax1A hax1_ne2 hax1Gx1 h2 hx1B
  have hz_notB : z ∉ H.UB := H.G2_edge_GA'_not_UB hz hu hx1 eg hx1u hx1B
  have hx1_notA : x1 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hx1B
  have hx2_notA : x2 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hx2B
  have hax1Rx1 : ax1 ∈ H.RA x1 := H.mem_RA_of_not_UA ox1 hax1A hax1Gx1 hx1_notA
  have hax2Rx2 : ax2 ∈ H.RA x2 := H.mem_RA_of_not_UA ox2 hax2A hax2Gx2 hx2_notA
  have hr12 : (c H.R).Adj x1 x2 := H.isR hx12 (fun eb12 => by
    obtain ⟨bs, hbsBx1⟩ := (mem_filter.1 hx1B).2; have hbsB := (mem_nb.1 hbsBx1).1
    obtain ⟨bx2, hbx2⟩ := (mem_filter.1 hx2B).2
    have hbsBx2 : bs ∈ H.BB x2 := (H.F2B ox1 ox2 hx12 eb12 hbsBx1 hbx2) ▸ hbx2
    have hBBx1_sub : ∀ b ∈ H.BB x1, b = bs := fun b hb => H.F2B ox1 ox2 hx12 eb12 hb hbsBx2
    have hBBx2_sub : ∀ b ∈ H.BB x2, b = bs := fun b hb => (H.F2B ox1 ox2 hx12 eb12 hbsBx1 hb).symm
    have hbr_ex : ∃ br ∈ H.GB z, br ≠ bs := by
      have h2 := (mem_filter.1 hzB2).2
      have : 0 < ((H.GB z).erase bs).card := by
        have := pred_card_le_card_erase (s := H.GB z) (a := bs); omega
      obtain ⟨br, hbr⟩ := card_pos.1 this
      exact ⟨br, (mem_erase.1 hbr).2, (mem_erase.1 hbr).1⟩
    obtain ⟨br, hbrGz, hbrs⟩ := hbr_ex; have hbrB := (mem_nb.1 hbrGz).1
    obtain ⟨bt, hbtB, hbts, hbtr⟩ := third3 H.cB (a := bs) (a' := br)
    have hbrRx1 : br ∈ H.RB x1 := mem_nb.2 ⟨hbrB, H.isR (H.neOB ox1 hbrB)
      (fun eb => hbrs (hBBx1_sub br (mem_nb.2 ⟨hbrB, eb⟩)))
      (fun eg' => (Finset.disjoint_left.1 hnuc1.1 hbrGz) (mem_nb.2 ⟨hbrB, eg'⟩))⟩
    have hbrRx2 : br ∈ H.RB x2 := mem_nb.2 ⟨hbrB, H.isR (H.neOB ox2 hbrB)
      (fun eb => hbrs (hBBx2_sub br (mem_nb.2 ⟨hbrB, eb⟩)))
      (fun eg' => (Finset.disjoint_left.1 hnuc2.1 hbrGz) (mem_nb.2 ⟨hbrB, eg'⟩))⟩
    have hax_eq : ax1 = ax2 := H.R2_cross ox1 ox2 hx12 hax1Rx1 hax2Rx2 hbrRx1 hbrRx2
    have hbtGx1 : bt ∈ H.GB x1 := mem_nb.2 ⟨hbtB, H.isG (H.neOB ox1 hbtB)
      (fun er => hbtr (H.cross_red_C5 ox1 ox2 hx12 hax1Rx1 (hax_eq ▸ hax2Rx2) (mem_nb.2 ⟨hbtB, er⟩) hbrRx2))
      (fun eb => hbts (hBBx1_sub bt (mem_nb.2 ⟨hbtB, eb⟩)))⟩
    have hbt_notGz : bt ∉ H.GB z := fun h => (Finset.disjoint_left.1 hnuc1.1 h) hbtGx1
    have hbt_notGu : bt ∉ H.GB u := fun h => (Finset.disjoint_left.1 hnuc1.2 h) hbtGx1
    have hbtRz : bt ∈ H.RB z := H.mem_RB_of_not_UB oz hbtB hbt_notGz hz_notB
    have eb_zx1 : (c H.Bl).Adj z x1 := H.isBl hzx1
      (fun er => hbtr (H.R1B oz ox1 hzx1 er hbtRz hbrRx1)) hng_zx1
    have eb_zx2 : (c H.Bl).Adj z x2 := H.isBl hzx2
      (fun er => hbtr (H.R1B oz ox2 hzx2 er hbtRz hbrRx2)) hng_zx2
    by_cases huB : u ∈ H.UB
    · have hu_notA : u ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) huB
      have ha2Ru : a2 ∈ H.RA u := H.mem_RA_of_not_UA ou ha2A ha2Gu hu_notA
      have eb_ux1 : (c H.Bl).Adj u x1 := H.isBl hx1u.symm
        (fun er => hax1_ne2.symm (H.R1A ou ox1 hx1u.symm er ha2Ru hax1Rx1)) hng_ux1
      have eb_ux2 : (c H.Bl).Adj u x2 := H.isBl hx2u.symm
        (fun er => hax2_ne2.symm (H.R1A ou ox2 hx2u.symm er ha2Ru hax2Rx2)) hng_ux2
      obtain ⟨bu, hbu⟩ := (mem_filter.1 huB).2
      have hbsBu : bs ∈ H.BB u := (H.F2B ou ox1 hx1u.symm eb_ux1 hbu hbsBx1) ▸ hbu
      exact H.cyc H.Bl
        (L1F.nd5 (H.neOB ox1 hbsB).symm (H.neOB oz hbsB).symm (H.neOB ox2 hbsB).symm (H.neOB ou hbsB).symm
          hzx1.symm hx12 hx1u hzx2 hzu hx2u)
        (mem_nb.1 hbsBx1).2.symm eb_zx1.symm eb_zx2 eb_ux2.symm (mem_nb.1 hbsBu).2
    · have hbtRu : bt ∈ H.RB u := H.mem_RB_of_not_UB ou hbtB hbt_notGu huB
      have eb_ux1 : (c H.Bl).Adj u x1 := H.isBl hx1u.symm
        (fun er => hbtr (H.R1B ou ox1 hx1u.symm er hbtRu hbrRx1)) hng_ux1
      have eb_ux2 : (c H.Bl).Adj u x2 := H.isBl hx2u.symm
        (fun er => hbtr (H.R1B ou ox2 hx2u.symm er hbtRu hbrRx2)) hng_ux2
      by_cases ha2Bu : a2 ∈ H.BA u
      ·
        exact H.cyc H.Bl
          (L1F.nd5 (H.neAB ha2A hbsB) (H.neOA ox1 ha2A).symm (H.neOA ox2 ha2A).symm (H.neOA ou ha2A).symm
            (H.neOB ox1 hbsB).symm (H.neOB ox2 hbsB).symm (H.neOB ou hbsB).symm hx12 hx1u hx2u)
          (H.bAB a2 ha2A bs hbsB) (mem_nb.1 hbsBx1).2.symm eb12 eb_ux2.symm (mem_nb.1 ha2Bu).2
      · have ha2Ru : a2 ∈ H.RA u := mem_nb.2 ⟨ha2A, H.isR (H.neOA ou ha2A)
          (fun eb => ha2Bu (mem_nb.2 ⟨ha2A, eb⟩)) (fun eg' => ha2Gu (mem_nb.2 ⟨ha2A, eg'⟩))⟩
        have hbr_notRu : br ∉ H.RB u := fun h => hax1_ne2.symm (H.R2_cross ou ox1 hx1u.symm ha2Ru hax1Rx1 h hbrRx1)
        have hbrGu : br ∈ H.GB u := mem_nb.2 ⟨hbrB, H.isG (H.neOB ou hbrB)
          (fun er => hbr_notRu (mem_nb.2 ⟨hbrB, er⟩))
          (fun eb => huB (mem_filter.2 ⟨ou, ⟨br, mem_nb.2 ⟨hbrB, eb⟩⟩⟩))⟩
        have hbsRu : bs ∈ H.RB u := mem_nb.2 ⟨hbsB, H.isR (H.neOB ou hbsB)
          (fun eb => huB (mem_filter.2 ⟨ou, ⟨bs, mem_nb.2 ⟨hbsB, eb⟩⟩⟩))
          (fun eg' => by
            have hc2 : 2 ≤ (H.GB u).card := by
              have := card_le_card (show ({br, bs} : Finset _) ⊆ H.GB u from fun v hv => by
                rcases mem_insert.1 hv with rfl | hv; exact hbrGu; rw [mem_singleton.1 hv]; exact mem_nb.2 ⟨hbsB, eg'⟩)
              rw [card_pair hbrs] at this; exact this
            exact (mem_sdiff.1 hu).2 (mem_filter.2 ⟨ou, hc2⟩))⟩
        by_cases ha2Bz : a2 ∈ H.BA z
        · exact H.cyc H.Bl
            (L1F.nd5 (H.neAB ha2A hbsB) (H.neOA ox1 ha2A).symm (H.neOA ox2 ha2A).symm (H.neOA oz ha2A).symm
              (H.neOB ox1 hbsB).symm (H.neOB ox2 hbsB).symm (H.neOB oz hbsB).symm hx12 hzx1.symm hzx2.symm)
            (H.bAB a2 ha2A bs hbsB) (mem_nb.1 hbsBx1).2.symm eb12 eb_zx2.symm (mem_nb.1 ha2Bz).2
        · have ha2Rz : a2 ∈ H.RA z := mem_nb.2 ⟨ha2A, H.isR (H.neOA oz ha2A)
            (fun eb => ha2Bz (mem_nb.2 ⟨ha2A, eb⟩)) (fun eg' => ha2Gz (mem_nb.2 ⟨ha2A, eg'⟩))⟩
          exact hbts (H.cross_red_C5 oz ou hzu ha2Rz ha2Ru hbtRz hbsRu)
  ) hng12
  have hax_eq : ax1 = ax2 := H.R1A ox1 ox2 hx12 hr12 hax1Rx1 hax2Rx2
  have hGA_eq : H.GA x1 = H.GA x2 := by rw [hGAx1, hGAx2, hax_eq]
  have hu_notB : u ∉ H.UB := fun huB => by
    have hu_notA : u ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) huB
    have ha2Ru : a2 ∈ H.RA u := H.mem_RA_of_not_UA ou ha2A ha2Gu hu_notA
    have eb_ux1 : (c H.Bl).Adj u x1 := H.isBl hx1u.symm
      (fun er => hax1_ne2.symm (H.R1A ou ox1 hx1u.symm er ha2Ru hax1Rx1)) hng_ux1
    have eb_ux2 : (c H.Bl).Adj u x2 := H.isBl hx2u.symm
      (fun er => hax2_ne2.symm (H.R1A ou ox2 hx2u.symm er ha2Ru hax2Rx2)) hng_ux2
    obtain ⟨bs, hbsBu⟩ := (mem_filter.1 huB).2; have hbsB := (mem_nb.1 hbsBu).1
    obtain ⟨bx1, hbx1⟩ := (mem_filter.1 hx1B).2
    obtain ⟨bx2, hbx2⟩ := (mem_filter.1 hx2B).2
    have hbsBx1 : bs ∈ H.BB x1 := (H.F2B ou ox1 hx1u.symm eb_ux1 hbsBu hbx1) ▸ hbx1
    have hbsBx2 : bs ∈ H.BB x2 := (H.F2B ou ox2 hx2u.symm eb_ux2 hbsBu hbx2) ▸ hbx2
    have hBBx1_sub : ∀ b ∈ H.BB x1, b = bs := fun b hb => (H.F2B ou ox1 hx1u.symm eb_ux1 hbsBu hb).symm
    have hBBx2_sub : ∀ b ∈ H.BB x2, b = bs := fun b hb => (H.F2B ou ox2 hx2u.symm eb_ux2 hbsBu hb).symm
    have hbr_ex : ∃ br ∈ H.GB z, br ≠ bs := by
      have h2 := (mem_filter.1 hzB2).2
      have : 0 < ((H.GB z).erase bs).card := by
        have := pred_card_le_card_erase (s := H.GB z) (a := bs); omega
      obtain ⟨br, hbr⟩ := card_pos.1 this
      exact ⟨br, (mem_erase.1 hbr).2, (mem_erase.1 hbr).1⟩
    obtain ⟨br, hbrGz, hbrs⟩ := hbr_ex; have hbrB := (mem_nb.1 hbrGz).1
    obtain ⟨bt, hbtB, hbts, hbtr⟩ := third3 H.cB (a := bs) (a' := br)
    have hbrRx1 : br ∈ H.RB x1 := mem_nb.2 ⟨hbrB, H.isR (H.neOB ox1 hbrB)
      (fun eb => hbrs (hBBx1_sub br (mem_nb.2 ⟨hbrB, eb⟩)))
      (fun eg' => (Finset.disjoint_left.1 hnuc1.1 hbrGz) (mem_nb.2 ⟨hbrB, eg'⟩))⟩
    have hbrRx2 : br ∈ H.RB x2 := mem_nb.2 ⟨hbrB, H.isR (H.neOB ox2 hbrB)
      (fun eb => hbrs (hBBx2_sub br (mem_nb.2 ⟨hbrB, eb⟩)))
      (fun eg' => (Finset.disjoint_left.1 hnuc2.1 hbrGz) (mem_nb.2 ⟨hbrB, eg'⟩))⟩
    have hbt_notGz : bt ∉ H.GB z := fun h => by
      have hbtRx1 : bt ∈ H.RB x1 := mem_nb.2 ⟨hbtB, H.isR (H.neOB ox1 hbtB)
        (fun eb => hbts (hBBx1_sub bt (mem_nb.2 ⟨hbtB, eb⟩)))
        (fun eg' => (Finset.disjoint_left.1 hnuc1.1 h) (mem_nb.2 ⟨hbtB, eg'⟩))⟩
      exact hbtr (H.R1B ox1 ox2 hx12 hr12 hbtRx1 hbrRx2)
    have hbtRz : bt ∈ H.RB z := H.mem_RB_of_not_UB oz hbtB hbt_notGz hz_notB
    have eb_zx1 : (c H.Bl).Adj z x1 := H.isBl hzx1
      (fun er => hbtr (H.R1B oz ox1 hzx1 er hbtRz hbrRx1)) hng_zx1
    have eb_zx2 : (c H.Bl).Adj z x2 := H.isBl hzx2
      (fun er => hbtr (H.R1B oz ox2 hzx2 er hbtRz hbrRx2)) hng_zx2
    exact H.cyc H.Bl
      (L1F.nd5 (H.neOB ox1 hbsB).symm (H.neOB oz hbsB).symm (H.neOB ox2 hbsB).symm (H.neOB ou hbsB).symm
        hzx1.symm hx12 hx1u hzx2 hzu hx2u)
      (mem_nb.1 hbsBx1).2.symm eb_zx1.symm eb_zx2 eb_ux2.symm (mem_nb.1 hbsBu).2
  exact ⟨hx1B, hx2B, hz_notB, hu_notB, hr12, hGA_eq⟩

theorem L_II2a_no_HB {z u x w : Fin 17}
    (hz : z ∈ H.G2) (hu : u ∈ H.GA') (hx : x ∈ H.GA') (eg : (c H.G).Adj z u)
    (hz_notB : z ∉ H.UB) (hu_notB : u ∉ H.UB) (hxu : x ≠ u) (hxB : x ∈ H.UB)
    (hw : w ∈ H.HB) (hw_notB : w ∉ H.UB) (hwu : w ≠ u) : False := by
  have hzA := (mem_inter.1 hz).1; have hzB2 := (mem_inter.1 hz).2
  have huA := (mem_sdiff.1 hu).1; have hxA := (mem_sdiff.1 hx).1
  have oz := H.GA2_O hzA; have ou := H.GA2_O huA; have ox := H.GA2_O hxA
  have ow := (mem_filter.1 hw).1
  have hzu : z ≠ u := eg.ne
  have hzx : z ≠ x := fun h => (mem_sdiff.1 hx).2 (h ▸ hzB2)
  have hwx : w ≠ x := fun h => hw_notB (h ▸ hxB)
  have hng_zx : ¬ (c H.G).Adj z x := fun e => hxu (H.GA2_deg_le1 hzA huA hxA eg e).symm
  have hng_ux : ¬ (c H.G).Adj u x := fun e => hzx (H.GA2_deg_le1 huA hzA hxA eg.symm e)
  have hge := H.gEdge_GA hzA huA hxA hzu hzx hxu.symm eg
  obtain ⟨a2, ha2A, ha2Gz, hGAz⟩ := H.GA_eq_erase hge.1
  have hGAu : H.GA u = H.A.erase a2 := hge.2.1.symm.trans hGAz
  have ha2Gu : a2 ∉ H.GA u := by rw [hGAu]; exact notMem_erase _ _
  obtain ⟨a0, ha0A, ha0Gx, hGAx⟩ := H.GA_eq_erase hge.2.2.1
  have ha02 : a0 ≠ a2 := fun h => hge.2.2.2 (by rw [hGAx, hGAz, h])
  obtain ⟨a1, ha1A, ha10, ha12⟩ := third3 H.cA (a := a0) (a' := a2)
  have ha0Gz : a0 ∈ H.GA z := by rw [hGAz]; exact mem_erase.2 ⟨ha02, ha0A⟩
  have ha1Gz : a1 ∈ H.GA z := by rw [hGAz]; exact mem_erase.2 ⟨ha12, ha1A⟩
  have ha0Gu : a0 ∈ H.GA u := by rw [hGAu]; exact mem_erase.2 ⟨ha02, ha0A⟩
  have ha1Gu : a1 ∈ H.GA u := by rw [hGAu]; exact mem_erase.2 ⟨ha12, ha1A⟩
  have ha1Gx : a1 ∈ H.GA x := by rw [hGAx]; exact mem_erase.2 ⟨ha10, ha1A⟩
  have ha2Gx : a2 ∈ H.GA x := by rw [hGAx]; exact mem_erase.2 ⟨ha02.symm, ha2A⟩
  have hx_notA : x ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hxB
  have ha0Rx : a0 ∈ H.RA x := H.mem_RA_of_not_UA ox ha0A ha0Gx hx_notA
  have huHB : u ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hu, hu_notB⟩)
  have hR2B := H.R2B ou ow hwu.symm (mem_filter.1 huHB).2 (mem_filter.1 hw).2
  have hb2_ex : ∃ b2 ∈ H.B, H.RB u = H.B.erase b2 := by
    have hlt : (H.RB u).card < H.B.card := by rw [hR2B.2, H.cB]; omega
    obtain ⟨b2, hb2⟩ := card_pos.1 (show 0 < (H.B \ H.RB u).card by
      have hsub : H.RB u ⊆ H.B := nb_sub c H.R u H.B
      rw [card_sdiff, inter_eq_left.2 hsub]; omega)
    rw [mem_sdiff] at hb2
    refine ⟨b2, hb2.1, eq_of_subset_of_card_le ?_ ?_⟩
    · intro b hb; exact mem_erase.2 ⟨fun h => hb2.2 (h ▸ hb), (mem_nb.1 hb).1⟩
    · rw [card_erase_of_mem hb2.1, H.cB, hR2B.2]
  obtain ⟨b2, hb2B, hRBu⟩ := hb2_ex
  have hRBw : H.RB w = H.B.erase b2 := hR2B.1.symm.trans hRBu
  obtain ⟨b0, hb0B, hb02⟩ := other3 H.cB (a := b2)
  obtain ⟨b1, hb1B, hb12, hb10⟩ := third3 H.cB (a := b2) (a' := b0)
  have hb0Ru : b0 ∈ H.RB u := by rw [hRBu]; exact mem_erase.2 ⟨hb02, hb0B⟩
  have hb1Ru : b1 ∈ H.RB u := by rw [hRBu]; exact mem_erase.2 ⟨hb12, hb1B⟩
  have hb0Rw : b0 ∈ H.RB w := by rw [hRBw]; exact mem_erase.2 ⟨hb02, hb0B⟩
  have hb1Rw : b1 ∈ H.RB w := by rw [hRBw]; exact mem_erase.2 ⟨hb12, hb1B⟩
  have hb2Gu : b2 ∈ H.GB u := mem_nb.2 ⟨hb2B, H.isG (H.neOB ou hb2B)
    (fun er => (notMem_erase b2 H.B) (hRBu ▸ mem_nb.2 ⟨hb2B, er⟩))
    (fun eb => hu_notB (mem_filter.2 ⟨ou, ⟨b2, mem_nb.2 ⟨hb2B, eb⟩⟩⟩))⟩
  have hb2Gw : b2 ∈ H.GB w := mem_nb.2 ⟨hb2B, H.isG (H.neOB ow hb2B)
    (fun er => (notMem_erase b2 H.B) (hRBw ▸ mem_nb.2 ⟨hb2B, er⟩))
    (fun eb => hw_notB (mem_filter.2 ⟨ow, ⟨b2, mem_nb.2 ⟨hb2B, eb⟩⟩⟩))⟩
  have hwz : w ≠ z := fun h => by
    have : 2 ≤ (H.GB z).card := (mem_filter.1 hzB2).2
    have hsub : H.GB w ⊆ {b2} := fun b hb => mem_singleton.2 (by
      by_contra hne
      have : b ∈ H.RB w := by rw [hRBw]; exact mem_erase.2 ⟨hne, (mem_nb.1 hb).1⟩
      exact H.dRG _ _ ⟨(mem_nb.1 this).2, (mem_nb.1 hb).2⟩)
    have hc1 := card_le_card hsub; rw [card_singleton, h] at hc1; omega
  have hnuc := H.nuclear_GA hzA huA hxA hzu hzx hxu.symm eg
  have hb2_notGx : b2 ∉ H.GB x := fun h => (Finset.disjoint_left.1 hnuc.2 hb2Gu) h
  have ha0_notGw : a0 ∉ H.GA w := fun h =>
    H.cyc H.G
      (L1F.nd5 (H.neOA oz ha0A).symm (H.neOA ou ha0A).symm (H.neAB ha0A hb2B) (H.neOA ow ha0A).symm
        hzu (H.neOB oz hb2B) hwz.symm (H.neOB ou hb2B) hwu.symm (H.neOB ow hb2B).symm)
      (mem_nb.1 ha0Gz).2.symm eg (mem_nb.1 hb2Gu).2 (mem_nb.1 hb2Gw).2.symm (mem_nb.1 h).2
  have ha1_notGw : a1 ∉ H.GA w := fun h =>
    H.cyc H.G
      (L1F.nd5 (H.neOA oz ha1A).symm (H.neOA ou ha1A).symm (H.neAB ha1A hb2B) (H.neOA ow ha1A).symm
        hzu (H.neOB oz hb2B) hwz.symm (H.neOB ou hb2B) hwu.symm (H.neOB ow hb2B).symm)
      (mem_nb.1 ha1Gz).2.symm eg (mem_nb.1 hb2Gu).2 (mem_nb.1 hb2Gw).2.symm (mem_nb.1 h).2
  have hng_zw : ¬ (c H.G).Adj z w := fun e =>
    H.cyc H.G
      (L1F.nd5 (H.neOA oz ha0A).symm (H.neOA ow ha0A).symm (H.neAB ha0A hb2B) (H.neOA ou ha0A).symm
        hwz.symm (H.neOB oz hb2B) hzu (H.neOB ow hb2B) hwu (H.neOB ou hb2B).symm)
      (mem_nb.1 ha0Gz).2.symm e (mem_nb.1 hb2Gw).2 (mem_nb.1 hb2Gu).2.symm (mem_nb.1 ha0Gu).2
  have hng_xw : ¬ (c H.G).Adj x w := fun e =>
    H.cyc H.G
      (L1F.nd5 (H.neOA ou ha1A).symm (H.neAB ha1A hb2B) (H.neOA ow ha1A).symm (H.neOA ox ha1A).symm
        (H.neOB ou hb2B) hwu.symm hxu.symm (H.neOB ow hb2B).symm (H.neOB ox hb2B).symm hwx)
      (mem_nb.1 ha1Gu).2.symm (mem_nb.1 hb2Gu).2 (mem_nb.1 hb2Gw).2.symm e.symm (mem_nb.1 ha1Gx).2
  have hb2Rz_of_G : (c H.G).Adj u w → b2 ∈ H.RB z ∧ b0 ∈ H.GB z ∧ b1 ∈ H.GB z := fun eg_uw => by
    have hb2_notGz : b2 ∉ H.GB z := fun h =>
      H.cyc H.G
        (L1F.nd5 (H.neOA oz ha0A).symm (H.neAB ha0A hb2B) (H.neOA ow ha0A).symm (H.neOA ou ha0A).symm
          (H.neOB oz hb2B) hwz.symm hzu (H.neOB ow hb2B).symm (H.neOB ou hb2B).symm hwu)
        (mem_nb.1 ha0Gz).2.symm (mem_nb.1 h).2 (mem_nb.1 hb2Gw).2.symm eg_uw.symm (mem_nb.1 ha0Gu).2
    have hGBz_eq : H.GB z = H.B.erase b2 := by
      apply eq_of_subset_of_card_le
      · intro b hb; exact mem_erase.2 ⟨fun h => hb2_notGz (h ▸ hb), (mem_nb.1 hb).1⟩
      · rw [card_erase_of_mem hb2B, H.cB]; exact (mem_filter.1 hzB2).2
    refine ⟨H.mem_RB_of_not_UB oz hb2B hb2_notGz hz_notB, ?_, ?_⟩
    · rw [hGBz_eq]; exact mem_erase.2 ⟨hb02, hb0B⟩
    · rw [hGBz_eq]; exact mem_erase.2 ⟨hb12, hb1B⟩
  by_cases ha2Ru : a2 ∈ H.RA u
  ·
    have ha0Bw : a0 ∈ H.BA w := mem_nb.2 ⟨ha0A, H.isBl (H.neOA ow ha0A)
      (fun er => H.HB_RA_le1 huHB hw hwu.symm ⟨a2, ha2Ru⟩ ⟨a0, mem_nb.2 ⟨ha0A, er⟩⟩)
      (fun eg' => ha0_notGw (mem_nb.2 ⟨ha0A, eg'⟩))⟩
    have eb_ux : (c H.Bl).Adj u x := H.isBl hxu.symm
      (fun er => ha02.symm (H.R1A ou ox hxu.symm er ha2Ru ha0Rx)) hng_ux
    obtain ⟨bx, hbx⟩ := (mem_filter.1 hxB).2; have hbxB := (mem_nb.1 hbx).1
    have eg_uw : (c H.G).Adj u w := H.isG hwu.symm
      (fun er => hb10.symm (H.R1B ou ow hwu.symm er hb0Ru hb1Rw))
      (fun eb_uw => H.cyc H.Bl
        (L1F.nd5 (H.neAB ha0A hbxB) (H.neOA ox ha0A).symm (H.neOA ou ha0A).symm (H.neOA ow ha0A).symm
          (H.neOB ox hbxB).symm (H.neOB ou hbxB).symm (H.neOB ow hbxB).symm hxu hwx.symm hwu.symm)
        (H.bAB a0 ha0A bx hbxB) (mem_nb.1 hbx).2.symm eb_ux.symm eb_uw (mem_nb.1 ha0Bw).2)
    have ⟨hb2Rz, _, _⟩ := hb2Rz_of_G eg_uw
    have eb_zw : (c H.Bl).Adj z w := H.isBl hwz.symm
      (fun er => hb02.symm (H.R1B oz ow hwz.symm er hb2Rz hb0Rw)) hng_zw
    have ha2Bz : a2 ∈ H.BA z := mem_nb.2 ⟨ha2A, H.isBl (H.neOA oz ha2A)
      (fun er => hb02.symm (H.cross_red_C5 oz ou hzu (mem_nb.2 ⟨ha2A, er⟩) ha2Ru hb2Rz hb0Ru))
      (fun eg' => ha2Gz (mem_nb.2 ⟨ha2A, eg'⟩))⟩
    exact ha02.symm (H.F2A oz ow hwz.symm eb_zw ha2Bz ha0Bw)
  ·
    have ha2Bu : a2 ∈ H.BA u := mem_nb.2 ⟨ha2A, H.isBl (H.neOA ou ha2A)
      (fun er => ha2Ru (mem_nb.2 ⟨ha2A, er⟩)) (fun eg' => ha2Gu (mem_nb.2 ⟨ha2A, eg'⟩))⟩
    by_cases hRBx01 : b0 ∈ H.RB x ∨ b1 ∈ H.RB x
    ·
      have ha0Bw : a0 ∈ H.BA w := mem_nb.2 ⟨ha0A, H.isBl (H.neOA ow ha0A)
        (fun er => by
          rcases hRBx01 with h0 | h1
          · exact hb10.symm (H.cross_red_C5 ox ow hwx.symm ha0Rx (mem_nb.2 ⟨ha0A, er⟩) h0 hb1Rw)
          · exact hb10 (H.cross_red_C5 ox ow hwx.symm ha0Rx (mem_nb.2 ⟨ha0A, er⟩) h1 hb0Rw))
        (fun eg' => ha0_notGw (mem_nb.2 ⟨ha0A, eg'⟩))⟩
      have eg_uw : (c H.G).Adj u w := H.isG hwu.symm
        (fun er => hb10.symm (H.R1B ou ow hwu.symm er hb0Ru hb1Rw))
        (fun eb => ha02.symm (H.F2A ou ow hwu.symm eb ha2Bu ha0Bw))
      have ⟨hb2Rz, _, _⟩ := hb2Rz_of_G eg_uw
      have eb_zw : (c H.Bl).Adj z w := H.isBl hwz.symm
        (fun er => hb02.symm (H.R1B oz ow hwz.symm er hb2Rz hb0Rw)) hng_zw
      have eb_zx : (c H.Bl).Adj z x := H.isBl hzx (fun er => by
        rcases hRBx01 with h0 | h1
        · exact hb02.symm (H.R1B oz ox hzx er hb2Rz h0)
        · exact hb12.symm (H.R1B oz ox hzx er hb2Rz h1)) hng_zx
      have hb2Bx : b2 ∈ H.BB x := mem_nb.2 ⟨hb2B, H.isBl (H.neOB ox hb2B)
        (fun er => by
          have hxHB : x ∈ H.HB := mem_filter.2 ⟨ox, by
            rcases hRBx01 with h0 | h1
            · have := card_le_card (show ({b0, b2} : Finset _) ⊆ H.RB x from fun v hv => by
                rcases mem_insert.1 hv with rfl | hv; exact h0; rw [mem_singleton.1 hv]; exact mem_nb.2 ⟨hb2B, er⟩)
              rw [card_pair hb02] at this; exact this
            · have := card_le_card (show ({b1, b2} : Finset _) ⊆ H.RB x from fun v hv => by
                rcases mem_insert.1 hv with rfl | hv; exact h1; rw [mem_singleton.1 hv]; exact mem_nb.2 ⟨hb2B, er⟩)
              rw [card_pair hb12] at this; exact this⟩
          have hR2x := (H.R2B ou ox hxu.symm (mem_filter.1 huHB).2 (mem_filter.1 hxHB).2).1
          exact (notMem_erase b2 H.B) (hRBu ▸ hR2x ▸ mem_nb.2 ⟨hb2B, er⟩))
        (fun eg' => hb2_notGx (mem_nb.2 ⟨hb2B, eg'⟩))⟩
      exact H.cyc H.Bl
        (L1F.nd5 (H.neAB ha0A hb2B) (H.neOA ox ha0A).symm (H.neOA oz ha0A).symm (H.neOA ow ha0A).symm
          (H.neOB ox hb2B).symm (H.neOB oz hb2B).symm (H.neOB ow hb2B).symm hzx.symm hwx.symm hwz.symm)
        (H.bAB a0 ha0A b2 hb2B) (mem_nb.1 hb2Bx).2.symm eb_zx.symm eb_zw (mem_nb.1 ha0Bw).2
    ·
      push Not at hRBx01
      have hbx01 : ∃ bx ∈ ({b0, b1} : Finset _), bx ∈ H.BB x := by
        by_contra hno; push Not at hno
        have h0 : b0 ∈ H.GB x := mem_nb.2 ⟨hb0B, H.isG (H.neOB ox hb0B)
          (fun er => hRBx01.1 (mem_nb.2 ⟨hb0B, er⟩)) (fun eb => hno b0 (mem_insert_self _ _) (mem_nb.2 ⟨hb0B, eb⟩))⟩
        have h1 : b1 ∈ H.GB x := mem_nb.2 ⟨hb1B, H.isG (H.neOB ox hb1B)
          (fun er => hRBx01.2 (mem_nb.2 ⟨hb1B, er⟩)) (fun eb => hno b1 (mem_insert_of_mem (mem_singleton_self _)) (mem_nb.2 ⟨hb1B, eb⟩))⟩
        have hc2 : 2 ≤ (H.GB x).card := by
          have := card_le_card (show ({b0, b1} : Finset _) ⊆ H.GB x from fun v hv => by
            rcases mem_insert.1 hv with rfl | hv; exact h0; rw [mem_singleton.1 hv]; exact h1)
          rw [card_pair hb10.symm] at this; exact this
        exact (mem_sdiff.1 hx).2 (mem_filter.2 ⟨ox, hc2⟩)
      obtain ⟨bx, _, hbxBx⟩ := hbx01; have hbxB := (mem_nb.1 hbxBx).1
      rcases H.cov u w hwu.symm with er_uw | eb_uw | eg_uw
      · exact hb10.symm (H.R1B ou ow hwu.symm er_uw hb0Ru hb1Rw)
      ·
        have ha1Rw : a1 ∈ H.RA w := mem_nb.2 ⟨ha1A, H.isR (H.neOA ow ha1A)
          (fun eb => ha12.symm (H.F2A ou ow hwu.symm eb_uw ha2Bu (mem_nb.2 ⟨ha1A, eb⟩)))
          (fun eg' => ha1_notGw (mem_nb.2 ⟨ha1A, eg'⟩))⟩
        have eb_xw : (c H.Bl).Adj x w := H.isBl hwx.symm
          (fun er => ha10.symm (H.R1A ox ow hwx.symm er ha0Rx ha1Rw)) hng_xw
        exact H.cyc H.Bl
          (L1F.nd5 (H.neAB ha2A hbxB) (H.neOA ox ha2A).symm (H.neOA ow ha2A).symm (H.neOA ou ha2A).symm
            (H.neOB ox hbxB).symm (H.neOB ow hbxB).symm (H.neOB ou hbxB).symm hwx.symm hxu hwu)
          (H.bAB a2 ha2A bx hbxB) (mem_nb.1 hbxBx).2.symm eb_xw eb_uw.symm (mem_nb.1 ha2Bu).2
      ·
        have ⟨hb2Rz, _, _⟩ := hb2Rz_of_G eg_uw
        have eb_zw : (c H.Bl).Adj z w := H.isBl hwz.symm
          (fun er => hb02.symm (H.R1B oz ow hwz.symm er hb2Rz hb0Rw)) hng_zw
        by_cases ha1Rw : a1 ∈ H.RA w
        · have eb_xw : (c H.Bl).Adj x w := H.isBl hwx.symm
            (fun er => ha10.symm (H.R1A ox ow hwx.symm er ha0Rx ha1Rw)) hng_xw
          by_cases ha2Rz : a2 ∈ H.RA z
          · have eb_zx : (c H.Bl).Adj z x := H.isBl hzx
              (fun er => ha02.symm (H.R1A oz ox hzx er ha2Rz ha0Rx)) hng_zx
            have ha2Bw : a2 ∈ H.BA w := mem_nb.2 ⟨ha2A, H.isBl (H.neOA ow ha2A)
              (fun er => hb02.symm (H.cross_red_C5 oz ow hwz.symm ha2Rz (mem_nb.2 ⟨ha2A, er⟩) hb2Rz hb0Rw))
              (fun eg' => H.cyc H.G
                (L1F.nd5 (H.neOA ou ha1A).symm (H.neOA ow ha1A).symm ha12 (H.neOA ox ha1A).symm
                  hwu.symm (H.neOA ou ha2A) hxu.symm (H.neOA ow ha2A) hwx (H.neOA ox ha2A).symm)
                (mem_nb.1 ha1Gu).2.symm eg_uw eg' (mem_nb.1 ha2Gx).2.symm (mem_nb.1 ha1Gx).2)⟩
            exact H.cyc H.Bl
              (L1F.nd5 (H.neAB ha2A hbxB) (H.neOA ox ha2A).symm (H.neOA oz ha2A).symm (H.neOA ow ha2A).symm
                (H.neOB ox hbxB).symm (H.neOB oz hbxB).symm (H.neOB ow hbxB).symm hzx.symm hwx.symm hwz.symm)
              (H.bAB a2 ha2A bx hbxB) (mem_nb.1 hbxBx).2.symm eb_zx.symm eb_zw (mem_nb.1 ha2Bw).2
          · have ha2Bz : a2 ∈ H.BA z := mem_nb.2 ⟨ha2A, H.isBl (H.neOA oz ha2A)
              (fun er => ha2Rz (mem_nb.2 ⟨ha2A, er⟩)) (fun eg' => ha2Gz (mem_nb.2 ⟨ha2A, eg'⟩))⟩
            exact H.cyc H.Bl
              (L1F.nd5 (H.neAB ha2A hbxB) (H.neOA ox ha2A).symm (H.neOA ow ha2A).symm (H.neOA oz ha2A).symm
                (H.neOB ox hbxB).symm (H.neOB ow hbxB).symm (H.neOB oz hbxB).symm hwx.symm hzx.symm hwz)
              (H.bAB a2 ha2A bx hbxB) (mem_nb.1 hbxBx).2.symm eb_xw eb_zw.symm (mem_nb.1 ha2Bz).2
        · have ha1Bw : a1 ∈ H.BA w := mem_nb.2 ⟨ha1A, H.isBl (H.neOA ow ha1A)
            (fun er => ha1Rw (mem_nb.2 ⟨ha1A, er⟩)) (fun eg' => ha1_notGw (mem_nb.2 ⟨ha1A, eg'⟩))⟩
          have ha2Rz : a2 ∈ H.RA z := mem_nb.2 ⟨ha2A, H.isR (H.neOA oz ha2A)
            (fun eb => ha12.symm (H.F2A oz ow hwz.symm eb_zw (mem_nb.2 ⟨ha2A, eb⟩) ha1Bw))
            (fun eg' => ha2Gz (mem_nb.2 ⟨ha2A, eg'⟩))⟩
          have eb_zx : (c H.Bl).Adj z x := H.isBl hzx
            (fun er => ha02.symm (H.R1A oz ox hzx er ha2Rz ha0Rx)) hng_zx
          exact H.cyc H.Bl
            (L1F.nd5 (H.neAB ha1A hbxB) (H.neOA ox ha1A).symm (H.neOA oz ha1A).symm (H.neOA ow ha1A).symm
              (H.neOB ox hbxB).symm (H.neOB oz hbxB).symm (H.neOB ow hbxB).symm hzx.symm hwx.symm hwz.symm)
            (H.bAB a1 ha1A bx hbxB) (mem_nb.1 hbxBx).2.symm eb_zx.symm eb_zw (mem_nb.1 ha1Bw).2

theorem L_II2a {z u x1 x2 : Fin 17}
    (hz : z ∈ H.G2) (hu : u ∈ H.GA') (hx1 : x1 ∈ H.GA') (hx2 : x2 ∈ H.GA')
    (eg : (c H.G).Adj z u) (hx1u : x1 ≠ u) (hx2u : x2 ≠ u) (hx12 : x1 ≠ x2)
    (hng12 : ¬ (c H.G).Adj x1 x2) : H.W.card ≤ 1 := by
  obtain ⟨hx1B, hx2B, hz_notB, hu_notB, _, hGA_eq⟩ := H.L_II2a_base hz hu hx1 hx2 eg hx1u hx2u hx12 hng12
  have hzA := (mem_inter.1 hz).1; have hzB2 := (mem_inter.1 hz).2
  have huA := (mem_sdiff.1 hu).1; have hx1A := (mem_sdiff.1 hx1).1; have hx2A := (mem_sdiff.1 hx2).1
  have oz := H.GA2_O hzA; have ou := H.GA2_O huA; have ox1 := H.GA2_O hx1A; have ox2 := H.GA2_O hx2A
  have hzu : z ≠ u := eg.ne
  have hzx1 : z ≠ x1 := fun h => (mem_sdiff.1 hx1).2 (h ▸ hzB2)
  have hWB0 : H.WB.card = 0 := by
    by_contra h; obtain ⟨w, hw⟩ := card_pos.1 (by omega : 0 < H.WB.card)
    have hw_notB : w ∉ H.UB := fun hb => (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 hw).2) hb
    have hwu : w ≠ u := fun he => (mem_sdiff.1 (mem_inter.1 hw).1).2 (by rw [he]; exact mem_union_left _ huA)
    exact H.L_II2a_no_HB hz hu hx1 eg hz_notB hu_notB hx1u hx1B (H.WB_sub_HB hw) hw_notB hwu
  have hW00 : H.W0.card = 0 := by
    by_contra h; obtain ⟨w, hw⟩ := card_pos.1 (by omega : 0 < H.W0.card)
    have hw_notB : w ∉ H.UB := fun hb => (mem_sdiff.1 (mem_inter.1 hw).2).2 (mem_union_right _ hb)
    have hwu : w ≠ u := fun he => (mem_sdiff.1 (mem_inter.1 hw).1).2 (by rw [he]; exact mem_union_left _ huA)
    exact H.L_II2a_no_HB hz hu hx1 eg hz_notB hu_notB hx1u hx1B (mem_inter.1 (H.W0_sub_HA_HB hw)).2 hw_notB hwu
  have hWA1 : H.WA.card ≤ 1 := by
    by_contra h2; push Not at h2
    obtain ⟨w1, hw1⟩ := card_pos.1 (by omega : 0 < H.WA.card)
    have cw := pred_card_le_card_erase (s := H.WA) (a := w1)
    obtain ⟨w2, hw2⟩ := card_pos.1 (show 0 < (H.WA.erase w1).card by omega)
    rw [mem_erase] at hw2; obtain ⟨hw21, hw2⟩ := hw2; have hw12 := hw21.symm
    have ow1 := H.W_O (mem_inter.1 hw1).1; have ow2 := H.W_O (mem_inter.1 hw2).1
    have hx1_notA : x1 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hx1B
    have hx2_notA : x2 ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hx2B
    have h1x1 : x1 ≠ w1 := fun h => (mem_sdiff.1 (mem_inter.1 hw1).1).2 (by rw [← h]; exact mem_union_left _ hx1A)
    have h2x1 : x1 ≠ w2 := fun h => (mem_sdiff.1 (mem_inter.1 hw2).1).2 (by rw [← h]; exact mem_union_left _ hx1A)
    have h1x2 : x2 ≠ w1 := fun h => (mem_sdiff.1 (mem_inter.1 hw1).1).2 (by rw [← h]; exact mem_union_left _ hx2A)
    have h2x2 : x2 ≠ w2 := fun h => (mem_sdiff.1 (mem_inter.1 hw2).1).2 (by rw [← h]; exact mem_union_left _ hx2A)
    have hbl_ex : ∃ x w wa, x ∈ H.GA' ∧ x ∈ H.UB ∧ x ≠ u ∧ H.GA x = H.GA x1 ∧
        w ∈ H.WA ∧ wa ∈ H.WA ∧ w ≠ wa ∧ (c H.Bl).Adj x w := by
      by_cases b11 : (c H.Bl).Adj x1 w1; exact ⟨x1, w1, w2, hx1, hx1B, hx1u, rfl, hw1, hw2, hw12, b11⟩
      by_cases b12 : (c H.Bl).Adj x1 w2; exact ⟨x1, w2, w1, hx1, hx1B, hx1u, rfl, hw2, hw1, hw21, b12⟩
      by_cases b21 : (c H.Bl).Adj x2 w1; exact ⟨x2, w1, w2, hx2, hx2B, hx2u, hGA_eq.symm, hw1, hw2, hw12, b21⟩
      by_cases b22 : (c H.Bl).Adj x2 w2; exact ⟨x2, w2, w1, hx2, hx2B, hx2u, hGA_eq.symm, hw2, hw1, hw21, b22⟩
      exact False.elim (H.WA2_R1_not_UA_le1 hw1 hw2 hw12 ox1 ox2 hx1_notA hx2_notA h1x1 h2x1 h1x2 h2x2 hx12 b11 b12 b21 b22)
    obtain ⟨x, w, wa, hx, hxB, hxu, hGAx_eq, hw, hwa, hwwa, eb_xw⟩ := hbl_ex
    have ox := H.GA2_O (mem_sdiff.1 hx).1
    have ow := H.W_O (mem_inter.1 hw).1; have owa := H.W_O (mem_inter.1 hwa).1
    have hge := H.gEdge_GA hzA huA hx1A hzu hzx1 hx1u.symm eg
    obtain ⟨a2, ha2A, ha2Gz, hGAz⟩ := H.GA_eq_erase hge.1
    have hGAu : H.GA u = H.A.erase a2 := hge.2.1.symm.trans hGAz
    have ha2Gu : a2 ∉ H.GA u := by rw [hGAu]; exact notMem_erase _ _
    obtain ⟨a0, ha0A, ha0Gx1, hGAx1⟩ := H.GA_eq_erase hge.2.2.1
    have ha02 : a0 ≠ a2 := fun h => hge.2.2.2 (by rw [hGAx1, hGAz, h])
    have ha0Gz : a0 ∈ H.GA z := by rw [hGAz]; exact mem_erase.2 ⟨ha02, ha0A⟩
    have hx_notA : x ∉ H.UA := fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hxB
    have ha0Rx : a0 ∈ H.RA x := H.mem_RA_of_not_UA ox ha0A (by rw [hGAx_eq, hGAx1]; exact notMem_erase _ _) hx_notA
    obtain ⟨bs, hbsBw⟩ := (mem_filter.1 (mem_inter.1 hw).2).2; have hbsB := (mem_nb.1 hbsBw).1
    obtain ⟨bx, hbxBx⟩ := (mem_filter.1 hxB).2
    have hbsBx : bs ∈ H.BB x := (H.F2B ox ow eb_xw.ne eb_xw hbxBx hbsBw) ▸ hbxBx
    have hBBw_sub : ∀ b ∈ H.BB w, b = bs := fun b hb => (H.F2B ox ow eb_xw.ne eb_xw hbsBx hb).symm
    have hBBx_sub : ∀ b ∈ H.BB x, b = bs := fun b hb => H.F2B ox ow eb_xw.ne eb_xw hb hbsBw
    obtain ⟨b1, hb1B, hb1s⟩ := other3 H.cB (a := bs)
    obtain ⟨b2, hb2B, hb2s, hb21⟩ := third3 H.cB (a := bs) (a' := b1)
    have hRBw_ne : (H.RB w).Nonempty := by
      by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
      have h1 : b1 ∈ H.GB w := mem_nb.2 ⟨hb1B, H.isG (H.neOB ow hb1B)
        (fun er => by have : b1 ∈ H.RB w := mem_nb.2 ⟨hb1B, er⟩; rw [hem] at this; exact notMem_empty _ this)
        (fun eb => hb1s (hBBw_sub b1 (mem_nb.2 ⟨hb1B, eb⟩)))⟩
      have h2 : b2 ∈ H.GB w := mem_nb.2 ⟨hb2B, H.isG (H.neOB ow hb2B)
        (fun er => by have : b2 ∈ H.RB w := mem_nb.2 ⟨hb2B, er⟩; rw [hem] at this; exact notMem_empty _ this)
        (fun eb => hb2s (hBBw_sub b2 (mem_nb.2 ⟨hb2B, eb⟩)))⟩
      have hc2 : 2 ≤ (H.GB w).card := by
        have := card_le_card (show ({b1, b2} : Finset _) ⊆ H.GB w from fun v hv => by
          rcases mem_insert.1 hv with rfl | hv; exact h1; rw [mem_singleton.1 hv]; exact h2)
        rw [card_pair hb21.symm] at this; exact this
      have := H.W_gB_le1 (mem_inter.1 hw).1; omega
    have hRBx_ne : (H.RB x).Nonempty := by
      by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
      have h1 : b1 ∈ H.GB x := mem_nb.2 ⟨hb1B, H.isG (H.neOB ox hb1B)
        (fun er => by have : b1 ∈ H.RB x := mem_nb.2 ⟨hb1B, er⟩; rw [hem] at this; exact notMem_empty _ this)
        (fun eb => hb1s (hBBx_sub b1 (mem_nb.2 ⟨hb1B, eb⟩)))⟩
      have h2 : b2 ∈ H.GB x := mem_nb.2 ⟨hb2B, H.isG (H.neOB ox hb2B)
        (fun er => by have : b2 ∈ H.RB x := mem_nb.2 ⟨hb2B, er⟩; rw [hem] at this; exact notMem_empty _ this)
        (fun eb => hb2s (hBBx_sub b2 (mem_nb.2 ⟨hb2B, eb⟩)))⟩
      have hc2 : 2 ≤ (H.GB x).card := by
        have := card_le_card (show ({b1, b2} : Finset _) ⊆ H.GB x from fun v hv => by
          rcases mem_insert.1 hv with rfl | hv; exact h1; rw [mem_singleton.1 hv]; exact h2)
        rw [card_pair hb21.symm] at this; exact this
      exact (mem_sdiff.1 hx).2 (mem_filter.2 ⟨ox, hc2⟩)
    obtain ⟨bw, hbwRw⟩ := hRBw_ne; obtain ⟨bxr, hbxrRx⟩ := hRBx_ne
    obtain ⟨a3, ha3A, hRAw, _, hGAw, hGAwa⟩ := H.WA_pair_struct hw hwa hwwa
    have hRAw_c : (H.RA w).card = 2 := by rw [hRAw, card_erase_of_mem ha3A, H.cA]
    have ha'_ex : ∃ a' ∈ H.RA w, a' ≠ a0 := by
      have : 0 < ((H.RA w).erase a0).card := by
        have := pred_card_le_card_erase (s := H.RA w) (a := a0); omega
      obtain ⟨a', ha'⟩ := card_pos.1 this
      exact ⟨a', (mem_erase.1 ha').2, (mem_erase.1 ha').1⟩
    obtain ⟨a', ha'Rw, ha'0⟩ := ha'_ex
    have hbw_ne_bxr : bw ≠ bxr := fun h =>
      ha'0 (H.R2_cross ow ox eb_xw.ne.symm ha'Rw ha0Rx hbwRw (h ▸ hbxrRx))
    have ha0_notRw : a0 ∉ H.RA w := fun h =>
      hbw_ne_bxr (H.cross_red_C5 ow ox eb_xw.ne.symm h ha0Rx hbwRw hbxrRx)
    have ha3_eq0 : a3 = a0 := by
      by_contra hne
      exact ha0_notRw (by rw [hRAw]; exact mem_erase.2 ⟨Ne.symm hne, ha0A⟩)
    have ha0Gwa : a0 ∈ H.GA wa := by rw [hGAwa, ha3_eq0]; exact mem_singleton_self _
    have huHB : u ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hu, hu_notB⟩)
    have hwu : w ≠ u := fun h => (mem_sdiff.1 (mem_inter.1 hw).1).2 (by rw [h]; exact mem_union_left _ huA)
    have ha2Bu : a2 ∈ H.BA u := mem_nb.2 ⟨ha2A, H.isBl (H.neOA ou ha2A)
      (fun er => by
        have ha2Ru : a2 ∈ H.RA u := mem_nb.2 ⟨ha2A, er⟩
        have h2u := (mem_filter.1 huHB).2
        have hbw_notRu : bw ∉ H.RB u := fun h => by
          have : 0 < ((H.RA w).erase a2).card := by
            have := pred_card_le_card_erase (s := H.RA w) (a := a2); omega
          obtain ⟨a'', ha''⟩ := card_pos.1 this; rw [mem_erase] at ha''
          exact ha''.1 (H.R2_cross ow ou hwu ha''.2 ha2Ru hbwRw h)
        have hbxr_notRu : bxr ∉ H.RB u := fun h =>
          ha02 (H.R2_cross ox ou hxu ha0Rx ha2Ru hbxrRx h)
        have hsub : H.RB u ⊆ (H.B.erase bw).erase bxr := fun b hb =>
          mem_erase.2 ⟨fun h => hbxr_notRu (h ▸ hb), mem_erase.2 ⟨fun h => hbw_notRu (h ▸ hb), (mem_nb.1 hb).1⟩⟩
        have hc := card_le_card hsub
        have hbwB := (mem_nb.1 hbwRw).1; have hbxrB := (mem_nb.1 hbxrRx).1
        rw [card_erase_of_mem (mem_erase.2 ⟨hbw_ne_bxr.symm, hbxrB⟩), card_erase_of_mem hbwB, H.cB] at hc
        omega)
      (fun eg' => ha2Gu (mem_nb.2 ⟨ha2A, eg'⟩))⟩
    have eg_wwa : (c H.G).Adj w wa := H.WA_green_clique hw hwa hwwa
    have hwz : w ≠ z := fun h => (mem_sdiff.1 (mem_inter.1 hw).1).2 (by rw [h]; exact mem_union_left _ hzA)
    have hwaz : wa ≠ z := fun h => (mem_sdiff.1 (mem_inter.1 hwa).1).2 (by rw [h]; exact mem_union_left _ hzA)
    have hwau : wa ≠ u := fun h => (mem_sdiff.1 (mem_inter.1 hwa).1).2 (by rw [h]; exact mem_union_left _ huA)
    have eb_uw : (c H.Bl).Adj u w := H.isBl hwu.symm
      (fun er => by
        have h2u := (mem_filter.1 huHB).2
        have : 0 < ((H.RB u).erase bw).card := by
          have := pred_card_le_card_erase (s := H.RB u) (a := bw); omega
        obtain ⟨b', hb'⟩ := card_pos.1 this; rw [mem_erase] at hb'
        exact hb'.1 (H.R1B ou ow hwu.symm er hb'.2 hbwRw))
      (fun eg_uw => H.cyc H.G
        (L1F.nd5 (H.neOA oz ha0A).symm (H.neOA ou ha0A).symm (H.neOA ow ha0A).symm (H.neOA owa ha0A).symm
          hzu hwz.symm hwaz.symm hwu.symm hwau.symm hwwa)
        (mem_nb.1 ha0Gz).2.symm eg eg_uw eg_wwa (mem_nb.1 ha0Gwa).2)
    exact H.cyc H.Bl
      (L1F.nd5 (H.neAB ha2A hbsB) (H.neOA ox ha2A).symm (H.neOA ow ha2A).symm (H.neOA ou ha2A).symm
        (H.neOB ox hbsB).symm (H.neOB ow hbsB).symm (H.neOB ou hbsB).symm eb_xw.ne hxu hwu)
      (H.bAB a2 ha2A bs hbsB) (mem_nb.1 hbsBx).2.symm eb_xw eb_uw.symm (mem_nb.1 ha2Bu).2
  have hWsum : H.W.card = H.WA.card + H.WB.card + H.W0.card := by
    rw [H.W_eq_union]
    have d1 : Disjoint H.WA H.WB := Finset.disjoint_left.2 fun x h1 h2 =>
      (Finset.disjoint_left.1 H.disj_UA_UB (mem_inter.1 h2).2) (mem_inter.1 h1).2
    have d2 : Disjoint (H.WA ∪ H.WB) H.W0 := Finset.disjoint_left.2 fun x h1 h2 => by
      have h2' := (mem_sdiff.1 (mem_inter.1 h2).2).2
      rcases mem_union.1 h1 with hA | hB
      · exact h2' (mem_union_right _ (mem_inter.1 hA).2)
      · exact h2' (mem_union_left _ (mem_inter.1 hB).2)
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1]
  omega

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

theorem O_card_split : H.GA'.card + H.GB'.card + H.G2.card + H.W.card = 11 := by
  have hU : H.GA2 ∪ H.GB2 = H.GA' ∪ H.GB' ∪ H.G2 := by
    ext x; simp only [GA', GB', G2, mem_union, mem_sdiff, mem_inter]
    tauto
  have hO : H.O = (H.GA2 ∪ H.GB2) ∪ H.W := by
    ext x; simp only [W, mem_union, mem_sdiff]
    constructor
    · intro hx; by_cases h : x ∈ H.GA2 ∨ x ∈ H.GB2; exacts [Or.inl h, Or.inr ⟨hx, h⟩]
    · rintro (h | ⟨h, _⟩)
      · rcases h with hA | hB; exacts [H.GA2_O hA, H.GB2_O hB]
      · exact h
  have hd1 : Disjoint H.GA' H.GB' := Finset.disjoint_left.2 (fun x hx hy => (mem_sdiff.1 hy).2 (mem_sdiff.1 hx).1)
  have hd2 : Disjoint (H.GA' ∪ H.GB') H.G2 := Finset.disjoint_left.2 (fun x hx hz => by
    rcases mem_union.1 hx with hA | hB
    · exact (mem_sdiff.1 hA).2 (mem_inter.1 hz).2
    · exact (mem_sdiff.1 hB).2 (mem_inter.1 hz).1)
  have hd3 : Disjoint (H.GA2 ∪ H.GB2) H.W := Finset.disjoint_left.2 (fun x hx hw => (mem_sdiff.1 hw).2 hx)
  have h11 := H.card_O
  rw [hO, card_union_of_disjoint hd3, hU, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at h11
  exact h11

theorem L_II1c {z u x1 y1 : Fin 17}
    (hz : z ∈ H.G2) (hu : u ∈ H.GA') (hx1 : x1 ∈ H.GA') (hy1 : y1 ∈ H.GA')
    (egzu : (c H.G).Adj z u) (egxy : (c H.G).Adj x1 y1)
    (hux1 : u ≠ x1) (huy1 : u ≠ y1) (hGB3 : 3 ≤ H.GB'.card) : False := by
  have hzA := (mem_inter.1 hz).1; have hzB2 := (mem_inter.1 hz).2
  have huA := (mem_sdiff.1 hu).1; have hx1A := (mem_sdiff.1 hx1).1; have hy1A := (mem_sdiff.1 hy1).1
  have oz := H.GA2_O hzA; have ou := H.GA2_O huA; have ox1 := H.GA2_O hx1A; have oy1 := H.GA2_O hy1A
  have hzu : z ≠ u := egzu.ne; have hx1y1 : x1 ≠ y1 := egxy.ne
  have hzx1 : z ≠ x1 := fun h => (mem_sdiff.1 hx1).2 (h ▸ hzB2)
  have hzy1 : z ≠ y1 := fun h => (mem_sdiff.1 hy1).2 (h ▸ hzB2)
  obtain ⟨a0, a1, a2, ha0A, ha1A, ha2A, ha01, ha12, ha02, hGAz, hGAx1, hGAy1,
    ha0Gz, ha1Gz, ha2Gz, ha1Gx1, ha2Gx1, ha0Gx1, ha1Gy1, ha2Gy1, ha0Gy1⟩ := H.GA2_edge_coords hz hx1 hy1 egxy
  have hGAu : H.GA u = H.A.erase a2 :=
    (H.gEdge_GA hzA huA hx1A hzu hzx1 hux1 egzu).2.1.symm.trans hGAz
  have ha0Gu : a0 ∈ H.GA u := by rw [hGAu]; exact mem_erase.2 ⟨ha02, ha0A⟩
  have ha1Gu : a1 ∈ H.GA u := by rw [hGAu]; exact mem_erase.2 ⟨ha12, ha1A⟩
  have ha2Gu : a2 ∉ H.GA u := by rw [hGAu]; exact notMem_erase _ _
  have hng_zx1 : ¬ (c H.G).Adj z x1 := fun eg => hux1 (H.GA2_deg_le1 hzA huA hx1A egzu eg)
  have hng_zy1 : ¬ (c H.G).Adj z y1 := fun eg => huy1 (H.GA2_deg_le1 hzA huA hy1A egzu eg)
  have hng_ux1 : ¬ (c H.G).Adj u x1 := fun eg => hzx1 (H.GA2_deg_le1 huA hzA hx1A egzu.symm eg)
  have hng_uy1 : ¬ (c H.G).Adj u y1 := fun eg => hzy1 (H.GA2_deg_le1 huA hzA hy1A egzu.symm eg)
  obtain ⟨v1, hv1⟩ := card_pos.1 (by omega : 0 < H.GB'.card)
  obtain ⟨v2, hv2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GB') (a := v1); omega : 0 < (H.GB'.erase v1).card)
  rw [mem_erase] at hv2'; obtain ⟨hv21, hv2⟩ := hv2'
  obtain ⟨v3, hv3'⟩ := card_pos.1 (by have := erase2 H.GB' v1 v2; omega : 0 < ((H.GB'.erase v1).erase v2).card)
  rw [mem_erase, mem_erase] at hv3'; obtain ⟨hv32, hv31, hv3⟩ := hv3'
  have hGAv_not01 : ∀ v ∈ H.GB', a0 ∉ H.GA v ∧ a1 ∉ H.GA v := by
    intro v hv
    have hvB := (mem_sdiff.1 hv).1; have ov := H.GB2_O hvB
    have hzv : z ≠ v := fun h => (mem_sdiff.1 hv).2 (h ▸ hzA)
    have huv : u ≠ v := fun h => (mem_sdiff.1 hv).2 (h ▸ huA)
    obtain ⟨b, hb⟩ := H.GB_inter_nonempty hzB2 hvB; rw [mem_inter] at hb; have hbB := (mem_nb.1 hb.1).1
    have hk : ∀ a, a ∈ H.GA u → a ∉ H.GA v := fun a hau hav => by
      have haA := (mem_nb.1 hau).1
      exact H.cyc H.G
        (L1F.nd5 (H.neOA ov haA).symm (H.neAB haA hbB) (H.neOA oz haA).symm (H.neOA ou haA).symm
          (H.neOB ov hbB) hzv.symm huv.symm (H.neOB oz hbB).symm (H.neOB ou hbB).symm hzu)
        (mem_nb.1 hav).2.symm (mem_nb.1 hb.2).2 (mem_nb.1 hb.1).2.symm egzu (mem_nb.1 hau).2
    exact ⟨hk a0 ha0Gu, hk a1 ha1Gu⟩
  have hxy_UB : x1 ∈ H.UB ∧ y1 ∈ H.UB := by
    have hkill_notUB : ∀ p q, p ∈ H.GA' → q ∈ H.GA' → (c H.G).Adj p q →
        u ≠ p → u ≠ q → H.GA p = H.A.erase a0 → H.GA q = H.A.erase a0 →
        p ∉ H.UB → False := by
      intro p q hp hq egpq hup huq hGAp hGAq hp_notB
      have hpA := (mem_sdiff.1 hp).1; have hqA := (mem_sdiff.1 hq).1
      have op := H.GA2_O hpA; have oq := H.GA2_O hqA
      have hzp : z ≠ p := fun h => (mem_sdiff.1 hp).2 (h ▸ hzB2)
      have hzq : z ≠ q := fun h => (mem_sdiff.1 hq).2 (h ▸ hzB2)
      have hng_up : ¬ (c H.G).Adj u p := fun eg => hzp (H.GA2_deg_le1 huA hzA hpA egzu.symm eg)
      have hng_uq : ¬ (c H.G).Adj u q := fun eg => hzq (H.GA2_deg_le1 huA hzA hqA egzu.symm eg)
      have hpHB : p ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hp, hp_notB⟩)
      have huB : u ∈ H.UB := by
        by_contra hu_notB
        exact H.Q2_not_UB_no_HB hz hp hq egpq hp_notB (H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hu, hu_notB⟩)) hu_notB hup huq
      have ha2Ru : a2 ∈ H.RA u := H.mem_RA_of_not_UA ou ha2A ha2Gu (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) huB)
      have ha0Gp : a0 ∉ H.GA p := by rw [hGAp]; exact notMem_erase _ _
      have ha0Gq : a0 ∉ H.GA q := by rw [hGAq]; exact notMem_erase _ _
      by_cases hqB : q ∈ H.UB
      · have ha0Rq : a0 ∈ H.RA q := H.mem_RA_of_not_UA oq ha0A ha0Gq (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hqB)
        have ebuq : (c H.Bl).Adj u q := H.isBl huq (fun er => ha02.symm (H.R1A ou oq huq er ha2Ru ha0Rq)) hng_uq
        obtain ⟨b0, hb0B, hBBu, hBBq⟩ := H.blue_UB_eq_singleton huB hqB ebuq
        have hGu1 : (H.GB u).card ≤ 1 := by
          have hnot := (mem_sdiff.1 hu).2; have : ¬ 2 ≤ (H.GB u).card := fun h => hnot (mem_filter.2 ⟨ou, h⟩); omega
        have hGq1 : (H.GB q).card ≤ 1 := by
          have hnot := (mem_sdiff.1 hq).2; have : ¬ 2 ≤ (H.GB q).card := fun h => hnot (mem_filter.2 ⟨oq, h⟩); omega
        obtain ⟨bu, hbu⟩ := card_pos.1 (by have hs := H.sumB ou; rw [hBBu, card_singleton] at hs; omega : 0 < (H.RB u).card)
        obtain ⟨b1, hb1⟩ := card_pos.1 (by have hs := H.sumB oq; rw [hBBq, card_singleton] at hs; omega : 0 < (H.RB q).card)
        have hb1B := (mem_nb.1 hb1).1
        have ebup : (c H.Bl).Adj u p := H.isBl hup (fun er => by
          obtain ⟨bp, hbp'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RB p) (a := bu); have := H.HB_card hpHB; omega : 0 < ((H.RB p).erase bu).card)
          rw [mem_erase] at hbp'; exact hbp'.1 (H.R1B op ou hup.symm er.symm hbp'.2 hbu)) hng_up
        rcases H.cov p a0 (H.neOA op ha0A) with erpa0 | ebpa0 | egpa0
        · obtain ⟨b', hb'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RB p) (a := b1); have := H.HB_card hpHB; omega : 0 < ((H.RB p).erase b1).card)
          rw [mem_erase] at hb'; obtain ⟨hb'1, hb'p⟩ := hb'; have hb'B := (mem_nb.1 hb'p).1
          exact H.cyc H.R
            (L1F.nd5 (H.neOA op ha0A).symm (H.neAB ha0A hb'B) (H.neAB ha0A hb1B) (H.neOA oq ha0A).symm
              (H.neOB op hb'B) (H.neOB op hb1B) egpq.ne hb'1 (H.neOB oq hb'B).symm (H.neOB oq hb1B).symm)
            erpa0.symm (mem_nb.1 hb'p).2 (H.rB b' hb'B b1 hb1B hb'1) (mem_nb.1 hb1).2.symm (mem_nb.1 ha0Rq).2
        · have hb0q : b0 ∈ H.BB q := by rw [hBBq]; exact mem_singleton_self b0
          exact H.cyc H.Bl
            (L1F.nd5 (H.neAB ha0A hb0B) (H.neOA oq ha0A).symm (H.neOA ou ha0A).symm (H.neOA op ha0A).symm
              (H.neOB oq hb0B).symm (H.neOB ou hb0B).symm (H.neOB op hb0B).symm huq.symm egpq.ne.symm hup)
            (H.bAB a0 ha0A b0 hb0B) (mem_nb.1 hb0q).2.symm ebuq.symm ebup ebpa0
        · exact ha0Gp (mem_nb.2 ⟨ha0A, egpa0⟩)
      · have hqHB : q ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hq, hqB⟩)
        have hR2B := H.R2B op oq egpq.ne (H.HB_card hpHB) (H.HB_card hqHB)
        obtain ⟨b1, hb1p⟩ := card_pos.1 (by have := hR2B.2; omega : 0 < (H.RB p).card)
        obtain ⟨b2, hb2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.RB p) (a := b1); have := hR2B.2; omega : 0 < ((H.RB p).erase b1).card)
        rw [mem_erase] at hb2'; obtain ⟨hb21, hb2p⟩ := hb2'
        have hb1q : b1 ∈ H.RB q := hR2B.1 ▸ hb1p; have hb2q : b2 ∈ H.RB q := hR2B.1 ▸ hb2p
        have hb1B := (mem_nb.1 hb1p).1; have hb2B := (mem_nb.1 hb2p).1
        have ov1 := H.GB2_O (mem_sdiff.1 hv1).1
        have hv1p : v1 ≠ p := fun h => (mem_sdiff.1 hv1).2 (h ▸ hpA)
        have hv1q : v1 ≠ q := fun h => (mem_sdiff.1 hv1).2 (h ▸ hqA)
        have hv1u : v1 ≠ u := fun h => (mem_sdiff.1 hv1).2 (h ▸ huA)
        have hng_v1p : ¬ (c H.G).Adj v1 p := fun eg => H.no_cross_of_G2 hz hp hv1 eg.symm
        have hng_v1q : ¬ (c H.G).Adj v1 q := fun eg => H.no_cross_of_G2 hz hq hv1 eg.symm
        have hng_v1u : ¬ (c H.G).Adj v1 u := fun eg => H.no_cross_of_G2 hz hu hv1 eg.symm
        have hnot_bothR : ¬ ((c H.R).Adj v1 p ∧ (c H.R).Adj v1 q) := fun ⟨erp, erq⟩ =>
          H.cyc H.R
            (L1F.nd5 (H.neOB op hb1B).symm (H.neOB ov1 hb1B).symm (H.neOB oq hb1B).symm hb21.symm
              hv1p.symm egpq.ne (H.neOB op hb2B) hv1q (H.neOB ov1 hb2B) (H.neOB oq hb2B))
            (mem_nb.1 hb1p).2.symm erp.symm erq (mem_nb.1 hb2q).2 (H.rB b1 hb1B b2 hb2B hb21.symm).symm
        have hBA_pq : a0 ∈ H.BA p ∨ a0 ∈ H.BA q := by
          by_contra h; push Not at h
          have hpR : a0 ∈ H.RA p := mem_nb.2 ⟨ha0A, H.isR (H.neOA op ha0A) (fun eb => h.1 (mem_nb.2 ⟨ha0A, eb⟩)) (fun eg => ha0Gp (mem_nb.2 ⟨ha0A, eg⟩))⟩
          have hqR : a0 ∈ H.RA q := mem_nb.2 ⟨ha0A, H.isR (H.neOA oq ha0A) (fun eb => h.2 (mem_nb.2 ⟨ha0A, eb⟩)) (fun eg => ha0Gq (mem_nb.2 ⟨ha0A, eg⟩))⟩
          exact H.HB_RA_le1 hpHB hqHB egpq.ne ⟨a0, hpR⟩ ⟨a0, hqR⟩
        have hkill_sym : ∀ r1 r2, r1 ∈ H.GA' → r2 ∈ H.GA' → r1 ≠ r2 →
            r1 ∈ H.HB → r2 ∈ H.HB → a0 ∈ H.BA r1 → a0 ∉ H.GA r2 →
            b1 ∈ H.RB r1 → b1 ∈ H.RB r2 → b2 ∈ H.RB r2 →
            u ≠ r1 → u ≠ r2 → ¬ (c H.G).Adj u r2 →
            v1 ≠ r1 → v1 ≠ r2 → ¬ (c H.G).Adj v1 r1 → ¬ (c H.G).Adj v1 r2 →
            ¬ ((c H.R).Adj v1 r1 ∧ (c H.R).Adj v1 r2) → False := by
          intro r1 r2 hr1 hr2 hr12 hr1HB hr2HB ha0Br1 ha0Gr2 hb1r1 hb1r2 hb2r2 hur1 hur2 hng_ur2 hv1r1 hv1r2 hng_v1r1 hng_v1r2 hnbR
          have or1 := H.GA2_O (mem_sdiff.1 hr1).1; have or2 := H.GA2_O (mem_sdiff.1 hr2).1
          obtain ⟨bu, hbu⟩ := (mem_filter.1 huB).2; have hbuB := (mem_nb.1 hbu).1
          have hR_v1r1 : (c H.R).Adj v1 r1 := by
            refine H.isR hv1r1 (fun ebv1r1 => ?_) hng_v1r1
            rcases H.cov v1 u hv1u with erv1u | ebv1u | egv1u
            · have ha0v1 : a0 ∈ H.BA v1 := mem_nb.2 ⟨ha0A, H.isBl (H.neOA ov1 ha0A)
                (fun er => ha02 (H.R1A ov1 ou hv1u erv1u (mem_nb.2 ⟨ha0A, er⟩) ha2Ru)) (fun eg => (hGAv_not01 v1 hv1).1 (mem_nb.2 ⟨ha0A, eg⟩))⟩
              have ha1v1 : a1 ∈ H.BA v1 := mem_nb.2 ⟨ha1A, H.isBl (H.neOA ov1 ha1A)
                (fun er => ha12 (H.R1A ov1 ou hv1u erv1u (mem_nb.2 ⟨ha1A, er⟩) ha2Ru)) (fun eg => (hGAv_not01 v1 hv1).2 (mem_nb.2 ⟨ha1A, eg⟩))⟩
              obtain ⟨_, _, hv1_eq, _⟩ := H.blue_UA_eq_singleton (mem_filter.2 ⟨ov1, ⟨a0, ha0v1⟩⟩) (mem_filter.2 ⟨or1, ⟨a0, ha0Br1⟩⟩) ebv1r1
              have h2 : 2 ≤ (H.BA v1).card := by
                have hc := card_le_card (show ({a0, a1} : Finset (Fin 17)) ⊆ H.BA v1 by
                  intro a ha; simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> assumption)
                rwa [card_pair ha01] at hc
              rw [hv1_eq, card_singleton] at h2; omega
            · exact H.cyc H.Bl
                (L1F.nd5 (H.neAB ha0A hbuB) (H.neOA ou ha0A).symm (H.neOA ov1 ha0A).symm (H.neOA or1 ha0A).symm
                  (H.neOB ou hbuB).symm (H.neOB ov1 hbuB).symm (H.neOB or1 hbuB).symm hv1u.symm hur1 hv1r1)
                (H.bAB a0 ha0A bu hbuB) (mem_nb.1 hbu).2.symm ebv1u.symm ebv1r1 (mem_nb.1 ha0Br1).2
            · exact hng_v1u egv1u
          have ebv1r2 : (c H.Bl).Adj v1 r2 := H.isBl hv1r2 (fun er => hnbR ⟨hR_v1r1, er⟩) hng_v1r2
          have ha0Rr2 : a0 ∈ H.RA r2 := by
            refine mem_nb.2 ⟨ha0A, H.isR (H.neOA or2 ha0A) (fun eb => ?_) (fun eg => ha0Gr2 (mem_nb.2 ⟨ha0A, eg⟩))⟩
            rcases H.cov v1 u hv1u with erv1u | ebv1u | egv1u
            · have ha0v1 : a0 ∈ H.BA v1 := mem_nb.2 ⟨ha0A, H.isBl (H.neOA ov1 ha0A)
                (fun er => ha02 (H.R1A ov1 ou hv1u erv1u (mem_nb.2 ⟨ha0A, er⟩) ha2Ru)) (fun eg => (hGAv_not01 v1 hv1).1 (mem_nb.2 ⟨ha0A, eg⟩))⟩
              have ha1v1 : a1 ∈ H.BA v1 := mem_nb.2 ⟨ha1A, H.isBl (H.neOA ov1 ha1A)
                (fun er => ha12 (H.R1A ov1 ou hv1u erv1u (mem_nb.2 ⟨ha1A, er⟩) ha2Ru)) (fun eg => (hGAv_not01 v1 hv1).2 (mem_nb.2 ⟨ha1A, eg⟩))⟩
              obtain ⟨_, _, hv1_eq, _⟩ := H.blue_UA_eq_singleton (mem_filter.2 ⟨ov1, ⟨a0, ha0v1⟩⟩) (mem_filter.2 ⟨or2, ⟨a0, mem_nb.2 ⟨ha0A, eb⟩⟩⟩) ebv1r2
              have h2 : 2 ≤ (H.BA v1).card := by
                have hc := card_le_card (show ({a0, a1} : Finset (Fin 17)) ⊆ H.BA v1 by
                  intro a ha; simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> assumption)
                rwa [card_pair ha01] at hc
              rw [hv1_eq, card_singleton] at h2; omega
            · exact H.cyc H.Bl
                (L1F.nd5 (H.neAB ha0A hbuB) (H.neOA ou ha0A).symm (H.neOA ov1 ha0A).symm (H.neOA or2 ha0A).symm
                  (H.neOB ou hbuB).symm (H.neOB ov1 hbuB).symm (H.neOB or2 hbuB).symm hv1u.symm hur2 hv1r2)
                (H.bAB a0 ha0A bu hbuB) (mem_nb.1 hbu).2.symm ebv1u.symm ebv1r2 eb
            · exact hng_v1u egv1u
          have ebur2 : (c H.Bl).Adj u r2 := H.isBl hur2 (fun er => ha02.symm (H.R1A ou or2 hur2 er ha2Ru ha0Rr2)) hng_ur2
          have hBAv1 : H.BA v1 = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro a ha; have haA := (mem_nb.1 ha).1
            exact H.cyc H.Bl
              (L1F.nd5 (H.neAB haA hbuB) (H.neOA ou haA).symm (H.neOA or2 haA).symm (H.neOA ov1 haA).symm
                (H.neOB ou hbuB).symm (H.neOB or2 hbuB).symm (H.neOB ov1 hbuB).symm hur2 hv1u.symm hv1r2.symm)
              (H.bAB a haA bu hbuB) (mem_nb.1 hbu).2.symm ebur2 ebv1r2.symm (mem_nb.1 ha).2
          have ha0Rv1 : a0 ∈ H.RA v1 := mem_nb.2 ⟨ha0A, H.isR (H.neOA ov1 ha0A)
            (fun eb => (eq_empty_iff_forall_notMem.1 hBAv1 a0) (mem_nb.2 ⟨ha0A, eb⟩))
            (fun eg => (hGAv_not01 v1 hv1).1 (mem_nb.2 ⟨ha0A, eg⟩))⟩
          exact H.cyc H.R
            (L1F.nd5 (H.neOA or2 ha0A).symm (H.neAB ha0A hb1B) (H.neOA or1 ha0A).symm (H.neOA ov1 ha0A).symm
              (H.neOB or2 hb1B) hr12.symm hv1r2.symm (H.neOB or1 hb1B).symm (H.neOB ov1 hb1B).symm hv1r1.symm)
            (mem_nb.1 ha0Rr2).2.symm (mem_nb.1 hb1r2).2 (mem_nb.1 hb1r1).2.symm hR_v1r1.symm (mem_nb.1 ha0Rv1).2
        rcases hBA_pq with hpBA | hqBA
        · exact hkill_sym p q hp hq egpq.ne hpHB hqHB hpBA ha0Gq hb1p hb1q hb2q hup huq hng_uq hv1p hv1q hng_v1p hng_v1q hnot_bothR
        · exact hkill_sym q p hq hp egpq.ne.symm hqHB hpHB hqBA ha0Gp hb1q hb1p hb2p huq hup hng_up hv1q hv1p hng_v1q hng_v1p (fun ⟨h1, h2⟩ => hnot_bothR ⟨h2, h1⟩)
    exact ⟨by by_contra h; exact hkill_notUB x1 y1 hx1 hy1 egxy hux1 huy1 hGAx1 hGAy1 h,
           by by_contra h; exact hkill_notUB y1 x1 hy1 hx1 egxy.symm huy1 hux1 hGAy1 hGAx1 h⟩
  obtain ⟨hx1B, hy1B⟩ := hxy_UB
  have ha0Rx1 : a0 ∈ H.RA x1 := H.mem_RA_of_not_UA ox1 ha0A ha0Gx1 (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hx1B)
  have ha0Ry1 : a0 ∈ H.RA y1 := H.mem_RA_of_not_UA oy1 ha0A ha0Gy1 (fun h => (Finset.disjoint_left.1 H.disj_UA_UB h) hy1B)
  have hBB_inter : (H.BB x1 ∩ H.BB y1).Nonempty := by
    by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
    have hkill_Rpair : ∀ bx by_, bx ∈ H.RB x1 → by_ ∈ H.RB y1 → bx ≠ by_ → False := fun bx by_ hbx hby hne => by
      have hbxB := (mem_nb.1 hbx).1; have hbyB := (mem_nb.1 hby).1
      exact H.cyc H.R
        (L1F.nd5 hne (H.neOB oy1 hbxB).symm (H.neAB ha0A hbxB).symm (H.neOB ox1 hbxB).symm
          (H.neOB oy1 hbyB).symm (H.neAB ha0A hbyB).symm (H.neOB ox1 hbyB).symm (H.neOA oy1 ha0A) hx1y1.symm (H.neOA ox1 ha0A).symm)
        (H.rB bx hbxB by_ hbyB hne) (mem_nb.1 hby).2.symm (mem_nb.1 ha0Ry1).2 (mem_nb.1 ha0Rx1).2.symm (mem_nb.1 hbx).2
    have hkill_G : ∀ p q bp bq, p ∈ H.GA' → q ∈ H.GA' → (c H.G).Adj p q →
        p ∈ H.UB → q ∈ H.UB → H.BB p ∩ H.BB q = ∅ →
        H.GA p = H.A.erase a0 → H.GA q = H.A.erase a0 →
        a0 ∈ H.RA p → a0 ∈ H.RA q →
        u ≠ q → ¬ (c H.G).Adj u q →
        bp ∈ H.BB p → bq ∈ H.BB q → bq ∈ H.GB p → False := by
      intro p q bp bq hp hq egpq hpB hqB hdisj hGAp hGAq ha0Rp ha0Rq huq hng_uq hbp hbq hbqGp
      have hpA := (mem_sdiff.1 hp).1; have hqA := (mem_sdiff.1 hq).1
      have op := H.GA2_O hpA; have oq := H.GA2_O hqA
      have hbpB := (mem_nb.1 hbp).1; have hbqB := (mem_nb.1 hbq).1
      have hbpq : bp ≠ bq := fun h => by
        have : bp ∈ H.BB p ∩ H.BB q := mem_inter.2 ⟨hbp, h ▸ hbq⟩; rw [hdisj] at this; exact notMem_empty _ this
      obtain ⟨b3, hb3B, hb3p, hb3q⟩ := third3 H.cB (a := bp) (a' := bq)
      have hzp : z ≠ p := fun h => (mem_sdiff.1 hp).2 (h ▸ hzB2)
      have hzq : z ≠ q := fun h => (mem_sdiff.1 hq).2 (h ▸ hzB2)
      have hnucZ := H.nuclear_GA hpA hqA hzA egpq.ne hzp.symm hzq.symm egpq
      have hnucU := H.nuclear_GA hpA hqA huA egpq.ne (fun h => hng_uq (h ▸ egpq)) huq.symm egpq
      have hbq_notGz : bq ∉ H.GB z := fun h => (Finset.disjoint_left.1 hnucZ.1 hbqGp) h
      have hGBz_eq : H.GB z = H.B.erase bq := eq_of_subset_of_card_le
        (fun b hb => mem_erase.2 ⟨fun h => hbq_notGz (h ▸ hb), (mem_nb.1 hb).1⟩)
        (by rw [card_erase_of_mem hbqB, H.cB]; exact (mem_filter.1 hzB2).2)
      have hbpGz : bp ∈ H.GB z := by rw [hGBz_eq]; exact mem_erase.2 ⟨hbpq, hbpB⟩
      have hb3Gz : b3 ∈ H.GB z := by rw [hGBz_eq]; exact mem_erase.2 ⟨hb3q, hb3B⟩
      have hGBq0 : H.GB q = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro b hb
        have hbB := (mem_nb.1 hb).1
        by_cases h1 : b = bq
        · exact H.dBG _ _ ⟨(mem_nb.1 hbq).2, (mem_nb.1 (h1 ▸ hb)).2⟩
        · exact (Finset.disjoint_left.1 hnucZ.2 hb) (by rw [hGBz_eq]; exact mem_erase.2 ⟨h1, hbB⟩)
      by_cases huB : u ∈ H.UB
      · have hGq2 : (H.GA q).card = 2 := by rw [hGAq, card_erase_of_mem ha0A, H.cA]
        have hGu2 : (H.GA u).card = 2 := by rw [hGAu, card_erase_of_mem ha2A, H.cA]
        have hGne : H.GA q ≠ H.GA u := fun h => by
          have : a0 ∈ H.GA q := h ▸ ha0Gu; rw [hGAq] at this; exact (mem_erase.1 this).1 rfl
        have hGuB : (H.GB u).card ≤ 1 := by
          have hnot := (mem_sdiff.1 hu).2; have : ¬ 2 ≤ (H.GB u).card := fun h => hnot (mem_filter.2 ⟨ou, h⟩); omega
        exact H.not_UB_pair_diff_GA hqA huA hqB huB hGq2 hGu2 hGne (fun eg => hng_uq eg.symm) hGBq0 hGuB
      ·
        have hbpRq : bp ∈ H.RB q := mem_nb.2 ⟨hbpB, H.isR (H.neOB oq hbpB)
          (fun eb => by have : bp ∈ H.BB p ∩ H.BB q := mem_inter.2 ⟨hbp, mem_nb.2 ⟨hbpB, eb⟩⟩; rw [hdisj] at this; exact notMem_empty _ this)
          (fun eg => by have h : bp ∈ H.GB q := mem_nb.2 ⟨hbpB, eg⟩; rw [hGBq0] at h; exact notMem_empty _ h)⟩
        by_cases h3Bq : b3 ∈ H.BB q
        ·
          have hb3Rp : b3 ∈ H.RB p := mem_nb.2 ⟨hb3B, H.isR (H.neOB op hb3B)
            (fun eb => by have : b3 ∈ H.BB p ∩ H.BB q := mem_inter.2 ⟨mem_nb.2 ⟨hb3B, eb⟩, h3Bq⟩; rw [hdisj] at this; exact notMem_empty _ this)
            (fun eg => (Finset.disjoint_left.1 hnucZ.1 (mem_nb.2 ⟨hb3B, eg⟩)) hb3Gz)⟩
          exact H.cyc H.R
            (L1F.nd5 hb3p (H.neOB oq hb3B).symm (H.neAB ha0A hb3B).symm (H.neOB op hb3B).symm
              (H.neOB oq hbpB).symm (H.neAB ha0A hbpB).symm (H.neOB op hbpB).symm (H.neOA oq ha0A) egpq.ne.symm (H.neOA op ha0A).symm)
            (H.rB b3 hb3B bp hbpB hb3p) (mem_nb.1 hbpRq).2.symm (mem_nb.1 ha0Rq).2 (mem_nb.1 ha0Rp).2.symm (mem_nb.1 hb3Rp).2
        ·
          have hb3Rq : b3 ∈ H.RB q := mem_nb.2 ⟨hb3B, H.isR (H.neOB oq hb3B)
            (fun eb => h3Bq (mem_nb.2 ⟨hb3B, eb⟩))
            (fun eg => by have h : b3 ∈ H.GB q := mem_nb.2 ⟨hb3B, eg⟩; rw [hGBq0] at h; exact notMem_empty _ h)⟩
          have hqHB : q ∈ H.HB := mem_filter.2 ⟨oq, by
            have hc := card_le_card (show ({bp, b3} : Finset (Fin 17)) ⊆ H.RB q by
              intro b hb; simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl <;> assumption)
            rwa [card_pair hb3p.symm] at hc⟩
          have huHB : u ∈ H.HB := H.GA'_not_UB_sub_HB (mem_sdiff.2 ⟨hu, huB⟩)
          have hR2 := H.R2B oq ou huq.symm (H.HB_card hqHB) (H.HB_card huHB)
          have hbq_notRu : bq ∉ H.RB u := fun h => H.dRB _ _ ⟨(mem_nb.1 (hR2.1.symm ▸ h)).2, (mem_nb.1 hbq).2⟩
          have hbqGu : bq ∈ H.GB u := mem_nb.2 ⟨hbqB, H.isG (H.neOB ou hbqB)
            (fun er => hbq_notRu (mem_nb.2 ⟨hbqB, er⟩)) (fun eb => huB (mem_filter.2 ⟨ou, ⟨bq, mem_nb.2 ⟨hbqB, eb⟩⟩⟩))⟩
          exact (Finset.disjoint_left.1 hnucU.1 hbqGp) hbqGu
    obtain ⟨b1, hb1⟩ := (mem_filter.1 hx1B).2; obtain ⟨b2, hb2⟩ := (mem_filter.1 hy1B).2
    have hb1B := (mem_nb.1 hb1).1; have hb2B := (mem_nb.1 hb2).1
    have hb12 : b1 ≠ b2 := fun h => by
      have : b1 ∈ H.BB x1 ∩ H.BB y1 := mem_inter.2 ⟨hb1, h ▸ hb2⟩; rw [hem] at this; exact notMem_empty _ this
    by_cases h2G : b2 ∈ H.GB x1
    · exact hkill_G x1 y1 b1 b2 hx1 hy1 egxy hx1B hy1B hem hGAx1 hGAy1 ha0Rx1 ha0Ry1 huy1 hng_uy1 hb1 hb2 h2G
    · by_cases h1G : b1 ∈ H.GB y1
      · exact hkill_G y1 x1 b2 b1 hy1 hx1 egxy.symm hy1B hx1B (by rw [inter_comm]; exact hem) hGAy1 hGAx1 ha0Ry1 ha0Rx1 hux1 hng_ux1 hb2 hb1 h1G
      · have hb2Rx1 : b2 ∈ H.RB x1 := mem_nb.2 ⟨hb2B, H.isR (H.neOB ox1 hb2B)
          (fun eb => by have : b2 ∈ H.BB x1 ∩ H.BB y1 := mem_inter.2 ⟨mem_nb.2 ⟨hb2B, eb⟩, hb2⟩; rw [hem] at this; exact notMem_empty _ this)
          (fun eg => h2G (mem_nb.2 ⟨hb2B, eg⟩))⟩
        have hb1Ry1 : b1 ∈ H.RB y1 := mem_nb.2 ⟨hb1B, H.isR (H.neOB oy1 hb1B)
          (fun eb => by have : b1 ∈ H.BB x1 ∩ H.BB y1 := mem_inter.2 ⟨hb1, mem_nb.2 ⟨hb1B, eb⟩⟩; rw [hem] at this; exact notMem_empty _ this)
          (fun eg => h1G (mem_nb.2 ⟨hb1B, eg⟩))⟩
        exact hkill_Rpair b2 b1 hb2Rx1 hb1Ry1 hb12.symm
  obtain ⟨b0, hb0⟩ := hBB_inter; rw [mem_inter] at hb0
  have hb0x1 := hb0.1; have hb0y1 := hb0.2; have hb0B := (mem_nb.1 hb0x1).1
  have hnoB_wv : ∀ w, w ∈ H.GA2 → H.GA w = H.A.erase a2 → w ≠ x1 → w ≠ y1 →
      ¬ (c H.G).Adj w x1 → ¬ (c H.G).Adj w y1 →
      ∀ v ∈ H.GB', w ≠ v → ¬ (c H.Bl).Adj w v := by
    intro w hwA hGAw hwx1 hwy1 hng_wx1 hng_wy1 v hv hwv ebwv
    have ow := H.GA2_O hwA; have ov := H.GB2_O (mem_sdiff.1 hv).1
    have hvx1 : v ≠ x1 := fun h => (mem_sdiff.1 hv).2 (h ▸ hx1A)
    have hvy1 : v ≠ y1 := fun h => (mem_sdiff.1 hv).2 (h ▸ hy1A)
    have hng_vx1 : ¬ (c H.G).Adj v x1 := fun eg => H.no_cross_of_G2 hz hx1 hv eg.symm
    have hng_vy1 : ¬ (c H.G).Adj v y1 := fun eg => H.no_cross_of_G2 hz hy1 hv eg.symm
    have ha2Gw : a2 ∉ H.GA w := by rw [hGAw]; exact notMem_erase _ _
    rcases H.cov w a2 (H.neOA ow ha2A) with erwa2 | ebwa2 | egwa2
    · have ebw1 : (c H.Bl).Adj w x1 := H.isBl hwx1 (fun er => ha02.symm (H.R1A ow ox1 hwx1 er (mem_nb.2 ⟨ha2A, erwa2⟩) ha0Rx1)) hng_wx1
      have ebw2 : (c H.Bl).Adj w y1 := H.isBl hwy1 (fun er => ha02.symm (H.R1A ow oy1 hwy1 er (mem_nb.2 ⟨ha2A, erwa2⟩) ha0Ry1)) hng_wy1
      have hBAv : H.BA v = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro a ha; have haA := (mem_nb.1 ha).1
        exact H.cyc H.Bl
          (L1F.nd5 (H.neAB haA hb0B) (H.neOA ox1 haA).symm (H.neOA ow haA).symm (H.neOA ov haA).symm
            (H.neOB ox1 hb0B).symm (H.neOB ow hb0B).symm (H.neOB ov hb0B).symm hwx1.symm hvx1.symm hwv)
          (H.bAB a haA b0 hb0B) (mem_nb.1 hb0x1).2.symm ebw1.symm ebwv (mem_nb.1 ha).2
      have ha1Rv : a1 ∈ H.RA v := mem_nb.2 ⟨ha1A, H.isR (H.neOA ov ha1A)
        (fun eb => (eq_empty_iff_forall_notMem.1 hBAv a1) (mem_nb.2 ⟨ha1A, eb⟩))
        (fun eg => (hGAv_not01 v hv).2 (mem_nb.2 ⟨ha1A, eg⟩))⟩
      have ebv1 : (c H.Bl).Adj v x1 := H.isBl hvx1 (fun er => ha01.symm (H.R1A ov ox1 hvx1 er ha1Rv ha0Rx1)) hng_vx1
      have ebv2 : (c H.Bl).Adj v y1 := H.isBl hvy1 (fun er => ha01.symm (H.R1A ov oy1 hvy1 er ha1Rv ha0Ry1)) hng_vy1
      exact H.cyc H.Bl
        (L1F.nd5 (H.neOB ox1 hb0B).symm (H.neOB ow hb0B).symm (H.neOB ov hb0B).symm (H.neOB oy1 hb0B).symm
          hwx1.symm hvx1.symm hx1y1 hwv hwy1 hvy1)
        (mem_nb.1 hb0x1).2.symm ebw1.symm ebwv ebv2 (mem_nb.1 hb0y1).2
    · have ervx1 : (c H.R).Adj v x1 := H.isR hvx1 (fun eb =>
        H.cyc H.Bl
          (L1F.nd5 (H.neOA ow ha2A).symm (H.neOA ov ha2A).symm (H.neOA ox1 ha2A).symm (H.neAB ha2A hb0B)
            hwv hwx1 (H.neOB ow hb0B) hvx1 (H.neOB ov hb0B) (H.neOB ox1 hb0B))
          ebwa2.symm ebwv eb (mem_nb.1 hb0x1).2 (H.bAB a2 ha2A b0 hb0B).symm) hng_vx1
      have ha1Bv : a1 ∈ H.BA v := mem_nb.2 ⟨ha1A, H.isBl (H.neOA ov ha1A)
        (fun er => ha01.symm (H.R1A ov ox1 hvx1 ervx1 (mem_nb.2 ⟨ha1A, er⟩) ha0Rx1))
        (fun eg => (hGAv_not01 v hv).2 (mem_nb.2 ⟨ha1A, eg⟩))⟩
      exact ha12.symm (H.blue_UA_same_BA ow ov ebwv (mem_nb.2 ⟨ha2A, ebwa2⟩) ha1Bv)
    · exact ha2Gw (mem_nb.2 ⟨ha2A, egwa2⟩)
  have hR_uv : ∀ v ∈ H.GB', (c H.R).Adj u v := fun v hv =>
    H.isR (fun h => (mem_sdiff.1 hv).2 (h ▸ huA))
      (hnoB_wv u huA hGAu hux1 huy1 hng_ux1 hng_uy1 v hv (fun h => (mem_sdiff.1 hv).2 (h ▸ huA)))
      (H.no_cross_of_G2 hz hu hv)
  have hR_zv : ∀ v ∈ H.GB', (c H.R).Adj z v := fun v hv => by
    have hzv : z ≠ v := fun h => (mem_sdiff.1 hv).2 (h ▸ hzA)
    refine H.isR hzv (hnoB_wv z hzA hGAz hzx1 hzy1 hng_zx1 hng_zy1 v hv hzv) (fun eg => ?_)
    obtain ⟨v', hv'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GB') (a := v); omega : 0 < (H.GB'.erase v).card)
    rw [mem_erase] at hv'
    exact H.L_II1b_GB2 hz hx1 hy1 egxy hv hv'.2 hv'.1.symm eg
  have hR_vv : ∀ a ∈ H.GB', ∀ b ∈ H.GB', a ≠ b → (c H.R).Adj a b := by
    intro a ha b hb hab
    refine H.isR hab (fun ebab => ?_) (fun eg => H.Q3 hz hx1 hy1 ha hb egxy eg)
    have oa := H.GB2_O (mem_sdiff.1 ha).1; have ob := H.GB2_O (mem_sdiff.1 hb).1
    have hax1 : a ≠ x1 := fun h => (mem_sdiff.1 ha).2 (h ▸ hx1A)
    have hay1 : a ≠ y1 := fun h => (mem_sdiff.1 ha).2 (h ▸ hy1A)
    have hbx1 : b ≠ x1 := fun h => (mem_sdiff.1 hb).2 (h ▸ hx1A)
    have hby1 : b ≠ y1 := fun h => (mem_sdiff.1 hb).2 (h ▸ hy1A)
    have hng_ax1 : ¬ (c H.G).Adj a x1 := fun eg => H.no_cross_of_G2 hz hx1 ha eg.symm
    have hng_by1 : ¬ (c H.G).Adj b y1 := fun eg => H.no_cross_of_G2 hz hy1 hb eg.symm
    have ebax1 : (c H.Bl).Adj a x1 := H.isBl hax1 (fun erax1 => by
      have ha1Ba : a1 ∈ H.BA a := mem_nb.2 ⟨ha1A, H.isBl (H.neOA oa ha1A)
        (fun er => ha01.symm (H.R1A oa ox1 hax1 erax1 (mem_nb.2 ⟨ha1A, er⟩) ha0Rx1))
        (fun eg => (hGAv_not01 a ha).2 (mem_nb.2 ⟨ha1A, eg⟩))⟩
      have erbx1 : (c H.R).Adj b x1 := H.isR hbx1 (fun eb =>
        H.cyc H.Bl
          (L1F.nd5 (H.neOA oa ha1A).symm (H.neOA ob ha1A).symm (H.neOA ox1 ha1A).symm (H.neAB ha1A hb0B)
            hab hax1 (H.neOB oa hb0B) hbx1 (H.neOB ob hb0B) (H.neOB ox1 hb0B))
          (mem_nb.1 ha1Ba).2.symm ebab eb (mem_nb.1 hb0x1).2 (H.bAB a1 ha1A b0 hb0B).symm)
        (fun eg => H.no_cross_of_G2 hz hx1 hb eg.symm)
      have ha1Bb : a1 ∈ H.BA b := mem_nb.2 ⟨ha1A, H.isBl (H.neOA ob ha1A)
        (fun er => ha01.symm (H.R1A ob ox1 hbx1 erbx1 (mem_nb.2 ⟨ha1A, er⟩) ha0Rx1))
        (fun eg => (hGAv_not01 b hb).2 (mem_nb.2 ⟨ha1A, eg⟩))⟩
      have ha0Ra : a0 ∈ H.RA a := mem_nb.2 ⟨ha0A, H.isR (H.neOA oa ha0A)
        (fun eb => ha01 (H.blue_UA_same_BA oa ob ebab (mem_nb.2 ⟨ha0A, eb⟩) ha1Bb))
        (fun eg => (hGAv_not01 a ha).1 (mem_nb.2 ⟨ha0A, eg⟩))⟩
      have hau : a ≠ u := fun h => (mem_sdiff.1 ha).2 (h ▸ huA)
      have hbu : b ≠ u := fun h => (mem_sdiff.1 hb).2 (h ▸ huA)
      exact H.cyc H.R
        (L1F.nd5 (H.neOA oa ha0A).symm (H.neOA ou ha0A).symm (H.neOA ob ha0A).symm (H.neOA ox1 ha0A).symm
          hau hab hax1 hbu.symm hux1 hbx1)
        (mem_nb.1 ha0Ra).2.symm (hR_uv a ha).symm (hR_uv b hb) erbx1 (mem_nb.1 ha0Rx1).2) hng_ax1
    have ebby1 : (c H.Bl).Adj b y1 := H.isBl hby1 (fun erby1 => by
      have ha1Bb : a1 ∈ H.BA b := mem_nb.2 ⟨ha1A, H.isBl (H.neOA ob ha1A)
        (fun er => ha01.symm (H.R1A ob oy1 hby1 erby1 (mem_nb.2 ⟨ha1A, er⟩) ha0Ry1))
        (fun eg => (hGAv_not01 b hb).2 (mem_nb.2 ⟨ha1A, eg⟩))⟩
      have eray1 : (c H.R).Adj a y1 := H.isR hay1 (fun eb =>
        H.cyc H.Bl
          (L1F.nd5 (H.neOA ob ha1A).symm (H.neOA oa ha1A).symm (H.neOA oy1 ha1A).symm (H.neAB ha1A hb0B)
            hab.symm hby1 (H.neOB ob hb0B) hay1 (H.neOB oa hb0B) (H.neOB oy1 hb0B))
          (mem_nb.1 ha1Bb).2.symm ebab.symm eb (mem_nb.1 hb0y1).2 (H.bAB a1 ha1A b0 hb0B).symm)
        (fun eg => H.no_cross_of_G2 hz hy1 ha eg.symm)
      have ha1Ba : a1 ∈ H.BA a := mem_nb.2 ⟨ha1A, H.isBl (H.neOA oa ha1A)
        (fun er => ha01.symm (H.R1A oa oy1 hay1 eray1 (mem_nb.2 ⟨ha1A, er⟩) ha0Ry1))
        (fun eg => (hGAv_not01 a ha).2 (mem_nb.2 ⟨ha1A, eg⟩))⟩
      have ha0Rb : a0 ∈ H.RA b := mem_nb.2 ⟨ha0A, H.isR (H.neOA ob ha0A)
        (fun eb => ha01 (H.blue_UA_same_BA ob oa ebab.symm (mem_nb.2 ⟨ha0A, eb⟩) ha1Ba))
        (fun eg => (hGAv_not01 b hb).1 (mem_nb.2 ⟨ha0A, eg⟩))⟩
      have hbu : b ≠ u := fun h => (mem_sdiff.1 hb).2 (h ▸ huA)
      have hau : a ≠ u := fun h => (mem_sdiff.1 ha).2 (h ▸ huA)
      exact H.cyc H.R
        (L1F.nd5 (H.neOA ob ha0A).symm (H.neOA ou ha0A).symm (H.neOA oa ha0A).symm (H.neOA oy1 ha0A).symm
          hbu hab.symm hby1 hau.symm huy1 hay1)
        (mem_nb.1 ha0Rb).2.symm (hR_uv b hb).symm (hR_uv a ha) eray1 (mem_nb.1 ha0Ry1).2) hng_by1
    exact H.cyc H.Bl
      (L1F.nd5 (H.neOB ox1 hb0B).symm (H.neOB oa hb0B).symm (H.neOB ob hb0B).symm (H.neOB oy1 hb0B).symm
        hax1.symm hbx1.symm hx1y1 hab hay1 hby1)
      (mem_nb.1 hb0x1).2.symm ebax1.symm ebab ebby1 (mem_nb.1 hb0y1).2
  have hzv1 : z ≠ v1 := fun h => (mem_sdiff.1 hv1).2 (h ▸ hzA)
  have hzv2 : z ≠ v2 := fun h => (mem_sdiff.1 hv2).2 (h ▸ hzA)
  have hzv3 : z ≠ v3 := fun h => (mem_sdiff.1 hv3).2 (h ▸ hzA)
  have huv1 : u ≠ v1 := fun h => (mem_sdiff.1 hv1).2 (h ▸ huA)
  have huv2 : u ≠ v2 := fun h => (mem_sdiff.1 hv2).2 (h ▸ huA)
  have huv3 : u ≠ v3 := fun h => (mem_sdiff.1 hv3).2 (h ▸ huA)
  exact H.cyc H.R
    (L1F.nd5 hzv1 hzv2 hzu hzv3 hv21.symm huv1.symm hv31.symm huv2.symm hv32.symm huv3)
    (hR_zv v1 hv1) (hR_vv v1 hv1 v2 hv2 hv21.symm) (hR_uv v2 hv2).symm (hR_uv v3 hv3) (hR_zv v3 hv3).symm


structure C16Props (H : Hyp c) : Prop where
  not_GA5_W3_A : 5 ≤ H.GA'.card → H.W.card ≤ 2
  not_GA5_W3_B : 5 ≤ H.GB'.card → H.W.card ≤ 2
  GA5_GB4_A : 5 ≤ H.GA'.card → 4 ≤ H.GB'.card → H.WB = ∅ ∧ H.W0 = ∅ ∧ H.W.card ≤ 1
  GA5_GB4_B : 5 ≤ H.GB'.card → 4 ≤ H.GA'.card → H.WA = ∅ ∧ H.W0 = ∅ ∧ H.W.card ≤ 1
  Q2_A : ∀ {z v x1 y1 : Fin 17}, z ∈ H.G2 → v ∈ H.GB2 → v ≠ z → x1 ∈ H.GA' → y1 ∈ H.GA' → (c H.G).Adj x1 y1 → H.W.card ≤ 2
  Q2_B : ∀ {z v x1 y1 : Fin 17}, z ∈ H.G2 → v ∈ H.GA2 → v ≠ z → x1 ∈ H.GB' → y1 ∈ H.GB' → (c H.G).Adj x1 y1 → H.W.card ≤ 2
  not_GA4_W4_A : 4 ≤ H.GA'.card → 4 ≤ H.W.card → False
  not_GA4_W4_B : 4 ≤ H.GB'.card → 4 ≤ H.W.card → False
  not_443 : H.GA'.card = 4 → H.GB'.card = 4 → H.W.card = 3 → False

theorem C16Props.swap (P : C16Props H) : C16Props H.swap where
  not_GA5_W3_A h := by rw [H.swap_W]; exact P.not_GA5_W3_B (H.swap_GA' ▸ h)
  not_GA5_W3_B h := by rw [H.swap_W]; exact P.not_GA5_W3_A (H.swap_GB' ▸ h)
  GA5_GB4_A h1 h2 := by
    rw [H.swap_WB, H.swap_W0, H.swap_W]
    exact P.GA5_GB4_B (H.swap_GA' ▸ h1) (H.swap_GB' ▸ h2)
  GA5_GB4_B h1 h2 := by
    rw [H.swap_WA, H.swap_W0, H.swap_W]
    exact P.GA5_GB4_A (H.swap_GB' ▸ h1) (H.swap_GA' ▸ h2)
  Q2_A hz hv hvz hx1 hy1 eg := by
    rw [H.swap_W]
    exact P.Q2_B (H.swap_G2 ▸ hz) (H.swap_GB2 ▸ hv) hvz (H.swap_GA' ▸ hx1) (H.swap_GA' ▸ hy1) eg
  Q2_B hz hv hvz hx1 hy1 eg := by
    rw [H.swap_W]
    exact P.Q2_A (H.swap_G2 ▸ hz) (H.swap_GA2 ▸ hv) hvz (H.swap_GB' ▸ hx1) (H.swap_GB' ▸ hy1) eg
  not_GA4_W4_A h1 h2 := P.not_GA4_W4_B (H.swap_GA' ▸ h1) (H.swap_W ▸ h2)
  not_GA4_W4_B h1 h2 := P.not_GA4_W4_A (H.swap_GB' ▸ h1) (H.swap_W ▸ h2)
  not_443 h1 h2 h3 := P.not_443 (H.swap_GB' ▸ h2) (H.swap_GA' ▸ h1) (H.swap_W ▸ h3)

theorem branch_I (P : C16Props H) (h2 : 2 ≤ H.G2.card) : False := by
  have hsplit := H.O_card_split
  have hGA5 := H.card_GA'_le5; have hGB5 := H.card_GB'_le5; have hW4 := H.card_W_le4
  by_cases hG2e : ∃ z1 ∈ H.G2, ∃ z2 ∈ H.G2, (c H.G).Adj z1 z2
  · obtain ⟨z1, hz1, z2, hz2, eg12⟩ := hG2e
    have hG2_le2 : H.G2.card ≤ 2 := by
      by_contra h3; push Not at h3; exact H.ind_G2 h3 z1 hz1 z2 hz2 eg12
    by_cases hA2 : 2 ≤ H.GA'.card
    · by_cases hB1 : 1 ≤ H.GB'.card
      · exact H.not_G2_edge_GA2_GB1 hz1 hz2 eg12 hA2 hB1
      · have := P.not_GA5_W3_A (by omega); omega
    · by_cases hB2 : 2 ≤ H.GB'.card
      · by_cases hA1 : 1 ≤ H.GA'.card
        · exact H.swap.not_G2_edge_GA2_GB1 (H.swap_G2.symm ▸ hz1) (H.swap_G2.symm ▸ hz2) eg12
            (by rw [H.swap_GA']; omega) (by rw [H.swap_GB']; omega)
        · have := P.not_GA5_W3_B (by omega); omega
      · omega
  · push Not at hG2e
    obtain ⟨z1, hz1⟩ := card_pos.1 (by omega : 0 < H.G2.card)
    obtain ⟨z2, hz2'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.G2) (a := z1); omega : 0 < (H.G2.erase z1).card)
    rw [mem_erase] at hz2'; obtain ⟨hz21, hz2⟩ := hz2'
    have hU_card : (H.GA2 ∪ H.GB2).card = H.GA'.card + H.GB'.card + H.G2.card := by
      have hO : H.O = (H.GA2 ∪ H.GB2) ∪ H.W := by
        ext x; simp only [W, mem_union, mem_sdiff]
        constructor
        · intro hx; by_cases h : x ∈ H.GA2 ∨ x ∈ H.GB2; exacts [Or.inl h, Or.inr ⟨hx, h⟩]
        · rintro (h | ⟨h, _⟩)
          · rcases h with hA | hB; exacts [H.GA2_O hA, H.GB2_O hB]
          · exact h
      have hd : Disjoint (H.GA2 ∪ H.GB2) H.W := Finset.disjoint_left.2 (fun x hx hw => (mem_sdiff.1 hw).2 hx)
      have h11 := H.card_O; rw [hO, card_union_of_disjoint hd] at h11; omega
    have hmem_part : ∀ w, w ∈ H.GA2 ∪ H.GB2 → w ∈ H.GA' ∨ w ∈ H.GB' ∨ w ∈ H.G2 := fun w hw => by
      by_cases hA : w ∈ H.GA2
      · by_cases hB : w ∈ H.GB2
        · exact Or.inr (Or.inr (mem_inter.2 ⟨hA, hB⟩))
        · exact Or.inl (mem_sdiff.2 ⟨hA, hB⟩)
      · exact Or.inr (Or.inl (mem_sdiff.2 ⟨(mem_union.1 hw).resolve_left hA, hA⟩))
    by_cases hGAe : ∃ x1 ∈ H.GA', ∃ y1 ∈ H.GA', (c H.G).Adj x1 y1
    · obtain ⟨x1, hx1, y1, hy1, egxy⟩ := hGAe
      have hW2 : H.W.card ≤ 2 := P.Q2_A hz1 (mem_inter.1 hz2).2 hz21 hx1 hy1 egxy
      set I := (H.GA2 ∪ H.GB2).erase x1
      have hx1U : x1 ∈ H.GA2 ∪ H.GB2 := mem_union_left _ (mem_sdiff.1 hx1).1
      have hI8 : 8 ≤ I.card := by rw [card_erase_of_mem hx1U, hU_card]; omega
      exact H.k8 H.G I hI8 (fun u hu v hv eg => by
        rw [mem_erase] at hu hv
        rcases hmem_part u hu.2 with huA | huB | hu2 <;> rcases hmem_part v hv.2 with hvA | hvB | hv2
        · have huy1 : u ≠ y1 := fun h => hv.1 (H.GA2_deg_le1 (mem_sdiff.1 hy1).1 (mem_sdiff.1 hvA).1 (mem_sdiff.1 hx1).1 (h ▸ eg) egxy.symm)
          have hvy1 : v ≠ y1 := fun h => hu.1 (H.GA2_deg_le1 (mem_sdiff.1 hy1).1 (mem_sdiff.1 huA).1 (mem_sdiff.1 hx1).1 (h ▸ eg.symm) egxy.symm)
          exact H.Q1 hz1 (mem_sdiff.1 hx1).1 (mem_sdiff.1 hy1).1 (mem_sdiff.1 huA).1 (mem_sdiff.1 hvA).1
            (fun h => (mem_sdiff.1 hx1).2 (h ▸ (mem_inter.1 hz1).2))
            (fun h => (mem_sdiff.1 hy1).2 (h ▸ (mem_inter.1 hz1).2))
            (fun h => (mem_sdiff.1 huA).2 (h ▸ (mem_inter.1 hz1).2))
            (fun h => (mem_sdiff.1 hvA).2 (h ▸ (mem_inter.1 hz1).2))
            hu.1.symm hv.1.symm huy1.symm hvy1.symm egxy eg
        · exact H.no_cross_of_G2 hz1 huA hvB eg
        · exact H.no_G2_GA' h2 hv2 huA eg.symm
        · exact H.no_cross_of_G2 hz1 hvA huB eg.symm
        · exact H.Q3 hz1 hx1 hy1 huB hvB egxy eg
        · exact H.no_G2_GB' h2 hv2 huB eg.symm
        · exact H.no_G2_GA' h2 hu2 hvA eg
        · exact H.no_G2_GB' h2 hu2 hvB eg
        · exact hG2e u hu2 v hv2 eg)
    · by_cases hGBe : ∃ x1 ∈ H.GB', ∃ y1 ∈ H.GB', (c H.G).Adj x1 y1
      · obtain ⟨x1, hx1, y1, hy1, eg⟩ := hGBe
        push Not at hGAe
        have hW2 : H.W.card ≤ 2 := by
          have := P.Q2_B hz1 (mem_inter.1 hz2).1 hz21
            hx1 hy1 eg
          exact this
        set I := (H.GA2 ∪ H.GB2).erase x1
        have hx1U : x1 ∈ H.GA2 ∪ H.GB2 := mem_union_right _ (mem_sdiff.1 hx1).1
        have hI8 : 8 ≤ I.card := by rw [card_erase_of_mem hx1U, hU_card]; omega
        exact H.k8 H.G I hI8 (fun u hu v hv eg' => by
          rw [mem_erase] at hu hv
          rcases hmem_part u hu.2 with huA | huB | hu2 <;> rcases hmem_part v hv.2 with hvA | hvB | hv2
          · exact hGAe u huA v hvA eg'
          · exact H.no_cross_of_G2 hz1 huA hvB eg'
          · exact H.no_G2_GA' h2 hv2 huA eg'.symm
          · exact H.no_cross_of_G2 hz1 hvA huB eg'.symm
          · have huy1 : u ≠ y1 := fun h => hv.1 (H.swap.GA2_deg_le1 (H.swap_GA2.symm ▸ (mem_sdiff.1 hy1).1)
              (H.swap_GA2.symm ▸ (mem_sdiff.1 hvB).1) (H.swap_GA2.symm ▸ (mem_sdiff.1 hx1).1) (h ▸ eg') eg.symm)
            have hvy1 : v ≠ y1 := fun h => hu.1 (H.swap.GA2_deg_le1 (H.swap_GA2.symm ▸ (mem_sdiff.1 hy1).1)
              (H.swap_GA2.symm ▸ (mem_sdiff.1 huB).1) (H.swap_GA2.symm ▸ (mem_sdiff.1 hx1).1) (h ▸ eg'.symm) eg.symm)
            exact H.swap.Q1 (H.swap_G2.symm ▸ hz1) (H.swap_GA2.symm ▸ (mem_sdiff.1 hx1).1) (H.swap_GA2.symm ▸ (mem_sdiff.1 hy1).1)
              (H.swap_GA2.symm ▸ (mem_sdiff.1 huB).1) (H.swap_GA2.symm ▸ (mem_sdiff.1 hvB).1)
              (fun (h : x1 = z1) => (mem_sdiff.1 hx1).2 (h ▸ (mem_inter.1 hz1).1))
              (fun (h : y1 = z1) => (mem_sdiff.1 hy1).2 (h ▸ (mem_inter.1 hz1).1))
              (fun (h : u = z1) => (mem_sdiff.1 huB).2 (h ▸ (mem_inter.1 hz1).1))
              (fun (h : v = z1) => (mem_sdiff.1 hvB).2 (h ▸ (mem_inter.1 hz1).1))
              hu.1.symm hv.1.symm huy1.symm hvy1.symm eg eg'
          · exact H.no_G2_GB' h2 hv2 huB eg'.symm
          · exact H.no_G2_GA' h2 hu2 hvA eg'
          · exact H.no_G2_GB' h2 hu2 hvB eg'
          · exact hG2e u hu2 v hv2 eg')
      · push Not at hGAe hGBe
        have hU_ind : ∀ u ∈ H.GA2 ∪ H.GB2, ∀ v ∈ H.GA2 ∪ H.GB2, ¬ (c H.G).Adj u v := by
          intro u hu v hv eg
          rcases hmem_part u hu with huA | huB | hu2 <;> rcases hmem_part v hv with hvA | hvB | hv2
          · exact hGAe u huA v hvA eg
          · exact H.no_cross_of_G2 hz1 huA hvB eg
          · exact H.no_G2_GA' h2 hv2 huA eg.symm
          · exact H.no_cross_of_G2 hz1 hvA huB eg.symm
          · exact hGBe u huB v hvB eg
          · exact H.no_G2_GB' h2 hv2 huB eg.symm
          · exact H.no_G2_GA' h2 hu2 hvA eg
          · exact H.no_G2_GB' h2 hu2 hvB eg
          · exact hG2e u hu2 v hv2 eg
        by_cases hU8 : 8 ≤ (H.GA2 ∪ H.GB2).card
        · exact H.k8 H.G (H.GA2 ∪ H.GB2) hU8 hU_ind
        · exact H.W4_killer Subset.rfl (by omega) hU_ind (by omega)

theorem branch_II_edge (P : C16Props H) (h1 : H.G2.card = 1) {x1 y1 : Fin 17}
    (hx1 : x1 ∈ H.GA') (hy1 : y1 ∈ H.GA') (egxy : (c H.G).Adj x1 y1) : False := by
  have hsplit := H.O_card_split
  have hGA5 := H.card_GA'_le5; have hW4 := H.card_W_le4
  obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < H.G2.card)
  obtain ⟨v0, hv0⟩ := card_pos.1 (by omega : 0 < H.GB'.card)
  have hv0z : v0 ≠ z := fun h => (mem_sdiff.1 hv0).2 (h ▸ (mem_inter.1 hz).1)
  have hW2 : H.W.card ≤ 2 := P.Q2_A hz (mem_sdiff.1 hv0).1 hv0z hx1 hy1 egxy
  have hAB_ind : ∀ u ∈ H.GA'.erase x1 ∪ H.GB', ∀ v ∈ H.GA'.erase x1 ∪ H.GB', ¬ (c H.G).Adj u v := by
    intro u hu v hv eg
    rcases mem_union.1 hu with huA | huB <;> rcases mem_union.1 hv with hvA | hvB
    · rw [mem_erase] at huA hvA
      have huy1 : u ≠ y1 := fun h => hvA.1 (H.GA2_deg_le1 (mem_sdiff.1 hy1).1 (mem_sdiff.1 hvA.2).1 (mem_sdiff.1 hx1).1 (h ▸ eg) egxy.symm)
      have hvy1 : v ≠ y1 := fun h => huA.1 (H.GA2_deg_le1 (mem_sdiff.1 hy1).1 (mem_sdiff.1 huA.2).1 (mem_sdiff.1 hx1).1 (h ▸ eg.symm) egxy.symm)
      exact H.Q1 hz (mem_sdiff.1 hx1).1 (mem_sdiff.1 hy1).1 (mem_sdiff.1 huA.2).1 (mem_sdiff.1 hvA.2).1
        (fun h => (mem_sdiff.1 hx1).2 (h ▸ (mem_inter.1 hz).2))
        (fun h => (mem_sdiff.1 hy1).2 (h ▸ (mem_inter.1 hz).2))
        (fun h => (mem_sdiff.1 huA.2).2 (h ▸ (mem_inter.1 hz).2))
        (fun h => (mem_sdiff.1 hvA.2).2 (h ▸ (mem_inter.1 hz).2))
        huA.1.symm hvA.1.symm huy1.symm hvy1.symm egxy eg
    · exact H.no_cross_of_G2 hz (mem_erase.1 huA).2 hvB eg
    · exact H.no_cross_of_G2 hz (mem_erase.1 hvA).2 huB eg.symm
    · exact H.Q3 hz hx1 hy1 huB hvB egxy eg
  have hdAB : Disjoint (H.GA'.erase x1) H.GB' := Finset.disjoint_left.2 (fun u hu hv =>
    (mem_sdiff.1 hv).2 (mem_sdiff.1 (mem_erase.1 hu).2).1)
  by_cases hW1 : H.W.card ≤ 1
  · have h8 : 8 ≤ (H.GA'.erase x1 ∪ H.GB').card := by
      rw [card_union_of_disjoint hdAB, card_erase_of_mem hx1]; omega
    exact H.k8 H.G (H.GA'.erase x1 ∪ H.GB') h8 hAB_ind
  · have hGB3 : 3 ≤ H.GB'.card := by omega
    have hzn : z ∉ H.GA'.erase x1 ∪ H.GB' := by
      intro h; rcases mem_union.1 h with hA | hB
      · exact (mem_sdiff.1 (mem_erase.1 hA).2).2 (mem_inter.1 hz).2
      · exact (mem_sdiff.1 hB).2 (mem_inter.1 hz).1
    have h8 : 8 ≤ (insert z (H.GA'.erase x1 ∪ H.GB')).card := by
      rw [card_insert_of_notMem hzn, card_union_of_disjoint hdAB, card_erase_of_mem hx1]; omega
    have hind : ∀ u ∈ insert z (H.GA'.erase x1 ∪ H.GB'), ∀ v ∈ insert z (H.GA'.erase x1 ∪ H.GB'), ¬ (c H.G).Adj u v := by
      have hz_no : ∀ v ∈ H.GA'.erase x1 ∪ H.GB', ¬ (c H.G).Adj z v := by
        intro v hv eg
        rcases mem_union.1 hv with hvA | hvB
        · rw [mem_erase] at hvA
          have hvy1 : v ≠ y1 := fun h => (mem_sdiff.1 hx1).2 (by
            have hzx1 : z = x1 := H.GA2_deg_le1 (mem_sdiff.1 hy1).1 (mem_inter.1 hz).1 (mem_sdiff.1 hx1).1 (h ▸ eg).symm egxy.symm
            exact hzx1 ▸ (mem_inter.1 hz).2)
          exact H.L_II1c hz hvA.2 hx1 hy1 eg egxy hvA.1 hvy1 hGB3
        · obtain ⟨v', hv'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GB') (a := v); omega : 0 < (H.GB'.erase v).card)
          rw [mem_erase] at hv'
          exact H.L_II1b_GB2 hz hx1 hy1 egxy hvB hv'.2 hv'.1.symm eg
      intro u hu v hv eg
      rcases mem_insert.1 hu with rfl | hu' <;> rcases mem_insert.1 hv with rfl | hv'
      · exact eg.ne rfl
      · exact hz_no v hv' eg
      · exact hz_no u hu' eg.symm
      · exact hAB_ind u hu' v hv' eg
    exact H.k8 H.G _ h8 hind

theorem branch_II_zA (P : C16Props H) (h1 : H.G2.card = 1)
    (hGAi : ∀ u ∈ H.GA', ∀ v ∈ H.GA', ¬ (c H.G).Adj u v)
    (hGBi : ∀ u ∈ H.GB', ∀ v ∈ H.GB', ¬ (c H.G).Adj u v)
    {z u : Fin 17} (hz : z ∈ H.G2) (hu : u ∈ H.GA') (eg : (c H.G).Adj z u) : False := by
  have hsplit := H.O_card_split
  have hGB5 := H.card_GB'_le5; have hW4 := H.card_W_le4
  by_cases hA3 : 3 ≤ H.GA'.card
  · obtain ⟨x1, hx1'⟩ := card_pos.1 (by have := pred_card_le_card_erase (s := H.GA') (a := u); omega : 0 < (H.GA'.erase u).card)
    rw [mem_erase] at hx1'; obtain ⟨h1u, hx1⟩ := hx1'
    obtain ⟨x2, hx2'⟩ := card_pos.1 (by have := erase2 H.GA' u x1; omega : 0 < ((H.GA'.erase u).erase x1).card)
    rw [mem_erase, mem_erase] at hx2'; obtain ⟨h21, h2u, hx2⟩ := hx2'
    have hW1 : H.W.card ≤ 1 := H.L_II2a hz hu hx1 hx2 eg h1u h2u h21.symm (hGAi x1 hx1 x2 hx2)
    have hdAB : Disjoint H.GA' H.GB' := Finset.disjoint_left.2 (fun a ha hb => (mem_sdiff.1 hb).2 (mem_sdiff.1 ha).1)
    have h8 : 8 ≤ (H.GA' ∪ H.GB').card := by rw [card_union_of_disjoint hdAB]; omega
    exact H.k8 H.G (H.GA' ∪ H.GB') h8 (fun a ha b hb e => by
      rcases mem_union.1 ha with haA | haB <;> rcases mem_union.1 hb with hbA | hbB
      · exact hGAi a haA b hbA e
      · exact H.no_cross_of_G2 hz haA hbB e
      · exact H.no_cross_of_G2 hz hbA haB e.symm
      · exact hGBi a haB b hbB e)
  · by_cases hB5 : 5 ≤ H.GB'.card
    · have := P.not_GA5_W3_B (by omega); omega
    · exact P.not_GA4_W4_B (by omega) (by omega)

theorem branch_II (P : C16Props H) (h1 : H.G2.card = 1) : False := by
  by_cases hGAe : ∃ x1 ∈ H.GA', ∃ y1 ∈ H.GA', (c H.G).Adj x1 y1
  · obtain ⟨x1, hx1, y1, hy1, eg⟩ := hGAe; exact H.branch_II_edge P h1 hx1 hy1 eg
  · by_cases hGBe : ∃ x1 ∈ H.GB', ∃ y1 ∈ H.GB', (c H.G).Adj x1 y1
    · obtain ⟨x1, hx1, y1, hy1, eg⟩ := hGBe
      exact H.swap.branch_II_edge P.swap (by rw [H.swap_G2]; exact h1) (H.swap_GA'.symm ▸ hx1) (H.swap_GA'.symm ▸ hy1) eg
    · push Not at hGAe hGBe
      obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < H.G2.card)
      by_cases hzA : ∃ u ∈ H.GA', (c H.G).Adj z u
      · obtain ⟨u, hu, eg⟩ := hzA; exact H.branch_II_zA P h1 hGAe hGBe hz hu eg
      · by_cases hzB : ∃ u ∈ H.GB', (c H.G).Adj z u
        · obtain ⟨u, hu, eg⟩ := hzB
          exact H.swap.branch_II_zA P.swap (by rw [H.swap_G2]; exact h1)
            (fun a ha b hb => hGBe a (H.swap_GA' ▸ ha) b (H.swap_GA' ▸ hb))
            (fun a ha b hb => hGAe a (H.swap_GB' ▸ ha) b (H.swap_GB' ▸ hb))
            (H.swap_G2.symm ▸ hz) (H.swap_GA'.symm ▸ hu) eg
        · push Not at hzA hzB
          have hG2_eq : H.G2 = {z} := eq_of_subset_of_card_le (fun w hw => by
            by_contra hne; rw [mem_singleton] at hne
            have hc := card_le_card (show ({z, w} : Finset (Fin 17)) ⊆ H.G2 by
              intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption)
            rw [card_pair (Ne.symm hne), h1] at hc; omega) (by rw [card_singleton, h1])
          have hU_ind : ∀ u ∈ H.GA2 ∪ H.GB2, ∀ v ∈ H.GA2 ∪ H.GB2, ¬ (c H.G).Adj u v := by
            intro u hu v hv eg
            have hmem_part : ∀ w, w ∈ H.GA2 ∪ H.GB2 → w ∈ H.GA' ∨ w ∈ H.GB' ∨ w = z := fun w hw => by
              by_cases hA : w ∈ H.GA2
              · by_cases hB : w ∈ H.GB2
                · exact Or.inr (Or.inr (mem_singleton.1 (hG2_eq ▸ mem_inter.2 ⟨hA, hB⟩)))
                · exact Or.inl (mem_sdiff.2 ⟨hA, hB⟩)
              · exact Or.inr (Or.inl (mem_sdiff.2 ⟨(mem_union.1 hw).resolve_left hA, hA⟩))
            rcases hmem_part u hu with huA | huB | rfl <;> rcases hmem_part v hv with hvA | hvB | rfl
            · exact hGAe u huA v hvA eg
            · exact H.no_cross_of_G2 hz huA hvB eg
            · exact hzA u huA eg.symm
            · exact H.no_cross_of_G2 hz hvA huB eg.symm
            · exact hGBe u huB v hvB eg
            · exact hzB u huB eg.symm
            · exact hzA v hvA eg
            · exact hzB v hvB eg
            · exact eg.ne rfl
          have hU_card : (H.GA2 ∪ H.GB2).card + H.W.card = 11 := by
            have hO : H.O = (H.GA2 ∪ H.GB2) ∪ H.W := by
              ext x; simp only [W, mem_union, mem_sdiff]
              constructor
              · intro hx; by_cases h : x ∈ H.GA2 ∨ x ∈ H.GB2; exacts [Or.inl h, Or.inr ⟨hx, h⟩]
              · rintro (h | ⟨h, _⟩)
                · rcases h with hA | hB; exacts [H.GA2_O hA, H.GB2_O hB]
                · exact h
            have hd : Disjoint (H.GA2 ∪ H.GB2) H.W := Finset.disjoint_left.2 (fun x hx hw => (mem_sdiff.1 hw).2 hx)
            have h11 := H.card_O; rw [hO, card_union_of_disjoint hd] at h11; exact h11
          have hW4 := H.card_W_le4
          by_cases hU8 : 8 ≤ (H.GA2 ∪ H.GB2).card
          · exact H.k8 H.G (H.GA2 ∪ H.GB2) hU8 hU_ind
          · exact H.W4_killer Subset.rfl (by omega) hU_ind (by omega)

theorem branch_III_ge (P : C16Props H) (h0 : H.G2.card = 0) (hle : H.GB'.card ≤ H.GA'.card) : False := by
  have hsplit := H.O_card_split
  have hGA5 := H.card_GA'_le5; have hGB5 := H.card_GB'_le5; have hW4 := H.card_W_le4
  by_cases hA5 : 5 ≤ H.GA'.card
  · by_cases hW3 : 3 ≤ H.W.card
    · have := P.not_GA5_W3_A hA5; omega
    · obtain ⟨hWB0, hW00, hW1⟩ := P.GA5_GB4_A hA5 (by omega)
      obtain ⟨hWA0, _, _⟩ := P.GA5_GB4_B (by omega) (by omega)
      have hWe : H.W = ∅ := by rw [H.W_eq_union, hWA0, hWB0, hW00, union_empty, union_empty]
      rw [hWe, card_empty] at hsplit; omega
  · by_cases hW4' : 4 ≤ H.W.card
    · exact P.not_GA4_W4_A (by omega) hW4'
    · exact P.not_443 (by omega) (by omega) (by omega)

theorem branch_III (P : C16Props H) (h0 : H.G2.card = 0) : False := by
  by_cases hle : H.GB'.card ≤ H.GA'.card
  · exact H.branch_III_ge P h0 hle
  · exact H.swap.branch_III_ge P.swap (by rw [H.swap_G2]; exact h0) (by rw [H.swap_GA', H.swap_GB']; omega)

theorem false (P : C16Props H) : False := by
  by_cases h2 : 2 ≤ H.G2.card
  · exact H.branch_I P h2
  · by_cases h1 : H.G2.card = 1
    · exact H.branch_II P h1
    · exact H.branch_III P (by omega)

end Hyp
end C16
end Erdos556N5

open Classical in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H2_R1_H1_R1.H4 := by
  intro c R Bl G A B hcfg
  dsimp only
  intro hGA5 hGA5B4 hQ2 hGA4
  let H : Erdos556N5.C16.Hyp c :=
    { R := R, Bl := Bl, G := G, A := A, B := B
      cA := hcfg.1, cB := hcfg.2.1, dAB := hcfg.2.2.1
      rA := hcfg.2.2.2.1, rB := hcfg.2.2.2.2.1, bAB := hcfg.2.2.2.2.2.1
      gS := hcfg.2.2.2.2.2.2.1, free := hcfg.2.2.2.2.2.2.2.1
      cov := hcfg.2.2.2.2.2.2.2.2.1, dRB := hcfg.2.2.2.2.2.2.2.2.2.1
      dRG := hcfg.2.2.2.2.2.2.2.2.2.2.1, dBG := hcfg.2.2.2.2.2.2.2.2.2.2.2.1
      k8 := hcfg.2.2.2.2.2.2.2.2.2.2.2.2 }
  have P : Erdos556N5.C16.Hyp.C16Props H :=
    ⟨hGA5.1, hGA5.2, hGA5B4.1, hGA5B4.2,
     fun hz hv hvz hx1 hy1 eg => hQ2.1 _ hz _ hv hvz _ hx1 _ hy1 eg,
     fun hz hv hvz hx1 hy1 eg => hQ2.2 _ hz _ hv hvz _ hx1 _ hy1 eg,
     hGA4.1, hGA4.2.1, hGA4.2.2⟩
  exact H.false P
