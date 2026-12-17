import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
namespace Erdos556EvenH4R1H3R1H3
open SimpleGraph Finset
open Sum (inl inr)
open scoped Classical
private def phi1 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.image u).max.getD 0)
private def phi2 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)
private noncomputable def bipEdgesIn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card
private def Top2CoreEngine : Prop :=
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min → 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi2 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 4 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        (∀ x y : (K : Set (Fin a ⊕ Fin b)), x ≠ y →
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
        phi2 K u < D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (u : Fin a ⊕ Fin b → ℕ) (K E : Finset (Fin a ⊕ Fin b)),
        E ⊆ K → 3 ≤ (K \ E).card → (∀ v ∈ K, u_min ≤ u v) →
        (∀ v ∈ K, (E.filter (G.Adj v)).card ≤ 1) →
        phi2 K u < D * bipEdgesIn G K →
        phi2 (K \ E) (fun v => u v - D) < D * bipEdgesIn G (K \ E))
private def FiniteEngines : Prop :=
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
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      2 * (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if L % 4 = 0 then L * L else if L % 2 = 1 then (L - 1) * (L - 1) else (L - 2) * (L - 2)) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → D ≤ u_min → 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi1 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 3 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        phi1 K u < D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card)
private def BipGHLM : Prop :=
  ∀ (a b : ℕ), 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (x y : Fin a ⊕ Fin b), x ≠ y → ¬ G.Adj x y →
        let Gxy : SimpleGraph (Fin a ⊕ Fin b) := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
        (Gxy.Connected ∧ ∀ v : Fin a ⊕ Fin b, (Gxy.induce {w | w ≠ v}).Connected) →
        ∀ k : ℕ, 1 ≤ k →
          (∀ v : Fin a ⊕ Fin b, v ≠ x → v ≠ y →
            k + 1 ≤ (Finset.univ.filter fun w : Fin a ⊕ Fin b => G.Adj v w).card) →
          ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
            ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j
private def JacksonVZ : Prop :=
  (∀ (m a b : ℕ), 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))) ∧
  (∀ (m a b : ℕ), 5 ≤ m → m ≤ a → m ≤ b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
      (∀ x : Fin a, (m + 3) / 2 ≤
        (Finset.univ.filter fun y : Fin b => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin b, (m + 3) / 2 ≤
        (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ G)
/- ### Auxiliary Computable Functions for `H1` and `H2` -/
private def dCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    if L % 4 = 0 then L / 2
    else if L % 2 = 1 then (L - 1) / 2
    else (L - 2) / 2
  else if m - 3 ≤ d then 2
  else (2 * L) / (d + 3)
private def eCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if m - 2 ≤ d then 2 * L
  else 2 * L + (m - 2 - d) * (L / ((d + 3) / 2))
private def alphaIv (u d : ℕ) : ℕ :=
  2 * (u / (d + 3)) + min 2 (u % (d + 3))
private def maxPairSumFloor (i j cap S_tot : ℕ) : ℕ :=
  if i = j then
    if i = 0 then 2 * cap else 2 * min cap (S_tot / i)
  else
    let lo := min i j
    let hi := max i j
    let v1 := min (2 * cap) ((2 * S_tot) / hi)
    let x2 := min cap (S_tot / lo)
    let y2 := min x2 ((S_tot - lo * x2) / (hi - lo))
    max v1 (x2 + y2)
private def bestPathMaxPairFloor (i1 i2 : ℕ) (rem : List ℕ) (cap S_tot : ℕ) : ℕ :=
  let hi_e := max i1 i2
  let lo_e := min i1 i2
  let zipA : List ℕ → Bool → List ℕ := fun l startLeft =>
    ((List.range l.length).foldl (fun (st : List ℕ × List ℕ × Bool) _ =>
      match st.1 with
      | [] => st
      | x :: xs =>
        if st.2.2 then (xs, x :: st.2.1, false)
        else
          match (x :: xs).reverse with
          | [] => st
          | y :: ys => (ys.reverse, y :: st.2.1, true)) (l, [], startLeft)).2.1.reverse
  let seqA := hi_e :: (zipA rem true ++ [lo_e])
  let seqB := hi_e :: (zipA rem false ++ [lo_e])
  let evalSeq : List ℕ → ℕ := fun s =>
    (s.zip s.tail).foldl (fun acc p => max acc (maxPairSumFloor p.1 p.2 cap S_tot)) 0
  min (evalSeq seqA) (evalSeq seqB)
private def zhCheckOk (a t y0 S_tot r_drop : ℕ) : Bool :=
  let ap := a - r_drop
  if ¬ (2 ≤ t ∧ t ≤ a ∧ 2 * t > a ∧ r_drop + 2 ≤ t ∧ ap + 1 ≤ y0) then false
  else if a = t then true
  else
    let q := a - t
    let cap := y0 - t
    let Aprime := (List.range ap).map (fun j => r_drop + 1 + j)
    let i1s := (List.range (a - t + 1)).map (fun j => t + j)
    let i2s := (List.range (a - (t - 1) + 1)).map (fun j => (t - 1) + j)
    i1s.all fun i1 =>
      i2s.all fun i2 =>
        if i1 = i2 then true
        else
          let avail := Aprime.filter (fun x => decide (x ≠ i1 ∧ x ≠ i2))
          (List.range (ap - 1)).all fun k =>
            let rem := avail.drop (avail.length - k)
            let w := bestPathMaxPairFloor i1 i2 rem cap S_tot
            decide (w + 2 + min (2 * q) (k + 1) ≤ y0)
/- ### Engine Specifications `H1` and `H2` -/
private def missBound (q c d : ℕ) : ℕ :=
  let span := d + 3
  c * (span / q) + min c (span % q)
private def maxDfreeQR (L d q r : ℕ) : ℕ :=
  let h := L / q
  let cap_all := dCSharp (L - d) d
  if r = q then cap_all
  else
    let base0 :=
      if q = 2 then L / 4
      else if q % 2 = 1 then min r ((q - 1) / 2) * h
      else
        let v0 := min r (2 * (q / 4)) * h
        if q / 2 ≤ r then max v0 (L / 4 + min (r - q / 2) (q / 4) * h)
        else v0
    let base1 := if 2 ≤ q ∧ q ≤ d + 1 ∧ 2 ≤ h then min base0 (r * (h / 2)) else base0
    min cap_all base1
private def minRForQ (L d q w : ℕ) : ℕ :=
  if w = 0 then 0
  else
    match (List.range q).find? (fun k => decide (w ≤ maxDfreeQR L d q (k + 1))) with
    | some k => k + 1
    | none => q
private def kappaWin (m d wa wb : ℕ) : ℕ :=
  if wa = 0 ∨ wb = 0 then 0
  else
    let L := m + d
    let divs := (List.range L).filterMap fun k =>
      let q := k + 1
      if L % q = 0 then some q else none
    divs.foldl (fun best q =>
      let h := L / q
      let ra := minRForQ L d q wa
      let rb := minRForQ L d q wb
      let c_min := min q (max ((wa + h - 1) / h) (max ((wb + h - 1) / h) (ra + rb - 1)))
      min best (c_min * h - missBound q c_min d)) (m - 3)
private def TradeoffAndZipperEngines : Prop :=
  (∀ (L d k : ℕ) [NeZero L], 6 ≤ L → 1 ≤ d → 1 ≤ k → k < L →
    ∀ (S T : Finset (ZMod L)), S.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ (S ×ˢ T).image (fun p => p.1 - p.2)) →
      ∃ gaps : List ℕ,
        gaps.length = S.card ∧
        gaps.sum = L ∧
        (∀ g ∈ gaps, g = 1 ∨ d + 2 ≤ g) ∧
        (∀ i : Fin gaps.length,
          gaps[i.val] = 1 → gaps[(i.val + 1) % gaps.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) ≠ 1) ∧
        T.card ≤ (gaps.map fun g => alphaIv (g - k) d).sum) ∧
  (∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
    let L := m + d
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      kappaWin m d S.card T.card ≤
        ((Finset.Icc 1 (m - 3)).filter (fun r => (r : ZMod L) ∈ D)).card) ∧
  (∀ (a y0 t S_tot r_drop : ℕ),
    zhCheckOk a t y0 S_tot r_drop = true →
    ∀ G : SimpleGraph (Fin a ⊕ Fin y0),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin y0 => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin y0, t ≤ (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      a * y0 ≤ (Finset.univ.filter fun p : Fin a × Fin y0 => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card + S_tot →
      ∀ (y1 y2 : Fin y0), y1 ≠ y2 →
        ∀ k : ℕ, 1 ≤ k → k ≤ a - r_drop →
          ∃ P : G.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k)
private def LemmaM5_3 : Prop :=
  ∀ (a b : ℕ), 5 ≤ a → a ≤ b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
      (∀ k : ℕ, 5 ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (∀ v : Fin a ⊕ Fin b, 3 ≤ (Finset.univ.filter fun w : Fin a ⊕ Fin b => G.Adj v w).card) →
      (Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card = 3 * b ∧
      3 * (a - 2) ≤ b ∧
      ∃ (a1 a3 : Fin a) (center : Fin (a - 2) → Fin a) (star : Fin b → Fin (a - 2)),
        a1 ≠ a3 ∧
        Function.Injective center ∧
        (∀ i : Fin (a - 2), center i ≠ a1 ∧ center i ≠ a3) ∧
        (∀ y : Fin b,
          G.Adj (Sum.inl a1) (Sum.inr y) ∧
          G.Adj (Sum.inl a3) (Sum.inr y) ∧
          G.Adj (Sum.inl (center (star y))) (Sum.inr y)) ∧
        (∀ y1 y2 : Fin b, y1 ≠ y2 → star y1 = star y2 →
          ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
            ∃ P : G.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * j)
private def Top1PeelAndKonig : Prop :=
  (∀ (D a b u_min : ℕ), 1 ≤ D → D < u_min → 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi1 (Finset.univ : Finset (Fin a ⊕ Fin b)) u ≤ D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 3 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        phi1 K u ≤ D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card) ∧
  (∀ (a b W0 p T0 : ℕ), 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ w : Fin a ⊕ Fin b → ℕ, (∀ v, w v ≤ W0) →
      T0 ≤ bipEdgesIn G Finset.univ + ∑ v : Fin a ⊕ Fin b, w v →
      (a + b - 2) * p + min p (1 + W0) + W0 < T0 →
      ∃ S : Finset (Fin a ⊕ Fin b), 2 ≤ S.card ∧
        T0 ≤ bipEdgesIn G S + (∑ v ∈ S, w v) + p * (a + b - S.card) ∧
        ∀ v ∈ S, p + 1 ≤ (S.filter (G.Adj v)).card + w v) ∧
  (∀ (a b : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)),
    (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    ∃ (CA : Finset (Fin a)) (CY : Finset (Fin b)) (M : Finset (Fin a × Fin b)),
      (∀ e ∈ M, G.Adj (Sum.inl e.1) (Sum.inr e.2)) ∧
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2) ∧
      (∀ x : Fin a, ∀ y : Fin b, G.Adj (Sum.inl x) (Sum.inr y) → x ∈ CA ∨ y ∈ CY) ∧
      CA.card + CY.card = M.card) ∧
  (∀ (a b t : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)),
    (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    1 ≤ t →
    ∃ S : Finset (Fin a ⊕ Fin b),
      (∀ v ∈ S, t ≤ (S.filter (G.Adj v)).card) ∧
      bipEdgesIn G Finset.univ ≤ bipEdgesIn G S + (t - 1) * (a + b - S.card))
/- ### Auxiliary Computable Functions for Micro-Cycle Engines (`H1`, `H2`) -/
private def isDfreeMask (L d mask : ℕ) : Bool :=
  (List.range L).all fun x =>
    if (mask >>> x) &&& 1 == 1 then
      (List.range d).all fun j =>
        let t := j + 2
        ((mask >>> ((x + t) % L)) &&& 1) == 0
    else true
private def popcntL (L mask : ℕ) : ℕ :=
  (List.range L).foldl (fun acc x => acc + ((mask >>> x) &&& 1)) 0
private def exactMaxT (L d : ℕ) (forb : ℕ → Bool) (wS : ℕ) : ℕ :=
  let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
  let sMasks := allDfree.filter fun m =>
    popcntL L m == wS && (wS == 0 || (m &&& 1 == 1))
  sMasks.foldl (fun best sm =>
    let allowedT := (List.range L).foldl (fun acc t =>
      let ok := (List.range L).all fun s =>
        if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
      if ok then acc ||| (1 <<< t) else acc) 0
    let bestT := allDfree.foldl (fun b tm =>
      if (tm &&& allowedT) == tm then max b (popcntL L tm) else b) 0
    max best bestT) 0
private def diffWinMask (L m sm tm : ℕ) : ℕ :=
  (List.range (m - 3)).foldl (fun acc j =>
    let r := j + 1
    let hit := (List.range L).any fun s =>
      ((sm >>> s) &&& 1 == 1) && ((tm >>> ((s + L - r) % L)) &&& 1 == 1)
    if hit then acc ||| (1 <<< j) else acc) 0
private def exactKneserR2Forb (m d1 d2 p1 q1 p2 q2 : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  let df1 := (List.range (1 <<< L1)).filter (fun mk => isDfreeMask L1 d1 mk)
  let df2 := (List.range (1 <<< L2)).filter (fun mk => isDfreeMask L2 d2 mk)
  let s1s := df1.filter fun mk => popcntL L1 mk == p1 && (p1 == 0 || (mk &&& 1 == 1))
  let t1s := df1.filter fun mk => popcntL L1 mk == q1
  let s2s := df2.filter fun mk => popcntL L2 mk == p2 && (p2 == 0 || (mk &&& 1 == 1))
  let t2s := df2.filter fun mk => popcntL L2 mk == q2
  let w1s := (s1s.flatMap fun sm => t1s.map fun tm => diffWinMask L1 m sm tm).eraseDups
  let w2s := (s2s.flatMap fun sm => t2s.map fun tm => diffWinMask L2 m sm tm).eraseDups
  w1s.all fun m1 =>
    w2s.all fun m2 =>
      (List.range (m - 3)).any fun j =>
        let r := j + 1
        let r2 := m - 2 - r
        ((m1 >>> j) &&& 1 == 1) && (1 ≤ r2) && (r2 ≤ m - 3) && ((m2 >>> (r2 - 1)) &&& 1 == 1)
private def singleVertexCKVal (m d W0 : ℕ) : ℕ :=
  match m, d, W0 with
  | 6, 1, 2 => 20
  | 6, 1, 3 => 19
  | 6, 2, 2 => 20
  | 7, 1, 2 => 24
  | 7, 1, 3 => 24
  | 7, 1, 4 => 24
  | 7, 2, 2 => 27
  | 7, 2, 3 => 23
  | 8, 1, 2 => 37
  | 8, 1, 3 => 30
  | 8, 1, 4 => 28
  | 8, 2, 2 => 35
  | 8, 2, 3 => 28
  | 8, 2, 4 => 28
  | 9, 1, 2 => 44
  | 9, 1, 3 => 36
  | 9, 1, 4 => 34
  | 9, 2, 2 => 41
  | 9, 2, 3 => 32
  | 9, 2, 4 => 32
  | _, _, _ => eCSharp m d
private def edgeCKVal (m wA wY : ℕ) : ℕ :=
  let lo := min wA wY
  let hi := max wA wY
  match m, lo, hi with
  | 5, 2, 2 => 14
  | 6, 1, 3 => 16
  | 6, 2, 3 => 0
  | 6, 3, 3 => 0
  | 7, 1, 3 => 21
  | 7, 2, 3 => 20
  | 7, 3, 3 => 19
  | 7, 1, 4 => 20
  | 7, 2, 4 => 20
  | 7, 3, 4 => 0
  | 7, 4, 4 => 0
  | 8, 3, 4 => 24
  | 8, 4, 4 => 24
  | _, _, _ => eCSharp m 1
private def crossGhlmCKVal (m delta wA wY : ℕ) : ℕ :=
  let lo := min wA wY
  let hi := max wA wY
  match m, delta, lo, hi with
  | 6, 3, 1, 2 => 17
  | 6, 3, 2, 2 => 14
  | 7, 4, 1, 2 => 20
  | 7, 4, 2, 2 => 16
  | 8, 4, 1, 2 => 25
  | 8, 4, 2, 2 => 20
  | 8, 4, 1, 3 => 23
  | 9, 4, 1, 4 => 26
  | 9, 4, 2, 4 => 24
  | _, _, _, _ => eCSharp m 1
/- ### Engine Specifications `H1` and `H2` -/
private def TradeoffsAndTwoCycleMicro : Prop :=
  (∀ (L d : ℕ) [NeZero L], 2 ≤ L → 1 ≤ d →
    ∀ (forb : ℕ → Bool) (S T : Finset (ZMod L)),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      (∀ s ∈ S, ∀ t ∈ T, forb (s - t).val = false) →
      T.card ≤ exactMaxT L d forb S.card) ∧
  (∀ (m d1 d2 : ℕ) [NeZero (m + d1)] [NeZero (m + d2)], 5 ≤ m → 1 ≤ d1 → 1 ≤ d2 →
    ∀ (S1 T1 : Finset (ZMod (m + d1))) (S2 T2 : Finset (ZMod (m + d2))),
      (∀ x ∈ S1, ∀ t : ℕ, 2 ≤ t → t ≤ d1 + 1 → x + (t : ZMod (m + d1)) ∉ S1) →
      (∀ y ∈ T1, ∀ t : ℕ, 2 ≤ t → t ≤ d1 + 1 → y + (t : ZMod (m + d1)) ∉ T1) →
      (∀ x ∈ S2, ∀ t : ℕ, 2 ≤ t → t ≤ d2 + 1 → x + (t : ZMod (m + d2)) ∉ S2) →
      (∀ y ∈ T2, ∀ t : ℕ, 2 ≤ t → t ≤ d2 + 1 → y + (t : ZMod (m + d2)) ∉ T2) →
      exactKneserR2Forb m d1 d2 S1.card T1.card S2.card T2.card = true →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ m - 3 ∧
        (∃ s1 ∈ S1, ∃ t1 ∈ T1, s1 - t1 = (r : ZMod (m + d1))) ∧
        (∃ s2 ∈ S2, ∃ t2 ∈ T2, s2 - t2 = ((m - 2 - r : ℕ) : ZMod (m + d2)))) ∧
  (∀ G : SimpleGraph (Fin 12 ⊕ Fin 12),
    (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ i : Fin 6, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
    (∀ i : Fin 6, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩)) →
    (∀ i : Fin 6, G.Adj (Sum.inl ⟨6 + i.val, by omega⟩) (Sum.inr ⟨6 + i.val, by omega⟩)) →
    (∀ i : Fin 6, G.Adj (Sum.inr ⟨6 + i.val, by omega⟩)
      (Sum.inl ⟨6 + (i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩)) →
    ¬ (cycleGraph 10 ⊑ G) →
    (Finset.univ.filter fun p : Fin 12 × Fin 12 => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 38) ∧
  (∀ (m : ℕ) (_hm : m = 6 ∨ m = 7 ∨ m = 8),
    let L := m + 1
    let cap := if m = 6 then 14 else if m = 7 then 16 else 22
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ cap)
private def exactDmax (m d : ℕ) : ℕ :=
  exactMaxT (m + d) d (fun _ => false) 0
private def svBoundMicro (m d W0 : ℕ) : ℕ :=
  if m = 5 ∧ d = 1 then 16
  else if d = 1 ∨ d = 2 then singleVertexCKVal m d W0
  else eCSharp m d
private def R1Micro (m : ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ ∃ W0 : ℕ, W0 ≤ exactDmax m d ∧
  ∃ (R : SimpleGraph (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d)))
    (w : Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d) → ℕ) (eC : ℕ),
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
    (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
    (∀ v, w v ≤ W0) ∧
    eC ≤ svBoundMicro m d W0 ∧
    (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC + bipEdgesIn R Finset.univ + ∑ v, w v) ∧
    (d = 1 → m ≤ 8 → ∀ x y, R.Adj x y →
      (edgeCKVal m (w x) (w y) = 0 → False) ∧ eC ≤ edgeCKVal m (w x) (w y)) ∧
    (d = 1 → 6 ≤ m → ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 →
      ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ m - 1 →
        (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 →
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) →
        eC ≤ crossGhlmCKVal m delta (w x) (w y)) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (m + d) d forb (w x)) ∧
    (∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (m + d) d forb (w x) ∧
        w x ≤ exactMaxT (m + d) d (fun r => forb ((m + d - r) % (m + d))) (w y))
/- ### Shared Micro Core Engine (`K` decomposition, `BipGHLM`, `Zipper-Hall`, `exactMaxT` tables, `Kneser` cliques) -/
private lemma bipEdgesIn_univ_eq {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) :
    bipEdgesIn G Finset.univ =
      (Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
  unfold bipEdgesIn; simp only [Finset.mem_univ, true_and]
private lemma bip_walk_parity {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {u v : Fin a ⊕ Fin b} (P : G.Walk u v) :
    (u.isLeft = v.isLeft ↔ P.length % 2 = 0) := by
  induction P with
  | nil => simp
  | @cons x y z hxy Q ih =>
    have hneq : x.isLeft ≠ y.isLeft := by
      rcases hbip x y hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> cases x <;> cases y <;> simp_all
    simp only [SimpleGraph.Walk.length_cons]
    cases hx : x.isLeft <;> cases hy : y.isLeft <;> cases hz : z.isLeft <;> simp_all <;> omega
private lemma walk_len_le_two_sides {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {u v : Fin a ⊕ Fin b} (P : G.Walk u v) (hP : P.IsPath) :
    (u.isLeft → v.isLeft → P.length ≤ 2 * (a - 1) ∧ P.length ≤ 2 * b) ∧
    (u.isRight → v.isRight → P.length ≤ 2 * a ∧ P.length ≤ 2 * (b - 1)) ∧
    (u.isLeft ≠ v.isLeft → P.length ≤ 2 * a - 1 ∧ P.length ≤ 2 * b - 1) := by
  have hnodup : P.support.Nodup := hP.support_nodup
  have hlen_s : P.support.length = P.length + 1 := SimpleGraph.Walk.length_support P
  let L_list := P.support.filter fun z => z.isLeft
  let R_list := P.support.filter fun z => z.isRight
  have hL_le : L_list.length ≤ a := by
    have hnd : L_list.Nodup := hnodup.filter _
    let f : Fin a ⊕ Fin b → Finset (Fin a) := fun z => match z with | Sum.inl x => {x} | Sum.inr _ => ∅
    have hsub : L_list.toFinset ⊆ Finset.univ.image Sum.inl := by
      intro z hz; rw [List.mem_toFinset, List.mem_filter] at hz
      cases z with
      | inl x => exact Finset.mem_image_of_mem Sum.inl (Finset.mem_univ x)
      | inr y => simp at hz
    calc L_list.length = L_list.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ.image Sum.inl : Finset (Fin a ⊕ Fin b)).card := Finset.card_le_card hsub
      _ ≤ a := Finset.card_image_le.trans (by simp)
  have hR_le : R_list.length ≤ b := by
    have hnd : R_list.Nodup := hnodup.filter _
    have hsub : R_list.toFinset ⊆ Finset.univ.image Sum.inr := by
      intro z hz; rw [List.mem_toFinset, List.mem_filter] at hz
      cases z with
      | inl x => simp at hz
      | inr y => exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ y)
    calc R_list.length = R_list.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ.image Sum.inr : Finset (Fin a ⊕ Fin b)).card := Finset.card_le_card hsub
      _ ≤ b := Finset.card_image_le.trans (by simp)
  have hcount : ∀ {x y : Fin a ⊕ Fin b} (Q : G.Walk x y),
      (x.isLeft → (Q.support.filter (·.isLeft)).length = Q.length / 2 + 1 ∧
                  (Q.support.filter (·.isRight)).length = (Q.length + 1) / 2) ∧
      (x.isRight → (Q.support.filter (·.isLeft)).length = (Q.length + 1) / 2 ∧
                   (Q.support.filter (·.isRight)).length = Q.length / 2 + 1) := by
    intro x y Q; induction Q with
    | @nil x0 =>
      constructor <;> intro h <;> cases x0 <;> simp [List.filter] at h ⊢
    | @cons x0 y0 z0 hxy Q ih =>
      rcases hbip x0 y0 hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hyr : y0.isRight = true := hy
        have hyl : y0.isLeft = false := by cases y0 <;> simp_all
        have hxr : x0.isRight = false := by cases x0 <;> simp_all
        have hih := ih.2 hyr
        constructor
        · intro _; simp only [SimpleGraph.Walk.support_cons, List.filter_cons, hx, hxr, ↓reduceIte,
            Bool.false_eq_true, List.length_cons, SimpleGraph.Walk.length_cons]
          omega
        · intro h; rw [hxr] at h; cases h
      · have hyl : y0.isLeft = true := hy
        have hxr : x0.isRight = true := hx
        have hxl : x0.isLeft = false := by cases x0 <;> simp_all
        have hih := ih.1 hyl
        constructor
        · intro h; rw [hxl] at h; cases h
        · intro _; simp only [SimpleGraph.Walk.support_cons, List.filter_cons, hxl, hxr, ↓reduceIte,
            Bool.false_eq_true, List.length_cons, SimpleGraph.Walk.length_cons]
          omega
  have hpar := bip_walk_parity hbip P
  refine ⟨?_, ?_, ?_⟩
  · intro hul hvl
    have hev : P.length % 2 = 0 := hpar.mp (by rw [hul, hvl])
    have hc := (hcount P).1 hul
    change L_list.length = P.length / 2 + 1 ∧ R_list.length = (P.length + 1) / 2 at hc
    omega
  · intro hur hvr
    have hul : u.isLeft = false := by cases u <;> simp_all
    have hvl : v.isLeft = false := by cases v <;> simp_all
    have hev : P.length % 2 = 0 := hpar.mp (by rw [hul, hvl])
    have hc := (hcount P).2 hur
    change L_list.length = (P.length + 1) / 2 ∧ R_list.length = P.length / 2 + 1 at hc
    omega
  · intro hneq
    have hodd : P.length % 2 = 1 := by
      have hne0 : P.length % 2 ≠ 0 := fun h0 => hneq (hpar.mpr h0)
      omega
    by_cases hul : u.isLeft = true
    · have hc := (hcount P).1 hul
      change L_list.length = P.length / 2 + 1 ∧ R_list.length = (P.length + 1) / 2 at hc
      omega
    · have hur : u.isRight = true := by cases u <;> simp_all
      have hc := (hcount P).2 hur
      change L_list.length = (P.length + 1) / 2 ∧ R_list.length = P.length / 2 + 1 at hc
      omega
/-- Extract a typed bipartite subgraph `H : SimpleGraph (Fin aK ⊕ Fin bK)` from any subset `K`. -/
private lemma extract_bip_sub {aR bR : ℕ} (R : SimpleGraph (Fin aR ⊕ Fin bR))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin aR ⊕ Fin bR)) :
    let KA : Finset (Fin aR) := Finset.univ.filter fun x => Sum.inl x ∈ K
    let KY : Finset (Fin bR) := Finset.univ.filter fun y => Sum.inr y ∈ K
    ∃ (H : SimpleGraph (Fin KA.card ⊕ Fin KY.card))
      (emb : (Fin KA.card ⊕ Fin KY.card) ≃ (K : Set (Fin aR ⊕ Fin bR))),
      (∀ u v, H.Adj u v ↔ R.Adj (emb u).val (emb v).val) ∧
      (∀ u, (emb u).val.isLeft ↔ u.isLeft) ∧
      (∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      K.card = KA.card + KY.card ∧
      bipEdgesIn R K = (Finset.univ.filter fun p : Fin KA.card × Fin KY.card => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ∧
      (∀ u : Fin KA.card ⊕ Fin KY.card,
        (Finset.univ.filter fun w => H.Adj u w).card = (K.filter (R.Adj (emb u).val)).card) ∧
      (∀ x : Fin KA.card,
        (Finset.univ.filter fun y : Fin KY.card => H.Adj (Sum.inl x) (Sum.inr y)).card =
        (K.filter (R.Adj (emb (Sum.inl x)).val)).card) ∧
      (∀ y : Fin KY.card,
        (Finset.univ.filter fun x : Fin KA.card => H.Adj (Sum.inl x) (Sum.inr y)).card =
        (K.filter (R.Adj (emb (Sum.inr y)).val)).card) := by
  intro KA KY
  let eA : Fin KA.card ≃ {x : Fin aR // x ∈ KA} := KA.equivFin.symm
  let eY : Fin KY.card ≃ {y : Fin bR // y ∈ KY} := KY.equivFin.symm
  let emb : (Fin KA.card ⊕ Fin KY.card) ≃ (K : Set (Fin aR ⊕ Fin bR)) :=
    { toFun := fun v => match v with
        | Sum.inl x => ⟨Sum.inl (eA x).1, (Finset.mem_filter.mp (eA x).2).2⟩
        | Sum.inr y => ⟨Sum.inr (eY y).1, (Finset.mem_filter.mp (eY y).2).2⟩
      invFun := fun ⟨z, hz⟩ => match z, hz with
        | Sum.inl x, hx => Sum.inl (eA.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        | Sum.inr y, hy => Sum.inr (eY.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩)
      left_inv := fun v => by
        cases v with
        | inl x => simp
        | inr y => simp
      right_inv := fun ⟨z, hz⟩ => by
        cases z with
        | inl x => simp
        | inr y => simp }
  let H : SimpleGraph (Fin KA.card ⊕ Fin KY.card) :=
    { Adj := fun u v => R.Adj (emb u).val (emb v).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v h; have h1 := hRb (emb u).val (emb v).val h; cases u <;> cases v <;> exact h1
  have hKcard : K.card = KA.card + KY.card := by
    have h1 := Fintype.card_congr emb
    simp only [Fintype.card_sum, Fintype.card_fin] at h1
    exact (Fintype.card_coe K).symm.trans h1.symm
  have hE : bipEdgesIn R K = (Finset.univ.filter fun p : Fin KA.card × Fin KY.card => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    unfold bipEdgesIn; symm
    refine Finset.card_bij (fun p _ => ((eA p.1).1, (eY p.2).1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(Finset.mem_filter.mp (eA p.1).2).2, (Finset.mem_filter.mp (eY p.2).2).2, hp⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst h))) (eY.injective (Subtype.ext (congrArg Prod.snd h)))
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(eA.symm ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1⟩⟩,
               eY.symm ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.1⟩⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change R.Adj (Sum.inl (eA (eA.symm _)).1) (Sum.inr (eY (eY.symm _)).1)
        rw [eA.apply_symm_apply, eY.apply_symm_apply]; exact hq.2.2
      · exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _)) (congrArg Subtype.val (eY.apply_symm_apply _))
  have hdeg : ∀ u : Fin KA.card ⊕ Fin KY.card,
      (Finset.univ.filter fun w => H.Adj u w).card = (K.filter (R.Adj (emb u).val)).card := by
    intro u
    refine Finset.card_bij (fun w _ => (emb w).val) ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨(emb w).2, hw⟩
    · intro w1 _ w2 _ h; exact emb.injective (Subtype.ext h)
    · intro z hz; rw [Finset.mem_filter] at hz
      refine ⟨emb.symm ⟨z, hz.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Subtype.val (emb.apply_symm_apply _)⟩
      change R.Adj (emb u).val (emb (emb.symm ⟨z, hz.1⟩)).val
      rw [emb.apply_symm_apply]; exact hz.2
  refine ⟨H, emb, fun _ _ => Iff.rfl, fun u => by cases u <;> rfl, hHb, hKcard, hE, hdeg, ?_, ?_⟩
  · intro x; rw [← hdeg (Sum.inl x)]
    refine Finset.card_bij (fun y _ => Sum.inr y) (fun y hy => by simpa using hy) (fun _ _ _ _ h => Sum.inr.inj h) ?_
    intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    cases w with
    | inl x' => exfalso; rcases hHb _ _ hw with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
    | inr y => exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  · intro y; rw [← hdeg (Sum.inr y)]
    refine Finset.card_bij (fun x _ => Sum.inl x) (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.symm)
      (fun _ _ _ _ h => Sum.inl.inj h) ?_
    intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    cases w with
    | inl x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.symm⟩, rfl⟩
    | inr y' => exfalso; rcases hHb _ _ hw with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
/-- Transport 2-connectivity across a graph isomorphism `emb : H ≃g R.induce K`. -/
private lemma two_conn_of_iso {a b aR bR : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {K : Finset (Fin aR ⊕ Fin bR)}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (emb : (Fin a ⊕ Fin b) ≃ (K : Set (Fin aR ⊕ Fin bR)))
    (hadj : ∀ u v, H.Adj u v ↔ R.Adj (emb u).val (emb v).val)
    (hc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (h2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) :
    H.Connected ∧ ∀ v : Fin a ⊕ Fin b, (H.induce {w | w ≠ v}).Connected := by
  let iso : H ≃g R.induce (K : Set (Fin aR ⊕ Fin bR)) :=
    { toEquiv := emb, map_rel_iff' := fun {u v} => (hadj u v).symm }
  constructor
  · haveI : Nonempty (Fin a ⊕ Fin b) := by obtain ⟨z⟩ := hc.nonempty; exact ⟨emb.symm z⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨P⟩ := hc (emb u) (emb v)
    exact ⟨(P.map iso.symm.toHom).copy (emb.symm_apply_apply u) (emb.symm_apply_apply v)⟩
  · intro v
    haveI : Nonempty ({w : Fin a ⊕ Fin b | w ≠ v} : Set (Fin a ⊕ Fin b)) := by
      obtain ⟨⟨z, hz⟩⟩ := (h2c (emb v)).nonempty
      exact ⟨⟨emb.symm z, fun h => hz (by rw [← h, emb.apply_symm_apply])⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ => ?_⟩
    have hu' : emb u ≠ emb v := fun h => hu (emb.injective h)
    have hw' : emb w ≠ emb v := fun h => hw (emb.injective h)
    obtain ⟨P⟩ := h2c (emb v) ⟨emb u, hu'⟩ ⟨emb w, hw'⟩
    let hom : (R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ emb v} →g H.induce {q | q ≠ v} :=
      { toFun := fun ⟨z, hz⟩ => ⟨emb.symm z, fun h => hz (by rw [← h, emb.apply_symm_apply])⟩
        map_rel' := fun {z1 z2} h => (hadj _ _).mpr (by simpa [emb.apply_symm_apply] using h) }
    exact ⟨(P.map hom).copy (Subtype.ext (emb.symm_apply_apply u)) (Subtype.ext (emb.symm_apply_apply w))⟩
/-- Apply `BipGHLM` in a 2-connected bipartite graph `H` to get `delta - 1` consecutive paths
between any distinct `x, y` (same-side, opp-side non-adj, OR opp-side adj by deleting edge `xy`!). -/
private lemma bipghlm_in_2conn {a b delta : ℕ} (hghlm : BipGHLM)
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (h2c : H.Connected ∧ ∀ v : Fin a ⊕ Fin b, (H.induce {w | w ≠ v}).Connected)
    (hd : 2 ≤ delta)
    (hdeg : ∀ v : Fin a ⊕ Fin b, delta ≤ (Finset.univ.filter fun w => H.Adj v w).card)
    (h3 : 3 ≤ a + b) (x y : Fin a ⊕ Fin b) (hxy : x ≠ y) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < delta - 1 →
      ∃ P : H.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j := by
  let H' : SimpleGraph (Fin a ⊕ Fin b) :=
    { Adj := fun u v => H.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
      symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (by tauto)⟩⟩
      loopless := ⟨fun u ⟨h1, _⟩ => h1.ne rfl⟩ }
  have hH'b : ∀ u v, H'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) :=
    fun u v h => hHb u v h.1
  have hnotadj : ¬ H'.Adj x y := fun h => h.2 (Or.inl ⟨rfl, rfl⟩)
  have hsup_eq : H' ⊔ SimpleGraph.fromEdgeSet {s(x, y)} = H ⊔ SimpleGraph.fromEdgeSet {s(x, y)} := by
    ext u v; simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      Sym2.eq_iff, H']
    by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · have hne : u ≠ v := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
      simp [h, hne]
    · simp [h]
  have h2c_sup : (H' ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Connected ∧
      ∀ v : Fin a ⊕ Fin b, ((H' ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {w | w ≠ v}).Connected := by
    rw [hsup_eq]
    have hle : H ≤ H ⊔ SimpleGraph.fromEdgeSet {s(x, y)} := le_sup_left
    constructor
    · haveI : Nonempty (Fin a ⊕ Fin b) := h2c.1.nonempty
      refine ⟨fun u v => ?_⟩
      obtain ⟨P⟩ := h2c.1 u v
      exact ⟨P.map (SimpleGraph.Hom.ofLE hle)⟩
    · intro v
      haveI : Nonempty ({w : Fin a ⊕ Fin b | w ≠ v} : Set (Fin a ⊕ Fin b)) := (h2c.2 v).nonempty
      refine ⟨fun u w => ?_⟩
      obtain ⟨P⟩ := h2c.2 v u w
      let hom : H.induce {w | w ≠ v} →g (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {w | w ≠ v} :=
        { toFun := id, map_rel' := fun h => hle h }
      exact ⟨P.map hom⟩
  have hdeg' : ∀ v : Fin a ⊕ Fin b, v ≠ x → v ≠ y →
      (delta - 1) + 1 ≤ (Finset.univ.filter fun w => H'.Adj v w).card := by
    intro v hvx hvy
    have heq : (Finset.univ.filter fun w => H'.Adj v w) = (Finset.univ.filter fun w => H.Adj v w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, H']
      exact ⟨fun h => h.1, fun h => ⟨h, fun hc => by rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction⟩⟩
    rw [heq]; have := hdeg v; omega
  obtain ⟨ℓ, hℓ2, hpaths⟩ := hghlm a b h3 H' hH'b x y hxy hnotadj h2c_sup (delta - 1) (by omega)
    (fun v hvx hvy => by convert hdeg' v hvx hvy)
  refine ⟨ℓ, hℓ2, fun j hj => ?_⟩
  obtain ⟨P, hPp, hPl⟩ := hpaths j hj
  let hom : H' →g H := { toFun := id, map_rel' := fun h => h.1 }
  exact ⟨P.map hom, hPp.map Function.injective_id, by rw [SimpleGraph.Walk.length_map, hPl]⟩
/-- Helper: `exactMaxT` lookup for same-side `k` consecutive even paths `2*l0 .. 2*(l0+k-1)` with `l0 ∈ [l0_min, l0_max]`. -/
private def checkSameTradeTable (m d W k l0_min l0_max : ℕ) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    (List.range (l0_max + 1 - l0_min)).all fun di =>
      let l0 := l0_min + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
      decide (min W (exactMaxT L d forb wS) ≤ tbl.getD wS 0)
private lemma same_trade_of_table {a b m d W k l0_min l0_max : ℕ}
    {R : SimpleGraph (Fin a ⊕ Fin b)} {w : Fin a ⊕ Fin b → ℕ}
    (hw : ∀ v, w v ≤ W)
    (htrade : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (m + d) d forb (w x))
    (tbl : List ℕ) (hchk : checkSameTradeTable m d W k l0_min l0_max tbl = true)
    {x y : Fin a ⊕ Fin b} (hxy : x ≠ y) (hsame : x.isLeft = y.isLeft)
    (hwx : w x < tbl.length)
    (l0 : ℕ) (hl1 : l0_min ≤ l0) (hl2 : l0 ≤ l0_max) (_hl_pos : 1 ≤ l0)
    (hpaths : ∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j)) :
    w y ≤ tbl.getD (w x) 0 := by
  let L := m + d
  let forb : ℕ → Bool := fun r =>
    (List.range d).any fun dh =>
      let h := m + dh
      (List.range k).any fun j =>
        let len := l0 + j
        decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
  have h1 : w y ≤ exactMaxT L d forb (w x) := by
    refine htrade x y hxy hsame forb ?_
    intro r _ hfr
    dsimp only [forb] at hfr
    rw [List.any_eq_true] at hfr; obtain ⟨dh, hdh, hfr2⟩ := hfr; rw [List.mem_range] at hdh
    rw [List.any_eq_true] at hfr2; obtain ⟨j, hj, hdec⟩ := hfr2; rw [List.mem_range] at hj
    rw [decide_eq_true_eq] at hdec
    exact ⟨m + dh, by omega, by omega, l0 + j, hdec.1, hdec.2, hpaths j hj⟩
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hchk (w x) (List.mem_range.mpr hwx))
    (l0 - l0_min) (List.mem_range.mpr (by omega))
  have hdi : l0_min + (l0 - l0_min) = l0 := by omega
  simp only [hdi, decide_eq_true_eq] at h2
  exact (le_min (hw y) h1).trans h2
/-- Helper: `exactMaxT` lookup for opposite-side `k` consecutive odd paths `2*l0-1 .. 2*(l0+k-1)-1`
(plus optional length-1 edge if `hasEdge = true`), symmetric in both directions (`w y ≤ tbl[w x]` AND `w x ≤ tbl[w y]`). -/
private def checkOppTradeTable (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    (List.range (l0_max + 1 - l0_min)).all fun di =>
      let l0 := l0_min + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          (if hasEdge then decide (1 + r + 1 = h ∨ (0 < r ∧ 1 + (L - r) = h)) else false) ||
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ (0 < r ∧ len + (L - r) = h)))
      decide (min W (exactMaxT L d forb wS) ≤ tbl.getD wS 0 ∧
              min W (exactMaxT L d (fun r => forb ((L - r) % L)) wS) ≤ tbl.getD wS 0)
private lemma opp_trade_of_table {a b m d W k l0_min l0_max : ℕ} {hasEdge : Bool}
    {R : SimpleGraph (Fin a ⊕ Fin b)} {w : Fin a ⊕ Fin b → ℕ}
    (hw : ∀ v, w v ≤ W)
    (htrade : ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (m + d) d forb (w x) ∧
        w x ≤ exactMaxT (m + d) d (fun r => forb ((m + d - r) % (m + d))) (w y))
    (tbl : List ℕ) (hchk : checkOppTradeTable m d W k l0_min l0_max hasEdge tbl = true)
    {x y : Fin a ⊕ Fin b} (hxl : x.isLeft) (hyr : y.isRight)
    (hwx : w x < tbl.length) (hwy : w y < tbl.length)
    (hadj : hasEdge = true → R.Adj x y)
    (l0 : ℕ) (hl1 : l0_min ≤ l0) (hl2 : l0 ≤ l0_max) (_hl_pos : 1 ≤ l0)
    (hpaths : ∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1) :
    w y ≤ tbl.getD (w x) 0 ∧ w x ≤ tbl.getD (w y) 0 := by
  let L := m + d
  let forb : ℕ → Bool := fun r =>
    (List.range d).any fun dh =>
      let h := m + dh
      (if hasEdge then decide (1 + r + 1 = h ∨ (0 < r ∧ 1 + (L - r) = h)) else false) ||
      (List.range k).any fun j =>
        let len := l0 + j
        decide (1 ≤ len ∧ (len + r + 1 = h ∨ (0 < r ∧ len + (L - r) = h)))
  have h1 := htrade x y hxl hyr forb (by
    intro r _ hfr; dsimp only [forb] at hfr
    rw [List.any_eq_true] at hfr; obtain ⟨dh, hdh, hfr2⟩ := hfr; rw [List.mem_range] at hdh
    rw [Bool.or_eq_true] at hfr2
    rcases hfr2 with hedge | hpath
    · cases hhe : hasEdge
      · rw [hhe] at hedge; simp at hedge
      · rw [hhe] at hedge; simp only [↓reduceIte, decide_eq_true_eq] at hedge
        exact ⟨m + dh, by omega, by omega, 1, le_refl 1, hedge,
          SimpleGraph.Walk.cons (hadj hhe) SimpleGraph.Walk.nil,
          by simp [SimpleGraph.Walk.isPath_def, (hadj hhe).ne], rfl⟩
    · rw [List.any_eq_true] at hpath; obtain ⟨j, hj, hdec⟩ := hpath; rw [List.mem_range] at hj
      rw [decide_eq_true_eq] at hdec
      exact ⟨m + dh, by omega, by omega, l0 + j, hdec.1, hdec.2, hpaths j hj⟩)
  have hdi : l0_min + (l0 - l0_min) = l0 := by omega
  have h2x := List.all_eq_true.mp (List.all_eq_true.mp hchk (w x) (List.mem_range.mpr hwx))
    (l0 - l0_min) (List.mem_range.mpr (by omega))
  have h2y := List.all_eq_true.mp (List.all_eq_true.mp hchk (w y) (List.mem_range.mpr hwy))
    (l0 - l0_min) (List.mem_range.mpr (by omega))
  simp only [hdi, decide_eq_true_eq] at h2x h2y
  exact ⟨(le_min (hw y) h1.1).trans h2x.1, (le_min (hw x) h1.2).trans h2y.2⟩
/-- Kneser clique excess verifier: checks that every `(a, b) ∈ [0..W1] × [0..W2]` with `a + b > Wkn`
lies in some clique of mutually `exactKneserFullForb`-incompatible pairs, and sums max excess per clique. -/
private lemma cycle_of_path_and_adj {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (k : ℕ) (hk : 2 ≤ k)
    (P : G.Walk x y) (hP : P.IsPath) (hlen : P.length = 2 * k - 1) :
    cycleGraph (2 * k) ⊑ G := by
  haveI : NeZero (2 * k) := ⟨by omega⟩
  have hsup_len : P.support.length = 2 * k := by rw [SimpleGraph.Walk.length_support, hlen]; omega
  let f : Fin (2 * k) → V := fun i => P.getVert i.val
  have hfinj : Function.Injective f := by
    intro i j hij
    have hnd := hP.support_nodup
    have h1 : P.support[i.val]'(by omega) = P.support[j.val]'(by omega) := by
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega : i.val ≤ P.length),
          ← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega : j.val ≤ P.length)]
      exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  have hf0 : f ⟨0, by omega⟩ = x := SimpleGraph.Walk.getVert_zero P
  have hflast : f ⟨2 * k - 1, by omega⟩ = y := by
    simp only [f, ← hlen]; exact SimpleGraph.Walk.getVert_length P
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  intro u v huv
  have h1val : (1 : Fin (2 * k)).val = 1 := by
    change 1 % (2 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
  have hstep : ∀ t : Fin (2 * k), G.Adj (f t) (f (t + 1)) := by
    intro t
    have htv : (t + 1).val = (t.val + 1) % (2 * k) := by
      rw [Fin.val_add, h1val]
    by_cases hlt : t.val + 1 < 2 * k
    · have ht1 : (t + 1).val = t.val + 1 := htv.trans (Nat.mod_eq_of_lt hlt)
      have h := SimpleGraph.Walk.adj_getVert_succ P (by omega : t.val < P.length)
      simpa only [f, ht1] using h
    · have hlast : t.val = 2 * k - 1 := by have := t.isLt; omega
      have ht0 : (t + 1).val = 0 := by rw [htv, show t.val + 1 = 2 * k by omega, Nat.mod_self]
      have ht_eq : t = ⟨2 * k - 1, by omega⟩ := Fin.ext hlast
      have ht1_eq : t + 1 = ⟨0, by omega⟩ := Fin.ext ht0
      have hft : f t = y := by rw [ht_eq]; exact hflast
      have hft1 : f (t + 1) = x := by rw [ht1_eq]; exact hf0
      rw [hft, hft1]; exact hxy.symm
  have hsub_add : ∀ a b : Fin (2 * k), (b - a).val = 1 → b = a + 1 := fun a b h => by
    have hba : b - a = 1 := Fin.ext (by rw [h, h1val])
    have : (b - a) + a = 1 + a := congrArg (· + a) hba
    simpa [sub_add_cancel, add_comm] using this
  rcases SimpleGraph.cycleGraph_adj'.mp huv with h | h
  · rw [hsub_add v u h]; exact (hstep v).symm
  · rw [hsub_add u v h]; exact hstep u
/-- Lift paths from `H : SimpleGraph (Fin aK ⊕ Fin bK)` back to `R` along `emb`. -/
private lemma lift_walk_emb {aK bK aR bR : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {K : Finset (Fin aR ⊕ Fin bR)}
    {H : SimpleGraph (Fin aK ⊕ Fin bK)}
    (emb : (Fin aK ⊕ Fin bK) ≃ (K : Set (Fin aR ⊕ Fin bR)))
    (hadj : ∀ u v, H.Adj u v ↔ R.Adj (emb u).val (emb v).val)
    {u v : Fin aK ⊕ Fin bK} (P : H.Walk u v) (hP : P.IsPath) :
    ∃ Q : R.Walk (emb u).val (emb v).val, Q.IsPath ∧ Q.length = P.length := by
  let hom : H →g R :=
    { toFun := fun z => (emb z).val
      map_rel' := fun h => (hadj _ _).mp h }
  have hinj : Function.Injective hom := fun x y h => emb.injective (Subtype.ext h)
  exact ⟨P.map hom, hP.map hinj, SimpleGraph.Walk.length_map hom P⟩
/-- Auxiliary foldl max bound over `List.range n`. -/
private def checkDfreeTree (L d : ℕ) (dfC : List (List ℕ)) : ℕ → ℕ → Bool
  | 0, hi => if isDfreeMask L d hi then dfC.any (fun c => c.contains hi) else true
  | k + 1, hi =>
    checkDfreeTree L d dfC k (2 * hi) &&
    (if (List.range d).all (fun j => if k + (j + 2) < L then (((2 * hi + 1) >>> (j + 2)) &&& 1) == 0 else true)
     then checkDfreeTree L d dfC k (2 * hi + 1)
     else true)
private lemma shiftRight_succ_eq_div2 (mk k : ℕ) : mk >>> (k + 1) = (mk >>> k) / 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]
private lemma shiftRight_add_eq (mk k t : ℕ) : (mk >>> k) >>> t = mk >>> (k + t) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
private lemma checkDfreeTree_sound (L d : ℕ) (dfC : List (List ℕ)) :
    ∀ (k hi : ℕ), k ≤ L → checkDfreeTree L d dfC k hi = true →
      ∀ mk : ℕ, mk >>> k = hi → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c := by
  intro k; induction k with
  | zero =>
    intro hi _ hchk mk hmk hdf
    simp only [Nat.shiftRight_zero] at hmk
    subst hmk
    unfold checkDfreeTree at hchk
    rw [if_pos hdf, List.any_eq_true] at hchk
    obtain ⟨c, hc, hmc⟩ := hchk
    exact ⟨c, hc, List.contains_iff_mem.mp hmc⟩
  | succ k ih =>
    intro hi hk hchk mk hmk hdf
    unfold checkDfreeTree at hchk
    rw [Bool.and_eq_true] at hchk
    rcases hchk with ⟨h0, h1⟩
    have hdiv : (mk >>> k) / 2 = hi := by rw [← shiftRight_succ_eq_div2, hmk]
    rcases Nat.mod_two_eq_zero_or_one (mk >>> k) with hm0 | hm1
    · have hq : mk >>> k = 2 * hi := by omega
      exact ih (2 * hi) (by omega) h0 mk hq hdf
    · have hq : mk >>> k = 2 * hi + 1 := by omega
      have hcan : (List.range d).all (fun j =>
          if k + (j + 2) < L then (((2 * hi + 1) >>> (j + 2)) &&& 1) == 0 else true) = true := by
        rw [List.all_eq_true]
        intro j hj; rw [List.mem_range] at hj
        split_ifs with hlt
        · unfold isDfreeMask at hdf
          have hx := List.all_eq_true.mp hdf k (List.mem_range.mpr (by omega))
          have hbit : ((mk >>> k) &&& 1 == 1) = true := by
            rw [Nat.and_one_is_mod, hm1]; rfl
          rw [if_pos hbit] at hx
          have hjx := List.all_eq_true.mp hx j (List.mem_range.mpr hj)
          dsimp only at hjx
          rw [Nat.mod_eq_of_lt hlt] at hjx
          rw [← hq, shiftRight_add_eq]
          exact hjx
        · rfl
      rw [if_pos hcan] at h1
      exact ih (2 * hi + 1) (by omega) h1 mk hq hdf
private lemma dfree_cover_of_tree (L d : ℕ) (dfC : List (List ℕ))
    (hchk : checkDfreeTree L d dfC L 0 = true) :
    ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c := by
  intro mk hlt hdf
  have hsh : mk >>> L = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    rw [Nat.shiftLeft_eq, one_mul] at hlt
    exact Nat.div_eq_of_lt hlt
  exact checkDfreeTree_sound L d dfC L 0 (le_refl L) hchk mk hsh hdf
/-- Constant-stack-depth kernel checker for `exactMaxT L d forb wS ≤ bound` using chunked `dfC`! -/
private def checkExactMaxTLe (L : ℕ) (forb : ℕ → Bool) (wS bound : ℕ) (dfC : List (List ℕ)) : Bool :=
  dfC.all fun cs => cs.all fun sm =>
    if popcntL L sm == wS && (wS == 0 || (sm &&& 1 == 1)) then
      let allowedT := (List.range L).foldl (fun acc t =>
        let ok := (List.range L).all fun s =>
          if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
        if ok then acc ||| (1 <<< t) else acc) 0
      dfC.all fun ct => ct.all fun tm =>
        if (tm &&& allowedT) == tm then decide (popcntL L tm ≤ bound) else true
    else true
private lemma foldl_le_const {α : Type*} (l : List α) (f : ℕ → α → ℕ) (C : ℕ)
    (hf : ∀ acc x, x ∈ l → acc ≤ C → f acc x ≤ C) :
    ∀ init, init ≤ C → l.foldl f init ≤ C := by
  induction l with
  | nil => intro init h; exact h
  | cons hd tl ih =>
    intro init h
    exact ih (fun acc x hx => hf acc x (List.mem_cons_of_mem hd hx)) (f init hd) (hf init hd (List.mem_cons_self ..) h)
private lemma exactMaxT_le_of_check (L d : ℕ) (forb : ℕ → Bool) (wS bound : ℕ) (dfC : List (List ℕ))
    (hcov : ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hchk : checkExactMaxTLe L forb wS bound dfC = true) :
    exactMaxT L d forb wS ≤ bound := by
  unfold exactMaxT
  let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
  have hall_sub : ∀ mk ∈ allDfree, ∃ c ∈ dfC, mk ∈ c := by
    intro mk hmk; rw [List.mem_filter, List.mem_range] at hmk
    exact hcov mk hmk.1 hmk.2
  refine foldl_le_const _ _ bound (fun best sm hsm hbest => ?_) 0 (Nat.zero_le bound)
  rw [List.mem_filter] at hsm
  obtain ⟨cs, hcs, hsm_c⟩ := hall_sub sm hsm.1
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk cs hcs) sm hsm_c
  rw [if_pos hsm.2] at h1
  refine max_le hbest ?_
  refine foldl_le_const allDfree _ bound (fun b tm htm hb => ?_) 0 (Nat.zero_le bound)
  obtain ⟨ct, hct, htm_c⟩ := hall_sub tm htm
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 ct hct) tm htm_c
  split_ifs with hok
  · rw [if_pos hok, decide_eq_true_eq] at h2; exact max_le hb h2
  · exact hb
/-- Constant-stack-depth verifier that `ws` covers all `diffFullWinMask L maxA sm tm` for `{2..d+1}`-free `sm, tm` of sizes `p, q`. -/
private def checkSameTradeTableFast (m d W k l0_min l0_max : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    if W ≤ tbl.getD wS 0 then true
    else
      (List.range (l0_max + 1 - l0_min)).all fun di =>
        let l0 := l0_min + di
        let L := m + d
        let forb : ℕ → Bool := fun r =>
          (List.range d).any fun dh =>
            let h := m + dh
            (List.range k).any fun j =>
              let len := l0 + j
              decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
        checkExactMaxTLe L forb wS (tbl.getD wS 0) dfC
private lemma checkSameTradeTable_of_fast (m d W k l0_min l0_max : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ)
    (hcov : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hfast : checkSameTradeTableFast m d W k l0_min l0_max dfC tbl = true) :
    checkSameTradeTable m d W k l0_min l0_max tbl = true := by
  unfold checkSameTradeTable
  rw [List.all_eq_true]; intro wS hwS
  rw [List.all_eq_true]; intro di hdi
  rw [decide_eq_true_eq]
  have hf := List.all_eq_true.mp hfast wS hwS
  by_cases hW : W ≤ tbl.getD wS 0
  · exact (min_le_left _ _).trans hW
  · rw [if_neg hW] at hf
    have h1 := List.all_eq_true.mp hf di hdi
    exact (min_le_right _ _).trans (exactMaxT_le_of_check (m + d) d _ wS (tbl.getD wS 0) dfC hcov h1)
private def checkOppTradeTableFast (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (dfC : List (List ℕ)) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    if W ≤ tbl.getD wS 0 then true
    else
      (List.range (l0_max + 1 - l0_min)).all fun di =>
        let l0 := l0_min + di
        let L := m + d
        let forb : ℕ → Bool := fun r =>
          (List.range d).any fun dh =>
            let h := m + dh
            (if hasEdge then decide (1 + r + 1 = h ∨ (0 < r ∧ 1 + (L - r) = h)) else false) ||
            (List.range k).any fun j =>
              let len := l0 + j
              decide (1 ≤ len ∧ (len + r + 1 = h ∨ (0 < r ∧ len + (L - r) = h)))
        checkExactMaxTLe L forb wS (tbl.getD wS 0) dfC &&
        checkExactMaxTLe L (fun r => forb ((L - r) % L)) wS (tbl.getD wS 0) dfC
private lemma checkOppTradeTable_of_fast (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (dfC : List (List ℕ)) (tbl : List ℕ)
    (hcov : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hfast : checkOppTradeTableFast m d W k l0_min l0_max hasEdge dfC tbl = true) :
    checkOppTradeTable m d W k l0_min l0_max hasEdge tbl = true := by
  unfold checkOppTradeTable
  rw [List.all_eq_true]; intro wS hwS
  rw [List.all_eq_true]; intro di hdi
  rw [decide_eq_true_eq]
  have hf := List.all_eq_true.mp hfast wS hwS
  by_cases hW : W ≤ tbl.getD wS 0
  · exact ⟨(min_le_left _ _).trans hW, (min_le_left _ _).trans hW⟩
  · rw [if_neg hW] at hf
    have h1 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hf di hdi)
    exact ⟨(min_le_right _ _).trans (exactMaxT_le_of_check (m + d) d _ wS (tbl.getD wS 0) dfC hcov h1.1),
           (min_le_right _ _).trans (exactMaxT_le_of_check (m + d) d _ wS (tbl.getD wS 0) dfC hcov h1.2)⟩
/- ### Shared R1 Core Engine (3-connected cherry, `j=1`/`j=2` Zarankiewicz, `Top2` discharging, Case-I peel+ZH) -/
/-- A path of even length `2*j` (`j >= 1`) in `R` between distinct `x, y` avoiding common neighbor `z`
closes with `x - z - y` to `C_{2*(j+1)}`. -/
private lemma cycle_of_path_and_cherry {V : Type*} {G : SimpleGraph V}
    {x y z : V} (hxz : G.Adj x z) (hzy : G.Adj z y) (j : ℕ) (hj : 1 ≤ j)
    (P : G.Walk x y) (hP : P.IsPath) (hlen : P.length = 2 * j) (hz_not : z ∉ P.support) :
    cycleGraph (2 * (j + 1)) ⊑ G := by
  have hsup_len : P.support.length = 2 * j + 1 := by rw [SimpleGraph.Walk.length_support, hlen]
  let Q : G.Walk z y := SimpleGraph.Walk.cons hxz.symm P
  have hQ_path : Q.IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨hP, hz_not⟩
  have hQ_len : Q.length = 2 * (j + 1) - 1 := by
    simp only [Q, SimpleGraph.Walk.length_cons, hlen]; omega
  exact cycle_of_path_and_adj hzy (j + 1) (by omega) Q hQ_path hQ_len
/-- Same-side length-2 cherry (`j = 1`) trade-table checker (needs NO 2-connectivity!). -/
private def checkCherryJ1Table (m d : ℕ) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    let L := m + d
    let forb : ℕ → Bool := fun r =>
      (List.range d).any fun dh =>
        let h := m + dh
        decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h)
    decide (exactMaxT L d forb wS ≤ tbl.getD wS 0)
private lemma cherry_j1_of_table {a b m d : ℕ}
    {R : SimpleGraph (Fin a ⊕ Fin b)} {w : Fin a ⊕ Fin b → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (htrade : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (m + d) d forb (w x))
    (tbl : List ℕ) (hchk : checkCherryJ1Table m d tbl = true)
    {x y z : Fin a ⊕ Fin b} (hxy : x ≠ y) (hxz : R.Adj x z) (hzy : R.Adj z y)
    (hwx : w x < tbl.length) :
    w y ≤ tbl.getD (w x) 0 := by
  have hsame : x.isLeft = y.isLeft := by
    rcases hRb x z hxz with ⟨hx, hz⟩ | ⟨hx, hz⟩ <;>
    rcases hRb z y hzy with ⟨hz2, hy⟩ | ⟨hz2, hy⟩ <;>
    cases x <;> cases y <;> cases z <;> simp at hx hz hz2 hy ⊢
  have hP : ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * 1 := by
    refine ⟨SimpleGraph.Walk.cons hxz (SimpleGraph.Walk.cons hzy SimpleGraph.Walk.nil), ?_, rfl⟩
    simp [SimpleGraph.Walk.isPath_def, hxz.ne, hzy.ne, hxy]
  let L := m + d
  let forb : ℕ → Bool := fun r =>
    (List.range d).any fun dh =>
      let h := m + dh
      decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h)
  have h1 : w y ≤ exactMaxT L d forb (w x) := by
    refine htrade x y hxy hsame forb ?_
    intro r _ hfr; dsimp only [forb] at hfr
    rw [List.any_eq_true] at hfr; obtain ⟨dh, hdh, hdec⟩ := hfr; rw [List.mem_range] at hdh
    rw [decide_eq_true_eq] at hdec
    exact ⟨m + dh, by omega, by omega, 1, le_refl 1, hdec, hP⟩
  have h2 := decide_eq_true_eq.mp (List.all_eq_true.mp hchk (w x) (List.mem_range.mpr hwx))
  exact h1.trans h2
private def checkCherryJ1TableFast (m d : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    let L := m + d
    let forb : ℕ → Bool := fun r =>
      (List.range d).any fun dh =>
        let h := m + dh
        decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h)
    checkExactMaxTLe L forb wS (tbl.getD wS 0) dfC
private lemma checkCherryJ1Table_of_fast (m d : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ)
    (hcov : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hfast : checkCherryJ1TableFast m d dfC tbl = true) :
    checkCherryJ1Table m d tbl = true := by
  unfold checkCherryJ1Table; rw [List.all_eq_true]; intro wS hwS; rw [decide_eq_true_eq]
  exact exactMaxT_le_of_check (m + d) d _ wS (tbl.getD wS 0) dfC hcov (List.all_eq_true.mp hfast wS hwS)
/-- Same-side `K_{2, 3}` checker (`j ∈ {1, 2}`: length-2 cherry AND length-4 path!). -/
private def checkK23Forb (m d w0 : ℕ) : Bool :=
  let L := m + d
  let forb : ℕ → Bool := fun r =>
    (List.range d).any fun dh =>
      let h := m + dh
      decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h ∨ 2 + r + 1 = h ∨ 2 + (L - r) + 1 = h)
  decide (exactMaxT L d forb w0 < w0)
private def checkK23ForbFast (m d w0 : ℕ) (dfC : List (List ℕ)) : Bool :=
  if w0 = 0 then false
  else
    let L := m + d
    let forb : ℕ → Bool := fun r =>
      (List.range d).any fun dh =>
        let h := m + dh
        decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h ∨ 2 + r + 1 = h ∨ 2 + (L - r) + 1 = h)
    checkExactMaxTLe L forb w0 (w0 - 1) dfC
private lemma checkK23Forb_of_fast (m d w0 : ℕ) (dfC : List (List ℕ))
    (hcov : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hfast : checkK23ForbFast m d w0 dfC = true) :
    checkK23Forb m d w0 = true := by
  unfold checkK23ForbFast at hfast
  by_cases h0 : w0 = 0
  · rw [if_pos h0] at hfast; cases hfast
  · rw [if_neg h0] at hfast
    unfold checkK23Forb; rw [decide_eq_true_eq]
    have hle := exactMaxT_le_of_check (m + d) d _ w0 (w0 - 1) dfC hcov hfast
    omega
/-- Zarankiewicz `K_{2, 3}` double-counting lemma: if `checkK23Forb m d w0 = true`, then for any
subset `S` on one side of `K` with `∀ x ∈ S, w x = w0 ∧ delta ≤ deg_K(x)` and `N = N_K(S)`,
we have `delta * (delta - 1) * S.card ≤ 2 * N.card * (N.card - 1)` (for `delta = 4`: `6 * S.card ≤ N.card * (N.card - 1)`!). -/
private lemma zarankiewicz_k23_bound {a b m d w0 delta : ℕ}
    {R : SimpleGraph (Fin a ⊕ Fin b)} {w : Fin a ⊕ Fin b → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (htrade : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (m + d) d forb (w x))
    (hchk : checkK23Forb m d w0 = true)
    (S N : Finset (Fin a ⊕ Fin b))
    (hSside : ∀ x ∈ S, ∀ y ∈ S, x.isLeft = y.isLeft)
    (hSw : ∀ x ∈ S, w x = w0)
    (hSdeg : ∀ x ∈ S, delta ≤ (N.filter (R.Adj x)).card) :
    delta * (delta - 1) * S.card ≤ 2 * N.card * (N.card - 1) := by
  have hno3 : ∀ z1 ∈ N, ∀ z2 ∈ N, z1 ≠ z2 →
      (S.filter fun x => R.Adj x z1 ∧ R.Adj x z2).card ≤ 2 := by
    intro z1 _ z2 _ hz12
    by_contra hgt; push_neg at hgt
    obtain ⟨x1, hx1, x2, hx2, x3, hx3, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    rw [Finset.mem_filter] at hx1 hx2 hx3
    have hneq_z : ∀ x ∈ S, x ≠ z1 ∧ x ≠ z2 := fun x hx => by
      have hsame := hSside x hx x1 hx1.1
      constructor
      · intro h; subst h; rcases hRb x1 x hx1.2.1 with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> cases x1 <;> cases x <;> simp at hl hr hsame
      · intro h; subst h; rcases hRb x1 x hx1.2.2 with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> cases x1 <;> cases x <;> simp at hl hr hsame
    have hP1 : ∃ P : R.Walk x1 x2, P.IsPath ∧ P.length = 2 * 1 := by
      refine ⟨SimpleGraph.Walk.cons hx1.2.1 (SimpleGraph.Walk.cons hx2.2.1.symm SimpleGraph.Walk.nil), ?_, rfl⟩
      simp [SimpleGraph.Walk.isPath_def, hx1.2.1.ne, hx2.2.1.ne.symm, h12]
    have hP2 : ∃ P : R.Walk x1 x2, P.IsPath ∧ P.length = 2 * 2 := by
      refine ⟨SimpleGraph.Walk.cons hx1.2.1 (SimpleGraph.Walk.cons hx3.2.1.symm
        (SimpleGraph.Walk.cons hx3.2.2 (SimpleGraph.Walk.cons hx2.2.2.symm SimpleGraph.Walk.nil))), ?_, rfl⟩
      have h1z1 := (hneq_z x1 hx1.1).1; have h1z2 := (hneq_z x1 hx1.1).2
      have h2z1 := (hneq_z x2 hx2.1).1; have h2z2 := (hneq_z x2 hx2.1).2
      have h3z1 := (hneq_z x3 hx3.1).1; have h3z2 := (hneq_z x3 hx3.1).2
      simp [SimpleGraph.Walk.isPath_def, h12, h13, h23, h12.symm, h13.symm, h23.symm, hz12, h1z1, h1z2, h2z1, h2z2, h3z1, h3z2,
        h1z1.symm, h1z2.symm, h2z1.symm, h2z2.symm, h3z1.symm, h3z2.symm, hz12.symm]
    let L := m + d
    let forb : ℕ → Bool := fun r =>
      (List.range d).any fun dh =>
        let h := m + dh
        decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h ∨ 2 + r + 1 = h ∨ 2 + (L - r) + 1 = h)
    have hle : w x2 ≤ exactMaxT L d forb (w x1) := by
      refine htrade x1 x2 h12 (hSside x1 hx1.1 x2 hx2.1) forb ?_
      intro r _ hfr; dsimp only [forb] at hfr
      rw [List.any_eq_true] at hfr; obtain ⟨dh, hdh, hdec⟩ := hfr; rw [List.mem_range] at hdh
      rw [decide_eq_true_eq] at hdec
      rcases hdec with h1 | h1 | h2 | h2
      · exact ⟨m + dh, by omega, by omega, 1, le_refl 1, Or.inl h1, hP1⟩
      · exact ⟨m + dh, by omega, by omega, 1, le_refl 1, Or.inr h1, hP1⟩
      · exact ⟨m + dh, by omega, by omega, 2, by omega, Or.inl h2, hP2⟩
      · exact ⟨m + dh, by omega, by omega, 2, by omega, Or.inr h2, hP2⟩
    rw [hSw x1 hx1.1, hSw x2 hx2.1] at hle
    have hlt := decide_eq_true_eq.mp hchk
    dsimp only [L, forb] at hle hlt; omega
  let T := (S ×ˢ N.offDiag).filter fun t => R.Adj t.1 t.2.1 ∧ R.Adj t.1 t.2.2
  have hlower : delta * (delta - 1) * S.card ≤ T.card := by
    have h1 : T.card = ∑ x ∈ S, ((N.filter (R.Adj x)).offDiag).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_offDiag]; tauto
    rw [h1]
    calc delta * (delta - 1) * S.card = ∑ _ ∈ S, delta * (delta - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S, ((N.filter (R.Adj x)).offDiag).card := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [Finset.offDiag_card]
        have hd := hSdeg x hx
        have h1' : delta * (delta - 1) ≤ (N.filter (R.Adj x)).card * ((N.filter (R.Adj x)).card - 1) :=
          Nat.mul_le_mul hd (Nat.sub_le_sub_right hd 1)
        have h2' : (N.filter (R.Adj x)).card * (N.filter (R.Adj x)).card - (N.filter (R.Adj x)).card =
            (N.filter (R.Adj x)).card * ((N.filter (R.Adj x)).card - 1) := by
          cases hn : (N.filter (R.Adj x)).card with
          | zero => simp
          | succ n => simp [Nat.mul_succ, Nat.add_sub_cancel]
        omega
  have hupper : T.card ≤ 2 * (N.card * (N.card - 1)) := by
    have h1 : T.card = ∑ p ∈ N.offDiag, (S.filter fun x => R.Adj x p.1 ∧ R.Adj x p.2).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    calc (∑ p ∈ N.offDiag, (S.filter fun x => R.Adj x p.1 ∧ R.Adj x p.2).card)
        ≤ ∑ _ ∈ N.offDiag, 2 := Finset.sum_le_sum fun p hp =>
          hno3 p.1 (Finset.mem_offDiag.mp hp).1 p.2 (Finset.mem_offDiag.mp hp).2.1 (Finset.mem_offDiag.mp hp).2.2
      _ = N.offDiag.card * 2 := by simp
      _ = 2 * (N.card * (N.card - 1)) := by
        rw [Finset.offDiag_card, mul_comm]
        have : N.card * N.card - N.card = N.card * (N.card - 1) := by
          cases hn : N.card with
          | zero => simp
          | succ n => simp [Nat.mul_succ, Nat.add_sub_cancel]
        rw [this]
  exact (hlower.trans hupper).trans_eq (mul_assoc 2 N.card (N.card - 1)).symm
private lemma exists_u2_budget_jump_top2 {a b : ℕ}
    (K S_hi N : Finset (Fin a ⊕ Fin b)) (hSK : S_hi ⊆ K) (hNK : N ⊆ K) (hdisj : Disjoint S_hi N)
    (u : Fin a ⊕ Fin b → ℕ) (u2_min floor_N def_v sur_N : ℕ)
    (huf : u2_min ≤ floor_N)
    (hS_def : ∀ v ∈ S_hi, u2_min - u v ≤ def_v)
    (hN_sur : ∀ v ∈ N, floor_N + sur_N ≤ u v)
    (hO_ge : ∀ v ∈ K, v ∉ S_hi → u2_min ≤ u v)
    (hbud : S_hi.card * def_v ≤ (N.card - 2) * sur_N)
    (hK2 : 2 ≤ K.card) :
    ∃ u2 : Fin a ⊕ Fin b → ℕ,
      (∀ v ∈ K, u2_min ≤ u2 v) ∧
      (∀ v ∈ K, v ∉ S_hi → u2 v ≤ u v) ∧
      (∀ v ∈ K, v ∈ N → u v - sur_N ≤ u2 v ∧ floor_N ≤ u2 v) ∧
      (∀ v ∈ K, v ∉ S_hi → v ∉ N → u2 v = u v) ∧
      (∑ v ∈ K, (u v - u2 v)) ≤ S_hi.card * def_v ∧
      phi2 K u2 ≤ phi2 K u := by
  have hne : K.offDiag.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
    exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
  obtain ⟨M1, hM1⟩ := Finset.max_of_nonempty (hne.image (fun p => u p.1 + u p.2))
  have hmem1 := Finset.mem_of_max hM1
  rw [Finset.mem_image] at hmem1
  obtain ⟨⟨x1, x2⟩, hp, hpeq⟩ := hmem1
  have hp' := Finset.mem_offDiag.mp hp
  let Nfree := (N.erase x1).erase x2
  have hNfree_card : N.card - 2 ≤ Nfree.card := by
    have h1 := Finset.card_erase_le (s := N) (a := x1)
    have h2 : N.card - 1 ≤ (N.erase x1).card := Finset.pred_card_le_card_erase
    have h3 : (N.erase x1).card - 1 ≤ ((N.erase x1).erase x2).card := Finset.pred_card_le_card_erase
    dsimp only [Nfree]; omega
  let need := ∑ v ∈ S_hi, (u2_min - u v)
  have hneed_le : need ≤ Nfree.card * sur_N := by
    have h1 : need ≤ S_hi.card * def_v := by
      calc need ≤ ∑ _ ∈ S_hi, def_v := Finset.sum_le_sum hS_def
        _ = S_hi.card * def_v := by simp
    exact h1.trans (hbud.trans (Nat.mul_le_mul_right sur_N hNfree_card))
  have hex_drop : ∀ (T : Finset (Fin a ⊕ Fin b)) (B : ℕ), B ≤ T.card * sur_N →
      ∃ d : Fin a ⊕ Fin b → ℕ, (∀ v, v ∉ T → d v = 0) ∧ (∀ v ∈ T, d v ≤ sur_N) ∧ (∑ v ∈ T, d v) = B := by
    intro T; induction T using Finset.induction with
    | empty =>
      intro B hB; simp at hB; subst hB
      exact ⟨fun _ => 0, fun _ _ => rfl, (fun _ h => by cases h), by simp⟩
    | @insert a s ha ih =>
      intro B hB
      rw [Finset.card_insert_of_notMem ha] at hB
      let da := min B sur_N
      have hrem : B - da ≤ s.card * sur_N := by
        dsimp only [da]; by_cases h : B ≤ sur_N
        · rw [min_eq_left h]; omega
        · rw [min_eq_right (by omega)]; have : sur_N ≤ B := by omega
          have hadd : (B - sur_N) + sur_N = B := Nat.sub_add_cancel this
          nlinarith
      obtain ⟨d0, h0out, h0le, h0sum⟩ := ih (B - da) hrem
      refine ⟨fun v => if v = a then da else d0 v, ?_, ?_, ?_⟩
      · intro v hv; rw [Finset.mem_insert, not_or] at hv
        dsimp only; rw [if_neg hv.1]; exact h0out v hv.2
      · intro v hv; rw [Finset.mem_insert] at hv
        dsimp only; rcases hv with rfl | hvs
        · rw [if_pos rfl]; exact min_le_right _ _
        · rw [if_neg (fun h => ha (by rwa [← h]))]; exact h0le v hvs
      · rw [Finset.sum_insert ha, if_pos rfl]
        have hseq : (∑ v ∈ s, if v = a then da else d0 v) = ∑ v ∈ s, d0 v :=
          Finset.sum_congr rfl fun v hv => if_neg (fun h => ha (by rwa [← h]))
        rw [hseq, h0sum]; dsimp only [da]; omega
  obtain ⟨drop, hdrop_out, hdrop_le, hdrop_sum⟩ := hex_drop Nfree need hneed_le
  let u2 : Fin a ⊕ Fin b → ℕ := fun v => if v ∈ S_hi then max (u v) u2_min else u v - drop v
  have hNfree_sub : Nfree ⊆ N := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hNfree_K : Nfree ⊆ K := hNfree_sub.trans hNK
  have hdisj_SNf : Disjoint S_hi Nfree := Disjoint.mono_right hNfree_sub hdisj
  refine ⟨u2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; dsimp only [u2]
    by_cases hvS : v ∈ S_hi
    · rw [if_pos hvS]; exact le_max_right _ _
    · rw [if_neg hvS]
      by_cases hvNf : v ∈ Nfree
      · have h1 := hN_sur v (hNfree_sub hvNf); have h2 := hdrop_le v hvNf; omega
      · rw [hdrop_out v hvNf]; simp; exact hO_ge v hv hvS
  · intro v _ hvS; dsimp only [u2]; rw [if_neg hvS]; exact Nat.sub_le _ _
  · intro v _ hvN; dsimp only [u2]
    have hvS : v ∉ S_hi := Finset.disjoint_right.mp hdisj hvN
    rw [if_neg hvS]
    by_cases hvNf : v ∈ Nfree
    · have h1 := hN_sur v hvN; have h2 := hdrop_le v hvNf; exact ⟨by omega, by omega⟩
    · rw [hdrop_out v hvNf]; simp; have := hN_sur v hvN; omega
  · intro v _ hvS hvN; dsimp only [u2]; rw [if_neg hvS, hdrop_out v (fun h => hvN (hNfree_sub h))]; simp
  · calc (∑ v ∈ K, (u v - u2 v))
        = (∑ v ∈ Nfree, (u v - u2 v)) + (∑ v ∈ K \ Nfree, (u v - u2 v)) := (Finset.sum_sdiff hNfree_K).symm.trans (add_comm _ _)
      _ ≤ (∑ v ∈ Nfree, drop v) + 0 := by
          refine Nat.add_le_add (Finset.sum_le_sum fun v hv => ?_) ?_
          · have hvS : v ∉ S_hi := Finset.disjoint_right.mp hdisj_SNf hv
            dsimp only [u2]; rw [if_neg hvS]; omega
          · rw [Finset.sum_eq_zero]; intro v hv
            have hv1 := Finset.mem_sdiff.mp hv; dsimp only [u2]
            by_cases hvS : v ∈ S_hi
            · rw [if_pos hvS]; omega
            · rw [if_neg hvS, hdrop_out v hv1.2]; omega
      _ = need := by rw [add_zero, hdrop_sum]
      _ ≤ S_hi.card * def_v := by
          calc need ≤ ∑ _ ∈ S_hi, def_v := Finset.sum_le_sum hS_def
            _ = S_hi.card * def_v := by simp
  · -- Prove `phi2 K u2 ≤ phi2 K u`: `∑ K u2 = ∑ K u`, AND `u2 x1 + u2 x2 ≥ u x1 + u x2`!
    have hsum_eq : (∑ v ∈ K, u2 v) = ∑ v ∈ K, u v := by
      have hSN_sub : S_hi ∪ Nfree ⊆ K := Finset.union_subset hSK hNfree_K
      have hsp2 : (∑ v ∈ K, u2 v) = (∑ v ∈ S_hi, u2 v) + (∑ v ∈ Nfree, u2 v) + (∑ v ∈ K \ (S_hi ∪ Nfree), u2 v) := by
        rw [← Finset.sum_sdiff hSN_sub, Finset.sum_union hdisj_SNf]; ring
      have hsp1 : (∑ v ∈ K, u v) = (∑ v ∈ S_hi, u v) + (∑ v ∈ Nfree, u v) + (∑ v ∈ K \ (S_hi ∪ Nfree), u v) := by
        rw [← Finset.sum_sdiff hSN_sub, Finset.sum_union hdisj_SNf]; ring
      have hS_eq : (∑ v ∈ S_hi, u2 v) = (∑ v ∈ S_hi, u v) + need := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => by dsimp only [u2]; rw [if_pos hv]; omega
      have hN_eq : (∑ v ∈ Nfree, u2 v) + need = ∑ v ∈ Nfree, u v := by
        rw [← hdrop_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => by
          have hvS : v ∉ S_hi := Finset.disjoint_right.mp hdisj_SNf hv
          dsimp only [u2]; rw [if_neg hvS]
          have h1 := hN_sur v (hNfree_sub hv); have h2 := hdrop_le v hv; omega
      have hO_eq : (∑ v ∈ K \ (S_hi ∪ Nfree), u2 v) = ∑ v ∈ K \ (S_hi ∪ Nfree), u v := by
        refine Finset.sum_congr rfl fun v hv => by
          rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hv
          dsimp only [u2]; rw [if_neg hv.2.1, hdrop_out v hv.2.2]; simp
      omega
    have hx1_ge : u x1 ≤ u2 x1 := by
      dsimp only [u2]; by_cases h : x1 ∈ S_hi
      · rw [if_pos h]; exact le_max_left _ _
      · rw [if_neg h, hdrop_out x1 (fun hm => (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 rfl)]; simp
    have hx2_ge : u x2 ≤ u2 x2 := by
      dsimp only [u2]; by_cases h : x2 ∈ S_hi
      · rw [if_pos h]; exact le_max_left _ _
      · rw [if_neg h, hdrop_out x2 (fun hm => (Finset.mem_erase.mp hm).1 rfl)]; simp
    have hmax_ge : ((K.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0) ≤
        ((K.offDiag.image (fun p => u2 p.1 + u2 p.2)).max.getD 0) := by
      obtain ⟨M2, hM2⟩ := Finset.max_of_nonempty (hne.image (fun p => u2 p.1 + u2 p.2))
      rw [hM1, hM2]
      have hle2 : u2 x1 + u2 x2 ≤ M2 := WithBot.coe_le_coe.mp (hM2 ▸ Finset.le_max (Finset.mem_image_of_mem _ hp))
      dsimp only at hpeq; dsimp only [Option.getD]; omega
    unfold phi2; omega
/- ### Case-I Graph-Theoretic Primitives (`peel_degen_bip`, `two_conn_of_deg_gt_half`, `complete_bip_paths`, `zipper_q1`) -/
/-- Exact `(t - 1)`-degenerate bipartite edge bound on `a + b` vertices. -/
private def eDegen (a b t : ℕ) : ℕ :=
  let n := a + b
  let d0 := t - 1
  if n ≤ 2 * d0 then (n / 2) * ((n + 1) / 2) else d0 * (n - d0)
/-- Exact bipartite `t`-core peeling with `(t - 1)`-degenerate edge bound when `S = ∅`. -/
private lemma peel_degen_bip {a b : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (t : ℕ) (ht : 1 ≤ t) :
    ∃ S : Finset (Fin a ⊕ Fin b),
      (∀ v ∈ S, t ≤ (S.filter (H.Adj v)).card) ∧
      (S.Nonempty → bipEdgesIn H Finset.univ ≤ bipEdgesIn H S + (t - 1) * (a + b - S.card)) ∧
      (S = ∅ → bipEdgesIn H Finset.univ ≤ eDegen a b t) := by
  have hrec : ∀ n : ℕ, ∀ U : Finset (Fin a ⊕ Fin b), U.card = n →
      ∃ S : Finset (Fin a ⊕ Fin b), S ⊆ U ∧
        (∀ v ∈ S, t ≤ (S.filter (H.Adj v)).card) ∧
        (S.Nonempty → bipEdgesIn H U ≤ bipEdgesIn H S + (t - 1) * (U.card - S.card)) ∧
        (S = ∅ → bipEdgesIn H U ≤
          let d0 := t - 1
          if U.card ≤ 2 * d0 then (U.card / 2) * ((U.card + 1) / 2) else d0 * (U.card - d0)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hUc
      have hcard_bip : bipEdgesIn H U ≤ (U.card / 2) * ((U.card + 1) / 2) := by
        let UA := Finset.univ.filter fun x : Fin a => Sum.inl x ∈ U
        let UB := Finset.univ.filter fun y : Fin b => Sum.inr y ∈ U
        have hsumU : UA.card + UB.card = U.card := by
          have h1 : (U.filter (fun v => v.isLeft = true)).card = UA.card := by
            symm
            refine Finset.card_bij (fun x _ => Sum.inl x) ?_ ?_ ?_
            · intro x hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩
            · intro x1 _ x2 _ heq; exact Sum.inl.inj heq
            · intro v hv; cases v with
              | inl x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, rfl⟩
              | inr _ => simp at hv
          have h2 : (U.filter (fun v => !v.isLeft)).card = UB.card := by
            symm
            refine Finset.card_bij (fun y _ => Sum.inr y) ?_ ?_ ?_
            · intro y hy; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩
            · intro y1 _ y2 _ heq; exact Sum.inr.inj heq
            · intro v hv; cases v with
              | inr y => exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, rfl⟩
              | inl _ => simp at hv
          have hpart := Finset.card_filter_add_card_filter_not (s := U) (p := fun v => v.isLeft = true)
          have heq2 : U.filter (fun v => ¬ (v.isLeft = true)) = U.filter (fun v => !v.isLeft) := by
            ext v; cases v <;> simp
          rw [heq2] at hpart; omega
        have he_le : bipEdgesIn H U ≤ UA.card * UB.card := by
          unfold bipEdgesIn
          calc (Finset.univ.filter fun p : Fin a × Fin b =>
                Sum.inl p.1 ∈ U ∧ Sum.inr p.2 ∈ U ∧ H.Adj (Sum.inl p.1) (Sum.inr p.2)).card
              ≤ (UA ×ˢ UB).card := Finset.card_le_card (fun p hp => by
                rw [Finset.mem_filter] at hp; rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
                exact ⟨⟨Finset.mem_univ _, hp.2.1⟩, ⟨Finset.mem_univ _, hp.2.2.1⟩⟩)
            _ = UA.card * UB.card := Finset.card_product UA UB
        have ham : 4 * (UA.card * UB.card) ≤ U.card * U.card := by
          zify; nlinarith [show (UA.card : ℤ) + UB.card = U.card by exact_mod_cast hsumU, sq_nonneg ((UA.card : ℤ) - UB.card)]
        have hq : U.card = (U.card / 2) + ((U.card + 1) / 2) := by omega
        have hdiff : (U.card + 1) / 2 - U.card / 2 ≤ 1 := by omega
        have hmul_eq : 4 * ((U.card / 2) * ((U.card + 1) / 2)) + ((U.card + 1) / 2 - U.card / 2) * ((U.card + 1) / 2 - U.card / 2) = U.card * U.card := by
          have h1 : (U.card / 2) ≤ (U.card + 1) / 2 := by omega
          zify [h1]; nlinarith
        have : 4 * (UA.card * UB.card) ≤ 4 * ((U.card / 2) * ((U.card + 1) / 2)) + 1 := by nlinarith
        omega
      by_cases hall : ∀ v ∈ U, t ≤ (U.filter (H.Adj v)).card
      · refine ⟨U, Finset.Subset.refl U, hall, fun _ => by simp, fun hU0 => ?_⟩
        subst hU0; unfold bipEdgesIn; simp
      · push_neg at hall
        obtain ⟨v0, hv0, hdeg0⟩ := hall
        let U' := U.erase v0
        have hU'c : U'.card = n - 1 := by rw [Finset.card_erase_of_mem hv0, hUc]
        have hn_pos : 0 < n := by rw [← hUc]; exact Finset.card_pos.mpr ⟨v0, hv0⟩
        have hstep : bipEdgesIn H U ≤ bipEdgesIn H U' + (U.filter (H.Adj v0)).card := by
          unfold bipEdgesIn
          let E1 := Finset.univ.filter fun p : Fin a × Fin b =>
            Sum.inl p.1 ∈ U ∧ Sum.inr p.2 ∈ U ∧ H.Adj (Sum.inl p.1) (Sum.inr p.2)
          let E2 := Finset.univ.filter fun p : Fin a × Fin b =>
            Sum.inl p.1 ∈ U' ∧ Sum.inr p.2 ∈ U' ∧ H.Adj (Sum.inl p.1) (Sum.inr p.2)
          let E0 := E1 \ E2
          have hE2_sub : E2 ⊆ E1 := fun p hp => by
            rw [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, (Finset.erase_subset _ _ hp.2.1), (Finset.erase_subset _ _ hp.2.2.1), hp.2.2.2⟩
          have hE0_le : E0.card ≤ (U.filter (H.Adj v0)).card := by
            cases v0 with
            | inl x0 =>
              refine Finset.card_le_card_of_injOn (fun p => Sum.inr p.2) ?_ ?_
              · intro p hp; simp only [E0, E1, E2, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at hp
                have hx0 : p.1 = x0 := by
                  by_contra hne
                  apply hp.2; refine ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨fun h => hne (Sum.inl.inj h), hp.1.2.1⟩, ?_, hp.1.2.2.2⟩
                  exact Finset.mem_erase.mpr ⟨(by intro h; cases h), hp.1.2.2.1⟩
                rw [hx0] at hp
                exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp.1.2.2.1, hp.1.2.2.2⟩)
              · intro p1 h1 p2 h2 heq
                simp only [E0, E1, E2, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at h1 h2
                have hx1 : p1.1 = x0 := by
                  by_contra hne; apply h1.2
                  exact ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨fun h => hne (Sum.inl.inj h), h1.1.2.1⟩,
                    Finset.mem_erase.mpr ⟨(by intro h; cases h), h1.1.2.2.1⟩, h1.1.2.2.2⟩
                have hx2 : p2.1 = x0 := by
                  by_contra hne; apply h2.2
                  exact ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨fun h => hne (Sum.inl.inj h), h2.1.2.1⟩,
                    Finset.mem_erase.mpr ⟨(by intro h; cases h), h2.1.2.2.1⟩, h2.1.2.2.2⟩
                exact Prod.ext (hx1.trans hx2.symm) (Sum.inr.inj heq)
            | inr y0 =>
              refine Finset.card_le_card_of_injOn (fun p => Sum.inl p.1) ?_ ?_
              · intro p hp; simp only [E0, E1, E2, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at hp
                have hy0 : p.2 = y0 := by
                  by_contra hne; apply hp.2
                  exact ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨(by intro h; cases h), hp.1.2.1⟩,
                    Finset.mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h), hp.1.2.2.1⟩, hp.1.2.2.2⟩
                rw [hy0] at hp
                exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp.1.2.1, hp.1.2.2.2.symm⟩)
              · intro p1 h1 p2 h2 heq
                simp only [E0, E1, E2, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at h1 h2
                have hy1 : p1.2 = y0 := by
                  by_contra hne; apply h1.2
                  exact ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨(by intro h; cases h), h1.1.2.1⟩,
                    Finset.mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h), h1.1.2.2.1⟩, h1.1.2.2.2⟩
                have hy2 : p2.2 = y0 := by
                  by_contra hne; apply h2.2
                  exact ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨(by intro h; cases h), h2.1.2.1⟩,
                    Finset.mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h), h2.1.2.2.1⟩, h2.1.2.2.2⟩
                exact Prod.ext (Sum.inl.inj heq) (hy1.trans hy2.symm)
          have hc := Finset.card_sdiff_add_card_eq_card hE2_sub
          change E1.card ≤ E2.card + (U.filter (H.Adj v0)).card
          change E0.card + E2.card = E1.card at hc; omega
        obtain ⟨S, hSU', hSdeg, hSne, hS0⟩ := ih (n - 1) (by omega) U' hU'c
        refine ⟨S, hSU'.trans (Finset.erase_subset _ _), hSdeg, ?_, ?_⟩
        · intro hne
          have h1 := hSne hne
          have hSU_c : S.card ≤ U'.card := Finset.card_le_card hSU'
          have : (t - 1) * (U.card - S.card) = (t - 1) * (U'.card - S.card) + (t - 1) := by
            have : U.card - S.card = (U'.card - S.card) + 1 := by omega
            rw [this, Nat.mul_add, mul_one]
          omega
        · intro hSe
          have h1 := hS0 hSe
          dsimp only [] at h1 ⊢
          by_cases hle : U.card ≤ 2 * (t - 1)
          · rw [if_pos hle]; exact hcard_bip
          · rw [if_neg hle]
            by_cases hle' : U'.card ≤ 2 * (t - 1)
            · rw [if_pos hle'] at h1
              have hUeq : U'.card = 2 * (t - 1) := by omega
              rw [hUeq] at h1
              have hd1 : (2 * (t - 1)) / 2 = t - 1 := by omega
              have hd2 : (2 * (t - 1) + 1) / 2 = t - 1 := by omega
              rw [hd1, hd2] at h1
              have : (t - 1) * (U.card - (t - 1)) = (t - 1) * (t - 1) + (t - 1) := by
                have : U.card - (t - 1) = (t - 1) + 1 := by omega
                rw [this, Nat.mul_add, mul_one]
              omega
            · rw [if_neg hle'] at h1
              have : (t - 1) * (U.card - (t - 1)) = (t - 1) * (U'.card - (t - 1)) + (t - 1) := by
                have : U.card - (t - 1) = (U'.card - (t - 1)) + 1 := by omega
                rw [this, Nat.mul_add, mul_one]
              omega
  obtain ⟨S, _, hSdeg, hSne, hS0⟩ := hrec (a + b) Finset.univ (by simp)
  refine ⟨S, hSdeg, fun hne => by simpa using hSne hne, fun h0 => by unfold eDegen; simpa using hS0 h0⟩
/-- Automatic 2-connectivity of a bipartite graph when `2 * t ≥ a + 2` (`t ≥ 2`, `t ≤ b`, `min deg ≥ t`). -/
private lemma two_conn_of_deg_gt_half {a b t : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (ht2 : 2 ≤ t) (htb : t ≤ b) (h2t : a + 2 ≤ 2 * t)
    (hdegA : ∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin b, t ≤ (Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y)).card) :
    H.Connected ∧ ∀ v : Fin a ⊕ Fin b, (H.induce {w | w ≠ v}).Connected := by
  have ha_pos : 0 < a := by
    have := hdegB ⟨0, by omega⟩
    have : (Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr ⟨0, by omega⟩)).card ≤ a :=
      (Finset.card_le_univ _).trans (by simp)
    omega
  have hcn_avoid : ∀ (y1 y2 : Fin b) (A0 : Finset (Fin a)), a - 1 ≤ A0.card →
      ∃ x ∈ A0, H.Adj (Sum.inl x) (Sum.inr y1) ∧ H.Adj (Sum.inl x) (Sum.inr y2) := by
    intro y1 y2 A0 hA0
    let N1 := A0.filter fun x => H.Adj (Sum.inl x) (Sum.inr y1)
    let N2 := A0.filter fun x => H.Adj (Sum.inl x) (Sum.inr y2)
    have hN1 : t - 1 ≤ N1.card := by
      have h1 := hdegB y1
      have hsub : (Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y1)) ⊆ N1 ∪ (Finset.univ \ A0) := by
        intro x hx; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        by_cases hxA : x ∈ A0
        · exact Or.inl ⟨hxA, (Finset.mem_filter.mp hx).2⟩
        · exact Or.inr ⟨Finset.mem_univ _, hxA⟩
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hca : (Finset.univ \ A0).card ≤ 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A0), Finset.card_univ, Fintype.card_fin]; omega
      omega
    have hN2 : t - 1 ≤ N2.card := by
      have h1 := hdegB y2
      have hsub : (Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y2)) ⊆ N2 ∪ (Finset.univ \ A0) := by
        intro x hx; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        by_cases hxA : x ∈ A0
        · exact Or.inl ⟨hxA, (Finset.mem_filter.mp hx).2⟩
        · exact Or.inr ⟨Finset.mem_univ _, hxA⟩
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hca : (Finset.univ \ A0).card ≤ 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A0), Finset.card_univ, Fintype.card_fin]; omega
      omega
    have hinter : 0 < (N1 ∩ N2).card := by
      have hu := Finset.card_union_add_card_inter N1 N2
      have hsub : N1 ∪ N2 ⊆ A0 := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hleA0 : (N1 ∪ N2).card ≤ A0.card := Finset.card_le_card hsub
      by_cases hA0a : A0.card = a
      · have hA0u : A0 = Finset.univ := Finset.eq_univ_of_card A0 (by simp [hA0a])
        have hN1' : t ≤ N1.card := by simpa [N1, hA0u] using hdegB y1
        have hN2' : t ≤ N2.card := by simpa [N2, hA0u] using hdegB y2
        omega
      · have : A0.card ≤ a - 1 := by
          have : A0.card ≤ a := (Finset.card_le_univ A0).trans (by simp); omega
        omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hinter
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hx
    exact ⟨x, hx.1.1, hx.1.2, hx.2.2⟩
  constructor
  · haveI : Nonempty (Fin a ⊕ Fin b) := ⟨Sum.inl ⟨0, ha_pos⟩⟩
    refine ⟨fun u v => ?_⟩
    have hreachB : ∀ y1 y2 : Fin b, H.Reachable (Sum.inr y1) (Sum.inr y2) := fun y1 y2 => by
      obtain ⟨x, _, h1, h2⟩ := hcn_avoid y1 y2 Finset.univ (by simp)
      exact ⟨SimpleGraph.Walk.cons h1.symm (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)⟩
    have htoB : ∀ w : Fin a ⊕ Fin b, ∃ y : Fin b, H.Reachable w (Sum.inr y) := fun w => by
      cases w with
      | inr y => exact ⟨y, SimpleGraph.Reachable.refl _⟩
      | inl x =>
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by have := hdegA x; omega : 0 < (Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)).card)
        exact ⟨y, ⟨SimpleGraph.Walk.cons (Finset.mem_filter.mp hy).2 SimpleGraph.Walk.nil⟩⟩
    obtain ⟨y1, hy1⟩ := htoB u; obtain ⟨y2, hy2⟩ := htoB v
    exact hy1.trans ((hreachB y1 y2).trans hy2.symm)
  · intro v
    haveI : Nonempty ({w : Fin a ⊕ Fin b | w ≠ v} : Set (Fin a ⊕ Fin b)) := by
      cases v with
      | inl _ => exact ⟨⟨Sum.inr ⟨0, by omega⟩, by simp⟩⟩
      | inr _ => exact ⟨⟨Sum.inl ⟨0, ha_pos⟩, by simp⟩⟩
    refine ⟨fun ⟨u1, hu1⟩ ⟨u2, hu2⟩ => ?_⟩
    let A0 : Finset (Fin a) := Finset.univ.filter fun x => Sum.inl x ≠ v
    have hA0 : a - 1 ≤ A0.card := by
      cases v with
      | inr _ => simp [A0]
      | inl x0 =>
        have : A0 = Finset.univ.erase x0 := by ext x; simp [A0]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hreachB : ∀ (y1 y2 : Fin b) (hy1 : Sum.inr y1 ≠ v) (hy2 : Sum.inr y2 ≠ v),
        (H.induce {w | w ≠ v}).Reachable ⟨Sum.inr y1, hy1⟩ ⟨Sum.inr y2, hy2⟩ := fun y1 y2 hy1 hy2 => by
      obtain ⟨x, hxA, h1, h2⟩ := hcn_avoid y1 y2 A0 hA0
      have hxne : Sum.inl x ≠ v := (Finset.mem_filter.mp hxA).2
      exact ⟨SimpleGraph.Walk.cons (G := H.induce {w | w ≠ v}) (u := ⟨Sum.inr y1, hy1⟩) (v := ⟨Sum.inl x, hxne⟩) h1.symm
        (SimpleGraph.Walk.cons (G := H.induce {w | w ≠ v}) (u := ⟨Sum.inl x, hxne⟩) (v := ⟨Sum.inr y2, hy2⟩) h2 SimpleGraph.Walk.nil)⟩
    have htoB : ∀ (w : Fin a ⊕ Fin b) (hw : w ≠ v),
        ∃ (y : Fin b) (hy : Sum.inr y ≠ v), (H.induce {q | q ≠ v}).Reachable ⟨w, hw⟩ ⟨Sum.inr y, hy⟩ := by
      intro w hw; cases w with
      | inr y => exact ⟨y, hw, SimpleGraph.Reachable.refl _⟩
      | inl x =>
        let Ny := (Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)).filter fun y => Sum.inr y ≠ v
        have hNy : 0 < Ny.card := by
          have h1 := hdegA x
          cases v with
          | inl _ =>
            have : Ny = Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y) := by ext y; simp [Ny]
            rw [this]; omega
          | inr y0 =>
            have : Ny = (Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)).erase y0 := by
              ext y; simp [Ny, and_comm]
            rw [this]
            by_cases hm : y0 ∈ Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)
            · rw [Finset.card_erase_of_mem hm]; omega
            · rw [Finset.erase_eq_of_notMem hm]; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hNy
        rw [Finset.mem_filter, Finset.mem_filter] at hy
        exact ⟨y, hy.2, ⟨SimpleGraph.Walk.cons (G := H.induce {q | q ≠ v}) (u := ⟨Sum.inl x, hw⟩) (v := ⟨Sum.inr y, hy.2⟩) hy.1.2 SimpleGraph.Walk.nil⟩⟩
    obtain ⟨y1, hy1, hr1⟩ := htoB u1 hu1
    obtain ⟨y2, hy2, hr2⟩ := htoB u2 hu2
    exact hr1.trans ((hreachB y1 y2 hy1 hy2).trans hr2.symm)
/-- Alternating even path builder from explicit vertex lists `xs : List (Fin a)` and `zs : List (Fin b)`. -/
private lemma even_path_of_lists {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (y1 y2 : Fin b) (xs : List (Fin a)) (zs : List (Fin b))
    (hxs_ne : xs ≠ []) (hxs_nd : xs.Nodup) (hzs_nd : zs.Nodup)
    (hlen : zs.length + 1 = xs.length)
    (hy12 : y1 ≠ y2) (hy1z : y1 ∉ zs) (hy2z : y2 ∉ zs)
    (hfirst : H.Adj (Sum.inr y1) (Sum.inl (xs.head hxs_ne)))
    (hlast : H.Adj (Sum.inl (xs.getLast hxs_ne)) (Sum.inr y2))
    (hstep : ∀ i : ℕ, (hi : i < zs.length) →
      H.Adj (Sum.inl (xs[i]'(by omega))) (Sum.inr zs[i]) ∧
      H.Adj (Sum.inr zs[i]) (Sum.inl (xs[i + 1]'(by omega)))) :
    ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * xs.length := by
  have hgen : ∀ (ys : List (Fin a)) (ws : List (Fin b)) (u : Fin b),
      (hys : ys ≠ []) → ys.Nodup → ws.Nodup → (hlen' : ws.length + 1 = ys.length) →
      u ≠ y2 → u ∉ ws → y2 ∉ ws →
      H.Adj (Sum.inr u) (Sum.inl (ys.head hys)) →
      H.Adj (Sum.inl (ys.getLast hys)) (Sum.inr y2) →
      (∀ i : ℕ, (hi : i < ws.length) →
        H.Adj (Sum.inl (ys[i]'(by omega))) (Sum.inr ws[i]) ∧
        H.Adj (Sum.inr ws[i]) (Sum.inl (ys[i + 1]'(by omega)))) →
      ∃ P : H.Walk (Sum.inr u) (Sum.inr y2), P.IsPath ∧ P.length = 2 * ys.length ∧
        (∀ x, Sum.inl x ∈ P.support → x ∈ ys) ∧
        (∀ y, Sum.inr y ∈ P.support → y = u ∨ y = y2 ∨ y ∈ ws) := by
    intro ys
    induction ys with
    | nil => intro _ _ h; exact False.elim (h rfl)
    | cons x rest ih =>
      intro ws u _ hys_nd hws_nd hlen' hu2 huw hy2w hf hl hst
      cases rest with
      | nil =>
        have hws0 : ws = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_nil, List.length_cons] at hlen'; omega)
        subst hws0
        simp only [List.head_cons, List.getLast_singleton] at hf hl
        refine ⟨SimpleGraph.Walk.cons hf (SimpleGraph.Walk.cons hl SimpleGraph.Walk.nil), ?_, rfl, ?_, ?_⟩
        · simp [SimpleGraph.Walk.isPath_def, hu2]
        · intro x' hx'; simp at hx'; simp [hx']
        · intro y' hy'; simp at hy'; rcases hy' with rfl | rfl <;> tauto
      | cons x2 rest2 =>
        cases ws with
        | nil => simp at hlen'
        | cons z ws2 =>
          simp only [List.head_cons] at hf
          have h0 := hst 0 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
          rw [List.nodup_cons] at hys_nd hws_nd
          simp only [List.mem_cons, not_or] at huw hy2w
          have hz_ne_y2 : z ≠ y2 := Ne.symm hy2w.1
          obtain ⟨P2, hP2p, hP2l, hP2A, hP2B⟩ := ih ws2 z (by simp) hys_nd.2 hws_nd.2
            (by simp only [List.length_cons] at hlen' ⊢; omega) hz_ne_y2 hws_nd.1 hy2w.2 h0.2
            (by simpa [List.getLast_cons] using hl)
            (fun i hi => by
              have hi' := hst (i + 1) (by simp; omega)
              simpa [List.getElem_cons_succ] using hi')
          let P1 : H.Walk (Sum.inl x) (Sum.inr y2) := SimpleGraph.Walk.cons h0.1 P2
          have hP1p : P1.IsPath := by
            dsimp only [P1]; rw [SimpleGraph.Walk.cons_isPath_iff]
            exact ⟨hP2p, fun hxmem => hys_nd.1 (hP2A x hxmem)⟩
          let P : H.Walk (Sum.inr u) (Sum.inr y2) := SimpleGraph.Walk.cons hf P1
          have hPp : P.IsPath := by
            dsimp only [P]; rw [SimpleGraph.Walk.cons_isPath_iff]
            refine ⟨hP1p, fun humem => ?_⟩
            simp only [P1, SimpleGraph.Walk.support_cons, List.mem_cons] at humem
            rcases humem with hbad | humem2
            · cases hbad
            · rcases hP2B u humem2 with h1 | h2 | h3
              · exact huw.1 h1
              · exact hu2 h2
              · exact huw.2 h3
          refine ⟨P, hPp, by simp only [P, P1, SimpleGraph.Walk.length_cons, hP2l, List.length_cons]; omega, ?_, ?_⟩
          · intro x' hx'; simp only [P, P1, SimpleGraph.Walk.support_cons, List.mem_cons] at hx'
            rcases hx' with h | h | h
            · cases h
            · rw [Sum.inl.inj h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem x (hP2A x' h)
          · intro y' hy'; simp only [P, P1, SimpleGraph.Walk.support_cons, List.mem_cons] at hy'
            rcases hy' with h | h | h
            · exact Or.inl (Sum.inr.inj h)
            · cases h
            · rcases hP2B y' h with rfl | rfl | hm
              · exact Or.inr (Or.inr List.mem_cons_self)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (List.mem_cons_of_mem z hm))
  obtain ⟨P, hPp, hPl, _, _⟩ := hgen xs zs y1 hxs_ne hxs_nd hzs_nd hlen hy12 hy1z hy2z hfirst hlast hstep
  exact ⟨P, hPp, hPl⟩
/-- Complete bipartite subgraph `SA × SB` yields all even paths `2*1 .. 2*min(|SA|, |SB|-1)` on `SB`. -/
private lemma complete_bip_paths_right {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (SA : Finset (Fin a)) (SB : Finset (Fin b))
    (hcomp : ∀ x ∈ SA, ∀ y ∈ SB, H.Adj (Sum.inl x) (Sum.inr y))
    {y1 y2 : Fin b} (hy1 : y1 ∈ SB) (hy2 : y2 ∈ SB) (hy12 : y1 ≠ y2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ SA.card) (hkB : k ≤ SB.card - 1) :
    ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k := by
  let xs := SA.toList.take k
  let zs := ((SB.erase y1).erase y2).toList.take (k - 1)
  have hxs_len : xs.length = k := by simp [xs, hkA]
  have hSB_er : k - 1 ≤ ((SB.erase y1).erase y2).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy12.symm, hy2⟩), Finset.card_erase_of_mem hy1]; omega
  have hzs_len : zs.length = k - 1 := by simp [zs, hSB_er]
  have hxs_ne : xs ≠ [] := fun h => by rw [h] at hxs_len; simp at hxs_len; omega
  have hxs_mem : ∀ x ∈ xs, x ∈ SA := fun x hx => Finset.mem_toList.mp (List.mem_of_mem_take hx)
  have hzs_mem : ∀ z ∈ zs, z ∈ SB ∧ z ≠ y1 ∧ z ≠ y2 := fun z hz => by
    have h1 := Finset.mem_toList.mp (List.mem_of_mem_take hz)
    rw [Finset.mem_erase, Finset.mem_erase] at h1
    exact ⟨h1.2.2, h1.2.1, h1.1⟩
  obtain ⟨P, hPp, hPl⟩ := even_path_of_lists y1 y2 xs zs hxs_ne
    (SA.nodup_toList.sublist (List.take_sublist _ _))
    (((SB.erase y1).erase y2).nodup_toList.sublist (List.take_sublist _ _))
    (by omega) hy12
    (fun h => (hzs_mem y1 h).2.1 rfl)
    (fun h => (hzs_mem y2 h).2.2 rfl)
    (hcomp _ (hxs_mem _ (List.head_mem hxs_ne)) y1 hy1).symm
    (hcomp _ (hxs_mem _ (List.getLast_mem hxs_ne)) y2 hy2)
    (fun i hi =>
      ⟨hcomp _ (hxs_mem _ (List.getElem_mem _)) _ (hzs_mem _ (List.getElem_mem _)).1,
       (hcomp _ (hxs_mem _ (List.getElem_mem _)) _ (hzs_mem _ (List.getElem_mem _)).1).symm⟩)
  exact ⟨P, hPp, by rw [hPl, hxs_len]⟩
/-- Complete bipartite subgraph `SA × SB` yields all even paths `2*1 .. 2*min(|SA|-1, |SB|)` on `SA`. -/
private lemma complete_bip_paths_left {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (SA : Finset (Fin a)) (SB : Finset (Fin b))
    (hcomp : ∀ x ∈ SA, ∀ y ∈ SB, H.Adj (Sum.inl x) (Sum.inr y))
    {x1 x2 : Fin a} (hx1 : x1 ∈ SA) (hx2 : x2 ∈ SA) (hx12 : x1 ≠ x2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ SA.card - 1) (hkB : k ≤ SB.card) :
    ∃ P : H.Walk (Sum.inl x1) (Sum.inl x2), P.IsPath ∧ P.length = 2 * k := by
  let H' : SimpleGraph (Fin b ⊕ Fin a) := H.comap Sum.swap
  obtain ⟨P, hPp, hPl⟩ := complete_bip_paths_right (H := H') SB SA (fun y hy x hx => (hcomp x hx y hy).symm)
    hx1 hx2 hx12 hk1 hkB hkA
  let hom : H' →g H := { toFun := Sum.swap, map_rel' := fun h => h }
  exact ⟨P.map hom, hPp.map (fun u v h => by change Sum.swap u = Sum.swap v at h; cases u <;> cases v <;> simp at h ⊢ <;> exact h),
    (SimpleGraph.Walk.length_map hom P).trans hPl⟩
/-- Theorem `zipper_q1`: Any bipartite `H : Fin a ⊕ Fin b` with `6 ≤ a`, `2 * a - 1 ≤ b`,
and `min deg(H) ≥ a - 1` has paths of EVERY even length `2 * k` (`1 ≤ k ≤ a - 1`) between ANY `y1 ≠ y2 : Fin b`! -/
private lemma zipper_q1 {a b : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (ha6 : 6 ≤ a) (hb : 2 * a - 1 ≤ b)
    (hdegA : ∀ x : Fin a, a - 1 ≤ (Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin b, a - 1 ≤ (Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y)).card)
    {y1 y2 : Fin b} (hy12 : y1 ≠ y2)
    {k : ℕ} (hk1 : 1 ≤ k) (hka : k ≤ a - 1) :
    ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k := by
  let Y' : Finset (Fin b) := (Finset.univ.erase y1).erase y2
  have hY'c : Y'.card = b - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy12.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hmiss_le1 : ∀ y : Fin b, (Finset.univ.filter fun x : Fin a => ¬ H.Adj (Sum.inl x) (Sum.inr y)).card ≤ 1 := by
    intro y
    have h1 := hdegB y
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a)))
      (p := fun x => H.Adj (Sum.inl x) (Sum.inr y))
    simp only [Finset.card_univ, Fintype.card_fin] at h2; omega
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    let N1 := Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y1)
    let N2 := Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y2)
    have hinter : 0 < (N1 ∩ N2).card := by
      have hu := Finset.card_union_add_card_inter N1 N2
      have hle : (N1 ∪ N2).card ≤ a := (Finset.card_le_univ _).trans (by simp)
      have h1 := hdegB y1; have h2 := hdegB y2; dsimp only [N1, N2] at hu hle ⊢; omega
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hinter
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hx0
    exact ⟨SimpleGraph.Walk.cons hx0.1.2.symm (SimpleGraph.Walk.cons hx0.2.2 SimpleGraph.Walk.nil),
      by simp [SimpleGraph.Walk.isPath_def, hy12], rfl⟩
  have hk2 : 2 ≤ k := by omega
  let B : Fin a → Finset (Fin b) := fun x => Y'.filter fun z => ¬ H.Adj (Sum.inl x) (Sum.inr z)
  let bad : Fin a → ℕ := fun x => (B x).card
  have hB_disj : ∀ x1 x2 : Fin a, x1 ≠ x2 → Disjoint (B x1) (B x2) := by
    intro x1 x2 hne
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rw [Finset.mem_filter] at hz1 hz2
    have hsub : ({x1, x2} : Finset (Fin a)) ⊆ Finset.univ.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr z) := by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1.2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2.2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    have := hmiss_le1 z; omega
  have hsum_bad : (∑ x : Fin a, bad x) ≤ b - 2 := by
    have h1 : (Finset.univ.biUnion B).card = ∑ x : Fin a, bad x :=
      Finset.card_biUnion fun x1 _ x2 _ hne => hB_disj x1 x2 hne
    have h2 : Finset.univ.biUnion B ⊆ Y' := Finset.biUnion_subset.mpr fun x _ => Finset.filter_subset _ _
    have h3 := Finset.card_le_card h2
    omega
  have hbad_cap : ∀ x : Fin a, bad x ≤ (b - 2) - (a - 3) := by
    intro x
    have h1 := hdegA x
    let Good := Y'.filter fun z => H.Adj (Sum.inl x) (Sum.inr z)
    have hG_ge : a - 3 ≤ Good.card := by
      have hsub : (Finset.univ.filter fun z : Fin b => H.Adj (Sum.inl x) (Sum.inr z)) ⊆ Good ∪ {y1, y2} := by
        intro z hz; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        by_cases h1z : z = y1
        · exact Or.inr (Or.inl h1z)
        · by_cases h2z : z = y2
          · exact Or.inr (Or.inr h2z)
          · exact Or.inl ⟨Finset.mem_erase.mpr ⟨h2z, Finset.mem_erase.mpr ⟨h1z, Finset.mem_univ _⟩⟩, (Finset.mem_filter.mp hz).2⟩
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hp : ({y1, y2} : Finset (Fin b)).card = 2 := Finset.card_pair hy12
      omega
    have hpart := Finset.card_filter_add_card_filter_not (s := Y') (p := fun z => H.Adj (Sum.inl x) (Sum.inr z))
    change Good.card + bad x = Y'.card at hpart
    omega
  have hneA : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨xm1, _, hxm1⟩ := Finset.exists_max_image Finset.univ bad hneA
  have hneA2 : (Finset.univ.erase xm1).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨xm2, hxm2_mem, hxm2⟩ := Finset.exists_max_image (Finset.univ.erase xm1) bad hneA2
  have hxm12 : xm2 ≠ xm1 := (Finset.mem_erase.mp hxm2_mem).1
  have hpair_no1 : ∀ u v : Fin a, u ≠ v → u ≠ xm1 → v ≠ xm1 → 3 * (bad u + bad v) ≤ 2 * (b - 2) := by
    intro u v huv hu1 hv1
    have hsub : ({xm1, u, v} : Finset (Fin a)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum3 : bad xm1 + bad u + bad v ≤ b - 2 := by
      have hs := Finset.sum_le_sum_of_subset (f := bad) hsub
      rw [Finset.sum_insert (by simp [hu1.symm, hv1.symm]), Finset.sum_pair huv] at hs
      omega
    have h1 := hxm1 u (Finset.mem_univ u); have h2 := hxm1 v (Finset.mem_univ v)
    omega
  have hpair_no12 : ∀ u v : Fin a, u ≠ v → u ≠ xm1 → v ≠ xm1 → u ≠ xm2 → v ≠ xm2 → 2 * (bad u + bad v) ≤ b - 2 := by
    intro u v huv hu1 hv1 hu2 hv2
    have hsub : ({xm1, xm2, u, v} : Finset (Fin a)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum4 : bad xm1 + bad xm2 + bad u + bad v ≤ b - 2 := by
      have hs := Finset.sum_le_sum_of_subset (f := bad) hsub
      rw [Finset.sum_insert (by simp [hxm12.symm, hu1.symm, hv1.symm]),
          Finset.sum_insert (by simp [hu2.symm, hv2.symm]), Finset.sum_pair huv] at hs
      omega
    have h1 := hxm1 u (Finset.mem_univ u)
    have h2 := hxm2 v (Finset.mem_erase.mpr ⟨hv1, Finset.mem_univ v⟩)
    omega
  have hgreedy : ∀ (xs : List (Fin a)) (hxs_len : xs.length = k) (hxs_nd : xs.Nodup),
      (∀ i : ℕ, (hi : i + 1 < k) →
        (i = 0 ∧ (xs[0]'(by omega) = xm1) ∧ bad (xs[0]'(by omega)) + bad (xs[1]'(by omega)) < b - 2) ∨
        (xs[i]'(by omega) ≠ xm1 ∧ xs[i + 1]'(by omega) ≠ xm1)) →
      ∃ (zs : List (Fin b)) (hzs_len : zs.length = k - 1), zs.Nodup ∧
        (∀ z ∈ zs, z ∈ Y') ∧
        ∀ i : ℕ, (hi : i < zs.length) →
          H.Adj (Sum.inl (xs[i]'(by omega))) (Sum.inr zs[i]) ∧
          H.Adj (Sum.inr zs[i]) (Sum.inl (xs[i + 1]'(by omega))) := by
    intro xs hxs_len hxs_nd hcond
    let cap : Fin (k - 1) → Finset (Fin b) := fun i =>
      Y'.filter fun z => H.Adj (Sum.inl (xs[i.val]'(by omega))) (Sum.inr z) ∧
                         H.Adj (Sum.inl (xs[i.val + 1]'(by omega))) (Sum.inr z)
    have hcap_eq : ∀ i : Fin (k - 1), (b - 2) - bad (xs[i.val]'(by omega)) - bad (xs[i.val + 1]'(by omega)) ≤ (cap i).card := by
      intro i
      have hsub : Y' ⊆ cap i ∪ (B (xs[i.val]'(by omega)) ∪ B (xs[i.val + 1]'(by omega))) := by
        intro z hz; rw [Finset.mem_union, Finset.mem_union]
        by_cases h1 : H.Adj (Sum.inl (xs[i.val]'(by omega))) (Sum.inr z)
        · by_cases h2 : H.Adj (Sum.inl (xs[i.val + 1]'(by omega))) (Sum.inr z)
          · exact Or.inl (Finset.mem_filter.mpr ⟨hz, h1, h2⟩)
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hz, h2⟩))
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hz, h1⟩))
      have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      change Y'.card ≤ (cap i).card + (bad _ + bad _) at hc; omega
    let tier : Fin (k - 1) → ℕ := fun i =>
      if xs[i.val]'(by omega) = xm1 then 0
      else if xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2 then 1
      else 2
    let S0 := Finset.univ.filter fun i : Fin (k - 1) => tier i = 0
    let S1 := Finset.univ.filter fun i : Fin (k - 1) => tier i = 1
    have hS0_le : S0.card ≤ 1 := by
      have hsub : S0 ⊆ {⟨0, by omega⟩} := fun i hi => by
        rw [Finset.mem_filter] at hi; rw [Finset.mem_singleton]
        rcases hi with ⟨_, hi⟩; dsimp only [tier] at hi
        by_cases h1 : xs[i.val]'(by omega) = xm1
        · rcases hcond i.val (by omega) with ⟨h0, _, _⟩ | ⟨hne1, _⟩
          · exact Fin.ext h0
          · exact False.elim (hne1 h1)
        · rw [if_neg h1] at hi; split_ifs at hi <;> omega
      exact (Finset.card_le_card hsub).trans (by simp)
    have hS1_le : S1.card ≤ 2 := by
      by_cases hex : ∃ j : Fin k, xs[j.val]'(by omega) = xm2
      · obtain ⟨j, hj⟩ := hex
        have hsub : S1 ⊆ (Finset.univ.filter fun i : Fin (k - 1) => i.val = j.val ∨ i.val + 1 = j.val) := by
          intro i hi; rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩
          rcases hi with ⟨_, hi⟩; dsimp only [tier] at hi
          by_cases h1 : xs[i.val]'(by omega) = xm1
          · rw [if_pos h1] at hi; omega
          · rw [if_neg h1] at hi
            by_cases h2 : xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2
            · rcases h2 with h2a | h2b
              · exact Or.inl ((List.Nodup.getElem_inj_iff hxs_nd).mp (h2a.trans hj.symm))
              · exact Or.inr ((List.Nodup.getElem_inj_iff hxs_nd).mp (h2b.trans hj.symm))
            · rw [if_neg h2] at hi; omega
        have hcard2 : (Finset.univ.filter fun i : Fin (k - 1) => i.val = j.val ∨ i.val + 1 = j.val).card ≤ 2 := by
          have hsub2 : (Finset.univ.filter fun i : Fin (k - 1) => i.val = j.val ∨ i.val + 1 = j.val).image Fin.val ⊆ {j.val, j.val - 1} := by
            intro x hx; rw [Finset.mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
            rw [Finset.mem_filter] at hi; rw [Finset.mem_insert, Finset.mem_singleton]
            rcases hi.2 with h | h
            · exact Or.inl h
            · exact Or.inr (by omega)
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          exact (Finset.card_le_card hsub2).trans Finset.card_le_two
        exact (Finset.card_le_card hsub).trans hcard2
      · push_neg at hex
        have h0 : S1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
          rw [Finset.mem_filter] at hi; rcases hi with ⟨_, hi⟩; dsimp only [tier] at hi
          by_cases h1 : xs[i.val]'(by omega) = xm1
          · rw [if_pos h1] at hi; omega
          · rw [if_neg h1] at hi
            by_cases h2 : xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2
            · rcases h2 with h2a | h2b
              · exact hex ⟨i.val, by omega⟩ h2a
              · exact hex ⟨i.val + 1, by omega⟩ h2b
            · rw [if_neg h2] at hi; omega
        rw [h0]; simp
    have hcap_tier : ∀ i : Fin (k - 1),
        (tier i = 0 → 1 ≤ (cap i).card) ∧
        (tier i = 1 → 3 ≤ (cap i).card) ∧
        (tier i = 2 → k - 1 ≤ (cap i).card) := by
      intro i
      have hne_pair : xs[i.val]'(by omega) ≠ xs[i.val + 1]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hxs_nd).mp h; omega
      have hc := hcap_eq i
      refine ⟨fun ht0 => ?_, fun ht1 => ?_, fun ht2 => ?_⟩
      · dsimp only [tier] at ht0
        by_cases h1 : xs[i.val]'(by omega) = xm1
        · rcases hcond i.val (by omega) with ⟨h0, _, hlt⟩ | ⟨hne1, _⟩
          · have he0 : xs[i.val]'(by omega) = xs[0]'(by omega) := by congr 1
            have he1 : xs[i.val + 1]'(by omega) = xs[1]'(by omega) := by congr 1; omega
            rw [he0, he1] at hc; omega
          · exact False.elim (hne1 h1)
        · rw [if_neg h1] at ht0; split_ifs at ht0 <;> omega
      · dsimp only [tier] at ht1
        by_cases h1 : xs[i.val]'(by omega) = xm1
        · rw [if_pos h1] at ht1; omega
        · rw [if_neg h1] at ht1
          by_cases h2 : xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2
          · rcases hcond i.val (by omega) with ⟨h0, h1eq, _⟩ | ⟨hne1, hne2⟩
            · exfalso; apply h1; simpa [h0] using h1eq
            · have hp := hpair_no1 _ _ hne_pair hne1 hne2; omega
          · rw [if_neg h2] at ht1; omega
      · dsimp only [tier] at ht2
        by_cases h1 : xs[i.val]'(by omega) = xm1
        · rw [if_pos h1] at ht2; omega
        · rw [if_neg h1] at ht2
          by_cases h2 : xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2
          · rw [if_pos h2] at ht2; omega
          · push_neg at h2
            rcases hcond i.val (by omega) with ⟨h0, h1eq, _⟩ | ⟨hne1, hne2⟩
            · exfalso; apply h1; simpa [h0] using h1eq
            · have hp := hpair_no12 _ _ hne_pair hne1 hne2 h2.1 h2.2; omega
    let S2 := Finset.univ.filter fun i : Fin (k - 1) => tier i = 2
    let ord : List (Fin (k - 1)) := S0.toList ++ S1.toList ++ S2.toList
    have hord_nd : ord.Nodup := by
      have hd01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
      have hd02 : Disjoint S0 S2 := Finset.disjoint_filter.mpr fun _ _ h0 h2 => by omega
      have hd12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨S0.nodup_toList, S1.nodup_toList, fun x hx y hy h =>
        Finset.disjoint_left.mp hd01 (Finset.mem_toList.mp hx) (h ▸ Finset.mem_toList.mp hy)⟩,
        S2.nodup_toList, fun x hx y hy h => ?_⟩
      rw [List.mem_append] at hx
      rcases hx with hx0 | hx1
      · exact Finset.disjoint_left.mp hd02 (Finset.mem_toList.mp hx0) (h ▸ Finset.mem_toList.mp hy)
      · exact Finset.disjoint_left.mp hd12 (Finset.mem_toList.mp hx1) (h ▸ Finset.mem_toList.mp hy)
    have hord_all : ∀ i : Fin (k - 1), i ∈ ord := by
      intro i; dsimp only [ord]; rw [List.mem_append, List.mem_append]
      have ht : tier i = 0 ∨ tier i = 1 ∨ tier i = 2 := by dsimp only [tier]; split_ifs <;> omega
      rcases ht with h | h | h
      · exact Or.inl (Or.inl (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      · exact Or.inl (Or.inr (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hord_len : ord.length = k - 1 := by
      have h1 : ord.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => List.mem_toFinset.mpr (hord_all i)
      have h2 := List.toFinset_card_of_nodup hord_nd
      rw [h1, Finset.card_univ, Fintype.card_fin] at h2; exact h2.symm
    have hord_cap : ∀ p : ℕ, (hp : p < ord.length) → p < (cap ord[p]).card := by
      intro p hp
      have hlen_ord : (S0.toList ++ S1.toList ++ S2.toList).length = k - 1 := hord_len
      dsimp only [ord] at hp ⊢
      by_cases h0 : p < S0.toList.length
      · have hm : (S0.toList ++ S1.toList ++ S2.toList)[p] ∈ S0 := by
          rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left h0]
          exact Finset.mem_toList.mp (List.getElem_mem _)
        have ht0 := (Finset.mem_filter.mp hm).2
        have hlen0 : S0.toList.length = S0.card := Finset.length_toList S0
        have := (hcap_tier _).1 ht0; omega
      · by_cases h1 : p < S0.toList.length + S1.toList.length
        · have hm : (S0.toList ++ S1.toList ++ S2.toList)[p] ∈ S1 := by
            rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_right (by omega)]
            exact Finset.mem_toList.mp (List.getElem_mem _)
          have ht1 := (Finset.mem_filter.mp hm).2
          have hlen0 : S0.toList.length = S0.card := Finset.length_toList S0
          have hlen1 : S1.toList.length = S1.card := Finset.length_toList S1
          have := (hcap_tier _).2.1 ht1; omega
        · have hm : (S0.toList ++ S1.toList ++ S2.toList)[p] ∈ S2 := by
            rw [List.getElem_append_right (by rw [List.length_append]; omega)]
            exact Finset.mem_toList.mp (List.getElem_mem _)
          have ht2 := (Finset.mem_filter.mp hm).2
          have := (hcap_tier _).2.2 ht2; omega
    have hsdr : ∀ m : ℕ, (hm : m ≤ ord.length) →
        ∃ f : Fin m → Fin b, Function.Injective f ∧ ∀ p : Fin m, f p ∈ cap (ord[p.val]'(by omega)) := by
      intro m; induction m with
      | zero => intro _; exact ⟨fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
      | succ m ih =>
        intro hm
        obtain ⟨f0, hf0_inj, hf0_mem⟩ := ih (by omega)
        let used : Finset (Fin b) := Finset.univ.image f0
        have hused_le : used.card ≤ m := Finset.card_image_le.trans (by simp)
        have hpos : 0 < (cap (ord[m]'(by omega)) \ used).card := by
          have h1 := hord_cap m (by omega)
          have h2 := Finset.card_sdiff_add_card_inter (cap (ord[m]'(by omega))) used
          have h3 : (cap (ord[m]'(by omega)) ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨z_new, hz_new⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_sdiff] at hz_new
        refine ⟨fun p => if h : p.val < m then f0 ⟨p.val, h⟩ else z_new, ?_, ?_⟩
        · intro p1 p2 heq
          by_cases h1 : p1.val < m <;> by_cases h2 : p2.val < m
          · simp only [dif_pos h1, dif_pos h2] at heq
            exact Fin.ext (by simpa using congrArg Fin.val (hf0_inj heq))
          · simp only [dif_pos h1, dif_neg h2] at heq
            exact False.elim (hz_new.2 (Finset.mem_image.mpr ⟨⟨p1.val, h1⟩, Finset.mem_univ _, heq⟩))
          · simp only [dif_neg h1, dif_pos h2] at heq
            exact False.elim (hz_new.2 (Finset.mem_image.mpr ⟨⟨p2.val, h2⟩, Finset.mem_univ _, heq.symm⟩))
          · exact Fin.ext (by omega)
        · intro p; by_cases h : p.val < m
          · simp only [dif_pos h]; exact hf0_mem ⟨p.val, h⟩
          · have hpm : p.val = m := by omega
            have hord_eq : ord[p.val]'(by omega) = ord[m]'(by omega) := by congr 1
            simp only [dif_neg h, hord_eq]; exact hz_new.1
    obtain ⟨f, hf_inj, hf_mem⟩ := hsdr ord.length (le_refl _)
    let posOf : Fin (k - 1) → Fin ord.length := fun i =>
      ⟨ord.idxOf i, List.idxOf_lt_length_iff.mpr (hord_all i)⟩
    have hpos_eq : ∀ i : Fin (k - 1), ord[(posOf i).val] = i := fun i => List.getElem_idxOf _
    have hpos_inj : Function.Injective posOf := fun i1 i2 h => by
      have := congrArg (fun p : Fin ord.length => ord[p.val]) h
      simpa only [hpos_eq] using this
    let zs : List (Fin b) := List.ofFn (fun i : Fin (k - 1) => f (posOf i))
    refine ⟨zs, by simp [zs], ?_, ?_, ?_⟩
    · rw [List.nodup_ofFn]; exact hf_inj.comp hpos_inj
    · intro z hz; rw [List.mem_ofFn] at hz; obtain ⟨i, rfl⟩ := hz
      exact (Finset.mem_filter.mp (hf_mem (posOf i))).1
    · intro i hi
      have hik : i < k - 1 := by simp [zs] at hi; exact hi
      have hget : zs[i] = f (posOf ⟨i, hik⟩) := by simp [zs]
      rw [hget]
      have hm := hf_mem (posOf ⟨i, hik⟩)
      rw [hpos_eq] at hm
      have hmf := (Finset.mem_filter.mp hm).2
      exact ⟨hmf.1, hmf.2.symm⟩
  let A_no1 : Finset (Fin a) := Finset.univ.erase xm1
  have hAno1_c : A_no1.card = a - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  by_cases hboth_miss : ∃ u ∈ A_no1, ¬ H.Adj (Sum.inl u) (Sum.inr y1) ∧ ¬ H.Adj (Sum.inl u) (Sum.inr y2)
  · obtain ⟨u, huA, hu1, hu2⟩ := hboth_miss
    have hxm1_y1 : H.Adj (Sum.inl xm1) (Sum.inr y1) := by
      by_contra hno
      have hsub : ({u, xm1} : Finset (Fin a)) ⊆ Finset.univ.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y1) := by
        intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair (Finset.mem_erase.mp huA).1] at this
      have := hmiss_le1 y1; omega
    have hS_adj : ∀ x ∈ A_no1.erase u, H.Adj (Sum.inl x) (Sum.inr y1) ∧ H.Adj (Sum.inl x) (Sum.inr y2) := by
      intro x hx; rw [Finset.mem_erase] at hx
      constructor
      · by_contra hno
        have hsub : ({u, x} : Finset (Fin a)) ⊆ Finset.univ.filter fun q => ¬ H.Adj (Sum.inl q) (Sum.inr y1) := by
          intro q hq; rw [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hx.1.symm] at this; have := hmiss_le1 y1; omega
      · by_contra hno
        have hsub : ({u, x} : Finset (Fin a)) ⊆ Finset.univ.filter fun q => ¬ H.Adj (Sum.inl q) (Sum.inr y2) := by
          intro q hq; rw [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hx.1.symm] at this; have := hmiss_le1 y2; omega
    let S := A_no1.erase u
    have hSc : S.card = a - 2 := by rw [Finset.card_erase_of_mem huA, hAno1_c]; omega
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x_min, hx_min_mem, hx_min⟩ := Finset.exists_min_image S bad hSne
    have hx_min_ne1 : x_min ≠ xm1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_min_mem).2).1
    have hbad_pair0 : bad xm1 + bad x_min < b - 2 := by
      have h1 : S.card * bad x_min ≤ ∑ x ∈ S, bad x := by
        calc S.card * bad x_min = ∑ _ ∈ S, bad x_min := by simp
          _ ≤ ∑ x ∈ S, bad x := Finset.sum_le_sum hx_min
      have h2 : bad xm1 + ∑ x ∈ S, bad x ≤ b - 2 := by
        have hnot : xm1 ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        have hs := Finset.sum_le_sum_of_subset (f := bad) (Finset.subset_univ (insert xm1 S))
        rw [Finset.sum_insert hnot] at hs; omega
      have h3 := hbad_cap xm1
      have hSc4 : 4 ≤ S.card := by omega
      have h4x : 4 * bad x_min ≤ S.card * bad x_min := Nat.mul_le_mul_right _ hSc4
      omega
    let rest := (S.erase x_min).toList.take (k - 2)
    have hrest_len : rest.length = k - 2 := by
      have : k - 2 ≤ (S.erase x_min).card := by rw [Finset.card_erase_of_mem hx_min_mem, hSc]; omega
      simp [rest, this]
    let xs : List (Fin a) := xm1 :: x_min :: rest
    have hxs_len : xs.length = k := by simp [xs, hrest_len]; omega
    have hxs_nd : xs.Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun h => ?_, fun h => ?_, (S.erase x_min).nodup_toList.sublist (List.take_sublist _ _)⟩
      · rw [List.mem_cons] at h
        rcases h with heq | hmem
        · exact hx_min_ne1 heq.symm
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_toList.mp (List.mem_of_mem_take hmem))).2).2).1 rfl
      · exact (Finset.mem_erase.mp (Finset.mem_toList.mp (List.mem_of_mem_take h))).1 rfl
    have hxs_memS : ∀ i : ℕ, (hi : 1 ≤ i) → (hi2 : i < k) → xs[i]'(by omega) ∈ S := by
      intro i hi hi2
      cases i with
      | zero => omega
      | succ j =>
        cases j with
        | zero => simp [xs, hx_min_mem]
        | succ j2 =>
          simp only [xs, List.getElem_cons_succ]
          exact (Finset.mem_erase.mp (Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _)))).2
    obtain ⟨zs, hzs_len, hzs_nd, hzs_Y', hzs_step⟩ := hgreedy xs hxs_len hxs_nd (fun i hi => by
      by_cases hi0 : i = 0
      · subst hi0; exact Or.inl ⟨rfl, by simp [xs], by simpa [xs] using hbad_pair0⟩
      · exact Or.inr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hxs_memS i (by omega) (by omega))).2).1 h,
                      fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hxs_memS (i + 1) (by omega) (by omega))).2).1 h⟩)
    have hxs_ne : xs ≠ [] := by simp [xs]
    have hlast_in_S : xs.getLast hxs_ne ∈ S := by
      rw [List.getLast_eq_getElem]
      exact hxs_memS (xs.length - 1) (by omega) (by omega)
    obtain ⟨P, hPp, hPl⟩ := even_path_of_lists y1 y2 xs zs hxs_ne hxs_nd hzs_nd (by omega) hy12
      (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hzs_Y' y1 h)).2).1 rfl)
      (fun h => (Finset.mem_erase.mp (hzs_Y' y2 h)).1 rfl)
      (by simpa [xs] using hxm1_y1.symm)
      (hS_adj _ hlast_in_S).2
      (fun i hi => hzs_step i (by omega))
    exact ⟨P, hPp, by rw [hPl, hxs_len]⟩
  · push_neg at hboth_miss
    have hex_pair : ∃ x0 xlast : Fin a, x0 ∈ A_no1 ∧ xlast ∈ A_no1 ∧ x0 ≠ xlast ∧
        H.Adj (Sum.inl x0) (Sum.inr y1) ∧ H.Adj (Sum.inl xlast) (Sum.inr y2) := by
      let G1 := A_no1.filter fun x => H.Adj (Sum.inl x) (Sum.inr y1)
      let G2 := A_no1.filter fun x => H.Adj (Sum.inl x) (Sum.inr y2)
      have hG1 : a - 2 ≤ G1.card := by
        have hsub : A_no1 \ G1 ⊆ Finset.univ.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y1) := by
          intro x hx; rw [Finset.mem_sdiff, Finset.mem_filter] at hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hx.2 ⟨hx.1, h⟩⟩
        have hc := (Finset.card_le_card hsub).trans (hmiss_le1 y1)
        have hcs := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A_no1 : G1 ⊆ A_no1)
        dsimp only [G1] at hc hcs ⊢; omega
      have hG2 : a - 2 ≤ G2.card := by
        have hsub : A_no1 \ G2 ⊆ Finset.univ.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y2) := by
          intro x hx; rw [Finset.mem_sdiff, Finset.mem_filter] at hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hx.2 ⟨hx.1, h⟩⟩
        have hc := (Finset.card_le_card hsub).trans (hmiss_le1 y2)
        have hcs := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A_no1 : G2 ⊆ A_no1)
        dsimp only [G2] at hc hcs ⊢; omega
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < G1.card)
      have hG2e : 0 < (G2.erase x0).card := by
        by_cases hm : x0 ∈ G2
        · rw [Finset.card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      obtain ⟨xl, hxl⟩ := Finset.card_pos.mp hG2e
      rw [Finset.mem_erase, Finset.mem_filter] at hxl
      rw [Finset.mem_filter] at hx0
      exact ⟨x0, xl, hx0.1, hxl.2.1, hxl.1.symm, hx0.2, hxl.2.2⟩
    obtain ⟨x0, xl, hx0A, hxlA, hx0l, hx0_y1, hxl_y2⟩ := hex_pair
    let mid := ((A_no1.erase x0).erase xl).toList.take (k - 2)
    have hmid_len : mid.length = k - 2 := by
      have : k - 2 ≤ ((A_no1.erase x0).erase xl).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx0l.symm, hxlA⟩), Finset.card_erase_of_mem hx0A, hAno1_c]; omega
      simp [mid, this]
    let xs : List (Fin a) := x0 :: (mid ++ [xl])
    have hxs_len : xs.length = k := by simp [xs, hmid_len]; omega
    have hmid_mem : ∀ x ∈ mid, x ∈ A_no1 ∧ x ≠ x0 ∧ x ≠ xl := fun x hx => by
      have h := Finset.mem_toList.mp (List.mem_of_mem_take hx)
      rw [Finset.mem_erase, Finset.mem_erase] at h
      exact ⟨h.2.2, h.2.1, h.1⟩
    have hxs_nd : xs.Nodup := by
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨fun h => ?_, ((A_no1.erase x0).erase xl).nodup_toList.sublist (List.take_sublist _ _),
        List.nodup_singleton _, fun x hx y hy h => ?_⟩
      · rw [List.mem_append, List.mem_singleton] at h
        rcases h with hm | heq
        · exact (hmid_mem x0 hm).2.1 rfl
        · exact hx0l heq
      · rw [List.mem_singleton] at hy; subst hy; exact (hmid_mem x hx).2.2 h
    have hxs_no1 : ∀ x ∈ xs, x ≠ xm1 := fun x hx => by
      simp only [xs, List.mem_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with h | hm
      · rw [h]; exact (Finset.mem_erase.mp hx0A).1
      · rcases hm with hm | h
        · exact (Finset.mem_erase.mp (hmid_mem x hm).1).1
        · simp at h; rw [h]; exact (Finset.mem_erase.mp hxlA).1
    obtain ⟨zs, hzs_len, hzs_nd, hzs_Y', hzs_step⟩ := hgreedy xs hxs_len hxs_nd (fun i hi =>
      Or.inr ⟨hxs_no1 _ (List.getElem_mem _), hxs_no1 _ (List.getElem_mem _)⟩)
    have hxs_ne : xs ≠ [] := by simp [xs]
    have hlast_eq : xs.getLast hxs_ne = xl := by
      simp [xs, List.getLast_cons, List.getLast_append_singleton]
    obtain ⟨P, hPp, hPl⟩ := even_path_of_lists y1 y2 xs zs hxs_ne hxs_nd hzs_nd (by omega) hy12
      (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hzs_Y' y1 h)).2).1 rfl)
      (fun h => (Finset.mem_erase.mp (hzs_Y' y2 h)).1 rfl)
      (by simpa [xs] using hx0_y1.symm)
      (by rw [hlast_eq]; exact hxl_y2)
      (fun i hi => hzs_step i (by omega))
    exact ⟨P, hPp, by rw [hPl, hxs_len]⟩
/- ### Fast Witness-Verified 2-Layer Case-I Engine (`close_case1_wit`) -/
private lemma foldMaxMono {α : Type*} (l : List α) (g : ℕ → α → ℕ)
    (hg : ∀ a x, a ≤ g a x) (a : ℕ) : a ≤ l.foldl g a := by
  induction l generalizing a with
  | nil => exact le_refl a
  | cons x xs ih => simp only [List.foldl_cons]; exact (hg a x).trans (ih (g a x))
private lemma foldMaxMem {α : Type*} (l : List α) (g : ℕ → α → ℕ) (h : α → ℕ)
    (hg : ∀ a x, a ≤ g a x) (hh : ∀ a x, h x ≤ g a x) (a : ℕ) {x : α} (hx : x ∈ l) :
    h x ≤ l.foldl g a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · exact (hh a x).trans (foldMaxMono ys g hg _)
    · exact ih (g a y) hys
/-- Upper bound on the sum of `(s - da)` vertices of side A with inner subset `SA` (`|SA| = aS`)
obeying `stA_in`, outer vertices obeying `stA`, monotone cost list `env`, and `oj_cap` on `delta` neighbors of `y0`. -/
private def sideABound (s aS delta da MA MSA : ℕ) (env stA stA_in : List ℕ) (ojMY : ℕ) : ℕ :=
  let remA := s - aS
  let v_norm := (List.range (min da aS + 1)).foldl (fun acc da1 =>
    let da2 := da - da1
    if da2 ≤ remA then
      let aS2 := aS - da1
      let remA2 := remA - da2
      let v_in := if aS2 > 0 then env.getD MSA 0 + (aS2 - 1) * env.getD (min MSA (stA_in.getD MSA 0)) 0 else 0
      let v_out :=
        if (MSA = MA ∧ aS > 0) ∨ remA2 = 0 then remA2 * env.getD (min MA (stA.getD MA 0)) 0
        else env.getD MA 0 + (remA2 - 1) * env.getD (min MA (stA.getD MA 0)) 0
      max acc (v_in + v_out)
    else acc) 0
  let c_oj := env.getD (min MA ojMY) 0
  let n_hi := min (s - da) (s - delta)
  let n_lo := (s - da) - n_hi
  let v_oj := if n_hi = 0 then n_lo * c_oj else env.getD MA 0 + (n_hi - 1) * env.getD (min MA (stA.getD MA 0)) 0 + n_lo * c_oj
  min v_norm v_oj
/-- Ternary upper bound on side Y with nested subsets `S2 ⊆ S1 ⊆ univ` (`|S2| = b2`, `|S1| = b1`, `b2 ≤ b1 ≤ big`). -/
private def sideYBoundTernary (big b1 b2 delta dy MY M1 M2 : ℕ)
    (env stY st1 st2 : List ℕ) (ojMA : ℕ) : ℕ :=
  let p1 := b1 - b2
  let p0 := big - b1
  let v_norm := (List.range (min dy b2 + 1)).foldl (fun acc1 dy2 =>
    let rem_d := dy - dy2
    (List.range (min rem_d p1 + 1)).foldl (fun acc2 dy1 =>
      let dy0 := rem_d - dy1
      if dy0 ≤ p0 then
        let n2 := b2 - dy2
        let n1 := p1 - dy1
        let n0 := p0 - dy0
        let v2 := if n2 > 0 then env.getD M2 0 + (n2 - 1) * env.getD (min M2 (st2.getD M2 0)) 0 else 0
        let v1 :=
          if (M2 = M1 ∧ b2 > 0) ∨ n1 = 0 then n1 * env.getD (min M1 (st1.getD M1 0)) 0
          else env.getD M1 0 + (n1 - 1) * env.getD (min M1 (st1.getD M1 0)) 0
        let v0 :=
          if (M1 = MY ∧ b1 > 0) ∨ n0 = 0 then n0 * env.getD (min MY (stY.getD MY 0)) 0
          else env.getD MY 0 + (n0 - 1) * env.getD (min MY (stY.getD MY 0)) 0
        max acc2 (v2 + v1 + v0)
      else acc2) acc1) 0
  let c_oj := env.getD (min MY ojMA) 0
  let n_hi := min (big - dy) (big - delta)
  let n_lo := (big - dy) - n_hi
  let v_oj := if n_hi = 0 then n_lo * c_oj else env.getD MY 0 + (n_hi - 1) * env.getD (min MY (stY.getD MY 0)) 0 + n_lo * c_oj
  min v_norm v_oj
/-- Constant-stack-depth Case-I weight checker (`vA + vY ≤ cap`) for `phi2` (`da + dy = 2`) with ternary `S2 ⊆ S1 ⊆ Y`. -/
private def checkSwSplitTernaryLe (s big aS b1 b2 delta W0 req_max : ℕ) (fullS : Bool)
    (env stA stY oa oj_cap stA_in st1 st2 : List ℕ) (cap : ℕ) : Bool :=
  (List.range (W0 + 1)).all fun MA =>
    (List.range (W0 + 1)).all fun MY =>
      if req_max ≤ max MA MY ∧ MY ≤ oa.getD MA 0 ∧ MA ≤ oa.getD MY 0 then
        (List.range (min 2 s + 1)).all fun da =>
          let dy := 2 - da
          if dy ≤ big then
            let ojMY := oj_cap.getD MY W0
            let ojMA := oj_cap.getD MA W0
            (List.range (MA + 1)).all fun MSA =>
              let vA := sideABound s aS delta da MA MSA env stA stA_in ojMY
              (List.range (MY + 1)).all fun M1 =>
                (List.range (M1 + 1)).all fun M2 =>
                  if !fullS || aS = 0 || b2 = 0 || (M2 ≤ oj_cap.getD MSA W0 ∧ MSA ≤ oj_cap.getD M2 W0) then
                    decide (vA + sideYBoundTernary big b1 b2 delta dy MY M1 M2 env stY st1 st2 ojMA ≤ cap)
                  else true
          else true
      else true
private def checkSwDualTernaryLe (s big aS b1 b2 delta W0 req_max : ℕ) (fullS : Bool)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap stA_in st1 st2 : List ℕ) (eD rhs : ℕ) : Bool :=
  if rhs < eD then false
  else
    let rem := rhs - eD
    (decide (B1 ≤ rem) && checkSwSplitTernaryLe s big aS b1 b2 delta W0 req_max fullS env1 stA stY oa oj_cap stA_in st1 st2 (rem - B1)) ||
    (!(B1 == B2 && env1 == env2) && decide (B2 ≤ rem) &&
      checkSwSplitTernaryLe s big aS b1 b2 delta W0 req_max fullS env2 stA stY oa oj_cap stA_in st1 st2 (rem - B2))
private def listMin (a b : List ℕ) : List ℕ :=
  (List.range (min a.length b.length)).map fun i => min (a.getD i 0) (b.getD i 0)
/-- Generic 1-subset sum bound on `T \ D` with max `M` on `T` and same-side trade table `st`. -/
private lemma sum_subset_diff_le {ι : Type*} [DecidableEq ι] {W0 : ℕ}
    {w : ι → ℕ} {cost : ι → ℕ} {env st : List ℕ}
    (hcost : ∀ x, cost x ≤ env.getD (w x) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hw : ∀ x, w x ≤ W0)
    (T P : Finset ι) (hPT : P ⊆ T)
    (hsame : ∀ x1 ∈ T, ∀ x2 ∈ T, x1 ≠ x2 → w x2 ≤ st.getD (w x1) 0)
    (M : ℕ) (hM_le : M ≤ W0)
    (hTmax : ∀ x ∈ T, w x ≤ M)
    (hMex : T.Nonempty → ∃ x0 ∈ T, w x0 = M) :
    (∑ x ∈ P, cost x) ≤ if P.card > 0 then env.getD M 0 + (P.card - 1) * env.getD (min M (st.getD M 0)) 0 else 0 := by
  by_cases hne : P.Nonempty
  · have hPpos : P.card > 0 := Finset.card_pos.mpr hne
    rw [if_pos hPpos]
    obtain ⟨x0, hx0T, hx0M⟩ := hMex (hne.mono hPT)
    have hrest_bnd : ∀ x ∈ P, x ≠ x0 → cost x ≤ env.getD (min M (st.getD M 0)) 0 := fun x hx hne0 =>
      (hcost x).trans (hmono _ _ (le_min (hTmax x (hPT hx)) (hx0M ▸ hsame x0 hx0T x (hPT hx) hne0.symm)) (le_trans (min_le_left _ _) hM_le))
    by_cases hm : x0 ∈ P
    · rw [← Finset.add_sum_erase _ _ hm]
      have h1 : cost x0 ≤ env.getD M 0 := hx0M ▸ hcost x0
      have h2 : (∑ x ∈ P.erase x0, cost x) ≤ (P.erase x0).card * env.getD (min M (st.getD M 0)) 0 := by
        calc (∑ x ∈ P.erase x0, cost x) ≤ ∑ _ ∈ P.erase x0, env.getD (min M (st.getD M 0)) 0 :=
              Finset.sum_le_sum fun x hx => hrest_bnd x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
          _ = (P.erase x0).card * env.getD (min M (st.getD M 0)) 0 := by simp
      rw [Finset.card_erase_of_mem hm] at h2; omega
    · have hall : (∑ x ∈ P, cost x) ≤ P.card * env.getD (min M (st.getD M 0)) 0 := by
        calc (∑ x ∈ P, cost x) ≤ ∑ _ ∈ P, env.getD (min M (st.getD M 0)) 0 :=
              Finset.sum_le_sum fun x hx => hrest_bnd x hx (fun h => hm (h ▸ hx))
          _ = P.card * env.getD (min M (st.getD M 0)) 0 := by simp
      have htop : env.getD (min M (st.getD M 0)) 0 ≤ env.getD M 0 := hmono _ _ (min_le_left _ _) hM_le
      have hmul : P.card * env.getD (min M (st.getD M 0)) 0 =
          env.getD (min M (st.getD M 0)) 0 + (P.card - 1) * env.getD (min M (st.getD M 0)) 0 := by
        cases hc : P.card with
        | zero => omega
        | succ n => simp [Nat.succ_mul, add_comm]
      omega
  · have h0 : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst h0; simp
/-- Generic `oj_cap` neighbor bound on `Fin n \ D`: if `N_lo` has `|N_lo| ≥ delta` and every `x ∈ N_lo` has `w x ≤ ojC`. -/
private lemma sum_oj_cap_le {ι : Type*} [Fintype ι] [DecidableEq ι] {delta W0 : ℕ}
    {w : ι → ℕ} {cost : ι → ℕ} {env st : List ℕ}
    (hcost : ∀ x, cost x ≤ env.getD (w x) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hw : ∀ x, w x ≤ W0)
    (hsame : ∀ x1 x2 : ι, x1 ≠ x2 → w x2 ≤ st.getD (w x1) 0)
    (x0 : ι) (hx0 : ∀ x, w x ≤ w x0)
    (Nlo : Finset ι) (hNlo_ge : delta ≤ Nlo.card) (ojC : ℕ) (hNlo_w : ∀ x ∈ Nlo, w x ≤ ojC)
    (D : Finset ι) :
    let n := Fintype.card ι
    let c_oj := env.getD (min (w x0) ojC) 0
    let n_hi := min (n - D.card) (n - delta)
    let n_lo := (n - D.card) - n_hi
    (∑ x ∈ Finset.univ \ D, cost x) ≤
      if n_hi = 0 then n_lo * c_oj
      else env.getD (w x0) 0 + (n_hi - 1) * env.getD (min (w x0) (st.getD (w x0) 0)) 0 + n_lo * c_oj := by
  intro n c_oj n_hi n_lo
  have hPcard : (Finset.univ \ D).card = n - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
  let Plo := (Finset.univ \ D) ∩ Nlo
  let Phi := (Finset.univ \ D) \ Nlo
  have hdisj : Disjoint Phi Plo := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hunion : Phi ∪ Plo = Finset.univ \ D := by ext x; simp [Phi, Plo]; tauto
  have hsum_sp : (∑ x ∈ Finset.univ \ D, cost x) = (∑ x ∈ Phi, cost x) + (∑ x ∈ Plo, cost x) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hcard_sp : Phi.card + Plo.card = n - D.card := by
    rw [← hPcard, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hPhi_le : Phi.card ≤ n_hi := by
    refine le_min (by omega) ?_
    have h1 : Phi ⊆ Finset.univ \ Nlo := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Nlo), Finset.card_univ] at h2; omega
  have hPlo_bnd : (∑ x ∈ Plo, cost x) ≤ Plo.card * c_oj := by
    calc (∑ x ∈ Plo, cost x) ≤ ∑ _ ∈ Plo, c_oj := Finset.sum_le_sum fun x hx =>
          (hcost x).trans (hmono _ _ (le_min (hx0 x) (hNlo_w x (Finset.mem_inter.mp hx).2)) (le_trans (min_le_left _ _) (hw x0)))
      _ = Plo.card * c_oj := by simp
  have hPhi_bnd : (∑ x ∈ Phi, cost x) ≤
      if Phi.card > 0 then env.getD (w x0) 0 + (Phi.card - 1) * env.getD (min (w x0) (st.getD (w x0) 0)) 0 else 0 :=
    sum_subset_diff_le hcost hmono hw Finset.univ Phi (Finset.subset_univ _) (fun x1 _ x2 _ h => hsame x1 x2 h)
      (w x0) (hw x0) (fun x _ => hx0 x) (fun _ => ⟨x0, Finset.mem_univ _, rfl⟩)
  have hcoj_le_top : c_oj ≤ env.getD (w x0) 0 := hmono _ _ (min_le_left _ _) (hw x0)
  let c_st := env.getD (min (w x0) (st.getD (w x0) 0)) 0
  have hPlo_sharp : (∑ x ∈ Plo, cost x) ≤
      (if x0 ∈ Plo then c_oj + (Plo.card - 1) * min c_oj c_st else Plo.card * min c_oj c_st) := by
    have hother : ∀ x ∈ Plo, x ≠ x0 → cost x ≤ min c_oj c_st := fun x hx hne =>
      le_min ((hcost x).trans (hmono _ _ (le_min (hx0 x) (hNlo_w x (Finset.mem_inter.mp hx).2)) (le_trans (min_le_left _ _) (hw x0))))
             ((hcost x).trans (hmono _ _ (le_min (hx0 x) (hsame x0 x hne.symm)) (le_trans (min_le_left _ _) (hw x0))))
    by_cases hm : x0 ∈ Plo
    · rw [if_pos hm, ← Finset.add_sum_erase _ _ hm]
      have h1 : cost x0 ≤ c_oj := (hcost x0).trans (hmono _ _ (le_min (le_refl _) (hNlo_w x0 (Finset.mem_inter.mp hm).2)) (le_trans (min_le_left _ _) (hw x0)))
      have h2 : (∑ x ∈ Plo.erase x0, cost x) ≤ (Plo.erase x0).card * min c_oj c_st := by
        calc (∑ x ∈ Plo.erase x0, cost x) ≤ ∑ _ ∈ Plo.erase x0, min c_oj c_st :=
              Finset.sum_le_sum fun x hx => hother x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
          _ = (Plo.erase x0).card * min c_oj c_st := by simp
      rw [Finset.card_erase_of_mem hm] at h2; omega
    · rw [if_neg hm]
      calc (∑ x ∈ Plo, cost x) ≤ ∑ _ ∈ Plo, min c_oj c_st :=
            Finset.sum_le_sum fun x hx => hother x hx (fun h => hm (h ▸ hx))
        _ = Plo.card * min c_oj c_st := by simp
  have hcst_le_top : c_st ≤ env.getD (w x0) 0 := hmono _ _ (min_le_left _ _) (hw x0)
  have hm_le_oj : min c_oj c_st ≤ c_oj := min_le_left _ _
  have hm_le_st : min c_oj c_st ≤ c_st := min_le_right _ _
  change (∑ x ∈ Phi, cost x) ≤ if Phi.card > 0 then env.getD (w x0) 0 + (Phi.card - 1) * c_st else 0 at hPhi_bnd
  change (∑ x ∈ Finset.univ \ D, cost x) ≤ if n_hi = 0 then n_lo * c_oj else env.getD (w x0) 0 + (n_hi - 1) * c_st + n_lo * c_oj
  by_cases hnhi0 : n_hi = 0
  · rw [if_pos hnhi0]
    have hPhi0 : Phi.card = 0 := by omega
    have hPlo_eq : Plo.card = n_lo := by omega
    rw [if_neg (by omega)] at hPhi_bnd
    rw [hsum_sp]; rw [hPlo_eq] at hPlo_bnd; omega
  · rw [if_neg hnhi0]
    by_cases hPhipos : Phi.card > 0
    · rw [if_pos hPhipos] at hPhi_bnd
      have hmul_st : (n_hi - 1) * c_st = (Phi.card - 1) * c_st + (n_hi - Phi.card) * c_st := by
        rw [← Nat.add_mul]; congr 1; omega
      have hmul_lo : Plo.card * min c_oj c_st = (n_hi - Phi.card) * min c_oj c_st + n_lo * min c_oj c_st := by
        rw [← Nat.add_mul]; congr 1; omega
      by_cases hm : x0 ∈ Plo
      · -- Wait: `x0 ∈ Plo`, so `x0 ∉ Phi`! Therefore EVERY `x ∈ Phi` has `cost x ≤ c_st`!
        have hPhi_all_st : (∑ x ∈ Phi, cost x) ≤ Phi.card * c_st := by
          calc (∑ x ∈ Phi, cost x) ≤ ∑ _ ∈ Phi, c_st := Finset.sum_le_sum fun x hx =>
                (hcost x).trans (hmono _ _ (le_min (hx0 x) (hsame x0 x (fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hm)))) (le_trans (min_le_left _ _) (hw x0)))
            _ = Phi.card * c_st := by simp
        rw [if_pos hm] at hPlo_sharp
        have hPlo_pos : 1 ≤ Plo.card := Finset.card_pos.mpr ⟨x0, hm⟩
        by_cases hPhieq : Phi.card = n_hi
        · have hPlo_eq : Plo.card = n_lo := by omega
          have h1 : Phi.card * c_st ≤ env.getD (w x0) 0 + (n_hi - 1) * c_st := by
            have : n_hi * c_st = c_st + (n_hi - 1) * c_st := by
              cases hn : n_hi with | zero => omega | succ k => simp [Nat.succ_mul, add_comm]
            rw [hPhieq, this]; omega
          have h2 : c_oj + (Plo.card - 1) * min c_oj c_st ≤ n_lo * c_oj := by
            have : (Plo.card - 1) * min c_oj c_st ≤ (Plo.card - 1) * c_oj := Nat.mul_le_mul_left _ hm_le_oj
            have h3 : c_oj + (Plo.card - 1) * c_oj = Plo.card * c_oj := by
              cases hp : Plo.card with | zero => omega | succ k => simp [Nat.succ_mul, add_comm]
            rw [hPlo_eq] at this h3 ⊢; omega
          omega
        · have hmul_lo2 : (Plo.card - 1) * min c_oj c_st = (n_hi - 1 - Phi.card) * min c_oj c_st + n_lo * min c_oj c_st := by
            rw [← Nat.add_mul]; congr 1; omega
          have hstep1 : Phi.card * c_st + (n_hi - 1 - Phi.card) * min c_oj c_st ≤ (n_hi - 1) * c_st := by
            have : (n_hi - 1 - Phi.card) * min c_oj c_st ≤ (n_hi - 1 - Phi.card) * c_st := Nat.mul_le_mul_left _ hm_le_st
            have hadd : Phi.card * c_st + (n_hi - 1 - Phi.card) * c_st = (n_hi - 1) * c_st := by
              rw [← Nat.add_mul]; congr 1; omega
            omega
          have hstep2 : n_lo * min c_oj c_st ≤ n_lo * c_oj := Nat.mul_le_mul_left _ hm_le_oj
          omega
      · rw [if_neg hm] at hPlo_sharp
        have h1 : (n_hi - Phi.card) * min c_oj c_st ≤ (n_hi - Phi.card) * c_st := Nat.mul_le_mul_left _ hm_le_st
        have h2 : n_lo * min c_oj c_st ≤ n_lo * c_oj := Nat.mul_le_mul_left _ hm_le_oj
        omega
    · -- `Phi.card = 0`, so `Plo.card = n_hi + n_lo`!
      rw [if_neg hPhipos] at hPhi_bnd
      have hPhi0 : Phi.card = 0 := by omega
      have hPlo_eq : Plo.card = n_hi + n_lo := by omega
      by_cases hm : x0 ∈ Plo
      · rw [if_pos hm] at hPlo_sharp
        have hmul : (Plo.card - 1) * min c_oj c_st = (n_hi - 1) * min c_oj c_st + n_lo * min c_oj c_st := by
          rw [← Nat.add_mul]; congr 1; omega
        have h1 : (n_hi - 1) * min c_oj c_st ≤ (n_hi - 1) * c_st := Nat.mul_le_mul_left _ hm_le_st
        have h2 : n_lo * min c_oj c_st ≤ n_lo * c_oj := Nat.mul_le_mul_left _ hm_le_oj
        omega
      · rw [if_neg hm] at hPlo_sharp
        have hmul : Plo.card * min c_oj c_st = min c_oj c_st + (n_hi - 1) * min c_oj c_st + n_lo * min c_oj c_st := by
          have : Plo.card = 1 + (n_hi - 1) + n_lo := by omega
          rw [this, Nat.add_mul, Nat.add_mul, one_mul]
        have h1 : (n_hi - 1) * min c_oj c_st ≤ (n_hi - 1) * c_st := Nat.mul_le_mul_left _ hm_le_st
        have h2 : n_lo * min c_oj c_st ≤ n_lo * c_oj := Nat.mul_le_mul_left _ hm_le_oj
        have h0 : min c_oj c_st ≤ env.getD (w x0) 0 := le_trans hm_le_oj hcoj_le_top
        omega
/-- Soundness of `sideABound`! -/
private lemma sum_sideA_le_sideABound {s big delta W0 : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wA : Fin s → ℕ} {costA : Fin s → ℕ}
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (env stA stA_in : List ℕ)
    (hcost : ∀ x : Fin s, costA x ≤ env.getD (wA x) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hwA : ∀ x, wA x ≤ W0)
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (SA : Finset (Fin s))
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (x0 : Fin s) (hx0 : ∀ x, wA x ≤ wA x0)
    (y0 : Fin big) (ojMY : ℕ)
    (hoj : ∀ x : Fin s, H.Adj (Sum.inl x) (Sum.inr y0) → wA x ≤ ojMY)
    (DA : Finset (Fin s)) :
    let MSA := if hne : SA.Nonempty then wA (Classical.choose (Finset.exists_max_image SA wA hne)) else 0
    (∑ x ∈ Finset.univ \ DA, costA x) ≤
      sideABound s SA.card delta DA.card (wA x0) MSA env stA stA_in ojMY := by
  intro MSA
  unfold sideABound; dsimp only []
  refine le_min ?_ ?_
  · let DA1 := SA ∩ DA
    let DA2 := (Finset.univ \ SA) ∩ DA
    have hDA_sum : DA1.card + DA2.card = DA.card := by
      have h1 : DA1 ∪ DA2 = DA := by ext x; simp [DA1, DA2]; tauto
      have h2 : Disjoint DA1 DA2 := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      rw [← Finset.card_union_of_disjoint h2, h1]
    have hDA1_le : DA1.card ≤ min DA.card SA.card := le_min (Finset.card_le_card Finset.inter_subset_right) (Finset.card_le_card Finset.inter_subset_left)
    have hDA2_le : DA2.card ≤ s - SA.card := by
      have h2 := Finset.card_le_card (Finset.inter_subset_left : DA2 ⊆ Finset.univ \ SA)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ SA), Finset.card_univ, Fintype.card_fin] at h2; exact h2
    have hsplit : (∑ x ∈ Finset.univ \ DA, costA x) =
        (∑ x ∈ SA \ DA, costA x) + (∑ x ∈ (Finset.univ \ SA) \ DA, costA x) := by
      have hdisj : Disjoint (SA \ DA) ((Finset.univ \ SA) \ DA) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
      rw [← Finset.sum_union hdisj]; congr 1; ext x; simp; tauto
    have hcard_in : (SA \ DA).card = SA.card - DA1.card := by
      have : SA \ DA = SA \ DA1 := by ext x; simp [DA1]
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_left]
    have hcard_out : ((Finset.univ \ SA) \ DA).card = (s - SA.card) - DA2.card := by
      have : (Finset.univ \ SA) \ DA = (Finset.univ \ SA) \ DA2 := by ext x; simp [DA2]
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_left, Finset.card_sdiff_of_subset (Finset.subset_univ SA), Finset.card_univ, Fintype.card_fin]
    have hMSA_le : MSA ≤ wA x0 := by
      dsimp only [MSA]; split_ifs with hne
      · exact hx0 _
      · omega
    have hin : (∑ x ∈ SA \ DA, costA x) ≤
        if SA.card - DA1.card > 0 then env.getD MSA 0 + (SA.card - DA1.card - 1) * env.getD (min MSA (stA_in.getD MSA 0)) 0 else 0 := by
      rw [← hcard_in]
      refine sum_subset_diff_le hcost hmono hwA SA (SA \ DA) Finset.sdiff_subset hsameSA MSA (hMSA_le.trans (hwA x0)) ?_ ?_
      · intro x hx; have hne : SA.Nonempty := ⟨x, hx⟩
        simp only [MSA, dif_pos hne]; exact (Classical.choose_spec (Finset.exists_max_image SA wA hne)).2 x hx
      · intro hne; exact ⟨Classical.choose (Finset.exists_max_image SA wA hne),
          (Classical.choose_spec (Finset.exists_max_image SA wA hne)).1, by simp [MSA, dif_pos hne]⟩
    have hout : (∑ x ∈ (Finset.univ \ SA) \ DA, costA x) ≤
        if (MSA = wA x0 ∧ SA.card > 0) ∨ (s - SA.card) - DA2.card = 0 then
          ((s - SA.card) - DA2.card) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0
        else env.getD (wA x0) 0 + ((s - SA.card) - DA2.card - 1) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0 := by
      by_cases hc : (MSA = wA x0 ∧ SA.card > 0) ∨ (s - SA.card) - DA2.card = 0
      · rw [if_pos hc]
        rcases hc with ⟨hMeq, hSApos⟩ | hrem0
        · have hSAne : SA.Nonempty := Finset.card_pos.mp hSApos
          let xs0 := Classical.choose (Finset.exists_max_image SA wA hSAne)
          have hxs0 := Classical.choose_spec (Finset.exists_max_image SA wA hSAne)
          have hxs0M : wA xs0 = wA x0 := by simpa [MSA, dif_pos hSAne, xs0] using hMeq
          calc (∑ x ∈ (Finset.univ \ SA) \ DA, costA x)
              ≤ ∑ _ ∈ (Finset.univ \ SA) \ DA, env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0 :=
                Finset.sum_le_sum fun x hx => (hcost x).trans (hmono _ _
                  (le_min (hx0 x) (hxs0M ▸ hsameA xs0 x (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 (h ▸ hxs0.1))))
                  (le_trans (min_le_left _ _) (hwA x0)))
            _ = ((s - SA.card) - DA2.card) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0 := by simp [hcard_out]
        · have h0 : (Finset.univ \ SA) \ DA = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [h0]; simp [hrem0]
      · rw [if_neg hc]
        have hpos : ((Finset.univ \ SA) \ DA).card > 0 := by omega
        have h1 := sum_subset_diff_le hcost hmono hwA Finset.univ ((Finset.univ \ SA) \ DA) (Finset.subset_univ _)
          (fun x1 _ x2 _ h => hsameA x1 x2 h) (wA x0) (hwA x0) (fun x _ => hx0 x) (fun _ => ⟨x0, Finset.mem_univ _, rfl⟩)
        rw [if_pos hpos, hcard_out] at h1; exact h1
    have hmem := foldMaxMem (List.range (min DA.card SA.card + 1))
      (fun acc da1 =>
        let da2 := DA.card - da1
        if da2 ≤ s - SA.card then
          let aS2 := SA.card - da1
          let remA2 := (s - SA.card) - da2
          let v_in := if aS2 > 0 then env.getD MSA 0 + (aS2 - 1) * env.getD (min MSA (stA_in.getD MSA 0)) 0 else 0
          let v_out :=
            if (MSA = wA x0 ∧ SA.card > 0) ∨ remA2 = 0 then remA2 * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0
            else env.getD (wA x0) 0 + (remA2 - 1) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0
          max acc (v_in + v_out)
        else acc)
      (fun da1 => if DA.card - da1 ≤ s - SA.card then
        (if SA.card - da1 > 0 then env.getD MSA 0 + (SA.card - da1 - 1) * env.getD (min MSA (stA_in.getD MSA 0)) 0 else 0) +
        (if (MSA = wA x0 ∧ SA.card > 0) ∨ (s - SA.card) - (DA.card - da1) = 0 then
          ((s - SA.card) - (DA.card - da1)) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0
         else env.getD (wA x0) 0 + ((s - SA.card) - (DA.card - da1) - 1) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0)
        else 0)
      (fun a x => by
        dsimp only []
        by_cases h : DA.card - x ≤ s - SA.card
        · simp only [if_pos h]; exact le_max_left _ _
        · simp only [if_neg h]; exact le_refl a)
      (fun a x => by
        dsimp only []
        by_cases h : DA.card - x ≤ s - SA.card
        · simp only [if_pos h]; exact le_max_right _ _
        · simp only [if_neg h]; exact Nat.zero_le a)
      0 (List.mem_range.mpr (by omega : DA1.card < min DA.card SA.card + 1))
    have hda2_eq : DA.card - DA1.card = DA2.card := by omega
    simp only [hda2_eq, if_pos hDA2_le] at hmem
    omega
  · -- Part 2: `v_oj` bound!
    have h := sum_oj_cap_le hcost hmono hwA hsameA x0 hx0
      (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y0)) (hdegB y0) ojMY
      (fun x hx => hoj x (Finset.mem_filter.mp hx).2) DA
    simpa [Fintype.card_fin] using h
/-- Soundness of `sideYBoundTernary` for `S2 ⊆ S1 ⊆ Finset.univ` on side Y! -/
private lemma sum_sideY_le_sideYBoundTernary {s big delta W0 : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wY : Fin big → ℕ} {costY : Fin big → ℕ}
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (env stY st1 st2 : List ℕ)
    (hcost : ∀ y : Fin big, costY y ≤ env.getD (wY y) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hwY : ∀ y, wY y ≤ W0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsame1 : ∀ y1 ∈ S1, ∀ y2 ∈ S1, y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0)
    (y0 : Fin big) (hy0 : ∀ y, wY y ≤ wY y0)
    (x0 : Fin s) (ojMA : ℕ)
    (hoj : ∀ y : Fin big, H.Adj (Sum.inl x0) (Sum.inr y) → wY y ≤ ojMA)
    (DY : Finset (Fin big)) :
    let M1 := if hne : S1.Nonempty then wY (Classical.choose (Finset.exists_max_image S1 wY hne)) else 0
    let M2 := if hne : S2.Nonempty then wY (Classical.choose (Finset.exists_max_image S2 wY hne)) else 0
    (∑ y ∈ Finset.univ \ DY, costY y) ≤
      sideYBoundTernary big S1.card S2.card delta DY.card (wY y0) M1 M2 env stY st1 st2 ojMA := by
  intro M1 M2
  unfold sideYBoundTernary; dsimp only []
  refine le_min ?_ ?_
  · let P2 := S2 \ DY
    let P1 := (S1 \ S2) \ DY
    let P0 := (Finset.univ \ S1) \ DY
    let DY2 := S2 ∩ DY
    let DY1 := (S1 \ S2) ∩ DY
    let DY0 := (Finset.univ \ S1) ∩ DY
    have hd21 : Disjoint P2 P1 := Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
    have hd20 : Disjoint P2 P0 := Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (hS21 (Finset.mem_sdiff.mp h1).1)
    have hd10 : Disjoint P1 P0 := Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1
    have hsplit : (∑ y ∈ Finset.univ \ DY, costY y) = (∑ y ∈ P2, costY y) + (∑ y ∈ P1, costY y) + (∑ y ∈ P0, costY y) := by
      have hu : (P2 ∪ P1) ∪ P0 = Finset.univ \ DY := by
        ext y; simp only [P2, P1, P0, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases h1 : y ∈ S1 <;> by_cases h2 : y ∈ S2 <;> by_cases hd : y ∈ DY <;> simp [h1, h2, hd] <;> try exact absurd (hS21 h2) h1
      rw [← hu, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd20, hd10⟩), Finset.sum_union hd21]
    have hDY_sum : DY2.card + DY1.card + DY0.card = DY.card := by
      have hdA : Disjoint DY2 DY1 := Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      have hdB : Disjoint (DY2 ∪ DY1) DY0 := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (hS21 (Finset.mem_inter.mp h1).1),
         Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).1⟩
      have hu : (DY2 ∪ DY1) ∪ DY0 = DY := by
        ext y; simp only [DY2, DY1, DY0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases h1 : y ∈ S1 <;> by_cases h2 : y ∈ S2 <;> by_cases hd : y ∈ DY <;> simp [h1, h2, hd] <;> try exact absurd (hS21 h2) h1
      rw [← hu, Finset.card_union_of_disjoint hdB, Finset.card_union_of_disjoint hdA]
    have hc2 : P2.card = S2.card - DY2.card := by
      have : P2 = S2 \ DY2 := by ext y; simp [P2, DY2]
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_left]
    have hc1 : P1.card = (S1.card - S2.card) - DY1.card := by
      have : P1 = (S1 \ S2) \ DY1 := by ext y; simp [P1, DY1]
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_left, Finset.card_sdiff_of_subset hS21]
    have hc0 : P0.card = (big - S1.card) - DY0.card := by
      have : P0 = (Finset.univ \ S1) \ DY0 := by ext y; simp [P0, DY0]
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_left, Finset.card_sdiff_of_subset (Finset.subset_univ S1), Finset.card_univ, Fintype.card_fin]
    have hM1_le : M1 ≤ wY y0 := by
      dsimp only [M1]; split_ifs with hne
      · exact hy0 _
      · omega
    have hM2_le : M2 ≤ M1 := by
      dsimp only [M2, M1]; split_ifs with h2 h1
      · exact (Classical.choose_spec (Finset.exists_max_image S1 wY h1)).2 _ (hS21 (Classical.choose_spec (Finset.exists_max_image S2 wY h2)).1)
      · exact False.elim (h1 (h2.mono hS21))
      · omega
      · omega
    have hb2 : (∑ y ∈ P2, costY y) ≤ if S2.card - DY2.card > 0 then env.getD M2 0 + (S2.card - DY2.card - 1) * env.getD (min M2 (st2.getD M2 0)) 0 else 0 := by
      rw [← hc2]
      refine sum_subset_diff_le hcost hmono hwY S2 P2 Finset.sdiff_subset hsame2 M2 (hM2_le.trans (hM1_le.trans (hwY y0))) ?_ ?_
      · intro y hy; have hne : S2.Nonempty := ⟨y, hy⟩
        simp only [M2, dif_pos hne]; exact (Classical.choose_spec (Finset.exists_max_image S2 wY hne)).2 y hy
      · intro hne; exact ⟨Classical.choose (Finset.exists_max_image S2 wY hne),
          (Classical.choose_spec (Finset.exists_max_image S2 wY hne)).1, by simp [M2, dif_pos hne]⟩
    have hb1 : (∑ y ∈ P1, costY y) ≤
        if (M2 = M1 ∧ S2.card > 0) ∨ (S1.card - S2.card) - DY1.card = 0 then
          ((S1.card - S2.card) - DY1.card) * env.getD (min M1 (st1.getD M1 0)) 0
        else env.getD M1 0 + ((S1.card - S2.card) - DY1.card - 1) * env.getD (min M1 (st1.getD M1 0)) 0 := by
      by_cases hc : (M2 = M1 ∧ S2.card > 0) ∨ (S1.card - S2.card) - DY1.card = 0
      · rw [if_pos hc]
        rcases hc with ⟨hMeq, hS2pos⟩ | hrem0
        · have hS2ne : S2.Nonempty := Finset.card_pos.mp hS2pos
          have hS1ne : S1.Nonempty := hS2ne.mono hS21
          let ys2 := Classical.choose (Finset.exists_max_image S2 wY hS2ne)
          have hys2 := Classical.choose_spec (Finset.exists_max_image S2 wY hS2ne)
          have hys2M : wY ys2 = M1 := by simpa [M2, dif_pos hS2ne, ys2] using hMeq
          calc (∑ y ∈ P1, costY y)
              ≤ ∑ _ ∈ P1, env.getD (min M1 (st1.getD M1 0)) 0 :=
                Finset.sum_le_sum fun y hy => (hcost y).trans (hmono _ _
                  (le_min (by simp only [M1, dif_pos hS1ne]; exact (Classical.choose_spec (Finset.exists_max_image S1 wY hS1ne)).2 y (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1)
                          (hys2M ▸ hsame1 ys2 (hS21 hys2.1) y (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
                            (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 (h ▸ hys2.1))))
                  (le_trans (min_le_left _ _) (hM1_le.trans (hwY y0))))
            _ = ((S1.card - S2.card) - DY1.card) * env.getD (min M1 (st1.getD M1 0)) 0 := by simp [hc1]
        · have h0 : P1 = ∅ := Finset.card_eq_zero.mp (by omega); rw [h0]; simp [hrem0]
      · rw [if_neg hc]
        have hP1pos : P1.card > 0 := by omega
        have hP1sub : P1 ⊆ S1 := Finset.sdiff_subset.trans Finset.sdiff_subset
        have h := sum_subset_diff_le hcost hmono hwY S1 P1 hP1sub hsame1 M1 (hM1_le.trans (hwY y0))
          (fun y hy => by have hne : S1.Nonempty := ⟨y, hy⟩; simp only [M1, dif_pos hne]; exact (Classical.choose_spec (Finset.exists_max_image S1 wY hne)).2 y hy)
          (fun hne => ⟨Classical.choose (Finset.exists_max_image S1 wY hne), (Classical.choose_spec (Finset.exists_max_image S1 wY hne)).1, by simp [M1, dif_pos hne]⟩)
        rw [if_pos hP1pos, hc1] at h; exact h
    have hb0 : (∑ y ∈ P0, costY y) ≤
        if (M1 = wY y0 ∧ S1.card > 0) ∨ (big - S1.card) - DY0.card = 0 then
          ((big - S1.card) - DY0.card) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0
        else env.getD (wY y0) 0 + ((big - S1.card) - DY0.card - 1) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0 := by
      by_cases hc : (M1 = wY y0 ∧ S1.card > 0) ∨ (big - S1.card) - DY0.card = 0
      · rw [if_pos hc]
        rcases hc with ⟨hMeq, hS1pos⟩ | hrem0
        · have hS1ne : S1.Nonempty := Finset.card_pos.mp hS1pos
          let ys1 := Classical.choose (Finset.exists_max_image S1 wY hS1ne)
          have hys1 := Classical.choose_spec (Finset.exists_max_image S1 wY hS1ne)
          have hys1M : wY ys1 = wY y0 := by simpa [M1, dif_pos hS1ne, ys1] using hMeq
          calc (∑ y ∈ P0, costY y)
              ≤ ∑ _ ∈ P0, env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0 :=
                Finset.sum_le_sum fun y hy => (hcost y).trans (hmono _ _
                  (le_min (hy0 y) (hys1M ▸ hsameY ys1 y (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 (h ▸ hys1.1))))
                  (le_trans (min_le_left _ _) (hwY y0)))
            _ = ((big - S1.card) - DY0.card) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0 := by simp [hc0]
        · have h0 : P0 = ∅ := Finset.card_eq_zero.mp (by omega); rw [h0]; simp [hrem0]
      · rw [if_neg hc]
        have hP0pos : P0.card > 0 := by omega
        have h := sum_subset_diff_le hcost hmono hwY Finset.univ P0 (Finset.subset_univ _)
          (fun y1 _ y2 _ h => hsameY y1 y2 h) (wY y0) (hwY y0) (fun y _ => hy0 y) (fun _ => ⟨y0, Finset.mem_univ _, rfl⟩)
        rw [if_pos hP0pos, hc0] at h; exact h
    have hDY2_le : DY2.card ≤ min DY.card S2.card := le_min (Finset.card_le_card Finset.inter_subset_right) (Finset.card_le_card Finset.inter_subset_left)
    have hDY1_le : DY1.card ≤ min (DY.card - DY2.card) (S1.card - S2.card) := by
      refine le_min (by omega) ?_
      have h1 := Finset.card_le_card (Finset.inter_subset_left : DY1 ⊆ S1 \ S2)
      rw [Finset.card_sdiff_of_subset hS21] at h1; exact h1
    have hDY0_le : DY0.card ≤ big - S1.card := by
      have h1 := Finset.card_le_card (Finset.inter_subset_left : DY0 ⊆ Finset.univ \ S1)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S1), Finset.card_univ, Fintype.card_fin] at h1; exact h1
    let body : ℕ → ℕ → ℕ := fun dy2 dy1 =>
      let dy0 := (DY.card - dy2) - dy1
      let n2 := S2.card - dy2
      let n1 := (S1.card - S2.card) - dy1
      let n0 := (big - S1.card) - dy0
      (if n2 > 0 then env.getD M2 0 + (n2 - 1) * env.getD (min M2 (st2.getD M2 0)) 0 else 0) +
      (if (M2 = M1 ∧ S2.card > 0) ∨ n1 = 0 then n1 * env.getD (min M1 (st1.getD M1 0)) 0
       else env.getD M1 0 + (n1 - 1) * env.getD (min M1 (st1.getD M1 0)) 0) +
      (if (M1 = wY y0 ∧ S1.card > 0) ∨ n0 = 0 then n0 * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0
       else env.getD (wY y0) 0 + (n0 - 1) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0)
    have hinner_mono : ∀ dy2 acc dy1, acc ≤ if (DY.card - dy2) - dy1 ≤ big - S1.card then max acc (body dy2 dy1) else acc := by
      intro dy2 acc dy1; dsimp only [body]
      by_cases h : (DY.card - dy2) - dy1 ≤ big - S1.card
      · simp only [if_pos h]; exact le_max_left _ _
      · simp only [if_neg h]; exact le_refl acc
    have houter_mono : ∀ acc dy2, acc ≤ (List.range (min (DY.card - dy2) (S1.card - S2.card) + 1)).foldl
        (fun acc2 dy1 => if (DY.card - dy2) - dy1 ≤ big - S1.card then max acc2 (body dy2 dy1) else acc2) acc :=
      fun acc dy2 => foldMaxMono _ _ (hinner_mono dy2) acc
    have h2 : ∀ acc, body DY2.card DY1.card ≤ (List.range (min (DY.card - DY2.card) (S1.card - S2.card) + 1)).foldl
        (fun acc2 dy1 => if (DY.card - DY2.card) - dy1 ≤ big - S1.card then max acc2 (body DY2.card dy1) else acc2) acc := by
      intro acc
      have := foldMaxMem (List.range (min (DY.card - DY2.card) (S1.card - S2.card) + 1))
        (fun acc2 dy1 => if (DY.card - DY2.card) - dy1 ≤ big - S1.card then max acc2 (body DY2.card dy1) else acc2)
        (fun dy1 => if dy1 = DY1.card then body DY2.card DY1.card else 0)
        (hinner_mono DY2.card)
        (fun a dy1 => by
          by_cases h : dy1 = DY1.card
          · subst h; have hd0 : (DY.card - DY2.card) - DY1.card = DY0.card := by omega
            simp only [hd0, if_pos hDY0_le, if_pos rfl]; exact le_max_right _ _
          · simp [h])
        acc (List.mem_range.mpr (by omega : DY1.card < min (DY.card - DY2.card) (S1.card - S2.card) + 1))
      simpa using this
    have h1 := foldMaxMem (List.range (min DY.card S2.card + 1))
      (fun acc1 dy2 => (List.range (min (DY.card - dy2) (S1.card - S2.card) + 1)).foldl
        (fun acc2 dy1 => if (DY.card - dy2) - dy1 ≤ big - S1.card then max acc2 (body dy2 dy1) else acc2) acc1)
      (fun dy2 => if dy2 = DY2.card then body DY2.card DY1.card else 0)
      houter_mono
      (fun a dy2 => by
        by_cases h : dy2 = DY2.card
        · subst h; simp only [if_pos rfl]; exact h2 a
        · simp [h])
      0 (List.mem_range.mpr (by omega : DY2.card < min DY.card S2.card + 1))
    have hd0 : (DY.card - DY2.card) - DY1.card = DY0.card := by omega
    have hbody_eq : body DY2.card DY1.card =
        (if S2.card - DY2.card > 0 then env.getD M2 0 + (S2.card - DY2.card - 1) * env.getD (min M2 (st2.getD M2 0)) 0 else 0) +
        (if (M2 = M1 ∧ S2.card > 0) ∨ (S1.card - S2.card) - DY1.card = 0 then ((S1.card - S2.card) - DY1.card) * env.getD (min M1 (st1.getD M1 0)) 0
         else env.getD M1 0 + ((S1.card - S2.card) - DY1.card - 1) * env.getD (min M1 (st1.getD M1 0)) 0) +
        (if (M1 = wY y0 ∧ S1.card > 0) ∨ (big - S1.card) - DY0.card = 0 then ((big - S1.card) - DY0.card) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0
         else env.getD (wY y0) 0 + ((big - S1.card) - DY0.card - 1) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0) := by
      dsimp only [body]; simp only [hd0]
    rw [if_pos rfl] at h1
    have hsum_le : (∑ y ∈ Finset.univ \ DY, costY y) ≤ body DY2.card DY1.card := by rw [hbody_eq]; omega
    exact hsum_le.trans h1
  · have h := sum_oj_cap_le hcost hmono hwY hsameY y0 hy0
      (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x0) (Sum.inr y)) (hdegA x0) ojMA
      (fun y hy => hoj y (Finset.mem_filter.mp hy).2) DY
    simpa [Fintype.card_fin] using h
/-- Soundness of `checkSwSplitTernaryLe`! -/
private lemma sum_cost_le_of_checkSwSplitTernary {s big delta W0 req_max cap : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wA : Fin s → ℕ} {wY : Fin big → ℕ} {costA : Fin s → ℕ} {costY : Fin big → ℕ}
    (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (env stA stY oa oj_cap stA_in st1 st2 : List ℕ) (fullS : Bool)
    (hcostA : ∀ x, costA x ≤ env.getD (wA x) 0)
    (hcostY : ∀ y, costY y ≤ env.getD (wY y) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hwA : ∀ x, wA x ≤ W0) (hwY : ∀ y, wY y ≤ W0)
    (hreq : req_max = 0 ∨ (∃ x, req_max ≤ wA x) ∨ (∃ y, req_max ≤ wY y))
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (hopp : ∀ (x : Fin s) (y : Fin big), wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big), H.Adj (Sum.inl x) (Sum.inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (SA : Finset (Fin s)) (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (hsame1 : ∀ y1 ∈ S1, ∀ y2 ∈ S1, y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0)
    (hfullS : fullS = true → ∀ x ∈ SA, ∀ y ∈ S2, H.Adj (Sum.inl x) (Sum.inr y))
    (DA : Finset (Fin s)) (DY : Finset (Fin big)) (hdrop2 : DA.card + DY.card = 2)
    (hchk : checkSwSplitTernaryLe s big SA.card S1.card S2.card delta W0 req_max fullS env stA stY oa oj_cap stA_in st1 st2 cap = true) :
    (∑ x ∈ Finset.univ \ DA, costA x) + (∑ y ∈ Finset.univ \ DY, costY y) ≤ cap := by
  have hneA : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩
  have hneY : (Finset.univ : Finset (Fin big)).Nonempty := ⟨⟨0, hbig_pos⟩, Finset.mem_univ _⟩
  obtain ⟨x0, _, hx0⟩ := Finset.exists_max_image Finset.univ wA hneA
  obtain ⟨y0, _, hy0⟩ := Finset.exists_max_image Finset.univ wY hneY
  have hreqM : req_max ≤ max (wA x0) (wY y0) := by
    rcases hreq with rfl | ⟨x, hx⟩ | ⟨y, hy⟩
    · omega
    · exact le_trans hx (le_trans (hx0 x (Finset.mem_univ _)) (le_max_left _ _))
    · exact le_trans hy (le_trans (hy0 y (Finset.mem_univ _)) (le_max_right _ _))
  have hopp0 := hopp x0 y0
  let MSA := if hne : SA.Nonempty then wA (Classical.choose (Finset.exists_max_image SA wA hne)) else 0
  let M1 := if hne : S1.Nonempty then wY (Classical.choose (Finset.exists_max_image S1 wY hne)) else 0
  let M2 := if hne : S2.Nonempty then wY (Classical.choose (Finset.exists_max_image S2 wY hne)) else 0
  have hMSA_le : MSA ≤ wA x0 := by
    dsimp only [MSA]; split_ifs
    · exact hx0 _ (Finset.mem_univ _)
    · omega
  have hM1_le : M1 ≤ wY y0 := by
    dsimp only [M1]; split_ifs
    · exact hy0 _ (Finset.mem_univ _)
    · omega
  have hM2_le : M2 ≤ M1 := by
    dsimp only [M2, M1]; split_ifs with h2 h1
    · exact (Classical.choose_spec (Finset.exists_max_image S1 wY h1)).2 _ (hS21 (Classical.choose_spec (Finset.exists_max_image S2 wY h2)).1)
    · exact False.elim (h1 (h2.mono hS21))
    · omega
    · omega
  have hsumA := sum_sideA_le_sideABound hdegB env stA stA_in hcostA hmono hwA hsameA SA hsameSA x0 (fun x => hx0 x (Finset.mem_univ _))
    y0 (oj_cap.getD (wY y0) W0) (fun x hadj => (hoj x y0 hadj).2) DA
  have hsumY := sum_sideY_le_sideYBoundTernary hdegA env stY st1 st2 hcostY hmono hwY hsameY S1 S2 hS21 hsame1 hsame2
    y0 (fun y => hy0 y (Finset.mem_univ _)) x0 (oj_cap.getD (wA x0) W0) (fun y hadj => (hoj x0 y hadj).1) DY
  have hDA_le : DA.card ≤ min 2 s := le_min (by omega) ((Finset.card_le_univ DA).trans (by simp))
  have hDY_le : DY.card ≤ big := (Finset.card_le_univ DY).trans (by simp)
  have hDY_eq : 2 - DA.card = DY.card := by omega
  unfold checkSwSplitTernaryLe at hchk
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk (wA x0) (List.mem_range.mpr (by have := hwA x0; omega)))
    (wY y0) (List.mem_range.mpr (by have := hwY y0; omega))
  rw [if_pos ⟨hreqM, hopp0.1, hopp0.2⟩] at h1
  have h2 := List.all_eq_true.mp h1 DA.card (List.mem_range.mpr (by omega))
  rw [if_pos (by omega)] at h2
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h2 MSA (List.mem_range.mpr (by omega)))
    M1 (List.mem_range.mpr (by omega))) M2 (List.mem_range.mpr (by omega))
  have hcond : (!fullS || SA.card = 0 || S2.card = 0 || (M2 ≤ oj_cap.getD MSA W0 ∧ MSA ≤ oj_cap.getD M2 W0)) = true := by
    by_cases hnf : (!fullS || SA.card = 0 || S2.card = 0) = true
    · rw [hnf]; rfl
    · have hfull_t : fullS = true := by cases fullS <;> simp at hnf ⊢
      simp only [hfull_t, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, not_or] at hnf
      have hSA_pos : 0 < SA.card := by omega
      have hS2_pos : 0 < S2.card := by omega
      have hSAne : SA.Nonempty := Finset.card_pos.mp hSA_pos
      have hS2ne : S2.Nonempty := Finset.card_pos.mp hS2_pos
      have hfull_oj : M2 ≤ oj_cap.getD MSA W0 ∧ MSA ≤ oj_cap.getD M2 W0 := by
        let xs0 := Classical.choose (Finset.exists_max_image SA wA hSAne)
        let ys2 := Classical.choose (Finset.exists_max_image S2 wY hS2ne)
        have hxs0 := (Classical.choose_spec (Finset.exists_max_image SA wA hSAne)).1
        have hys2 := (Classical.choose_spec (Finset.exists_max_image S2 wY hS2ne)).1
        have hadj := hfullS hfull_t xs0 hxs0 ys2 hys2
        simpa [MSA, M2, dif_pos hSAne, dif_pos hS2ne, xs0, ys2] using hoj xs0 ys2 hadj
      rw [Bool.or_eq_true]; exact Or.inr (decide_eq_true hfull_oj)
  rw [if_pos hcond, decide_eq_true_eq, hDY_eq] at h3
  exact (Nat.add_le_add hsumA hsumY).trans h3
private def zhMaxSGo (aS t b2 r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi + 1) / 2
      if zhCheckOk aS t b2 mid r then zhMaxSGo aS t b2 r fuel mid hi
      else zhMaxSGo aS t b2 r fuel lo (mid - 1)
private def zhMaxS (aS t b2 s1 r : ℕ) : ℕ :=
  if zhCheckOk aS t b2 s1 r then s1
  else zhMaxSGo aS t b2 r 7 0 s1
/-- Fast breakpoint checker for a single `S`-block (`S2 ⊆ S1`, `|S2_A| = aS`, `|S2_B| = b2`, `|S1_B| = b1`, min deg `t`). -/
private def checkSBlockFast (s big aS t b1 b2 ep e_up delta W0 D c_num u_min req_max : ℕ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap stA_in st1 stY_base : List ℕ) (zh_tbls : List (List ℕ)) : Bool :=
  let n_eff := s + big - 2
  let rhs := n_eff * c_num
  let e_min := max (aS * t) (b2 * t)
  let e_max := min (aS * b2) e_up
  if e_max < e_min || D * (e_max + ep) ≤ n_eff * u_min then true
  else
    let fullS := (t == aS)
    let stA_u := if fullS && aS ≥ 2 then listMin stA_in (zh_tbls.getD (aS - 1) stA_in) else stA_in
    let k_q1 :=
      if fullS && b2 ≥ aS + 1 then aS
      else if aS ≥ 6 && t + 1 ≥ aS && b2 ≥ 2 * aS - 1 then aS - 1
      else 0
    let okInterval (lo_e hi_e kk : ℕ) : Bool :=
      if hi_e < lo_e || D * (hi_e + ep) ≤ n_eff * u_min then true
      else
        let st2 := if kk ≥ 1 then listMin stY_base (zh_tbls.getD kk stY_base) else stY_base
        if checkSwDualTernaryLe s big aS b1 b2 delta W0 req_max fullS env1 B1 env2 B2 stA stY oa oj_cap stA_u st1 st2 (D * (hi_e + ep)) rhs then true
        else
          let s_hi := aS * b2 - lo_e
          if s_hi < b2 && b2 - s_hi ≥ 2 then
            let bf := b2 - s_hi
            let kf := min aS (bf - 1)
            let stf := listMin stY_base (zh_tbls.getD kf stY_base)
            let stAf := if aS ≥ 2 && bf ≥ aS - 1 then listMin stA_u (zh_tbls.getD (aS - 1) stA_u) else stA_u
            checkSwDualTernaryLe s big aS b1 bf delta W0 req_max true env1 B1 env2 B2 stA stY oa oj_cap stAf st1 stf (D * (hi_e + ep)) rhs
          else false
    let go (r : ℕ) (cur_hi : ℕ) : ℕ × Bool :=
      if cur_hi < e_min || D * (cur_hi + ep) ≤ n_eff * u_min then (0, true)
      else if aS - r ≤ k_q1 then (cur_hi, true)
      else
        let s1 := aS * b2 - e_min
        let S_max := zhMaxS aS t b2 s1 r
        if b2 ≥ 2 && t ≥ 2 && zhCheckOk aS t b2 S_max r then
          let lo_e := max e_min (aS * b2 - S_max)
          if cur_hi < lo_e then (cur_hi, true)
          else if okInterval lo_e cur_hi (aS - r) then
            (if lo_e = 0 then 0 else lo_e - 1, true)
          else (cur_hi, false)
        else (cur_hi, true)
    let (h1, ok0) := go 0 e_max
    if !ok0 then false
    else
      let (h2, ok1) := go 1 h1
      if !ok1 then false
      else
        let (h3, ok2) := go 2 h2
        if !ok2 then false
        else
          if okInterval e_min h3 k_q1 then true
          else
            let s_cut := b2 / 3
            if s_cut < b2 && aS * b2 ≥ s_cut then
              let lo_fd := max e_min (aS * b2 - s_cut)
              okInterval lo_fd h3 k_q1 && okInterval e_min (if lo_fd = 0 then 0 else lo_fd - 1) k_q1
            else false
/-- Witness-driven 2-layer Case-I checker for a single `(s, big)` pair.
`wit = (t1, sub)` where `t1 = 0` means direct kill; `t1 ≥ delta` peels at `t1`, and for each `(a1, b1)`
looks up `t2 := (sub.find? (fun p => p.1 == a1 && p.2.1 == b1)).map (·.2.2) |>.getD 0`. -/
private def checkCase1PairWit (s big delta W0 D c_num u_min req_max : ℕ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap : List ℕ) (zh_tbls : List (List ℕ))
    (st2cA st2cY : ℕ → ℕ → List ℕ)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ)) : Bool :=
  let n_eff := s + big - 2
  let rhs := n_eff * c_num
  if D * (s * big) ≤ n_eff * u_min then true
  else if checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * (s * big)) rhs then true
  else if t1 < delta || s < t1 then false
  else
    let emp1_ok := (t1 == delta) ||
      (let ed1 := eDegen s big t1
       decide (D * ed1 ≤ n_eff * u_min) ||
       checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * ed1) rhs)
      if !emp1_ok then false
      else
        let aLo1 := if t1 = delta then s else t1
        let bLo1 := if t1 = delta then big else t1
        (List.range (s + 1 - aLo1)).all fun ia1 =>
          let a1 := aLo1 + ia1
          (List.range (big + 1 - bLo1)).all fun ib1 =>
            let b1 := bLo1 + ib1
            let ep1 := (t1 - 1) * (s + big - a1 - b1)
            let stA1 := if 2 * t1 ≥ a1 + 2 && t1 ≥ 2 then listMin stA (st2cA a1 t1) else stA
            let stY1_2c := if 2 * t1 ≥ a1 + 2 && t1 ≥ 2 then listMin stY (st2cY a1 t1) else stY
            let t2 := match sub.find? (fun p => p.1 == a1 && p.2.1 == b1) with
              | some p => p.2.2
              | none => 0
            if t2 = 0 then
              checkSBlockFast s big a1 t1 b1 b1 ep1 (a1 * b1) delta W0 D c_num u_min req_max
                env1 B1 env2 B2 stA stY oa oj_cap stA1 stY1_2c stY1_2c zh_tbls
            else if t2 ≤ t1 || a1 < t2 then false
            else
              let k1_q1 :=
                if t1 == a1 && b1 ≥ a1 + 1 then a1
                else if a1 ≥ 6 && t1 + 1 ≥ a1 && b1 ≥ 2 * a1 - 1 then a1 - 1
                else 0
              let stY1 := if k1_q1 ≥ 1 then listMin stY1_2c (zh_tbls.getD k1_q1 stY1_2c) else stY1_2c
              let ed2 := eDegen a1 b1 t2
              let emp2_ok := checkSBlockFast s big a1 t1 b1 b1 ep1 ed2 delta W0 D c_num u_min req_max
                env1 B1 env2 B2 stA stY oa oj_cap stA1 stY1 stY1 zh_tbls
              emp2_ok &&
              (List.range (a1 + 1 - t2)).all fun ia2 =>
                let a2 := t2 + ia2
                (List.range (b1 + 1 - t2)).all fun ib2 =>
                  let b2 := t2 + ib2
                  let ep2 := ep1 + (t2 - 1) * (a1 + b1 - a2 - b2)
                  let stA2 := if 2 * t2 ≥ a2 + 2 && t2 ≥ 2 then listMin stA1 (st2cA a2 t2) else stA1
                  let stY2 := if 2 * t2 ≥ a2 + 2 && t2 ≥ 2 then listMin stY1 (st2cY a2 t2) else stY1
                  checkSBlockFast s big a2 t2 b1 b2 ep2 (a2 * b2) delta W0 D c_num u_min req_max
                    env1 B1 env2 B2 stA stY oa oj_cap stA2 stY1 stY2 zh_tbls
private lemma listMin_getD_le (a b : List ℕ) (i : ℕ) (ha : i < a.length) (hb : i < b.length) :
    (listMin a b).getD i 0 = min (a.getD i 0) (b.getD i 0) := by
  unfold listMin
  have hlt : i < min a.length b.length := lt_min ha hb
  have hlen : i < ((List.range (min a.length b.length)).map fun j => min (a.getD j 0) (b.getD j 0)).length := by
    simp [hlt]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_range]
private lemma listMin_length (a b : List ℕ) : (listMin a b).length = min a.length b.length := by
  unfold listMin; simp
/-- Extract bipartite subgraph on `SA × SB` from `H : Fin s ⊕ Fin big` and lift paths back to `H`. -/
private lemma extract_pair_sub {s big : ℕ} (H : SimpleGraph (Fin s ⊕ Fin big))
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (SA : Finset (Fin s)) (SB : Finset (Fin big)) :
    ∃ (HS : SimpleGraph (Fin SA.card ⊕ Fin SB.card))
      (eA : Fin SA.card ≃ {x : Fin s // x ∈ SA})
      (eB : Fin SB.card ≃ {y : Fin big // y ∈ SB}),
      (∀ u v, HS.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      (∀ (x : Fin SA.card) (y : Fin SB.card), HS.Adj (Sum.inl x) (Sum.inr y) ↔ H.Adj (Sum.inl (eA x).1) (Sum.inr (eB y).1)) ∧
      ((Finset.univ.filter fun p : Fin SA.card × Fin SB.card => HS.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
        ((SA ×ˢ SB).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card) ∧
      (∀ x : Fin SA.card, (Finset.univ.filter fun y : Fin SB.card => HS.Adj (Sum.inl x) (Sum.inr y)).card =
        (SB.filter fun y => H.Adj (Sum.inl (eA x).1) (Sum.inr y)).card) ∧
      (∀ y : Fin SB.card, (Finset.univ.filter fun x : Fin SA.card => HS.Adj (Sum.inl x) (Sum.inr y)).card =
        (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr (eB y).1)).card) ∧
      (∀ (x1 x2 : Fin SA.card) (P : HS.Walk (Sum.inl x1) (Sum.inl x2)), P.IsPath →
        ∃ Q : H.Walk (Sum.inl (eA x1).1) (Sum.inl (eA x2).1), Q.IsPath ∧ Q.length = P.length) ∧
      (∀ (y1 y2 : Fin SB.card) (P : HS.Walk (Sum.inr y1) (Sum.inr y2)), P.IsPath →
        ∃ Q : H.Walk (Sum.inr (eB y1).1) (Sum.inr (eB y2).1), Q.IsPath ∧ Q.length = P.length) := by
  let eA : Fin SA.card ≃ {x : Fin s // x ∈ SA} := SA.equivFin.symm
  let eB : Fin SB.card ≃ {y : Fin big // y ∈ SB} := SB.equivFin.symm
  let liftV : Fin SA.card ⊕ Fin SB.card → Fin s ⊕ Fin big := fun v => match v with
    | Sum.inl x => Sum.inl (eA x).1
    | Sum.inr y => Sum.inr (eB y).1
  have hlift_inj : Function.Injective liftV := by
    intro u v h; cases u <;> cases v <;> simp [liftV] at h
    · exact congrArg Sum.inl h
    · exact congrArg Sum.inr h
  let HS : SimpleGraph (Fin SA.card ⊕ Fin SB.card) :=
    { Adj := fun u v => H.Adj (liftV u) (liftV v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  let hom : HS →g H := { toFun := liftV, map_rel' := fun h => h }
  refine ⟨HS, eA, eB, ?_, fun _ _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h; have := hHb (liftV u) (liftV v) h; cases u <;> cases v <;> exact this
  · refine Finset.card_bij (fun p _ => ((eA p.1).1, (eB p.2).1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
      exact ⟨⟨(eA p.1).2, (eB p.2).2⟩, hp⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst h))) (eB.injective (Subtype.ext (congrArg Prod.snd h)))
    · intro q hq; rw [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨(eA.symm ⟨q.1, hq.1.1⟩, eB.symm ⟨q.2, hq.1.2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change H.Adj (Sum.inl (eA (eA.symm _)).1) (Sum.inr (eB (eB.symm _)).1)
        rw [eA.apply_symm_apply, eB.apply_symm_apply]; exact hq.2
      · exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _)) (congrArg Subtype.val (eB.apply_symm_apply _))
  · intro x
    refine Finset.card_bij (fun y _ => (eB y).1) ?_ ?_ ?_
    · intro y hy; rw [Finset.mem_filter] at hy ⊢; exact ⟨(eB y).2, hy.2⟩
    · intro y1 _ y2 _ h; exact eB.injective (Subtype.ext h)
    · intro y hy; rw [Finset.mem_filter] at hy
      refine ⟨eB.symm ⟨y, hy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Subtype.val (eB.apply_symm_apply _)⟩
      change H.Adj (Sum.inl (eA x).1) (Sum.inr (eB (eB.symm _)).1); rw [eB.apply_symm_apply]; exact hy.2
  · intro y
    refine Finset.card_bij (fun x _ => (eA x).1) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨(eA x).2, hx.2⟩
    · intro x1 _ x2 _ h; exact eA.injective (Subtype.ext h)
    · intro x hx; rw [Finset.mem_filter] at hx
      refine ⟨eA.symm ⟨x, hx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Subtype.val (eA.apply_symm_apply _)⟩
      change H.Adj (Sum.inl (eA (eA.symm _)).1) (Sum.inr (eB y).1); rw [eA.apply_symm_apply]; exact hx.2
  · intro x1 x2 P hP; exact ⟨P.map hom, hP.map hlift_inj, SimpleGraph.Walk.length_map hom P⟩
  · intro y1 y2 P hP; exact ⟨P.map hom, hP.map hlift_inj, SimpleGraph.Walk.length_map hom P⟩
/-- Soundness of `swDualTernary`: proves contradiction if `D * eH + swDualTernary ≤ rhs`. -/
private lemma dual_kill {s big delta W0 D c_num req_max : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wA : Fin s → ℕ} {wY : Fin big → ℕ}
    {cost1A cost2A : Fin s → ℕ} {cost1Y cost2Y : Fin big → ℕ}
    (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap stA_in st1 st2 : List ℕ) (fullS : Bool)
    (hc1A : ∀ x, cost1A x ≤ env1.getD (wA x) 0) (hc1Y : ∀ y, cost1Y y ≤ env1.getD (wY y) 0)
    (hmono1 : ∀ i j, i ≤ j → j ≤ W0 → env1.getD i 0 ≤ env1.getD j 0)
    (hc2A : ∀ x, cost2A x ≤ env2.getD (wA x) 0) (hc2Y : ∀ y, cost2Y y ≤ env2.getD (wY y) 0)
    (hmono2 : ∀ i j, i ≤ j → j ≤ W0 → env2.getD i 0 ≤ env2.getD j 0)
    (hwA : ∀ x, wA x ≤ W0) (hwY : ∀ y, wY y ≤ W0)
    (hreq : req_max = 0 ∨ (∃ x, req_max ≤ wA x) ∨ (∃ y, req_max ≤ wY y))
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (hopp : ∀ (x : Fin s) (y : Fin big), wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big), H.Adj (Sum.inl x) (Sum.inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (SA : Finset (Fin s)) (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (hsame1 : ∀ y1 ∈ S1, ∀ y2 ∈ S1, y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0)
    (hfullS : fullS = true → ∀ x ∈ SA, ∀ y ∈ S2, H.Adj (Sum.inl x) (Sum.inr y))
    (DA : Finset (Fin s)) (DY : Finset (Fin big)) (hdrop2 : DA.card + DY.card = 2)
    (e_up : ℕ) (he_le : bipEdgesIn H Finset.univ ≤ e_up)
    (hrhs1 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ + (∑ x ∈ Finset.univ \ DA, cost1A x) + (∑ y ∈ Finset.univ \ DY, cost1Y y) + B1)
    (hrhs2 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ + (∑ x ∈ Finset.univ \ DA, cost2A x) + (∑ y ∈ Finset.univ \ DY, cost2Y y) + B2)
    (hkill : checkSwDualTernaryLe s big SA.card S1.card S2.card delta W0 req_max fullS env1 B1 env2 B2 stA stY oa oj_cap stA_in st1 st2 (D * e_up) ((s + big - 2) * c_num) = true) :
    False := by
  have heD : D * bipEdgesIn H Finset.univ ≤ D * e_up := Nat.mul_le_mul_left D he_le
  unfold checkSwDualTernaryLe at hkill
  by_cases hlt : (s + big - 2) * c_num < D * e_up
  · rw [if_pos hlt] at hkill; cases hkill
  · rw [if_neg hlt, Bool.or_eq_true] at hkill
    rcases hkill with h1 | h2
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hs := sum_cost_le_of_checkSwSplitTernary hs_pos hbig_pos hdegA hdegB env1 stA stY oa oj_cap stA_in st1 st2 fullS
        hc1A hc1Y hmono1 hwA hwY hreq hsameA hsameY hopp hoj SA S1 S2 hS21 hsameSA hsame1 hsame2 hfullS DA DY hdrop2 h1.2
      omega
    · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
      have hs := sum_cost_le_of_checkSwSplitTernary hs_pos hbig_pos hdegA hdegB env2 stA stY oa oj_cap stA_in st1 st2 fullS
        hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj SA S1 S2 hS21 hsameSA hsame1 hsame2 hfullS DA DY hdrop2 h2.2
      omega
/-- Soundness of `checkSBlockFast`! -/
private lemma close_sblock_fast {s big t ep e_up delta W0 D c_num u_min req_max : ℕ}
    (htz : TradeoffAndZipperEngines)
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {wA : Fin s → ℕ} {wY : Fin big → ℕ}
    {cost1A cost2A : Fin s → ℕ} {cost1Y cost2Y : Fin big → ℕ}
    (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap stA_in st1 stY_base : List ℕ) (zh_tbls : List (List ℕ))
    (hc1A : ∀ x, cost1A x ≤ env1.getD (wA x) 0) (hc1Y : ∀ y, cost1Y y ≤ env1.getD (wY y) 0)
    (hmono1 : ∀ i j, i ≤ j → j ≤ W0 → env1.getD i 0 ≤ env1.getD j 0)
    (hc2A : ∀ x, cost2A x ≤ env2.getD (wA x) 0) (hc2Y : ∀ y, cost2Y y ≤ env2.getD (wY y) 0)
    (hmono2 : ∀ i j, i ≤ j → j ≤ W0 → env2.getD i 0 ≤ env2.getD j 0)
    (hwA : ∀ x, wA x ≤ W0) (hwY : ∀ y, wY y ≤ W0)
    (hreq : req_max = 0 ∨ (∃ x, req_max ≤ wA x) ∨ (∃ y, req_max ≤ wY y))
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (hopp : ∀ (x : Fin s) (y : Fin big), wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big), H.Adj (Sum.inl x) (Sum.inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (SA : Finset (Fin s)) (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (hsame1 : ∀ y1 ∈ S1, ∀ y2 ∈ S1, y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2_base : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ stY_base.getD (wY y1) 0)
    (hstAin_len : W0 < stA_in.length) (hstYb_len : W0 < stY_base.length)
    (hzh_tbl_len : ∀ kk, 1 ≤ kk → kk ≤ s → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_A : ∀ (kk : ℕ) (x1 x2 : Fin s), x1 ≠ x2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (Sum.inl x1) (Sum.inl x2), P.IsPath ∧ P.length = 2 * j) →
      wA x2 ≤ (zh_tbls.getD kk []).getD (wA x1) 0)
    (hzh_Y : ∀ (kk : ℕ) (y1 y2 : Fin big), y1 ≠ y2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * j) →
      wY y2 ≤ (zh_tbls.getD kk []).getD (wY y1) 0)
    (ht1 : 1 ≤ t)
    (ht_degA : ∀ x ∈ SA, t ≤ (S2.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (ht_degB : ∀ y ∈ S2, t ≤ (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (he_bound : bipEdgesIn H Finset.univ ≤ ((SA ×ˢ S2).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ep)
    (he_up : ((SA ×ˢ S2).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ e_up)
    (DA : Finset (Fin s)) (DY : Finset (Fin big)) (hdrop2 : DA.card + DY.card = 2)
    (humin_lt : (s + big - 2) * u_min < D * bipEdgesIn H Finset.univ)
    (hrhs1 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ + (∑ x ∈ Finset.univ \ DA, cost1A x) + (∑ y ∈ Finset.univ \ DY, cost1Y y) + B1)
    (hrhs2 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ + (∑ x ∈ Finset.univ \ DA, cost2A x) + (∑ y ∈ Finset.univ \ DY, cost2Y y) + B2)
    (hchk : checkSBlockFast s big SA.card t S1.card S2.card ep e_up delta W0 D c_num u_min req_max
      env1 B1 env2 B2 stA stY oa oj_cap stA_in st1 stY_base zh_tbls = true) :
    False := by
  let aS := SA.card
  let b1 := S1.card
  let b2 := S2.card
  let eS := ((SA ×ˢ S2).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card
  have haS_le_s : aS ≤ s := (Finset.card_le_univ SA).trans (by simp)
  have heS_geA : aS * t ≤ eS := by
    have h1 : eS = ∑ x ∈ SA, (S2.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card := by
      dsimp only [eS]; rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ S2).symm
    rw [h1]; calc aS * t = ∑ _ ∈ SA, t := by simp [aS]
      _ ≤ ∑ x ∈ SA, (S2.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card := Finset.sum_le_sum ht_degA
  have heS_geB : b2 * t ≤ eS := by
    have h1 : eS = ∑ y ∈ S2, (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card := by
      dsimp only [eS]; rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y _ => (Finset.card_filter _ SA).symm
    rw [h1]; calc b2 * t = ∑ _ ∈ S2, t := by simp [b2]
      _ ≤ ∑ y ∈ S2, (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card := Finset.sum_le_sum ht_degB
  have heS_le_ab : eS ≤ aS * b2 := by
    calc eS ≤ (SA ×ˢ S2).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = aS * b2 := Finset.card_product SA S2
  have he_min_le : max (aS * t) (b2 * t) ≤ eS := max_le heS_geA heS_geB
  have he_le_max : eS ≤ min (aS * b2) e_up := le_min heS_le_ab he_up
  have hfull_adj : (t == aS) = true → ∀ x ∈ SA, ∀ y ∈ S2, H.Adj (Sum.inl x) (Sum.inr y) := by
    intro hf x hx y hy
    have hteq : t = aS := beq_iff_eq.mp hf
    have hd := ht_degB y hy; rw [hteq] at hd
    have hsub := Finset.filter_subset (fun x => H.Adj (Sum.inl x) (Sum.inr y)) SA
    have heq : SA.filter (fun x => H.Adj (Sum.inl x) (Sum.inr y)) = SA :=
      Finset.eq_of_subset_of_card_le hsub hd
    have hx' : x ∈ SA.filter (fun x => H.Adj (Sum.inl x) (Sum.inr y)) := heq.symm ▸ hx
    exact (Finset.mem_filter.mp hx').2
  have hzh_getD : ∀ (kk : ℕ) (fb : List ℕ), 1 ≤ kk → kk ≤ s → zh_tbls.getD kk fb = zh_tbls.getD kk [] := by
    intro kk fb hk1 hks
    have hlt := (hzh_tbl_len kk hk1 hks).2
    rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt]
  let fullS := (t == aS)
  let stA_u := if fullS && aS ≥ 2 then listMin stA_in (zh_tbls.getD (aS - 1) stA_in) else stA_in
  have hstAu_len : W0 < stA_u.length := by
    dsimp only [stA_u]; split_ifs with hc
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [listMin_length, hzh_getD (aS - 1) stA_in (by omega) (by omega)]
      exact lt_min hstAin_len (hzh_tbl_len (aS - 1) (by omega) (by omega)).1
    · exact hstAin_len
  have hsameSA_u : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_u.getD (wA x1) 0 := by
    intro x1 hx1 x2 hx2 hne; dsimp only [stA_u]; split_ifs with hc
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hcomp := hfull_adj hc.1
      have hteq : t = aS := beq_iff_eq.mp hc.1
      have hb2_ge : aS ≤ b2 := by
        have := ht_degA x1 hx1; have hle := Finset.card_le_card (Finset.filter_subset (fun y => H.Adj (Sum.inl x1) (Sum.inr y)) S2); omega
      rw [hzh_getD (aS - 1) stA_in (by omega) (by omega),
          listMin_getD_le _ _ (wA x1) (by have := hwA x1; omega)
            (by have := hwA x1; have := (hzh_tbl_len (aS - 1) (by omega) (by omega)).1; omega)]
      refine le_min (hsameSA x1 hx1 x2 hx2 hne) (hzh_A (aS - 1) x1 x2 hne (by omega) (by omega) fun j hj1 hj2 => ?_)
      exact complete_bip_paths_left SA S2 hcomp hx1 hx2 hne hj1 (by omega) (by omega)
    · exact hsameSA x1 hx1 x2 hx2 hne
  let k_q1 :=
    if fullS && b2 ≥ aS + 1 then aS
    else if aS ≥ 6 && t + 1 ≥ aS && b2 ≥ 2 * aS - 1 then aS - 1
    else 0
  have hk_q1_le : k_q1 ≤ s := by dsimp only [k_q1]; split_ifs <;> omega
  have hk_q1_paths : k_q1 = 0 ∨ (1 ≤ k_q1 ∧ ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 →
      ∀ j, 1 ≤ j → j ≤ k_q1 → ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * j) := by
    dsimp only [k_q1]; split_ifs with hc1 hc2
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc1
      by_cases ha0 : aS = 0
      · exact Or.inl ha0
      · right; refine ⟨by omega, fun y1 hy1 y2 hy2 hne j hj1 hj2 => ?_⟩
        exact complete_bip_paths_right SA S2 (hfull_adj hc1.1) hy1 hy2 hne hj1 hj2 (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      right; refine ⟨by omega, fun y1 hy1 y2 hy2 hne j hj1 hj2 => ?_⟩
      obtain ⟨HS, eA, eB, _, _, _, hdegHS_A, hdegHS_B, _, hliftY⟩ := extract_pair_sub H hHb SA S2
      let y1' := eB.symm ⟨y1, hy1⟩; let y2' := eB.symm ⟨y2, hy2⟩
      have hne' : y1' ≠ y2' := fun h => hne (congrArg Subtype.val (eB.symm.injective h))
      obtain ⟨P, hPp, hPl⟩ := zipper_q1 HS hc2.1.1 (by omega)
        (fun x => by rw [hdegHS_A x]; have := ht_degA (eA x).1 (eA x).2; omega)
        (fun y => by rw [hdegHS_B y]; have := ht_degB (eB y).1 (eB y).2; omega)
        hne' hj1 hj2
      obtain ⟨Q, hQp, hQl⟩ := hliftY y1' y2' P hPp
      have h1 : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1, hy1⟩)
      have h2 : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2, hy2⟩)
      exact ⟨Q.copy (congrArg Sum.inr h1) (congrArg Sum.inr h2), by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup, by rw [SimpleGraph.Walk.length_copy, hQl, hPl]⟩
    · exact Or.inl rfl
  let okInterval (lo_e hi_e kk : ℕ) : Bool :=
    if hi_e < lo_e || D * (hi_e + ep) ≤ (s + big - 2) * u_min then true
    else
      let st2 := if kk ≥ 1 then listMin stY_base (zh_tbls.getD kk stY_base) else stY_base
      if checkSwDualTernaryLe s big aS b1 b2 delta W0 req_max fullS env1 B1 env2 B2 stA stY oa oj_cap stA_u st1 st2 (D * (hi_e + ep)) ((s + big - 2) * c_num) then true
      else
        let s_hi := aS * b2 - lo_e
        if s_hi < b2 && b2 - s_hi ≥ 2 then
          let bf := b2 - s_hi
          let kf := min aS (bf - 1)
          let stf := listMin stY_base (zh_tbls.getD kf stY_base)
          let stAf := if aS ≥ 2 && bf ≥ aS - 1 then listMin stA_u (zh_tbls.getD (aS - 1) stA_u) else stA_u
          checkSwDualTernaryLe s big aS b1 bf delta W0 req_max true env1 B1 env2 B2 stA stY oa oj_cap stAf st1 stf (D * (hi_e + ep)) ((s + big - 2) * c_num)
        else false
  have hok_sound : ∀ lo_e hi_e kk : ℕ, lo_e ≤ eS → eS ≤ hi_e → kk ≤ s →
      (kk = 0 ∨ (1 ≤ kk ∧ ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 →
        ∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * j)) →
      okInterval lo_e hi_e kk = true → False := by
    intro lo_e hi_e kk hlo hhi hk_le hk_p hok
    dsimp only [okInterval] at hok
    by_cases htriv : (hi_e < lo_e || D * (hi_e + ep) ≤ (s + big - 2) * u_min) = true
    · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at htriv
      rcases htriv with h1 | h2
      · omega
      · have hle : D * bipEdgesIn H Finset.univ ≤ D * (hi_e + ep) := Nat.mul_le_mul_left D (by omega)
        omega
    · rw [if_neg (by simp [htriv])] at hok
      let st2 := if kk ≥ 1 then listMin stY_base (zh_tbls.getD kk stY_base) else stY_base
      have hsame2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0 := by
        intro y1 hy1 y2 hy2 hne; dsimp only [st2]; split_ifs with hk1
        · rcases hk_p with h0 | ⟨_, hp⟩
          · omega
          · rw [hzh_getD kk stY_base hk1 hk_le,
                listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                  (by have := hwY y1; have := (hzh_tbl_len kk hk1 hk_le).1; omega)]
            exact le_min (hsame2_base y1 hy1 y2 hy2 hne) (hzh_Y kk y1 y2 hne hk1 hk_le (hp y1 hy1 y2 hy2 hne))
        · exact hsame2_base y1 hy1 y2 hy2 hne
      by_cases hsw : checkSwDualTernaryLe s big aS b1 b2 delta W0 req_max fullS env1 B1 env2 B2 stA stY oa oj_cap stA_u st1 st2 (D * (hi_e + ep)) ((s + big - 2) * c_num) = true
      · exact dual_kill hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap stA_u st1 st2 fullS
          hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj SA S1 S2 hS21 hsameSA_u hsame1 hsame2
          hfull_adj DA DY hdrop2 (hi_e + ep) (by omega) hrhs1 hrhs2 hsw
      · rw [if_neg hsw] at hok
        by_cases hfd : (aS * b2 - lo_e < b2 && b2 - (aS * b2 - lo_e) ≥ 2) = true
        · rw [if_pos hfd] at hok
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hfd
          let B_full := S2.filter fun y => ∀ x ∈ SA, H.Adj (Sum.inl x) (Sum.inr y)
          have hBf_card : b2 - (aS * b2 - lo_e) ≤ B_full.card := by
            have hmiss_sum : (S2 \ B_full).card ≤ aS * b2 - eS := by
              have heq_e : eS + ∑ y ∈ S2, (SA.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y)).card = aS * b2 := by
                have h1 : eS = ∑ y ∈ S2, (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card := by
                  dsimp only [eS]; rw [Finset.card_filter, Finset.sum_product_right]
                  refine Finset.sum_congr rfl fun y _ => (Finset.card_filter _ SA).symm
                rw [h1, ← Finset.sum_add_distrib]
                have h2 : ∀ y ∈ S2, (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card +
                    (SA.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y)).card = aS := fun y _ =>
                  Finset.card_filter_add_card_filter_not (s := SA) _
                rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
              have hle : (S2 \ B_full).card ≤ ∑ y ∈ S2, (SA.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y)).card := by
                calc (S2 \ B_full).card = ∑ _ ∈ S2 \ B_full, 1 := by simp
                  _ ≤ ∑ y ∈ S2 \ B_full, (SA.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y)).card := by
                        refine Finset.sum_le_sum fun y hy => ?_
                        rw [Finset.mem_sdiff, Finset.mem_filter] at hy
                        have hnot : ¬ ∀ x ∈ SA, H.Adj (Sum.inl x) (Sum.inr y) := fun hall => hy.2 ⟨hy.1, hall⟩
                        push_neg at hnot; obtain ⟨x, hx, hna⟩ := hnot
                        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hna⟩⟩
                  _ ≤ ∑ y ∈ S2, (SA.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y)).card :=
                        Finset.sum_le_sum_of_subset Finset.sdiff_subset
              omega
            have hcs := Finset.card_sdiff_of_subset (Finset.filter_subset _ S2 : B_full ⊆ S2)
            have hBf_le : B_full.card ≤ S2.card := Finset.card_le_card (Finset.filter_subset _ S2)
            dsimp only [b2, B_full] at hmiss_sum hcs hBf_le ⊢; omega
          obtain ⟨B_sub, hBsub_f, hBsub_c⟩ := Finset.exists_subset_card_eq hBf_card
          have hBsub_S2 : B_sub ⊆ S2 := hBsub_f.trans (Finset.filter_subset _ S2)
          have hBsub_S1 : B_sub ⊆ S1 := hBsub_S2.trans hS21
          have hcomp_f : ∀ x ∈ SA, ∀ y ∈ B_sub, H.Adj (Sum.inl x) (Sum.inr y) := fun x hx y hy =>
            (Finset.mem_filter.mp (hBsub_f hy)).2 x hx
          let bf := b2 - (aS * b2 - lo_e)
          let kf := min aS (bf - 1)
          let stf := listMin stY_base (zh_tbls.getD kf stY_base)
          let stAf := if aS ≥ 2 && bf ≥ aS - 1 then listMin stA_u (zh_tbls.getD (aS - 1) stA_u) else stA_u
          have hsame_Bsub : ∀ y1 ∈ B_sub, ∀ y2 ∈ B_sub, y1 ≠ y2 → wY y2 ≤ stf.getD (wY y1) 0 := by
            intro y1 hy1 y2 hy2 hne; dsimp only [stf]
            by_cases ha0 : aS = 0
            · have hkf0 : kf = 0 := by dsimp only [kf]; omega
              exfalso
              obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < B_sub.card)
              have h1 := ht_degB y0 (hBsub_S2 hy0)
              have h2 : (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr y0)).card ≤ aS := Finset.card_le_card (Finset.filter_subset _ _)
              have hS_e : aS * b2 = 0 := by rw [ha0, zero_mul]
              omega
            · have hkf1 : 1 ≤ kf := by dsimp only [kf, bf]; omega
              have hkf_le : kf ≤ s := by dsimp only [kf]; omega
              rw [hzh_getD kf stY_base hkf1 hkf_le,
                  listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                    (by have := hwY y1; have := (hzh_tbl_len kf hkf1 hkf_le).1; omega)]
              refine le_min (hsame2_base y1 (hBsub_S2 hy1) y2 (hBsub_S2 hy2) hne)
                (hzh_Y kf y1 y2 hne hkf1 hkf_le fun j hj1 hj2 => ?_)
              exact complete_bip_paths_right SA B_sub hcomp_f hy1 hy2 hne hj1 (by dsimp only [kf] at hj2; omega) (by dsimp only [kf, bf] at hj2; omega)
          have hsame_SAf : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stAf.getD (wA x1) 0 := by
            intro x1 hx1 x2 hx2 hne; dsimp only [stAf]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [hzh_getD (aS - 1) stA_u (by omega) (by omega),
                  listMin_getD_le _ _ (wA x1) (by have := hwA x1; omega)
                    (by have := hwA x1; have := (hzh_tbl_len (aS - 1) (by omega) (by omega)).1; omega)]
              refine le_min (hsameSA_u x1 hx1 x2 hx2 hne) (hzh_A (aS - 1) x1 x2 hne (by omega) (by omega) fun j hj1 hj2 => ?_)
              exact complete_bip_paths_left SA B_sub hcomp_f hx1 hx2 hne hj1 hj2 (by omega)
            · exact hsameSA_u x1 hx1 x2 hx2 hne
          have hok' : checkSwDualTernaryLe s big SA.card S1.card B_sub.card delta W0 req_max true env1 B1 env2 B2 stA stY oa oj_cap stAf st1 stf (D * (hi_e + ep)) ((s + big - 2) * c_num) = true := by
            rw [hBsub_c]; exact hok
          exact dual_kill hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap stAf st1 stf true
            hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj SA S1 B_sub hBsub_S1 hsame_SAf hsame1 hsame_Bsub
            (fun _ => hcomp_f) DA DY hdrop2 (hi_e + ep) (by omega) hrhs1 hrhs2 hok'
        · rw [if_neg (by simp [hfd])] at hok; cases hok
  unfold checkSBlockFast at hchk
  change (if min (aS * b2) e_up < max (aS * t) (b2 * t) || D * (min (aS * b2) e_up + ep) ≤ (s + big - 2) * u_min then true else _) = true at hchk
  by_cases htriv0 : (min (aS * b2) e_up < max (aS * t) (b2 * t) || D * (min (aS * b2) e_up + ep) ≤ (s + big - 2) * u_min) = true
  · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at htriv0
    rcases htriv0 with h1 | h2
    · omega
    · have hle : D * bipEdgesIn H Finset.univ ≤ D * (min (aS * b2) e_up + ep) := Nat.mul_le_mul_left D (by omega)
      omega
  · rw [if_neg htriv0] at hchk
    let go (r : ℕ) (cur_hi : ℕ) : ℕ × Bool :=
      if cur_hi < max (aS * t) (b2 * t) || D * (cur_hi + ep) ≤ (s + big - 2) * u_min then (0, true)
      else if aS - r ≤ k_q1 then (cur_hi, true)
      else
        let s1 := aS * b2 - max (aS * t) (b2 * t)
        let S_max := zhMaxS aS t b2 s1 r
        if b2 ≥ 2 && t ≥ 2 && zhCheckOk aS t b2 S_max r then
          let lo_e := max (max (aS * t) (b2 * t)) (aS * b2 - S_max)
          if cur_hi < lo_e then (cur_hi, true)
          else if okInterval lo_e cur_hi (aS - r) then
            (if lo_e = 0 then 0 else lo_e - 1, true)
          else (cur_hi, false)
        else (cur_hi, true)
    have hgo_sound : ∀ r cur_hi : ℕ, eS ≤ cur_hi → (go r cur_hi).2 = true → eS ≤ (go r cur_hi).1 := by
      intro r cur_hi hhi hok_g
      dsimp only [go] at hok_g ⊢
      by_cases ht1 : (cur_hi < max (aS * t) (b2 * t) || D * (cur_hi + ep) ≤ (s + big - 2) * u_min) = true
      · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ht1
        rcases ht1 with h1 | h2
        · omega
        · exfalso; have hle : D * bipEdgesIn H Finset.univ ≤ D * (cur_hi + ep) := Nat.mul_le_mul_left D (by omega); omega
      · rw [if_neg ht1] at hok_g ⊢
        by_cases hkq : aS - r ≤ k_q1
        · rw [if_pos hkq]; exact hhi
        · rw [if_neg hkq] at hok_g ⊢
          let s1 := aS * b2 - max (aS * t) (b2 * t)
          let S_max := zhMaxS aS t b2 s1 r
          by_cases hzh : (b2 ≥ 2 && t ≥ 2 && zhCheckOk aS t b2 S_max r) = true
          · rw [if_pos hzh] at hok_g ⊢
            let lo_e := max (max (aS * t) (b2 * t)) (aS * b2 - S_max)
            by_cases hlt : cur_hi < lo_e
            · rw [if_pos hlt]; exact hhi
            · rw [if_neg hlt] at hok_g ⊢
              by_cases hoki : okInterval lo_e cur_hi (aS - r) = true
              · rw [if_pos hoki]; dsimp only
                by_cases hge_lo : lo_e ≤ eS
                · exfalso
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hzh
                  refine hok_sound lo_e cur_hi (aS - r) hge_lo hhi (by omega) ?_ hoki
                  right; refine ⟨by omega, fun y1 hy1 y2 hy2 hne j hj1 hj2 => ?_⟩
                  obtain ⟨HS, eA, eB, hHSb, _, hHSe, hdegHS_A, hdegHS_B, _, hliftY⟩ := extract_pair_sub H hHb SA S2
                  let y1' := eB.symm ⟨y1, hy1⟩; let y2' := eB.symm ⟨y2, hy2⟩
                  have hne' : y1' ≠ y2' := fun h => hne (congrArg Subtype.val (eB.symm.injective h))
                  have hS_bound : aS * b2 ≤ (Finset.univ.filter fun p : Fin aS × Fin b2 => HS.Adj (Sum.inl p.1) (Sum.inr p.2)).card + S_max := by
                    rw [hHSe]; change aS * b2 ≤ eS + S_max; omega
                  obtain ⟨P, hPp, hPl⟩ := htz.2.2 aS b2 t S_max r hzh.2 HS hHSb
                    (fun x => by rw [hdegHS_A x]; exact ht_degA (eA x).1 (eA x).2)
                    (fun y => by rw [hdegHS_B y]; exact ht_degB (eB y).1 (eB y).2)
                    hS_bound y1' y2' hne' j hj1 hj2
                  obtain ⟨Q, hQp, hQl⟩ := hliftY y1' y2' P hPp
                  have h1 : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1, hy1⟩)
                  have h2 : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2, hy2⟩)
                  exact ⟨Q.copy (congrArg Sum.inr h1) (congrArg Sum.inr h2), by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup, by rw [SimpleGraph.Walk.length_copy, hQl, hPl]⟩
                · dsimp only [lo_e, S_max, s1] at hge_lo ⊢; split_ifs <;> omega
              · rw [if_neg hoki] at hok_g; cases hok_g
          · rw [if_neg hzh]; exact hhi
    change (let p1 := go 0 (min (aS * b2) e_up); if !p1.2 then false else
            let p2 := go 1 p1.1; if !p2.2 then false else
            let p3 := go 2 p2.1; if !p3.2 then false else
            if okInterval (max (aS * t) (b2 * t)) p3.1 k_q1 then true
            else let s_cut := b2 / 3;
              if s_cut < b2 && aS * b2 ≥ s_cut then
                let lo_fd := max (max (aS * t) (b2 * t)) (aS * b2 - s_cut)
                okInterval lo_fd p3.1 k_q1 && okInterval (max (aS * t) (b2 * t)) (if lo_fd = 0 then 0 else lo_fd - 1) k_q1
              else false) = true at hchk
    dsimp only at hchk
    have hok0 : (go 0 (min (aS * b2) e_up)).2 = true := by cases h : (go 0 (min (aS * b2) e_up)).2 <;> simp [h] at hchk ⊢
    have he1 : eS ≤ (go 0 (min (aS * b2) e_up)).1 := hgo_sound 0 _ he_le_max hok0
    simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hok1 : (go 1 (go 0 (min (aS * b2) e_up)).1).2 = true := by cases h : (go 1 _).2 <;> simp [h] at hchk ⊢
    have he2 : eS ≤ (go 1 (go 0 (min (aS * b2) e_up)).1).1 := hgo_sound 1 _ he1 hok1
    simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hok2 : (go 2 (go 1 (go 0 (min (aS * b2) e_up)).1).1).2 = true := by cases h : (go 2 _).2 <;> simp [h] at hchk ⊢
    have he3 : eS ≤ (go 2 (go 1 (go 0 (min (aS * b2) e_up)).1).1).1 := hgo_sound 2 _ he2 hok2
    simp only [hok2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    let h3 := (go 2 (go 1 (go 0 (min (aS * b2) e_up)).1).1).1
    by_cases hrem : okInterval (max (aS * t) (b2 * t)) h3 k_q1 = true
    · exact hok_sound _ h3 k_q1 he_min_le he3 hk_q1_le hk_q1_paths hrem
    · rw [if_neg hrem] at hchk
      by_cases hcut : (b2 / 3 < b2 && aS * b2 ≥ b2 / 3) = true
      · rw [if_pos hcut, Bool.and_eq_true] at hchk
        let lo_fd := max (max (aS * t) (b2 * t)) (aS * b2 - b2 / 3)
        by_cases hge_fd : lo_fd ≤ eS
        · exact hok_sound lo_fd h3 k_q1 hge_fd he3 hk_q1_le hk_q1_paths hchk.1
        · exact hok_sound _ (if lo_fd = 0 then 0 else lo_fd - 1) k_q1 he_min_le (by split_ifs <;> omega) hk_q1_le hk_q1_paths hchk.2
      · rw [if_neg (by simp [hcut])] at hchk; cases hchk
/-- Soundness of `checkCase1PairWit`: 2-layer Case-I peel + 2-conn `BipGHLM` + `zipper_q1` + `Zipper-Hall`! -/
private lemma close_case1_pair_wit {s big delta W0 D c_num u_min req_max : ℕ}
    (hghlm : BipGHLM) (htz : TradeoffAndZipperEngines)
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {wA : Fin s → ℕ} {wY : Fin big → ℕ}
    {cost1A cost2A : Fin s → ℕ} {cost1Y cost2Y : Fin big → ℕ}
    (hdel2 : 2 ≤ delta) (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap : List ℕ) (zh_tbls : List (List ℕ))
    (st2cA st2cY : ℕ → ℕ → List ℕ)
    (hc1A : ∀ x, cost1A x ≤ env1.getD (wA x) 0) (hc1Y : ∀ y, cost1Y y ≤ env1.getD (wY y) 0)
    (hmono1 : ∀ i j, i ≤ j → j ≤ W0 → env1.getD i 0 ≤ env1.getD j 0)
    (hc2A : ∀ x, cost2A x ≤ env2.getD (wA x) 0) (hc2Y : ∀ y, cost2Y y ≤ env2.getD (wY y) 0)
    (hmono2 : ∀ i j, i ≤ j → j ≤ W0 → env2.getD i 0 ≤ env2.getD j 0)
    (hwA : ∀ x, wA x ≤ W0) (hwY : ∀ y, wY y ≤ W0)
    (hreq : req_max = 0 ∨ (∃ x, req_max ≤ wA x) ∨ (∃ y, req_max ≤ wY y))
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (hopp : ∀ (x : Fin s) (y : Fin big), wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big), H.Adj (Sum.inl x) (Sum.inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (hstA_len : W0 < stA.length) (hstY_len : W0 < stY.length)
    (hst2c_len : ∀ a0 t0, t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      W0 < (st2cA a0 t0).length ∧ W0 < (st2cY a0 t0).length)
    (hzh_tbl_len : ∀ kk, 1 ≤ kk → kk ≤ s → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_A : ∀ (kk : ℕ) (x1 x2 : Fin s), x1 ≠ x2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (Sum.inl x1) (Sum.inl x2), P.IsPath ∧ P.length = 2 * j) →
      wA x2 ≤ (zh_tbls.getD kk []).getD (wA x1) 0)
    (hzh_Y : ∀ (kk : ℕ) (y1 y2 : Fin big), y1 ≠ y2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * j) →
      wY y2 ≤ (zh_tbls.getD kk []).getD (wY y1) 0)
    (hst2c_A : ∀ (a0 t0 : ℕ) (x1 x2 : Fin s), x1 ≠ x2 → t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 + t0 - 2 ≤ a0 - 1 ∧
        ∀ j, j < t0 - 1 → ∃ P : H.Walk (Sum.inl x1) (Sum.inl x2), P.IsPath ∧ P.length = 2 * (l0 + j)) →
      wA x2 ≤ (st2cA a0 t0).getD (wA x1) 0)
    (hst2c_Y : ∀ (a0 t0 : ℕ) (y1 y2 : Fin big), y1 ≠ y2 → t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 + t0 - 2 ≤ a0 ∧
        ∀ j, j < t0 - 1 → ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * (l0 + j)) →
      wY y2 ≤ (st2cY a0 t0).getD (wY y1) 0)
    (DA : Finset (Fin s)) (DY : Finset (Fin big)) (hdrop2 : DA.card + DY.card = 2)
    (humin_lt : (s + big - 2) * u_min < D * bipEdgesIn H Finset.univ)
    (hrhs1 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ + (∑ x ∈ Finset.univ \ DA, cost1A x) + (∑ y ∈ Finset.univ \ DY, cost1Y y) + B1)
    (hrhs2 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ + (∑ x ∈ Finset.univ \ DA, cost2A x) + (∑ y ∈ Finset.univ \ DY, cost2Y y) + B2)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ))
    (hchk : checkCase1PairWit s big delta W0 D c_num u_min req_max env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub = true) :
    False := by
  have heH_le_sb : bipEdgesIn H Finset.univ ≤ s * big := by
    rw [bipEdgesIn_univ_eq]
    calc (Finset.univ.filter fun p : Fin s × Fin big => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card
        ≤ (Finset.univ : Finset (Fin s × Fin big)).card := Finset.card_le_univ _
      _ = s * big := by simp
  have h2c_upgrade : ∀ (SA : Finset (Fin s)) (SB : Finset (Fin big)) (t0 : ℕ),
      2 ≤ t0 → t0 ≤ SA.card → t0 ≤ SB.card → SA.card + 2 ≤ 2 * t0 →
      (∀ x ∈ SA, t0 ≤ (SB.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y ∈ SB, t0 ≤ (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ (st2cA SA.card t0).getD (wA x1) 0) ∧
      (∀ y1 ∈ SB, ∀ y2 ∈ SB, y1 ≠ y2 → wY y2 ≤ (st2cY SA.card t0).getD (wY y1) 0) := by
    intro SA SB t0 ht2 hta htb h2t hdA hdB
    have haS_le : SA.card ≤ s := (Finset.card_le_univ SA).trans (by simp)
    obtain ⟨HS, eA, eB, hHSb, _, _, hdegHS_A, hdegHS_B, hliftA, hliftB⟩ := extract_pair_sub H hHb SA SB
    have hHS2c := two_conn_of_deg_gt_half HS ht2 htb h2t
      (fun x => by rw [hdegHS_A x]; exact hdA (eA x).1 (eA x).2)
      (fun y => by rw [hdegHS_B y]; exact hdB (eB y).1 (eB y).2)
    have hHSdeg : ∀ v : Fin SA.card ⊕ Fin SB.card, t0 ≤ (Finset.univ.filter fun w => HS.Adj v w).card := by
      intro v; cases v with
      | inl x =>
        have heq : (Finset.univ.filter fun w => HS.Adj (Sum.inl x) w).card =
            (Finset.univ.filter fun y : Fin SB.card => HS.Adj (Sum.inl x) (Sum.inr y)).card := by
          refine Finset.card_bij (fun w _ => match w with | Sum.inr y => y | Sum.inl _ => ⟨0, by omega⟩) ?_ ?_ ?_
          · intro w hw; rw [Finset.mem_filter] at hw ⊢; cases w with
            | inl _ => exfalso; rcases hHSb _ _ hw.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
            | inr y => exact ⟨Finset.mem_univ _, hw.2⟩
          · intro w1 h1 w2 h2 h; rw [Finset.mem_filter] at h1 h2; cases w1 with
            | inl _ => exfalso; rcases hHSb _ _ h1.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
            | inr y1 => cases w2 with
              | inl _ => exfalso; rcases hHSb _ _ h2.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
              | inr y2 => exact congrArg Sum.inr h
          · intro y hy; rw [Finset.mem_filter] at hy; exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩
        rw [heq, hdegHS_A x]; exact hdA (eA x).1 (eA x).2
      | inr y =>
        have heq : (Finset.univ.filter fun w => HS.Adj (Sum.inr y) w).card =
            (Finset.univ.filter fun x : Fin SA.card => HS.Adj (Sum.inl x) (Sum.inr y)).card := by
          refine Finset.card_bij (fun w _ => match w with | Sum.inl x => x | Sum.inr _ => ⟨0, by omega⟩) ?_ ?_ ?_
          · intro w hw; rw [Finset.mem_filter] at hw ⊢; cases w with
            | inr _ => exfalso; rcases hHSb _ _ hw.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
            | inl x => exact ⟨Finset.mem_univ _, hw.2.symm⟩
          · intro w1 h1 w2 h2 h; rw [Finset.mem_filter] at h1 h2; cases w1 with
            | inr _ => exfalso; rcases hHSb _ _ h1.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
            | inl x1 => cases w2 with
              | inr _ => exfalso; rcases hHSb _ _ h2.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
              | inl x2 => exact congrArg Sum.inl h
          · intro x hx; rw [Finset.mem_filter] at hx; exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.symm⟩, rfl⟩
        rw [heq, hdegHS_B y]; exact hdB (eB y).1 (eB y).2
    constructor
    · intro x1 hx1 x2 hx2 hne
      let x1' := eA.symm ⟨x1, hx1⟩; let x2' := eA.symm ⟨x2, hx2⟩
      have hne' : (Sum.inl x1' : Fin SA.card ⊕ Fin SB.card) ≠ Sum.inl x2' := fun h =>
        hne (congrArg Subtype.val (eA.symm.injective (Sum.inl.inj h)))
      obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm HS hHSb hHS2c ht2 hHSdeg (by omega) (Sum.inl x1') (Sum.inl x2') hne'
      have hev : ℓ % 2 = 0 := by obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega); have := (bip_walk_parity hHSb P0).mp rfl; rw [hP0l] at this; omega
      have hhi : ℓ / 2 + t0 - 2 ≤ SA.card - 1 := by
        obtain ⟨Pm, hPmp, hPml⟩ := hPex (t0 - 2) (by omega)
        have hwl := (walk_len_le_two_sides hHSb Pm hPmp).1 rfl rfl; omega
      refine hst2c_A SA.card t0 x1 x2 hne hta haS_le ht2 h2t ⟨ℓ / 2, by omega, hhi, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl⟩ := hPex j hj
      obtain ⟨Q, hQp, hQl⟩ := hliftA x1' x2' P hPp
      have h1 : (eA x1').1 = x1 := congrArg Subtype.val (eA.apply_symm_apply ⟨x1, hx1⟩)
      have h2 : (eA x2').1 = x2 := congrArg Subtype.val (eA.apply_symm_apply ⟨x2, hx2⟩)
      exact ⟨Q.copy (congrArg Sum.inl h1) (congrArg Sum.inl h2), by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup, by rw [SimpleGraph.Walk.length_copy, hQl, hPl]; omega⟩
    · intro y1 hy1 y2 hy2 hne
      let y1' := eB.symm ⟨y1, hy1⟩; let y2' := eB.symm ⟨y2, hy2⟩
      have hne' : (Sum.inr y1' : Fin SA.card ⊕ Fin SB.card) ≠ Sum.inr y2' := fun h =>
        hne (congrArg Subtype.val (eB.symm.injective (Sum.inr.inj h)))
      obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm HS hHSb hHS2c ht2 hHSdeg (by omega) (Sum.inr y1') (Sum.inr y2') hne'
      have hev : ℓ % 2 = 0 := by obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega); have := (bip_walk_parity hHSb P0).mp rfl; rw [hP0l] at this; omega
      have hhi : ℓ / 2 + t0 - 2 ≤ SA.card := by
        obtain ⟨Pm, hPmp, hPml⟩ := hPex (t0 - 2) (by omega)
        have hwl := (walk_len_le_two_sides hHSb Pm hPmp).2.1 rfl rfl; omega
      refine hst2c_Y SA.card t0 y1 y2 hne hta haS_le ht2 h2t ⟨ℓ / 2, by omega, hhi, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl⟩ := hPex j hj
      obtain ⟨Q, hQp, hQl⟩ := hliftB y1' y2' P hPp
      have h1 : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1, hy1⟩)
      have h2 : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2, hy2⟩)
      exact ⟨Q.copy (congrArg Sum.inr h1) (congrArg Sum.inr h2), by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup, by rw [SimpleGraph.Walk.length_copy, hQl, hPl]; omega⟩
  unfold checkCase1PairWit at hchk
  by_cases htriv1 : D * (s * big) ≤ (s + big - 2) * u_min
  · have hle : D * bipEdgesIn H Finset.univ ≤ D * (s * big) := Nat.mul_le_mul_left D heH_le_sb; omega
  · rw [if_neg htriv1] at hchk
    by_cases hdir : checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * (s * big)) ((s + big - 2) * c_num) = true
    · exact dual_kill hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap stA stY stY false
        hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj ∅ ∅ ∅ (Finset.Subset.refl ∅)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
        DA DY hdrop2 (s * big) heH_le_sb hrhs1 hrhs2 hdir
    · rw [if_neg hdir] at hchk
      by_cases ht1_bad : (t1 < delta || s < t1) = true
      · rw [if_pos ht1_bad] at hchk; cases hchk
      · rw [if_neg ht1_bad] at hchk
        have ht1_lo : delta ≤ t1 := by simp [Bool.or_eq_true] at ht1_bad; omega
        have ht1_hi : t1 ≤ s := by simp [Bool.or_eq_true] at ht1_bad; omega
        have hex_L1 : (t1 ≠ delta ∧ bipEdgesIn H Finset.univ ≤ eDegen s big t1) ∨
            ∃ (SA1 : Finset (Fin s)) (SB1 : Finset (Fin big)),
              (t1 = delta → SA1.card = s ∧ SB1.card = big) ∧
              t1 ≤ SA1.card ∧ t1 ≤ SB1.card ∧
              (∀ x ∈ SA1, t1 ≤ (SB1.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card) ∧
              (∀ y ∈ SB1, t1 ≤ (SA1.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card) ∧
              bipEdgesIn H Finset.univ ≤ ((SA1 ×ˢ SB1).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
                (t1 - 1) * (s + big - SA1.card - SB1.card) := by
          by_cases hteq : t1 = delta
          · subst hteq; right
            refine ⟨Finset.univ, Finset.univ, fun _ => by simp, ?_, ?_, ?_, ?_, ?_⟩
            · have := hdegB ⟨0, hbig_pos⟩; have hle : (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr ⟨0, hbig_pos⟩)).card ≤ s := (Finset.card_le_univ _).trans (by simp); simp; omega
            · have := hdegA ⟨0, hs_pos⟩; have hle : (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl ⟨0, hs_pos⟩) (Sum.inr y)).card ≤ big := (Finset.card_le_univ _).trans (by simp); simp; omega
            · intro x _; exact hdegA x
            · intro y _; exact hdegB y
            · rw [bipEdgesIn_univ_eq]; simp [Finset.univ_product_univ]
          · obtain ⟨S, hSdeg, hSne, hS0⟩ := peel_degen_bip H hHb t1 (by omega)
            by_cases hSe : S = ∅
            · exact Or.inl ⟨hteq, hS0 hSe⟩
            · right
              have hSpos : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
              let SA1 := Finset.univ.filter fun x : Fin s => Sum.inl x ∈ S
              let SB1 := Finset.univ.filter fun y : Fin big => Sum.inr y ∈ S
              have hScard : S.card = SA1.card + SB1.card := by
                have h1 := (extract_bip_sub H hHb S)
                obtain ⟨_, _, _, _, _, hc, _, _, _, _⟩ := h1; exact hc
              have hSe_eq : bipEdgesIn H S = ((SA1 ×ˢ SB1).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
                unfold bipEdgesIn; congr 1; ext ⟨x, y⟩; simp [SA1, SB1, and_assoc]
              have hdA1 : ∀ x ∈ SA1, t1 ≤ (SB1.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card := by
                intro x hx; have hxS : Sum.inl x ∈ S := (Finset.mem_filter.mp hx).2
                have hd := hSdeg (Sum.inl x) hxS
                have heq : (S.filter (H.Adj (Sum.inl x))).card = (SB1.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card := by
                  refine Finset.card_bij (fun z _ => match z with | Sum.inr y => y | Sum.inl _ => ⟨0, hbig_pos⟩) ?_ ?_ ?_
                  · intro z hz; rw [Finset.mem_filter] at hz ⊢; cases z with
                    | inl _ => exfalso; rcases hHb _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                    | inr y => exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩, hz.2⟩
                  · intro z1 h1 z2 h2 h; rw [Finset.mem_filter] at h1 h2; cases z1 with
                    | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                    | inr y1 => cases z2 with
                      | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                      | inr y2 => exact congrArg Sum.inr h
                  · intro y hy; rw [Finset.mem_filter] at hy; exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy.1).2, hy.2⟩, rfl⟩
                omega
              have hdB1 : ∀ y ∈ SB1, t1 ≤ (SA1.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card := by
                intro y hy; have hyS : Sum.inr y ∈ S := (Finset.mem_filter.mp hy).2
                have hd := hSdeg (Sum.inr y) hyS
                have heq : (S.filter (H.Adj (Sum.inr y))).card = (SA1.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card := by
                  refine Finset.card_bij (fun z _ => match z with | Sum.inl x => x | Sum.inr _ => ⟨0, hs_pos⟩) ?_ ?_ ?_
                  · intro z hz; rw [Finset.mem_filter] at hz ⊢; cases z with
                    | inr _ => exfalso; rcases hHb _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                    | inl x => exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩, hz.2.symm⟩
                  · intro z1 h1 z2 h2 h; rw [Finset.mem_filter] at h1 h2; cases z1 with
                    | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                    | inl x1 => cases z2 with
                      | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                      | inl x2 => exact congrArg Sum.inl h
                  · intro x hx; rw [Finset.mem_filter] at hx; exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx.1).2, hx.2.symm⟩, rfl⟩
                omega
              have hA1_ge : t1 ≤ SA1.card ∧ t1 ≤ SB1.card := by
                obtain ⟨v0, hv0⟩ := hSpos
                cases v0 with
                | inl x0 =>
                  have hx0 : x0 ∈ SA1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
                  have hB : t1 ≤ SB1.card := (hdA1 x0 hx0).trans (Finset.card_le_card (Finset.filter_subset _ _))
                  obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < SB1.card)
                  exact ⟨(hdB1 y0 hy0).trans (Finset.card_le_card (Finset.filter_subset _ _)), hB⟩
                | inr y0 =>
                  have hy0 : y0 ∈ SB1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
                  have hA : t1 ≤ SA1.card := (hdB1 y0 hy0).trans (Finset.card_le_card (Finset.filter_subset _ _))
                  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < SA1.card)
                  exact ⟨hA, (hdA1 x0 hx0).trans (Finset.card_le_card (Finset.filter_subset _ _))⟩
              have he1 := hSne hSpos; rw [hSe_eq, hScard, Nat.sub_add_eq] at he1
              exact ⟨SA1, SB1, fun h => False.elim (hteq h), hA1_ge.1, hA1_ge.2, hdA1, hdB1, he1⟩
        let emp1_ok := (t1 == delta) ||
          (decide (D * eDegen s big t1 ≤ (s + big - 2) * u_min) ||
           checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * eDegen s big t1) ((s + big - 2) * c_num))
        have hemp1 : emp1_ok = true := by cases h : emp1_ok <;> simp [emp1_ok, h] at hchk ⊢
        rcases hex_L1 with ⟨htne, hed1⟩ | ⟨SA1, SB1, hfull_sz, hA1_ge, hB1_ge, hdA1, hdB1, he1_bnd⟩
        · dsimp only [emp1_ok] at hemp1
          have hbf : (t1 == delta) = false := beq_false_of_ne htne
          rw [hbf, Bool.false_or, Bool.or_eq_true] at hemp1
          rcases hemp1 with hu | hsw
          · rw [decide_eq_true_eq] at hu
            have hle : D * bipEdgesIn H Finset.univ ≤ D * eDegen s big t1 := Nat.mul_le_mul_left D hed1; omega
          · exact dual_kill hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap stA stY stY false
              hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj ∅ ∅ ∅ (Finset.Subset.refl ∅)
              (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
              DA DY hdrop2 (eDegen s big t1) hed1 hrhs1 hrhs2 hsw
        · dsimp only [emp1_ok] at hemp1
          simp only [hemp1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          let a1 := SA1.card; let b1 := SB1.card
          have ha1_le : a1 ≤ s := (Finset.card_le_univ SA1).trans (by simp)
          have hb1_le : b1 ≤ big := (Finset.card_le_univ SB1).trans (by simp)
          let aLo1 := if t1 = delta then s else t1
          let bLo1 := if t1 = delta then big else t1
          have haLo1 : aLo1 ≤ a1 := by
            dsimp only [aLo1]; split_ifs with h
            · exact (hfull_sz h).1.ge
            · exact hA1_ge
          have hbLo1 : bLo1 ≤ b1 := by
            dsimp only [bLo1]; split_ifs with h
            · exact (hfull_sz h).2.ge
            · exact hB1_ge
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk (a1 - aLo1) (List.mem_range.mpr (by omega)))
            (b1 - bLo1) (List.mem_range.mpr (by omega))
          have ha1e : aLo1 + (a1 - aLo1) = a1 := by omega
          have hb1e : bLo1 + (b1 - bLo1) = b1 := by omega
          dsimp only [aLo1, bLo1] at ha1e hb1e h1
          simp only [ha1e, hb1e] at h1
          let ep1 := (t1 - 1) * (s + big - a1 - b1)
          let stA1 := if 2 * t1 ≥ a1 + 2 && t1 ≥ 2 then listMin stA (st2cA a1 t1) else stA
          let stY1_2c := if 2 * t1 ≥ a1 + 2 && t1 ≥ 2 then listMin stY (st2cY a1 t1) else stY
          have hstA1_len : W0 < stA1.length := by
            dsimp only [stA1]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [listMin_length]; exact lt_min hstA_len (hst2c_len a1 t1 hA1_ge ha1_le hc.2 hc.1).1
            · exact hstA_len
          have hstY1_2c_len : W0 < stY1_2c.length := by
            dsimp only [stY1_2c]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [listMin_length]; exact lt_min hstY_len (hst2c_len a1 t1 hA1_ge ha1_le hc.2 hc.1).2
            · exact hstY_len
          have hsameA1 : ∀ x1 ∈ SA1, ∀ x2 ∈ SA1, x1 ≠ x2 → wA x2 ≤ stA1.getD (wA x1) 0 := by
            intro x1 hx1 x2 hx2 hne; dsimp only [stA1]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [listMin_getD_le _ _ (wA x1) (by have := hwA x1; omega)
                    (by have := hwA x1; have := (hst2c_len a1 t1 hA1_ge ha1_le hc.2 hc.1).1; omega)]
              exact le_min (hsameA x1 x2 hne) ((h2c_upgrade SA1 SB1 t1 hc.2 hA1_ge hB1_ge hc.1 hdA1 hdB1).1 x1 hx1 x2 hx2 hne)
            · exact hsameA x1 x2 hne
          have hsameY1_2c : ∀ y1 ∈ SB1, ∀ y2 ∈ SB1, y1 ≠ y2 → wY y2 ≤ stY1_2c.getD (wY y1) 0 := by
            intro y1 hy1 y2 hy2 hne; dsimp only [stY1_2c]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                    (by have := hwY y1; have := (hst2c_len a1 t1 hA1_ge ha1_le hc.2 hc.1).2; omega)]
              exact le_min (hsameY y1 y2 hne) ((h2c_upgrade SA1 SB1 t1 hc.2 hA1_ge hB1_ge hc.1 hdA1 hdB1).2 y1 hy1 y2 hy2 hne)
            · exact hsameY y1 y2 hne
          let t2 := match sub.find? (fun p => p.1 == a1 && p.2.1 == b1) with | some p => p.2.2 | none => 0
          by_cases ht2_0 : t2 = 0
          · rw [if_pos ht2_0] at h1
            have he1_up : ((SA1 ×ˢ SB1).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ a1 * b1 :=
              (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_product SA1 SB1)
            exact close_sblock_fast htz hHb hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap
              stA1 stY1_2c stY1_2c zh_tbls hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj
              SA1 SB1 SB1 (Finset.Subset.refl SB1) hsameA1 hsameY1_2c hsameY1_2c hstA1_len hstY1_2c_len hzh_tbl_len hzh_A hzh_Y
              (by omega) hdA1 hdB1 he1_bnd he1_up DA DY hdrop2 humin_lt hrhs1 hrhs2 h1
          · rw [if_neg ht2_0] at h1
            by_cases ht2_bad : (t2 ≤ t1 || a1 < t2) = true
            · rw [if_pos ht2_bad] at h1; cases h1
            · rw [if_neg ht2_bad] at h1
              have ht2_gt : t1 < t2 := by simp [Bool.or_eq_true] at ht2_bad; omega
              have ht2_le : t2 ≤ a1 := by simp [Bool.or_eq_true] at ht2_bad; omega
              let k1_q1 :=
                if (t1 == a1) && b1 ≥ a1 + 1 then a1
                else if a1 ≥ 6 && t1 + 1 ≥ a1 && b1 ≥ 2 * a1 - 1 then a1 - 1
                else 0
              let stY1 := if k1_q1 ≥ 1 then listMin stY1_2c (zh_tbls.getD k1_q1 stY1_2c) else stY1_2c
              have hzh_getD : ∀ (kk : ℕ) (fb : List ℕ), 1 ≤ kk → kk ≤ s → zh_tbls.getD kk fb = zh_tbls.getD kk [] := fun kk fb h1' h2' => by
                have hlt := (hzh_tbl_len kk h1' h2').2; rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt]
              have hstY1_len : W0 < stY1.length := by
                dsimp only [stY1]; split_ifs with hk
                · have hkle : k1_q1 ≤ s := by dsimp only [k1_q1]; split_ifs <;> omega
                  rw [listMin_length, hzh_getD k1_q1 stY1_2c hk hkle]
                  exact lt_min hstY1_2c_len (hzh_tbl_len k1_q1 hk hkle).1
                · exact hstY1_2c_len
              have hsameY1 : ∀ y1 ∈ SB1, ∀ y2 ∈ SB1, y1 ≠ y2 → wY y2 ≤ stY1.getD (wY y1) 0 := by
                intro y1 hy1 y2 hy2 hne; dsimp only [stY1]; split_ifs with hk
                · have hkle : k1_q1 ≤ s := by dsimp only [k1_q1]; split_ifs <;> omega
                  rw [hzh_getD k1_q1 stY1_2c hk hkle,
                      listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                        (by have := hwY y1; have := (hzh_tbl_len k1_q1 hk hkle).1; omega)]
                  refine le_min (hsameY1_2c y1 hy1 y2 hy2 hne) (hzh_Y k1_q1 y1 y2 hne hk hkle fun j hj1 hj2 => ?_)
                  dsimp only [k1_q1] at hk hj2; split_ifs at hk hj2 with hc1 hc2
                  · rw [Bool.and_eq_true, decide_eq_true_eq] at hc1
                    have hcomp : ∀ x ∈ SA1, ∀ y ∈ SB1, H.Adj (Sum.inl x) (Sum.inr y) := fun x hx y hy => by
                      have hteq : t1 = a1 := beq_iff_eq.mp hc1.1
                      have hd := hdB1 y hy; rw [hteq] at hd
                      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ SA1) hd
                      have hx' : x ∈ SA1.filter (fun x => H.Adj (Sum.inl x) (Sum.inr y)) := heq.symm ▸ hx
                      exact (Finset.mem_filter.mp hx').2
                    exact complete_bip_paths_right SA1 SB1 hcomp hy1 hy2 hne hj1 hj2 (by omega)
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
                    obtain ⟨HS, eA, eB, _, _, _, hdegHS_A, hdegHS_B, _, hliftY⟩ := extract_pair_sub H hHb SA1 SB1
                    let y1' := eB.symm ⟨y1, hy1⟩; let y2' := eB.symm ⟨y2, hy2⟩
                    have hne' : y1' ≠ y2' := fun h => hne (congrArg Subtype.val (eB.symm.injective h))
                    obtain ⟨P, hPp, hPl⟩ := zipper_q1 HS hc2.1.1 (by omega)
                      (fun x => by rw [hdegHS_A x]; have := hdA1 (eA x).1 (eA x).2; omega)
                      (fun y => by rw [hdegHS_B y]; have := hdB1 (eB y).1 (eB y).2; omega)
                      hne' hj1 hj2
                    obtain ⟨Q, hQp, hQl⟩ := hliftY y1' y2' P hPp
                    have ha' : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1, hy1⟩)
                    have hb' : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2, hy2⟩)
                    exact ⟨Q.copy (congrArg Sum.inr ha') (congrArg Sum.inr hb'), by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup, by rw [SimpleGraph.Walk.length_copy, hQl, hPl]⟩
                  · omega
                · exact hsameY1_2c y1 hy1 y2 hy2 hne
              rw [Bool.and_eq_true] at h1
              rcases h1 with ⟨hemp2_chk, hall2⟩
              obtain ⟨HS1, eA1, eB1, hHS1b, hHS1adj, hHS1e, _, _, _, _⟩ := extract_pair_sub H hHb SA1 SB1
              obtain ⟨S2_raw, hS2deg, hS2ne, hS20⟩ := peel_degen_bip HS1 hHS1b t2 (by omega)
              by_cases hS2e : S2_raw = ∅
              · have hed2 : ((SA1 ×ˢ SB1).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ eDegen a1 b1 t2 := by
                  rw [← hHS1e, ← bipEdgesIn_univ_eq]; exact hS20 hS2e
                exact close_sblock_fast htz hHb hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap
                  stA1 stY1 stY1 zh_tbls hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj
                  SA1 SB1 SB1 (Finset.Subset.refl SB1) hsameA1 hsameY1 hsameY1 hstA1_len hstY1_len hzh_tbl_len hzh_A hzh_Y
                  (by omega) hdA1 hdB1 he1_bnd hed2 DA DY hdrop2 humin_lt hrhs1 hrhs2 hemp2_chk
              · have hS2pos : S2_raw.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS2e
                let SA2_raw := Finset.univ.filter fun x : Fin a1 => Sum.inl x ∈ S2_raw
                let SB2_raw := Finset.univ.filter fun y : Fin b1 => Sum.inr y ∈ S2_raw
                let SA2 : Finset (Fin s) := SA2_raw.image fun x => (eA1 x).1
                let SB2 : Finset (Fin big) := SB2_raw.image fun y => (eB1 y).1
                have hSA2_sub : SA2 ⊆ SA1 := fun x hx => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact (eA1 u).2
                have hSB2_sub : SB2 ⊆ SB1 := fun y hy => by obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy; exact (eB1 v).2
                have hSA2_c : SA2.card = SA2_raw.card := Finset.card_image_of_injective _ (fun u1 u2 h => eA1.injective (Subtype.ext h))
                have hSB2_c : SB2.card = SB2_raw.card := Finset.card_image_of_injective _ (fun v1 v2 h => eB1.injective (Subtype.ext h))
                have hS2_card : S2_raw.card = SA2.card + SB2.card := by
                  obtain ⟨_, _, _, _, _, hc, _, _, _, _⟩ := extract_bip_sub HS1 hHS1b S2_raw
                  rw [hSA2_c, hSB2_c]; exact hc
                have hdA2 : ∀ x ∈ SA2, t2 ≤ (SB2.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card := by
                  intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
                  have huS : Sum.inl u ∈ S2_raw := (Finset.mem_filter.mp hu).2
                  have hd := hS2deg (Sum.inl u) huS
                  have heq : (S2_raw.filter (HS1.Adj (Sum.inl u))).card = (SB2.filter fun y => H.Adj (Sum.inl (eA1 u).1) (Sum.inr y)).card := by
                    refine Finset.card_bij (fun z _ => match z with | Sum.inr v => (eB1 v).1 | Sum.inl _ => ⟨0, hbig_pos⟩) ?_ ?_ ?_
                    · intro z hz; rw [Finset.mem_filter] at hz ⊢; cases z with
                      | inl _ => exfalso; rcases hHS1b _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                      | inr v => exact ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩), (hHS1adj u v).mp hz.2⟩
                    · intro z1 h1' z2 h2' h; rw [Finset.mem_filter] at h1' h2'; cases z1 with
                      | inl _ => exfalso; rcases hHS1b _ _ h1'.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                      | inr v1 => cases z2 with
                        | inl _ => exfalso; rcases hHS1b _ _ h2'.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                        | inr v2 => exact congrArg Sum.inr (eB1.injective (Subtype.ext h))
                    · intro y hy; rw [Finset.mem_filter] at hy; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy.1
                      exact ⟨Sum.inr v, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, (hHS1adj u v).mpr hy.2⟩, rfl⟩
                  omega
                have hdB2 : ∀ y ∈ SB2, t2 ≤ (SA2.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card := by
                  intro y hy; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
                  have hvS : Sum.inr v ∈ S2_raw := (Finset.mem_filter.mp hv).2
                  have hd := hS2deg (Sum.inr v) hvS
                  have heq : (S2_raw.filter (HS1.Adj (Sum.inr v))).card = (SA2.filter fun x => H.Adj (Sum.inl x) (Sum.inr (eB1 v).1)).card := by
                    refine Finset.card_bij (fun z _ => match z with | Sum.inl u => (eA1 u).1 | Sum.inr _ => ⟨0, hs_pos⟩) ?_ ?_ ?_
                    · intro z hz; rw [Finset.mem_filter] at hz ⊢; cases z with
                      | inr _ => exfalso; rcases hHS1b _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                      | inl u => exact ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩), (hHS1adj u v).mp hz.2.symm⟩
                    · intro z1 h1' z2 h2' h; rw [Finset.mem_filter] at h1' h2'; cases z1 with
                      | inr _ => exfalso; rcases hHS1b _ _ h1'.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                      | inl u1 => cases z2 with
                        | inr _ => exfalso; rcases hHS1b _ _ h2'.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                        | inl u2 => exact congrArg Sum.inl (eA1.injective (Subtype.ext h))
                    · intro x hx; rw [Finset.mem_filter] at hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx.1
                      exact ⟨Sum.inl u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, ((hHS1adj u v).mpr hx.2).symm⟩, rfl⟩
                  omega
                have hA2_ge : t2 ≤ SA2.card ∧ t2 ≤ SB2.card := by
                  obtain ⟨v0, hv0⟩ := hS2pos; cases v0 with
                  | inl u0 =>
                    have hx0 : (eA1 u0).1 ∈ SA2 := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩)
                    have hB : t2 ≤ SB2.card := (hdA2 _ hx0).trans (Finset.card_le_card (Finset.filter_subset _ _))
                    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < SB2.card)
                    exact ⟨(hdB2 y0 hy0).trans (Finset.card_le_card (Finset.filter_subset _ _)), hB⟩
                  | inr v0 =>
                    have hy0 : (eB1 v0).1 ∈ SB2 := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩)
                    have hA : t2 ≤ SA2.card := (hdB2 _ hy0).trans (Finset.card_le_card (Finset.filter_subset _ _))
                    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < SA2.card)
                    exact ⟨hA, (hdA2 x0 hx0).trans (Finset.card_le_card (Finset.filter_subset _ _))⟩
                have hA2_le : SA2.card ≤ a1 := Finset.card_le_card hSA2_sub
                have hB2_le : SB2.card ≤ b1 := Finset.card_le_card hSB2_sub
                have hS2_edges : bipEdgesIn HS1 S2_raw = ((SA2 ×ˢ SB2).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
                  unfold bipEdgesIn
                  refine Finset.card_bij (fun p _ => ((eA1 p.1).1, (eB1 p.2).1)) ?_ ?_ ?_
                  · intro p hp; rw [Finset.mem_filter] at hp ⊢; rw [Finset.mem_product]
                    exact ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩),
                            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.1⟩)⟩,
                           (hHS1adj p.1 p.2).mp hp.2.2.2⟩
                  · intro p1 _ p2 _ h
                    exact Prod.ext (eA1.injective (Subtype.ext (congrArg Prod.fst h))) (eB1.injective (Subtype.ext (congrArg Prod.snd h)))
                  · intro q hq; rw [Finset.mem_filter, Finset.mem_product] at hq
                    obtain ⟨u, hu, hqu⟩ := Finset.mem_image.mp hq.1.1
                    obtain ⟨v, hv, hqv⟩ := Finset.mem_image.mp hq.1.2
                    refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2,
                      (hHS1adj u v).mpr (by rw [hqu, hqv]; exact hq.2)⟩, Prod.ext hqu hqv⟩
                have he2_bnd : bipEdgesIn H Finset.univ ≤ ((SA2 ×ˢ SB2).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
                    (ep1 + (t2 - 1) * (a1 + b1 - SA2.card - SB2.card)) := by
                  have hpeel := hS2ne hS2pos
                  rw [bipEdgesIn_univ_eq, hHS1e, hS2_edges, hS2_card] at hpeel
                  have hsub : a1 + b1 - (SA2.card + SB2.card) = a1 + b1 - SA2.card - SB2.card := by omega
                  rw [hsub] at hpeel
                  have h1 := Nat.add_le_add_right hpeel ep1
                  have := he1_bnd.trans h1
                  omega
                have he2_up : ((SA2 ×ˢ SB2).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ SA2.card * SB2.card :=
                  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_product SA2 SB2)
                have h2_chk := List.all_eq_true.mp (List.all_eq_true.mp hall2 (SA2.card - t2) (List.mem_range.mpr (by omega)))
                  (SB2.card - t2) (List.mem_range.mpr (by omega))
                have ha2e : t2 + (SA2.card - t2) = SA2.card := by omega
                have hb2e : t2 + (SB2.card - t2) = SB2.card := by omega
                rw [ha2e, hb2e] at h2_chk
                let stA2 := if 2 * t2 ≥ SA2.card + 2 && t2 ≥ 2 then listMin stA1 (st2cA SA2.card t2) else stA1
                let stY2 := if 2 * t2 ≥ SA2.card + 2 && t2 ≥ 2 then listMin stY1 (st2cY SA2.card t2) else stY1
                have hstA2_len : W0 < stA2.length := by
                  dsimp only [stA2]; split_ifs with hc
                  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
                    rw [listMin_length]; exact lt_min hstA1_len (hst2c_len SA2.card t2 hA2_ge.1 (by omega) hc.2 hc.1).1
                  · exact hstA1_len
                have hstY2_len : W0 < stY2.length := by
                  dsimp only [stY2]; split_ifs with hc
                  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
                    rw [listMin_length]; exact lt_min hstY1_len (hst2c_len SA2.card t2 hA2_ge.1 (by omega) hc.2 hc.1).2
                  · exact hstY1_len
                have hsameA2 : ∀ x1 ∈ SA2, ∀ x2 ∈ SA2, x1 ≠ x2 → wA x2 ≤ stA2.getD (wA x1) 0 := by
                  intro x1 hx1 x2 hx2 hne; dsimp only [stA2]; split_ifs with hc
                  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
                    rw [listMin_getD_le _ _ (wA x1) (by have := hwA x1; omega)
                          (by have := hwA x1; have := (hst2c_len SA2.card t2 hA2_ge.1 (by omega) hc.2 hc.1).1; omega)]
                    exact le_min (hsameA1 x1 (hSA2_sub hx1) x2 (hSA2_sub hx2) hne)
                      ((h2c_upgrade SA2 SB2 t2 hc.2 hA2_ge.1 hA2_ge.2 hc.1 hdA2 hdB2).1 x1 hx1 x2 hx2 hne)
                  · exact hsameA1 x1 (hSA2_sub hx1) x2 (hSA2_sub hx2) hne
                have hsameY2 : ∀ y1 ∈ SB2, ∀ y2 ∈ SB2, y1 ≠ y2 → wY y2 ≤ stY2.getD (wY y1) 0 := by
                  intro y1 hy1 y2 hy2 hne; dsimp only [stY2]; split_ifs with hc
                  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
                    rw [listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                          (by have := hwY y1; have := (hst2c_len SA2.card t2 hA2_ge.1 (by omega) hc.2 hc.1).2; omega)]
                    exact le_min (hsameY1 y1 (hSB2_sub hy1) y2 (hSB2_sub hy2) hne)
                      ((h2c_upgrade SA2 SB2 t2 hc.2 hA2_ge.1 hA2_ge.2 hc.1 hdA2 hdB2).2 y1 hy1 y2 hy2 hne)
                  · exact hsameY1 y1 (hSB2_sub hy1) y2 (hSB2_sub hy2) hne
                exact close_sblock_fast htz hHb hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap
                  stA2 stY1 stY2 zh_tbls hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj
                  SA2 SB1 SB2 hSB2_sub hsameA2 hsameY1 hsameY2 hstA2_len hstY2_len hzh_tbl_len hzh_A hzh_Y
                  (by omega) hdA2 hdB2 he2_bnd he2_up DA DY hdrop2 humin_lt hrhs1 hrhs2 h2_chk
private def jacksonBound (m a b : ℕ) : ℕ :=
  if min a b ≤ m - 1 then a * b
  else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
  else (m - 1) * (a + b - (2 * m - 3))
private def exactDmaxFast56 (m d : ℕ) : ℕ :=
  match m, d with
  | 5, _ => 2
  | 6, 1 => 3 | 6, _ => 2
  | _, _ => 2
private def df_5_1 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 32, 33, 36, 48]]
private lemma cov_5_1 : ∀ mk : ℕ, mk < 1 <<< (5 + 1) → isDfreeMask (5 + 1) 1 mk = true → ∃ c ∈ df_5_1, mk ∈ c :=
  dfree_cover_of_tree (5 + 1) 1 df_5_1 (by decide)
private def df_5_2 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 65, 96]]
private lemma cov_5_2 : ∀ mk : ℕ, mk < 1 <<< (5 + 2) → isDfreeMask (5 + 2) 2 mk = true → ∃ c ∈ df_5_2, mk ∈ c :=
  dfree_cover_of_tree (5 + 2) 2 df_5_2 (by decide)
private def df_5_3 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 129, 192]]
private lemma cov_5_3 : ∀ mk : ℕ, mk < 1 <<< (5 + 3) → isDfreeMask (5 + 3) 3 mk = true → ∃ c ∈ df_5_3, mk ∈ c :=
  dfree_cover_of_tree (5 + 3) 3 df_5_3 (by decide)
private def df_5_4 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 257, 384]]
private lemma cov_5_4 : ∀ mk : ℕ, mk < 1 <<< (5 + 4) → isDfreeMask (5 + 4) 4 mk = true → ∃ c ∈ df_5_4, mk ∈ c :=
  dfree_cover_of_tree (5 + 4) 4 df_5_4 (by decide)
private def df_5_5 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 513], [768]]
private lemma cov_5_5 : ∀ mk : ℕ, mk < 1 <<< (5 + 5) → isDfreeMask (5 + 5) 5 mk = true → ∃ c ∈ df_5_5, mk ∈ c :=
  dfree_cover_of_tree (5 + 5) 5 df_5_5 (by decide)
private def df_5_6 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1025, 1536]]
private lemma cov_5_6 : ∀ mk : ℕ, mk < 1 <<< (5 + 6) → isDfreeMask (5 + 6) 6 mk = true → ∃ c ∈ df_5_6, mk ∈ c :=
  dfree_cover_of_tree (5 + 6) 6 df_5_6 (by decide)
private def df_5_7 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1536, 2048, 2049, 3072]]
private lemma cov_5_7 : ∀ mk : ℕ, mk < 1 <<< (5 + 7) → isDfreeMask (5 + 7) 7 mk = true → ∃ c ∈ df_5_7, mk ∈ c :=
  dfree_cover_of_tree (5 + 7) 7 df_5_7 (by decide)
private def df_6_1 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 19, 24, 25, 32, 34, 36, 38, 48], [50, 64, 65, 68, 72, 73, 76, 96, 100]]
private lemma cov_6_1 : ∀ mk : ℕ, mk < 1 <<< (6 + 1) → isDfreeMask (6 + 1) 1 mk = true → ∃ c ∈ df_6_1, mk ∈ c :=
  dfree_cover_of_tree (6 + 1) 1 df_6_1 (by decide)
private def df_6_2 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 17, 24, 32, 34, 48, 64, 68, 96, 128, 129, 136], [192]]
private lemma cov_6_2 : ∀ mk : ℕ, mk < 1 <<< (6 + 2) → isDfreeMask (6 + 2) 2 mk = true → ∃ c ∈ df_6_2, mk ∈ c :=
  dfree_cover_of_tree (6 + 2) 2 df_6_2 (by decide)
private def df_6_3 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 257, 384]]
private lemma cov_6_3 : ∀ mk : ℕ, mk < 1 <<< (6 + 3) → isDfreeMask (6 + 3) 3 mk = true → ∃ c ∈ df_6_3, mk ∈ c :=
  dfree_cover_of_tree (6 + 3) 3 df_6_3 (by decide)
private def df_6_4 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 513], [768]]
private lemma cov_6_4 : ∀ mk : ℕ, mk < 1 <<< (6 + 4) → isDfreeMask (6 + 4) 4 mk = true → ∃ c ∈ df_6_4, mk ∈ c :=
  dfree_cover_of_tree (6 + 4) 4 df_6_4 (by decide)
private def df_6_5 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1025, 1536]]
private lemma cov_6_5 : ∀ mk : ℕ, mk < 1 <<< (6 + 5) → isDfreeMask (6 + 5) 5 mk = true → ∃ c ∈ df_6_5, mk ∈ c :=
  dfree_cover_of_tree (6 + 5) 5 df_6_5 (by decide)
private def df_6_6 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1536, 2048, 2049, 3072]]
private lemma cov_6_6 : ∀ mk : ℕ, mk < 1 <<< (6 + 6) → isDfreeMask (6 + 6) 6 mk = true → ∃ c ∈ df_6_6, mk ∈ c :=
  dfree_cover_of_tree (6 + 6) 6 df_6_6 (by decide)
private def df_6_7 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768], [1024, 1536, 2048, 3072, 4096, 4097, 6144]]
private lemma cov_6_7 : ∀ mk : ℕ, mk < 1 <<< (6 + 7) → isDfreeMask (6 + 7) 7 mk = true → ∃ c ∈ df_6_7, mk ∈ c :=
  dfree_cover_of_tree (6 + 7) 7 df_6_7 (by decide)
private lemma exactDmax_le_fast56 (m d : ℕ) (hm5 : 5 ≤ m) (hm6 : m ≤ 6) (hd1 : 1 ≤ d) (hd7 : d ≤ 7) :
    exactDmax m d ≤ exactDmaxFast56 m d := by
  have hm : m = 5 ∨ m = 6 := by omega
  have hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hm with rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_5_1 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_5_2 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_5_3 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_5_4 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_5_5 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_5_6 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_5_7 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_6_1 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_6_2 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_6_3 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_6_4 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_6_5 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_6_6 (by decide)
  · exact exactMaxT_le_of_check _ _ _ _ _ _ cov_6_7 (by decide)
private def survR1_56 : List (ℕ × ℕ × ℕ) := [(5, 1, 2), (5, 2, 2), (5, 3, 2), (6, 1, 2), (6, 1, 3), (6, 2, 2)]
private def checkNonSurvR1_56 : Bool :=
  [5, 6].all fun m =>
    (List.range 7).all fun i =>
      let d := i + 1
      (List.range (exactDmaxFast56 m d + 1)).all fun W0 =>
        if survR1_56.contains (m, d, W0) then true
        else
          let aR := 3 * m - 1 - d
          let bR := 3 * m - 2 - d
          decide (3 * (svBoundMicro m d W0 + jacksonBound m aR bR + (aR + bR) * W0) < (4 * m - 1) * (4 * m - 2))
private lemma ok_nonSurvR1_56 : checkNonSurvR1_56 = true := by decide
private abbrev sTT := checkSameTradeTable
private abbrev oTT := checkOppTradeTable
private abbrev cST := @checkSameTradeTable_of_fast
private abbrev cOT := @checkOppTradeTable_of_fast
lemma s0 : sTT 5 1 2 3 1 1 [2, 1, 0] = true := cST _ _ _ _ _ _ df_5_1 _ cov_5_1 (by decide)
lemma s1 : sTT 5 1 2 4 1 1 [2, 0, 0] = true := cST _ _ _ _ _ _ df_5_1 _ cov_5_1 (by decide)
lemma s2 : sTT 5 2 2 4 1 1 [2, 0, 0] = true := cST _ _ _ _ _ _ df_5_2 _ cov_5_2 (by decide)
lemma s3 : sTT 5 3 2 4 1 1 [2, 0, 0] = true := cST _ _ _ _ _ _ df_5_3 _ cov_5_3 (by decide)
lemma s4 : sTT 6 1 3 1 1 1 [3, 3, 3, 2] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s5 : sTT 6 1 3 4 1 1 [3, 1, 0, 0] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s6 : sTT 6 1 3 5 1 1 [3, 0, 0, 0] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s7 : sTT 6 1 3 3 1 3 [3, 2, 2, 0] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s8 : sTT 6 1 3 2 1 1 [3, 3, 3, 2] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s9 : sTT 6 1 3 3 1 1 [3, 2, 2, 0] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s10 : sTT 5 2 2 1 1 1 [2, 2, 2] = true := cST _ _ _ _ _ _ df_5_2 _ cov_5_2 (by decide)
lemma s11 : sTT 5 2 2 2 1 1 [2, 2, 2] = true := cST _ _ _ _ _ _ df_5_2 _ cov_5_2 (by decide)
lemma s12 : sTT 5 2 2 3 1 1 [2, 1, 0] = true := cST _ _ _ _ _ _ df_5_2 _ cov_5_2 (by decide)
lemma s13 : sTT 5 2 2 1 1 2 [2, 2, 2] = true := cST _ _ _ _ _ _ df_5_2 _ cov_5_2 (by decide)
lemma s14 : sTT 5 2 2 2 1 2 [2, 2, 2] = true := cST _ _ _ _ _ _ df_5_2 _ cov_5_2 (by decide)
lemma s15 : sTT 5 2 2 2 1 3 [2, 2, 2] = true := cST _ _ _ _ _ _ df_5_2 _ cov_5_2 (by decide)
lemma s16 : sTT 5 2 2 3 1 2 [2, 1, 0] = true := cST _ _ _ _ _ _ df_5_2 _ cov_5_2 (by decide)
lemma s17 : sTT 5 3 2 1 1 1 [2, 2, 2] = true := cST _ _ _ _ _ _ df_5_3 _ cov_5_3 (by decide)
lemma s18 : sTT 5 3 2 2 1 1 [2, 2, 2] = true := cST _ _ _ _ _ _ df_5_3 _ cov_5_3 (by decide)
lemma s19 : sTT 5 3 2 3 1 1 [2, 1, 0] = true := cST _ _ _ _ _ _ df_5_3 _ cov_5_3 (by decide)
lemma s20 : sTT 5 3 2 1 1 2 [2, 2, 2] = true := cST _ _ _ _ _ _ df_5_3 _ cov_5_3 (by decide)
lemma s21 : sTT 5 3 2 2 1 2 [2, 2, 2] = true := cST _ _ _ _ _ _ df_5_3 _ cov_5_3 (by decide)
lemma s22 : sTT 5 3 2 2 1 3 [2, 2, 2] = true := cST _ _ _ _ _ _ df_5_3 _ cov_5_3 (by decide)
lemma s23 : sTT 5 3 2 3 1 2 [2, 1, 0] = true := cST _ _ _ _ _ _ df_5_3 _ cov_5_3 (by decide)
lemma s24 : sTT 6 2 2 1 1 1 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma s25 : sTT 6 2 2 2 1 1 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma s26 : sTT 6 2 2 3 1 1 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma s27 : sTT 6 2 2 4 1 1 [2, 1, 0] = true := cST _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma s28 : sTT 6 2 2 5 1 1 [2, 0, 0] = true := cST _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma s29 : sTT 6 2 2 1 1 2 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma s30 : sTT 6 2 2 2 1 2 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma s31 : sTT 6 2 2 2 1 3 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma s32 : sTT 6 2 2 3 1 2 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma s33 : sTT 6 2 2 3 1 3 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma s34 : sTT 6 2 2 4 1 2 [2, 1, 0] = true := cST _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma s35 : sTT 6 1 2 1 1 1 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s36 : sTT 6 1 2 2 1 1 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s37 : sTT 6 1 2 3 1 1 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s38 : sTT 6 1 2 4 1 1 [2, 1, 0] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s39 : sTT 6 1 2 5 1 1 [2, 0, 0] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s40 : sTT 6 1 2 1 1 2 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s41 : sTT 6 1 2 2 1 2 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s42 : sTT 6 1 2 2 1 3 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s43 : sTT 6 1 2 3 1 2 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s44 : sTT 6 1 2 3 1 3 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s45 : sTT 6 1 2 4 1 2 [2, 1, 0] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s46 : sTT 6 1 2 2 1 4 [2, 2, 2] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s47 : sTT 6 1 3 1 1 2 [3, 3, 3, 2] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s48 : sTT 6 1 3 2 1 2 [3, 3, 3, 2] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s49 : sTT 6 1 3 2 1 3 [3, 3, 3, 2] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s50 : sTT 6 1 3 3 1 2 [3, 2, 2, 0] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma s51 : sTT 6 1 3 4 1 2 [3, 1, 0, 0] = true := cST _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma o0 : oTT 5 1 2 2 2 3 false [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_5_1 _ cov_5_1 (by decide)
lemma o1 : oTT 5 1 2 2 2 2 true [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_5_1 _ cov_5_1 (by decide)
lemma o2 : oTT 6 1 3 3 2 3 false [3, 2, 1, 0] = true := cOT _ _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma o3 : oTT 6 1 3 3 2 3 true [3, 2, 1, 0] = true := cOT _ _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma o4 : oTT 5 2 2 2 2 2 false [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_5_2 _ cov_5_2 (by decide)
lemma o5 : oTT 5 2 2 2 2 2 true [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_5_2 _ cov_5_2 (by decide)
lemma o6 : oTT 5 2 2 2 2 3 false [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_5_2 _ cov_5_2 (by decide)
lemma o7 : oTT 5 2 2 2 2 3 true [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_5_2 _ cov_5_2 (by decide)
lemma o8 : oTT 5 3 2 2 2 2 false [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_5_3 _ cov_5_3 (by decide)
lemma o9 : oTT 5 3 2 2 2 2 true [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_5_3 _ cov_5_3 (by decide)
lemma o10 : oTT 5 3 2 2 2 3 false [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_5_3 _ cov_5_3 (by decide)
lemma o11 : oTT 5 3 2 2 2 3 true [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_5_3 _ cov_5_3 (by decide)
lemma o12 : oTT 6 2 2 3 2 2 false [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma o13 : oTT 6 2 2 3 2 2 true [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma o14 : oTT 6 2 2 3 2 3 false [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma o15 : oTT 6 2 2 3 2 3 true [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_6_2 _ cov_6_2 (by decide)
lemma o16 : oTT 6 1 2 3 2 2 false [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma o17 : oTT 6 1 2 3 2 2 true [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma o18 : oTT 6 1 2 3 2 3 false [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma o19 : oTT 6 1 2 3 2 3 true [2, 2, 1] = true := cOT _ _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma o20 : oTT 6 1 2 2 2 2 false [2, 2, 2] = true := cOT _ _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma o21 : oTT 6 1 2 2 2 2 true [2, 2, 2] = true := cOT _ _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma o22 : oTT 6 1 2 2 2 3 false [2, 2, 2] = true := cOT _ _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma o23 : oTT 6 1 2 2 2 3 true [2, 2, 2] = true := cOT _ _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma o24 : oTT 6 1 2 2 2 4 false [2, 2, 2] = true := cOT _ _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma o25 : oTT 6 1 2 2 2 4 true [2, 2, 2] = true := cOT _ _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma o26 : oTT 6 1 3 3 2 2 false [3, 2, 1, 0] = true := cOT _ _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
lemma o27 : oTT 6 1 3 3 2 2 true [3, 2, 1, 0] = true := cOT _ _ _ _ _ _ _ df_6_1 _ cov_6_1 (by decide)
def zhTbls_5_2_2 : List (List ℕ) := [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]]
def st2cA_5_2_2 (a1 t1 : ℕ) : List ℕ :=
  match a1, t1 with
  | 2, 2 => [2, 2, 2]
  | 3, 3 => [2, 2, 2]
  | 4, 3 => [2, 2, 2]
  | 4, 4 => [2, 1, 0]
  | _, _ => [2, 2, 2]
def st2cY_5_2_2 (a1 t1 : ℕ) : List ℕ :=
  match a1, t1 with
  | 2, 2 => [2, 2, 2]
  | 3, 3 => [2, 2, 2]
  | 4, 3 => [2, 2, 2]
  | 4, 4 => [2, 1, 0]
  | _, _ => [2, 2, 2]
def zhTbls_5_3_2 : List (List ℕ) := [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]]
def st2cA_5_3_2 (a1 t1 : ℕ) : List ℕ :=
  match a1, t1 with
  | 2, 2 => [2, 2, 2]
  | 3, 3 => [2, 2, 2]
  | 4, 3 => [2, 2, 2]
  | 4, 4 => [2, 1, 0]
  | _, _ => [2, 2, 2]
def st2cY_5_3_2 (a1 t1 : ℕ) : List ℕ :=
  match a1, t1 with
  | 2, 2 => [2, 2, 2]
  | 3, 3 => [2, 2, 2]
  | 4, 3 => [2, 2, 2]
  | 4, 4 => [2, 1, 0]
  | _, _ => [2, 2, 2]
def zhTbls_6_1_2 : List (List ℕ) := [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]]
def st2cA_6_1_2 (a1 t1 : ℕ) : List ℕ :=
  match a1, t1 with
  | 2, 2 => [2, 2, 2]
  | 3, 3 => [2, 2, 2]
  | 4, 3 => [2, 2, 2]
  | 4, 4 => [2, 2, 2]
  | 5, 4 => [2, 2, 2]
  | 5, 5 => [2, 1, 0]
  | _, _ => [2, 2, 2]
def st2cY_6_1_2 (a1 t1 : ℕ) : List ℕ :=
  match a1, t1 with
  | 2, 2 => [2, 2, 2]
  | 3, 3 => [2, 2, 2]
  | 4, 3 => [2, 2, 2]
  | 4, 4 => [2, 2, 2]
  | 5, 4 => [2, 2, 2]
  | 5, 5 => [2, 1, 0]
  | _, _ => [2, 2, 2]
def zhTbls_6_1_3 : List (List ℕ) := [[3, 3, 3, 3], [3, 3, 3, 2], [3, 3, 3, 2], [3, 2, 2, 0], [3, 1, 0, 0], [3, 0, 0, 0]]
def st2cA_6_1_3 (a1 t1 : ℕ) : List ℕ :=
  match a1, t1 with
  | 2, 2 => [3, 3, 3, 2]
  | 3, 3 => [3, 3, 3, 2]
  | 4, 3 => [3, 3, 3, 2]
  | 4, 4 => [3, 2, 2, 0]
  | 5, 4 => [3, 2, 2, 0]
  | 5, 5 => [3, 1, 0, 0]
  | _, _ => [3, 3, 3, 3]
def st2cY_6_1_3 (a1 t1 : ℕ) : List ℕ :=
  match a1, t1 with
  | 2, 2 => [3, 3, 3, 2]
  | 3, 3 => [3, 3, 3, 2]
  | 4, 3 => [3, 3, 3, 2]
  | 4, 4 => [3, 2, 2, 0]
  | 5, 4 => [3, 2, 2, 0]
  | 5, 5 => [3, 1, 0, 0]
  | _, _ => [3, 3, 3, 3]
def zhTbls_6_2_2 : List (List ℕ) := [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 1, 0], [2, 0, 0]]
def st2cA_6_2_2 (a1 t1 : ℕ) : List ℕ :=
  match a1, t1 with
  | 2, 2 => [2, 2, 2]
  | 3, 3 => [2, 2, 2]
  | 4, 3 => [2, 2, 2]
  | 4, 4 => [2, 2, 2]
  | 5, 4 => [2, 2, 2]
  | 5, 5 => [2, 1, 0]
  | _, _ => [2, 2, 2]
def st2cY_6_2_2 (a1 t1 : ℕ) : List ℕ :=
  match a1, t1 with
  | 2, 2 => [2, 2, 2]
  | 3, 3 => [2, 2, 2]
  | 4, 3 => [2, 2, 2]
  | 4, 4 => [2, 2, 2]
  | 5, 4 => [2, 2, 2]
  | 5, 5 => [2, 1, 0]
  | _, _ => [2, 2, 2]
private lemma top2_subcore_on_K {aR bR D u_min : ℕ}
    (ht2 : Top2CoreEngine)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hD : 1 ≤ D) (hu_2D : 2 * D ≤ u_min)
    (K : Finset (Fin aR ⊕ Fin bR)) (hK3 : 3 ≤ K.card)
    (u : Fin aR ⊕ Fin bR → ℕ)
    (hu_ge : ∀ v ∈ K, u_min ≤ u v)
    (hphi : phi2 K u < D * bipEdgesIn R K) :
    ∃ K' : Finset (Fin aR ⊕ Fin bR), K' ⊆ K ∧ 4 ≤ K'.card ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      phi2 K' u < D * bipEdgesIn R K' ∧
      ∀ v ∈ K', u_min < D * (K'.filter (R.Adj v)).card := by
  obtain ⟨H, emb, hadj, hisL, hHb, hKcard, hEeq, _, _, _⟩ := extract_bip_sub R hRb K
  let uH : Fin (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card ⊕
           Fin (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card → ℕ := fun z => u (emb z).1
  have hphiH : phi2 Finset.univ uH = phi2 K u := by
    unfold phi2
    have hsum : (∑ z : Fin _ ⊕ Fin _, uH z) = ∑ v ∈ K, u v :=
      Finset.sum_bij (fun z _ => (emb z).1) (fun z _ => (emb z).2)
        (fun _ _ _ _ h => emb.injective (Subtype.ext h))
        (fun v hv => ⟨emb.symm ⟨v, hv⟩, Finset.mem_univ _, congrArg Subtype.val (emb.apply_symm_apply ⟨v, hv⟩)⟩) (fun _ _ => rfl)
    have himg : (Finset.univ.offDiag.image fun p => uH p.1 + uH p.2) = K.offDiag.image (fun p => u p.1 + u p.2) := by
      ext val; simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨z1, z2⟩, hne, rfl⟩; exact ⟨((emb z1).1, (emb z2).1), ⟨(emb z1).2, (emb z2).2, fun h => hne (emb.injective (Subtype.ext h))⟩, rfl⟩
      · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩; refine ⟨(emb.symm ⟨v1, hv1⟩, emb.symm ⟨v2, hv2⟩), fun h => hne (congrArg Subtype.val (emb.symm.injective h)), ?_⟩; simp only [uH, emb.apply_symm_apply]
    rw [hsum, himg]
  have hphiH_lt : phi2 Finset.univ uH < D * bipEdgesIn H Finset.univ := by rw [hphiH, bipEdgesIn_univ_eq, ← hEeq]; exact hphi
  obtain ⟨S, hS4, hSc, hS2c, hS3c, hSphi, hSdeg⟩ :=
    ht2.1 D _ _ u_min hD hu_2D (by omega) H hHb uH (fun z => hu_ge (emb z).1 (emb z).2) hphiH_lt
  let K' : Finset (Fin aR ⊕ Fin bR) := S.image fun z => (emb z).1
  have hK'sub : K' ⊆ K := fun v hv => by obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv; exact (emb z).2
  have hinj_e : Function.Injective (fun z => (emb z).1) := fun _ _ h => emb.injective (Subtype.ext h)
  have hK'card : K'.card = S.card := Finset.card_image_of_injective S hinj_e
  let iso : H.induce (S : Set _) ≃g R.induce (K' : Set _) :=
    { toFun := fun z => ⟨(emb z.1).1, Finset.mem_image_of_mem _ z.2⟩
      invFun := fun v => ⟨emb.symm ⟨v.1, hK'sub (Finset.mem_coe.mp v.2)⟩, by
        obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp (Finset.mem_coe.mp v.2)
        have hz_eq : emb.symm ⟨v.1, hK'sub (Finset.mem_coe.mp v.2)⟩ = z := emb.injective (by rw [emb.apply_symm_apply]; exact Subtype.ext hzv.symm)
        rwa [hz_eq]⟩
      left_inv := fun z => Subtype.ext (emb.symm_apply_apply z.1)
      right_inv := fun v => by apply Subtype.ext; change (emb (emb.symm ⟨v.1, hK'sub (Finset.mem_coe.mp v.2)⟩)).1 = v.1; rw [emb.apply_symm_apply]
      map_rel_iff' := fun {z1 z2} => (hadj z1.1 z2.1).symm }
  have hphiK' : phi2 K' u = phi2 S uH := by
    unfold phi2
    have hsum : (∑ v ∈ K', u v) = ∑ z ∈ S, uH z := by rw [Finset.sum_image (fun _ _ _ _ h => hinj_e h)]
    have himg : (K'.offDiag.image fun p => u p.1 + u p.2) = S.offDiag.image (fun p => uH p.1 + uH p.2) := by
      ext val; simp only [Finset.mem_image, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
        obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hv1; obtain ⟨z2, hz2, rfl⟩ := Finset.mem_image.mp hv2
        exact ⟨(z1, z2), ⟨hz1, hz2, fun h => hne (congrArg (fun t => (emb t).1) h)⟩, rfl⟩
      · rintro ⟨⟨z1, z2⟩, ⟨hz1, hz2, hne⟩, rfl⟩
        exact ⟨((emb z1).1, (emb z2).1), ⟨Finset.mem_image_of_mem _ hz1, Finset.mem_image_of_mem _ hz2, fun h => hne (hinj_e h)⟩, rfl⟩
    rw [hsum, himg]
  have hEK' : bipEdgesIn R K' = bipEdgesIn H S := by
    symm; unfold bipEdgesIn
    have haR_pos : 0 < aR := by
      by_cases h0 : (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card = 0
      · exfalso; obtain ⟨z⟩ := hSc.nonempty; cases hz1 : z.1 with
        | inl x => exact absurd (Finset.card_pos.mpr ⟨x, Finset.mem_univ _⟩) (by simp [h0])
        | inr y => have hyS : Sum.inr y ∈ S := by rw [← hz1]; exact Finset.mem_coe.mp z.2
                   have h1 := hSdeg (Sum.inr y) hyS
                   obtain ⟨w, hw⟩ := Finset.card_pos.mp (by by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at h1; omega : 0 < (S.filter (H.Adj (Sum.inr y))).card)
                   rw [Finset.mem_filter] at hw; rcases hHb _ _ hw.2 with ⟨hl, _⟩ | ⟨_, hl⟩
                   · cases hl
                   · cases w with | inl x => exact absurd (Finset.card_pos.mpr ⟨x, Finset.mem_univ _⟩) (by simp [h0]) | inr _ => cases hl
      · obtain ⟨x, _⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card); exact Nat.pos_of_ne_zero (fun ha => Fin.elim0 (ha ▸ x))
    have hbR_pos : 0 < bR := by
      by_cases h0 : (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card = 0
      · exfalso; obtain ⟨z⟩ := hSc.nonempty; cases hz1 : z.1 with
        | inr y => exact absurd (Finset.card_pos.mpr ⟨y, Finset.mem_univ _⟩) (by simp [h0])
        | inl x => have hxS : Sum.inl x ∈ S := by rw [← hz1]; exact Finset.mem_coe.mp z.2
                   have h1 := hSdeg (Sum.inl x) hxS
                   obtain ⟨w, hw⟩ := Finset.card_pos.mp (by by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at h1; omega : 0 < (S.filter (H.Adj (Sum.inl x))).card)
                   rw [Finset.mem_filter] at hw; rcases hHb _ _ hw.2 with ⟨_, hr⟩ | ⟨hr, _⟩
                   · cases w with | inr y => exact absurd (Finset.card_pos.mpr ⟨y, Finset.mem_univ _⟩) (by simp [h0]) | inl _ => cases hr
                   · cases hr
      · obtain ⟨y, _⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card); exact Nat.pos_of_ne_zero (fun hb => Fin.elim0 (hb ▸ y))
    let fA : Fin (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card → Fin aR := fun x =>
      match (emb (Sum.inl x)).1 with | Sum.inl a => a | Sum.inr _ => ⟨0, haR_pos⟩
    let fY : Fin (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card → Fin bR := fun y =>
      match (emb (Sum.inr y)).1 with | Sum.inr b => b | Sum.inl _ => ⟨0, hbR_pos⟩
    have hfA_eq : ∀ x, (emb (Sum.inl x)).1 = Sum.inl (fA x) := fun x => by
      dsimp only [fA]; cases h : (emb (Sum.inl x)).1 with
      | inl a => rfl
      | inr _ => exfalso; have := (hisL (Sum.inl x)).mpr rfl; rw [h] at this; cases this
    have hfY_eq : ∀ y, (emb (Sum.inr y)).1 = Sum.inr (fY y) := fun y => by
      dsimp only [fY]; cases h : (emb (Sum.inr y)).1 with
      | inr b => rfl
      | inl _ => exfalso; have := (hisL (Sum.inr y)).mp (by rw [h]; rfl); cases this
    refine Finset.card_bij (fun q _ => (fA q.1, fY q.2)) ?_ ?_ ?_
    · intro q hq; rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · rw [← hfA_eq q.1]; exact Finset.mem_image_of_mem _ hq.2.1
      · rw [← hfY_eq q.2]; exact Finset.mem_image_of_mem _ hq.2.2.1
      · rw [← hfA_eq q.1, ← hfY_eq q.2]; exact (hadj _ _).mp hq.2.2.2
    · intro q1 _ q2 _ h
      have h1 : Sum.inl (fA q1.1) = (Sum.inl (fA q2.1) : Fin aR ⊕ Fin bR) := congrArg Sum.inl (congrArg Prod.fst h)
      have h2 : Sum.inr (fY q1.2) = (Sum.inr (fY q2.2) : Fin aR ⊕ Fin bR) := congrArg Sum.inr (congrArg Prod.snd h)
      rw [← hfA_eq, ← hfA_eq] at h1; rw [← hfY_eq, ← hfY_eq] at h2
      exact Prod.ext (Sum.inl.inj (hinj_e h1)) (Sum.inr.inj (hinj_e h2))
    · intro p hp; rw [Finset.mem_filter] at hp
      obtain ⟨z1, hz1, hz1v⟩ := Finset.mem_image.mp hp.2.1; obtain ⟨z2, hz2, hz2v⟩ := Finset.mem_image.mp hp.2.2.1
      cases z1 with
      | inr y => exfalso; have := (hisL (Sum.inr y)).mp (by rw [hz1v]; rfl); cases this
      | inl x1 => cases z2 with
        | inl x => exfalso; have := (hisL (Sum.inl x)).mpr rfl; rw [hz2v] at this; cases this
        | inr y2 =>
          refine ⟨(x1, y2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, hz2, (hadj _ _).mpr (by rw [hz1v, hz2v]; exact hp.2.2.2)⟩, ?_⟩
          exact Prod.ext (Sum.inl.inj ((hfA_eq x1).symm.trans hz1v)) (Sum.inr.inj ((hfY_eq y2).symm.trans hz2v))
  refine ⟨K', hK'sub, by omega, ?_, ?_, ?_, by rw [hphiK', hEK']; exact hSphi, ?_⟩
  · haveI : Nonempty (K' : Set (Fin aR ⊕ Fin bR)) := ⟨iso (Classical.choice hSc.nonempty)⟩
    refine ⟨fun u v => ?_⟩; obtain ⟨P⟩ := hSc (iso.symm u) (iso.symm v)
    exact ⟨(P.map iso.toHom).copy (iso.apply_symm_apply u) (iso.apply_symm_apply v)⟩
  · intro x
    haveI : Nonempty ↑{z : (K' : Set (Fin aR ⊕ Fin bR)) | z ≠ x} := by
      obtain ⟨⟨z, hz⟩⟩ := (hS2c (iso.symm x)).nonempty
      exact ⟨⟨iso z, fun h => hz ((iso.symm_apply_apply z).symm.trans (congrArg (fun q => iso.symm q) h))⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
    obtain ⟨P⟩ := hS2c (iso.symm x) ⟨iso.symm u, fun h => hu (iso.symm.injective h)⟩ ⟨iso.symm v, fun h => hv (iso.symm.injective h)⟩
    let hom : (H.induce (S : Set _)).induce {z | z ≠ iso.symm x} →g (R.induce (K' : Set _)).induce {z | z ≠ x} :=
      { toFun := fun ⟨z, hz⟩ => ⟨iso z, fun h => hz ((iso.symm_apply_apply z).symm.trans (congrArg (fun q => iso.symm q) h))⟩
        map_rel' := fun h => iso.map_rel_iff.mpr h }
    exact ⟨(P.map hom).copy (Subtype.ext (iso.apply_symm_apply u)) (Subtype.ext (iso.apply_symm_apply v))⟩
  · intro x y hxy
    have hxy' : iso.symm x ≠ iso.symm y := fun h => hxy (iso.symm.injective h)
    haveI : Nonempty ↑{z : (K' : Set (Fin aR ⊕ Fin bR)) | z ≠ x ∧ z ≠ y} := by
      obtain ⟨⟨z, hz1, hz2⟩⟩ := (hS3c (iso.symm x) (iso.symm y) hxy').nonempty
      exact ⟨⟨iso z, fun h => hz1 ((iso.symm_apply_apply z).symm.trans (congrArg (fun q => iso.symm q) h)), fun h => hz2 ((iso.symm_apply_apply z).symm.trans (congrArg (fun q => iso.symm q) h))⟩⟩
    refine ⟨fun ⟨u, hu1, hu2⟩ ⟨v, hv1, hv2⟩ => ?_⟩
    obtain ⟨P⟩ := hS3c (iso.symm x) (iso.symm y) hxy'
      ⟨iso.symm u, fun h => hu1 (iso.symm.injective h), fun h => hu2 (iso.symm.injective h)⟩
      ⟨iso.symm v, fun h => hv1 (iso.symm.injective h), fun h => hv2 (iso.symm.injective h)⟩
    let hom : (H.induce (S : Set _)).induce {z | z ≠ iso.symm x ∧ z ≠ iso.symm y} →g (R.induce (K' : Set _)).induce {z | z ≠ x ∧ z ≠ y} :=
      { toFun := fun z => ⟨iso z.1, fun h => z.2.1 ((iso.symm_apply_apply z.1).symm.trans (congrArg (fun q => iso.symm q) h)), fun h => z.2.2 ((iso.symm_apply_apply z.1).symm.trans (congrArg (fun q => iso.symm q) h))⟩
        map_rel' := fun h => iso.map_rel_iff.mpr h }
    exact ⟨(P.map hom).copy (Subtype.ext (iso.apply_symm_apply u)) (Subtype.ext (iso.apply_symm_apply v))⟩
  · intro v hv; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv; have hdeg := hSdeg z hz
    have heq : (K'.filter (R.Adj (emb z).1)).card = (S.filter (H.Adj z)).card := by
      refine Finset.card_bij (fun w hw => emb.symm ⟨w, hK'sub (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw; rw [Finset.mem_filter] at hw ⊢; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw.1
        rw [emb.symm_apply_apply]; exact ⟨hq, (hadj z q).mpr hw.2⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val (emb.symm.injective h)
      · intro q hq; rw [Finset.mem_filter] at hq
        exact ⟨(emb q).1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq.1, (hadj z q).mp hq.2⟩, emb.symm_apply_apply q⟩
    rw [heq]; exact hdeg
private lemma phi2_init_lt {aR bR W0 D c1 T0 : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v, w v ≤ W0) (hc1 : W0 * D ≤ c1) (hn2 : 2 ≤ aR + bR)
    (hT : T0 ≤ bipEdgesIn R Finset.univ + ∑ v, w v)
    (harith : (aR + bR - 2) * c1 + 2 * W0 * D < T0 * D) :
    phi2 Finset.univ (fun v => c1 - D * w v) < D * bipEdgesIn R Finset.univ := by
  let u : Fin aR ⊕ Fin bR → ℕ := fun v => c1 - D * w v
  have hsum : (∑ v : Fin aR ⊕ Fin bR, u v) + D * (∑ v, w v) = (aR + bR) * c1 := by
    have h1 : ∀ v : Fin aR ⊕ Fin bR, u v + D * w v = c1 := fun v => by dsimp only [u]; have := hw v; have : D * w v ≤ W0 * D := (by nlinarith); omega
    calc (∑ v, u v) + D * (∑ v, w v) = ∑ v, (u v + D * w v) := by rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ _v : Fin aR ⊕ Fin bR, c1 := Finset.sum_congr rfl (fun v _ => h1 v)
      _ = (aR + bR) * c1 := by simp
  have hne : (Finset.univ : Finset (Fin aR ⊕ Fin bR)).offDiag.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by simp; omega : 1 < (Finset.univ : Finset (Fin aR ⊕ Fin bR)).card)
    exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
  obtain ⟨p, hp⟩ := hne
  have hmax_ge : 2 * (c1 - W0 * D) ≤ ((Finset.univ.offDiag.image fun q => u q.1 + u q.2).max.getD 0) := by
    obtain ⟨M, hM⟩ := Finset.max_of_nonempty (Finset.Nonempty.image ⟨p, hp⟩ (fun q => u q.1 + u q.2))
    rw [hM]; dsimp only [Option.getD]
    have hle : u p.1 + u p.2 ≤ M := by have h1 := Finset.le_max (Finset.mem_image_of_mem (fun q => u q.1 + u q.2) hp); rw [hM] at h1; exact WithBot.coe_le_coe.mp h1
    have hu1 : c1 - W0 * D ≤ u p.1 := by dsimp only [u]; have h1 : D * w p.1 ≤ W0 * D := (by have := hw p.1; nlinarith); omega
    have hu2 : c1 - W0 * D ≤ u p.2 := by dsimp only [u]; have h1 : D * w p.2 ≤ W0 * D := (by have := hw p.2; nlinarith); omega
    omega
  unfold phi2; dsimp only
  have hmul : (aR + bR - 2) * c1 + 2 * c1 = (aR + bR) * c1 := by
    have : aR + bR - 2 + 2 = aR + bR := by omega
    calc (aR + bR - 2) * c1 + 2 * c1 = (aR + bR - 2 + 2) * c1 := by ring
      _ = (aR + bR) * c1 := by rw [this]
  have hT' : T0 * D ≤ D * bipEdgesIn R Finset.univ + D * (∑ v, w v) := by
    have := Nat.mul_le_mul_right D hT; linarith
  dsimp only [u] at hsum hmax_ge
  have hw_sum : D * (∑ v : Fin aR ⊕ Fin bR, w v) ≤ (aR + bR - 2) * c1 + 2 * W0 * D := by
    have hsw : (∑ v : Fin aR ⊕ Fin bR, w v) ≤ (aR + bR) * W0 :=
      (Finset.sum_le_sum fun v _ => hw v).trans (by simp)
    have h1 : D * (∑ v : Fin aR ⊕ Fin bR, w v) ≤ (aR + bR) * (W0 * D) := by nlinarith
    have h2 : (aR + bR - 2) * (W0 * D) ≤ (aR + bR - 2) * c1 := Nat.mul_le_mul_left _ hc1
    have h3 : (aR + bR) * (W0 * D) = (aR + bR - 2) * (W0 * D) + 2 * W0 * D := by
      have : aR + bR = aR + bR - 2 + 2 := by omega
      calc (aR + bR) * (W0 * D) = (aR + bR - 2 + 2) * (W0 * D) := by rw [← this]
        _ = (aR + bR - 2) * (W0 * D) + 2 * W0 * D := by ring
    omega
  have hpos : 0 < D * bipEdgesIn R Finset.univ := by omega
  have h2w : 2 * (c1 - W0 * D) + 2 * (W0 * D) = 2 * c1 := by omega
  have h2a : 2 * (W0 * D) = 2 * W0 * D := by ring
  omega
private lemma phi2_on_S_lt {aR bR D c1 M_eff : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {S : Finset (Fin aR ⊕ Fin bR)} {we : Fin aR ⊕ Fin bR → ℕ}
    (hS2 : 2 ≤ S.card) (hwe : ∀ v ∈ S, we v ≤ M_eff) (hc1 : M_eff ≤ c1)
    (hT : (S.card - 2) * c1 + 2 * M_eff < D * bipEdgesIn R S + ∑ v ∈ S, we v) :
    phi2 S (fun v => c1 - we v) < D * bipEdgesIn R S := by
  let u : Fin aR ⊕ Fin bR → ℕ := fun v => c1 - we v
  have hsum : (∑ v ∈ S, u v) + (∑ v ∈ S, we v) = S.card * c1 := by
    calc (∑ v ∈ S, u v) + (∑ v ∈ S, we v) = ∑ v ∈ S, (u v + we v) := (Finset.sum_add_distrib).symm
      _ = ∑ _ ∈ S, c1 := Finset.sum_congr rfl fun v hv => by dsimp only [u]; have := hwe v hv; omega
      _ = S.card * c1 := by simp
  have hne : S.offDiag.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
  obtain ⟨p, hp⟩ := hne; have hp' := Finset.mem_offDiag.mp hp
  have hmax_ge : 2 * (c1 - M_eff) ≤ ((S.offDiag.image fun q => u q.1 + u q.2).max.getD 0) := by
    obtain ⟨M, hM⟩ := Finset.max_of_nonempty (Finset.Nonempty.image ⟨p, hp⟩ (fun q => u q.1 + u q.2))
    rw [hM]; dsimp only [Option.getD]
    have hle := Finset.le_max_of_eq (Finset.mem_image_of_mem _ hp) hM
    have h1 := hwe p.1 hp'.1; have h2 := hwe p.2 hp'.2.1; dsimp only [u] at hle; omega
  unfold phi2; dsimp only
  have hmul : (S.card - 2) * c1 + 2 * c1 = S.card * c1 := by
    have : S.card - 2 + 2 = S.card := by omega
    calc (S.card - 2) * c1 + 2 * c1 = (S.card - 2 + 2) * c1 := by ring
      _ = S.card * c1 := by rw [this]
  dsimp only [u] at hsum hmax_ge
  have hwe_sum : (∑ v ∈ S, we v) ≤ (S.card - 2) * c1 + 2 * M_eff := by
    have h1 : (∑ v ∈ S, we v) ≤ S.card * M_eff := (Finset.sum_le_sum fun v hv => hwe v hv).trans (by simp)
    have h2 : (S.card - 2) * M_eff ≤ (S.card - 2) * c1 := Nat.mul_le_mul_left _ hc1
    have h3 : S.card * M_eff = (S.card - 2) * M_eff + 2 * M_eff := by
      have : S.card = S.card - 2 + 2 := by omega
      calc S.card * M_eff = (S.card - 2 + 2) * M_eff := by rw [← this]
        _ = (S.card - 2) * M_eff + 2 * M_eff := by ring
    omega
  have hpos : 0 < D * bipEdgesIn R S := by omega
  have h2m : 2 * (c1 - M_eff) + 2 * M_eff = 2 * c1 := by omega
  omega
private lemma bud_of_pointwise_pen {V : Type*} [DecidableEq V]
    {K : Finset V} {u w pen : V → ℕ} {c B : ℕ} {env : List ℕ}
    (hpw : ∀ v ∈ K, c ≤ u v + env.getD (w v) 0 + pen v)
    (hpen : (∑ v ∈ K, pen v) ≤ B)
    (D2 : Finset V) (hsub : D2 ⊆ K) (hc : D2.card = 2) :
    (K.card - 2) * c ≤ (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, env.getD (w v) 0) + B := by
  have hcard : (K \ D2).card = K.card - 2 := by rw [Finset.card_sdiff_of_subset hsub, hc]
  have hsum : (K.card - 2) * c ≤ (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, env.getD (w v) 0) + (∑ v ∈ K \ D2, pen v) := by
    calc (K.card - 2) * c = ∑ _ ∈ K \ D2, c := by rw [Finset.sum_const, smul_eq_mul, hcard]
      _ ≤ ∑ v ∈ K \ D2, (u v + env.getD (w v) 0 + pen v) := Finset.sum_le_sum fun v hv => hpw v (Finset.mem_sdiff.mp hv).1
      _ = (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, env.getD (w v) 0) + (∑ v ∈ K \ D2, pen v) := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hpen_le : (∑ v ∈ K \ D2, pen v) ≤ B := (Finset.sum_le_sum_of_subset Finset.sdiff_subset).trans hpen
  omega
private def checkMonoEnv (W0 : ℕ) (env : List ℕ) : Bool :=
  (List.range (W0 + 1)).all fun j => (List.range (j + 1)).all fun i => decide (env.getD i 0 ≤ env.getD j 0)
private lemma mono_of_checkMonoEnv {W0 : ℕ} {env : List ℕ}
    (hchk : checkMonoEnv W0 env = true) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ W0) :
    env.getD i 0 ≤ env.getD j 0 :=
  decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk j (List.mem_range.mpr (by omega))) i (List.mem_range.mpr (by omega)))
private lemma close_case1_oriented_m {m aR bR s big d delta W0 D c_num u_min req_max : ℕ}
    (hghlm : BipGHLM) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v, w v ≤ W0)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < m + d → forb r = true → ∃ h : ℕ, m ≤ h ∧ h < m + d ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT (m + d) d forb (w x))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < m + d → forb r = true → ∃ h : ℕ, m ≤ h ∧ h < m + d ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT (m + d) d forb (w x) ∧ w x ≤ exactMaxT (m + d) d (fun r => forb ((m + d - r) % (m + d))) (w y))
    {K : Finset (Fin aR ⊕ Fin bR)} {H : SimpleGraph (Fin s ⊕ Fin big)}
    (eo : (Fin s ⊕ Fin big) ≃ (K : Set (Fin aR ⊕ Fin bR)))
    (hadj : ∀ u v, H.Adj u v ↔ R.Adj (eo u).1 (eo v).1)
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hsideA : ∀ x1 x2 : Fin s, (eo (Sum.inl x1)).1.isLeft = (eo (Sum.inl x2)).1.isLeft)
    (hsideY : ∀ y1 y2 : Fin big, (eo (Sum.inr y1)).1.isLeft = (eo (Sum.inr y2)).1.isLeft)
    (hsideOpp : ∀ (x : Fin s) (y : Fin big), ((eo (Sum.inl x)).1.isLeft ∧ (eo (Sum.inr y)).1.isRight) ∨ ((eo (Sum.inl x)).1.isRight ∧ (eo (Sum.inr y)).1.isLeft))
    (hdel2 : 2 ≤ delta) (hs_del : delta ≤ s) (hs_lt : s < m) (hs_big : s ≤ big)
    (hH2c : H.Connected ∧ ∀ v : Fin s ⊕ Fin big, (H.induce {z | z ≠ v}).Connected)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card)
    {u cost1 cost2 : Fin aR ⊕ Fin bR → ℕ}
    (hu_min : ∀ v ∈ K, u_min ≤ u v)
    (hphiH : phi2 Finset.univ (fun z => u (eo z).1) < D * bipEdgesIn H Finset.univ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (hc1 : ∀ v ∈ K, cost1 v ≤ env1.getD (w v) 0) (hc2 : ∀ v ∈ K, cost2 v ≤ env2.getD (w v) 0)
    (hmono1 : ∀ i j, i ≤ j → j ≤ W0 → env1.getD i 0 ≤ env1.getD j 0)
    (hmono2 : ∀ i j, i ≤ j → j ≤ W0 → env2.getD i 0 ≤ env2.getD j 0)
    (hbud1 : ∀ D2 : Finset (Fin aR ⊕ Fin bR), D2 ⊆ K → D2.card = 2 → (K.card - 2) * c_num ≤ (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, cost1 v) + B1)
    (hbud2 : ∀ D2 : Finset (Fin aR ⊕ Fin bR), D2 ⊆ K → D2.card = 2 → (K.card - 2) * c_num ≤ (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, cost2 v) + B2)
    (hreq : req_max = 0 ∨ ∃ v ∈ K, req_max ≤ w v)
    (stA stY oa oj_raw oj_cap : List ℕ) (zh_tbls : List (List ℕ)) (st2cA st2cY : ℕ → ℕ → List ℕ)
    (hstA_len : W0 < stA.length) (hstY_len : W0 < stY.length) (hoa_len : W0 < oa.length) (hoj_raw_len : W0 < oj_raw.length)
    (hstA_chk : checkSameTradeTable m d W0 (delta - 1) 1 (s - (delta - 1)) stA = true)
    (hstY_chk : checkSameTradeTable m d W0 (delta - 1) 1 (s - (delta - 1) + 1) stY = true)
    (hoa_chk : checkOppTradeTable m d W0 (delta - 1) 2 (s - (delta - 1) + 1) false oa = true)
    (hoj_raw_chk : checkOppTradeTable m d W0 (delta - 1) 2 (s - (delta - 1) + 1) true oj_raw = true)
    (hoj_cap_ok : ∀ (x : Fin s) (y : Fin big), H.Adj (Sum.inl x) (Sum.inr y) →
      w (eo (Sum.inr y)).1 ≤ oj_raw.getD (w (eo (Sum.inl x)).1) 0 → w (eo (Sum.inl x)).1 ≤ oj_raw.getD (w (eo (Sum.inr y)).1) 0 →
      w (eo (Sum.inr y)).1 ≤ oj_cap.getD (w (eo (Sum.inl x)).1) W0 ∧ w (eo (Sum.inl x)).1 ≤ oj_cap.getD (w (eo (Sum.inr y)).1) W0)
    (hzh_len : ∀ kk, 1 ≤ kk → kk ≤ s → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_chk : ∀ kk, 1 ≤ kk → kk ≤ s → checkSameTradeTable m d W0 kk 1 1 (zh_tbls.getD kk []) = true)
    (hst2c_len : ∀ a0 t0, t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 → W0 < (st2cA a0 t0).length ∧ W0 < (st2cY a0 t0).length)
    (hst2c_chk : ∀ a0 t0, t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      checkSameTradeTable m d W0 (t0 - 1) 1 (a0 - t0 + 1) (st2cA a0 t0) = true ∧
      checkSameTradeTable m d W0 (t0 - 1) 1 (a0 - t0 + 2) (st2cY a0 t0) = true)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ))
    (hchk : checkCase1PairWit s big delta W0 D c_num u_min req_max env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub = true) : False := by
  have hKcard : K.card = s + big := by have := Fintype.card_congr eo; simp at this; omega
  have hdegH : ∀ v : Fin s ⊕ Fin big, delta ≤ (Finset.univ.filter fun q => H.Adj v q).card := by
    intro v; cases v with
    | inl x =>
      have heq : (Finset.univ.filter fun q => H.Adj (Sum.inl x) q).card = (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card := by
        refine Finset.card_bij (fun q _ => match q with | Sum.inr y => y | Sum.inl _ => ⟨0, by omega⟩) ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_filter] at hq ⊢; cases q with
          | inl _ => exfalso; rcases hHb _ _ hq.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
          | inr y => exact ⟨Finset.mem_univ _, hq.2⟩
        · intro q1 h1 q2 h2 h; rw [Finset.mem_filter] at h1 h2; cases q1 with
          | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
          | inr y1 => cases q2 with
            | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
            | inr y2 => exact congrArg Sum.inr h
        · intro y hy; rw [Finset.mem_filter] at hy; exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩
      rw [heq]; exact hdegA x
    | inr y =>
      have heq : (Finset.univ.filter fun q => H.Adj (Sum.inr y) q).card = (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card := by
        refine Finset.card_bij (fun q _ => match q with | Sum.inl x => x | Sum.inr _ => ⟨0, by omega⟩) ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_filter] at hq ⊢; cases q with
          | inr _ => exfalso; rcases hHb _ _ hq.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
          | inl x => exact ⟨Finset.mem_univ _, hq.2.symm⟩
        · intro q1 h1 q2 h2 h; rw [Finset.mem_filter] at h1 h2; cases q1 with
          | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
          | inl x1 => cases q2 with
            | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
            | inl x2 => exact congrArg Sum.inl h
        · intro x hx; rw [Finset.mem_filter] at hx; exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.symm⟩, rfl⟩
      rw [heq]; exact hdegB y
  have hstA_prop : ∀ x1 x2 : Fin s, x1 ≠ x2 → w (eo (Sum.inl x2)).1 ≤ stA.getD (w (eo (Sum.inl x1)).1) 0 := by
    intro x1 x2 hne
    obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (Sum.inl x1) (Sum.inl x2) (fun h => hne (Sum.inl.inj h))
    obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
    have heven : ℓ % 2 = 0 := by have := (bip_walk_parity hHb P0).mp rfl; rw [hP0l] at this; omega
    obtain ⟨Pmax, hPmp, hPml⟩ := hPex (delta - 2) (by omega)
    have hwl := (walk_len_le_two_sides hHb Pmax hPmp).1 rfl rfl
    let l0 := ℓ / 2
    refine same_trade_of_table hw htrade_same stA hstA_chk (fun h => hne (Sum.inl.inj (eo.injective (Subtype.ext h)))) (hsideA x1 x2)
      (by have := hw (eo (Sum.inl x1)).1; omega) l0 (by omega) (by omega) (by omega) fun j hj => ?_
    obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp
    exact ⟨Q, hQp, by omega⟩
  have hstY_prop : ∀ y1 y2 : Fin big, y1 ≠ y2 → w (eo (Sum.inr y2)).1 ≤ stY.getD (w (eo (Sum.inr y1)).1) 0 := by
    intro y1 y2 hne
    obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (Sum.inr y1) (Sum.inr y2) (fun h => hne (Sum.inr.inj h))
    obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
    have heven : ℓ % 2 = 0 := by have := (bip_walk_parity hHb P0).mp rfl; rw [hP0l] at this; omega
    obtain ⟨Pmax, hPmp, hPml⟩ := hPex (delta - 2) (by omega)
    have hwl := (walk_len_le_two_sides hHb Pmax hPmp).2.1 rfl rfl
    let l0 := ℓ / 2
    refine same_trade_of_table hw htrade_same stY hstY_chk (fun h => hne (Sum.inr.inj (eo.injective (Subtype.ext h)))) (hsideY y1 y2)
      (by have := hw (eo (Sum.inr y1)).1; omega) l0 (by omega) (by omega) (by omega) fun j hj => ?_
    obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp
    exact ⟨Q, hQp, by omega⟩
  have hoa_prop : ∀ (x : Fin s) (y : Fin big), w (eo (Sum.inr y)).1 ≤ oa.getD (w (eo (Sum.inl x)).1) 0 ∧ w (eo (Sum.inl x)).1 ≤ oa.getD (w (eo (Sum.inr y)).1) 0 := by
    intro x y
    obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (Sum.inl x) (Sum.inr y) (by simp)
    obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
    have hodd : ℓ % 2 = 1 := by have hpar := bip_walk_parity hHb P0; have hne0 : ℓ % 2 ≠ 0 := (by intro h0; have := hpar.mpr (by rw [hP0l]; omega); simp at this); omega
    obtain ⟨Pmax, hPmp, hPml⟩ := hPex (delta - 2) (by omega)
    have hwl := (walk_len_le_two_sides hHb Pmax hPmp).2.2 (by simp)
    let l0 := (ℓ + 1) / 2
    rcases hsideOpp x y with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
    · exact opp_trade_of_table hw htrade_opp oa hoa_chk hxl hyr (by have := hw (eo (Sum.inl x)).1; omega) (by have := hw (eo (Sum.inr y)).1; omega) (fun h => by cases h) l0 (by omega) (by omega) (by omega) fun j hj => by
        obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
    · have h := opp_trade_of_table hw htrade_opp oa hoa_chk hyl hxr (by have := hw (eo (Sum.inr y)).1; omega) (by have := hw (eo (Sum.inl x)).1; omega) (fun h => by cases h) l0 (by omega) (by omega) (by omega) fun j hj => by
        obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q.reverse, hQp.reverse, by simp [hQl, hPl]; omega⟩
      exact ⟨h.2, h.1⟩
  have hoj_prop : ∀ (x : Fin s) (y : Fin big), H.Adj (Sum.inl x) (Sum.inr y) →
      w (eo (Sum.inr y)).1 ≤ oj_cap.getD (w (eo (Sum.inl x)).1) W0 ∧ w (eo (Sum.inl x)).1 ≤ oj_cap.getD (w (eo (Sum.inr y)).1) W0 := by
    intro x y hxy
    obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (Sum.inl x) (Sum.inr y) (by simp)
    obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
    have hodd : ℓ % 2 = 1 := by have hpar := bip_walk_parity hHb P0; have hne0 : ℓ % 2 ≠ 0 := (by intro h0; have := hpar.mpr (by rw [hP0l]; omega); simp at this); omega
    obtain ⟨Pmax, hPmp, hPml⟩ := hPex (delta - 2) (by omega)
    have hwl := (walk_len_le_two_sides hHb Pmax hPmp).2.2 (by simp)
    let l0 := (ℓ + 1) / 2
    have hraw : w (eo (Sum.inr y)).1 ≤ oj_raw.getD (w (eo (Sum.inl x)).1) 0 ∧ w (eo (Sum.inl x)).1 ≤ oj_raw.getD (w (eo (Sum.inr y)).1) 0 := by
      rcases hsideOpp x y with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
      · exact opp_trade_of_table hw htrade_opp oj_raw hoj_raw_chk hxl hyr (by have := hw (eo (Sum.inl x)).1; omega) (by have := hw (eo (Sum.inr y)).1; omega) (fun _ => (hadj _ _).mp hxy) l0 (by omega) (by omega) (by omega) fun j hj => by
          obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
      · have h := opp_trade_of_table hw htrade_opp oj_raw hoj_raw_chk hyl hxr (by have := hw (eo (Sum.inr y)).1; omega) (by have := hw (eo (Sum.inl x)).1; omega) (fun _ => ((hadj _ _).mp hxy).symm) l0 (by omega) (by omega) (by omega) fun j hj => by
          obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q.reverse, hQp.reverse, by simp [hQl, hPl]; omega⟩
        exact ⟨h.2, h.1⟩
    exact hoj_cap_ok x y hxy hraw.1 hraw.2
  let uH : Fin s ⊕ Fin big → ℕ := fun z => u (eo z).1
  have hne_od : (Finset.univ : Finset (Fin s ⊕ Fin big)).offDiag.Nonempty := by
    have h2 : 1 < (Finset.univ : Finset (Fin s ⊕ Fin big)).card := by simp; omega
    obtain ⟨z1, hz1, z2, hz2, hne⟩ := Finset.one_lt_card.mp h2
    exact ⟨(z1, z2), Finset.mem_offDiag.mpr ⟨hz1, hz2, hne⟩⟩
  obtain ⟨M, hM⟩ := Finset.max_of_nonempty (hne_od.image fun p => uH p.1 + uH p.2)
  have hmem := Finset.mem_of_max hM; rw [Finset.mem_image] at hmem
  obtain ⟨⟨z1, z2⟩, hp, hpeq⟩ := hmem; have hp' := Finset.mem_offDiag.mp hp; have hz12 : z1 ≠ z2 := hp'.2.2
  let D_H : Finset (Fin s ⊕ Fin big) := {z1, z2}
  let DA : Finset (Fin s) := Finset.univ.filter fun x => Sum.inl x ∈ D_H
  let DY : Finset (Fin big) := Finset.univ.filter fun y => Sum.inr y ∈ D_H
  let D2 : Finset (Fin aR ⊕ Fin bR) := {(eo z1).1, (eo z2).1}
  have hD_H_card : D_H.card = 2 := Finset.card_pair hz12
  have hdrop2 : DA.card + DY.card = 2 := by
    have heq : D_H.card = DA.card + DY.card := by
      have hdisj : Disjoint (DA.image Sum.inl) (DY.image Sum.inr) := Finset.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y, _, h⟩ := Finset.mem_image.mp h2; cases h
      have hun : D_H = DA.image Sum.inl ∪ DY.image Sum.inr := by ext z; cases z with | inl x => simp [DA] | inr y => simp [DY]
      rw [hun, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_image_of_injective _ Sum.inr_injective]
    omega
  have hD2_sub : D2 ⊆ K := by intro v hv; simp only [D2, Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl; exact (eo z1).2; exact (eo z2).2
  have hD2_card : D2.card = 2 := Finset.card_pair (fun h => hz12 (eo.injective (Subtype.ext h)))
  have hsum_sdiff_eq : ∀ f : Fin aR ⊕ Fin bR → ℕ,
      (∑ v ∈ K \ D2, f v) = (∑ x ∈ Finset.univ \ DA, f (eo (Sum.inl x)).1) + (∑ y ∈ Finset.univ \ DY, f (eo (Sum.inr y)).1) := by
    intro f
    have h1 : (∑ v ∈ K \ D2, f v) = ∑ z ∈ Finset.univ \ D_H, f (eo z).1 := by
      symm; refine Finset.sum_bij (fun z _ => (eo z).1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro z hz; rw [Finset.mem_sdiff] at hz ⊢; refine ⟨(eo z).2, fun h => hz.2 ?_⟩
        simp only [D2, D_H, Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h; exact Or.inl (eo.injective (Subtype.ext h)); exact Or.inr (eo.injective (Subtype.ext h))
      · intro a _ b _ h; exact eo.injective (Subtype.ext h)
      · intro v hv; rw [Finset.mem_sdiff] at hv
        refine ⟨eo.symm ⟨v, hv.1⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hv.2 ?_⟩, congrArg Subtype.val (eo.apply_symm_apply ⟨v, hv.1⟩)⟩
        simp only [D2, D_H, Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h
        · left; exact congrArg Subtype.val ((eo.apply_symm_apply ⟨v, hv.1⟩).symm.trans (congrArg eo h))
        · right; exact congrArg Subtype.val ((eo.apply_symm_apply ⟨v, hv.1⟩).symm.trans (congrArg eo h))
    rw [h1]
    have hdisj : Disjoint ((Finset.univ \ DA).image Sum.inl) ((Finset.univ \ DY).image Sum.inr) :=
      Finset.disjoint_left.mpr fun z ha hb => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, _, h⟩ := Finset.mem_image.mp hb; cases h
    have hun : Finset.univ \ D_H = (Finset.univ \ DA).image Sum.inl ∪ (Finset.univ \ DY).image Sum.inr := by
      ext z; cases z with | inl x => simp [DA] | inr y => simp [DY]
    rw [hun, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h), Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
  have hphi_eq_sdiff : phi2 Finset.univ uH = ∑ v ∈ K \ D2, u v := by
    have hsum_split : (∑ z : Fin s ⊕ Fin big, uH z) = (∑ z ∈ Finset.univ \ D_H, uH z) + (uH z1 + uH z2) := by
      rw [← Finset.sum_pair hz12, Finset.sum_sdiff (Finset.subset_univ D_H)]
    have hphi_val : phi2 Finset.univ uH = (∑ z : Fin s ⊕ Fin big, uH z) - (uH z1 + uH z2) := by unfold phi2; rw [hM, ← hpeq]; rfl
    have hsum_sdiff_u : (∑ z ∈ Finset.univ \ D_H, uH z) = ∑ v ∈ K \ D2, u v := by
      have h2 := hsum_sdiff_eq u
      have hdisj : Disjoint ((Finset.univ \ DA).image Sum.inl) ((Finset.univ \ DY).image Sum.inr) :=
        Finset.disjoint_left.mpr fun z ha hb => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, _, h⟩ := Finset.mem_image.mp hb; cases h
      have hun : Finset.univ \ D_H = (Finset.univ \ DA).image Sum.inl ∪ (Finset.univ \ DY).image Sum.inr := by
        ext z; cases z with | inl x => simp [DA] | inr y => simp [DY]
      rw [h2, hun, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h), Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    omega
  have humin_lt : (s + big - 2) * u_min < D * bipEdgesIn H Finset.univ := by
    have h1 : (K.card - 2) * u_min ≤ ∑ v ∈ K \ D2, u v := by
      have hc : (K \ D2).card = K.card - 2 := by rw [Finset.card_sdiff_of_subset hD2_sub, hD2_card]
      calc (K.card - 2) * u_min = ∑ _ ∈ K \ D2, u_min := by rw [Finset.sum_const, smul_eq_mul, hc]
        _ ≤ ∑ v ∈ K \ D2, u v := Finset.sum_le_sum fun v hv => hu_min v (Finset.mem_sdiff.mp hv).1
    have hlt : ∑ v ∈ K \ D2, u v < D * bipEdgesIn H Finset.univ := by rw [← hphi_eq_sdiff]; exact hphiH
    rw [hKcard] at h1; omega
  have hrhs1 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ +
      (∑ x ∈ Finset.univ \ DA, cost1 (eo (Sum.inl x)).1) + (∑ y ∈ Finset.univ \ DY, cost1 (eo (Sum.inr y)).1) + B1 := by
    have h1 := hbud1 D2 hD2_sub hD2_card
    have hlt : ∑ v ∈ K \ D2, u v < D * bipEdgesIn H Finset.univ := by rw [← hphi_eq_sdiff]; exact hphiH
    rw [hKcard, hsum_sdiff_eq cost1] at h1; omega
  have hrhs2 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ +
      (∑ x ∈ Finset.univ \ DA, cost2 (eo (Sum.inl x)).1) + (∑ y ∈ Finset.univ \ DY, cost2 (eo (Sum.inr y)).1) + B2 := by
    have h1 := hbud2 D2 hD2_sub hD2_card
    have hlt : ∑ v ∈ K \ D2, u v < D * bipEdgesIn H Finset.univ := by rw [← hphi_eq_sdiff]; exact hphiH
    rw [hKcard, hsum_sdiff_eq cost2] at h1; omega
  refine close_case1_pair_wit hghlm htz hHb hdel2 (by omega) (by omega) hdegA hdegB
    env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY
    (fun x => hc1 _ (eo (Sum.inl x)).2) (fun y => hc1 _ (eo (Sum.inr y)).2) hmono1
    (fun x => hc2 _ (eo (Sum.inl x)).2) (fun y => hc2 _ (eo (Sum.inr y)).2) hmono2
    (fun x => hw _) (fun y => hw _)
    (by rcases hreq with rfl | ⟨v, hv, hvw⟩
        · exact Or.inl rfl
        · right; cases hz : eo.symm ⟨v, hv⟩ with
          | inl x => left; refine ⟨x, ?_⟩; have h1 : (eo (Sum.inl x)).1 = v := by rw [← hz]; exact congrArg Subtype.val (eo.apply_symm_apply ⟨v, hv⟩)
                     rwa [h1]
          | inr y => right; refine ⟨y, ?_⟩; have h1 : (eo (Sum.inr y)).1 = v := by rw [← hz]; exact congrArg Subtype.val (eo.apply_symm_apply ⟨v, hv⟩)
                     rwa [h1])
    hstA_prop hstY_prop hoa_prop hoj_prop hstA_len hstY_len hst2c_len hzh_len ?_ ?_ ?_ ?_ DA DY hdrop2 humin_lt hrhs1 hrhs2 t1 sub hchk
  · intro kk x1 x2 hne hk1 hks hpaths
    refine same_trade_of_table hw htrade_same (zh_tbls.getD kk []) (hzh_chk kk hk1 hks)
      (fun h => hne (Sum.inl.inj (eo.injective (Subtype.ext h)))) (hsideA x1 x2)
      (by have := hw (eo (Sum.inl x1)).1; have := (hzh_len kk hk1 hks).1; omega) 1 (le_refl 1) (le_refl 1) (le_refl 1) ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths (1 + j) (by omega) (by omega)
    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
  · intro kk y1 y2 hne hk1 hks hpaths
    refine same_trade_of_table hw htrade_same (zh_tbls.getD kk []) (hzh_chk kk hk1 hks)
      (fun h => hne (Sum.inr.inj (eo.injective (Subtype.ext h)))) (hsideY y1 y2)
      (by have := hw (eo (Sum.inr y1)).1; have := (hzh_len kk hk1 hks).1; omega) 1 (le_refl 1) (le_refl 1) (le_refl 1) ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths (1 + j) (by omega) (by omega)
    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
  · intro a0 t0 x1 x2 hne hta has ht2 h2t hpaths
    obtain ⟨l0, hl01, hl0hi, hps⟩ := hpaths
    refine same_trade_of_table hw htrade_same (st2cA a0 t0) (hst2c_chk a0 t0 hta has ht2 h2t).1
      (fun h => hne (Sum.inl.inj (eo.injective (Subtype.ext h)))) (hsideA x1 x2)
      (by have := hw (eo (Sum.inl x1)).1; have := (hst2c_len a0 t0 hta has ht2 h2t).1; omega) l0 hl01 (by omega) hl01 ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hps j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
  · intro a0 t0 y1 y2 hne hta has ht2 h2t hpaths
    obtain ⟨l0, hl01, hl0hi, hps⟩ := hpaths
    refine same_trade_of_table hw htrade_same (st2cY a0 t0) (hst2c_chk a0 t0 hta has ht2 h2t).2
      (fun h => hne (Sum.inr.inj (eo.injective (Subtype.ext h)))) (hsideY y1 y2)
      (by have := hw (eo (Sum.inr y1)).1; have := (hst2c_len a0 t0 hta has ht2 h2t).2; omega) l0 hl01 (by omega) hl01 ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hps j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
private lemma close_case1_top2_box_m {m aCap aR bR d delta W0 D c_num u_min req_max : ℕ}
    (hghlm : BipGHLM) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w u : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hw : ∀ v, w v ≤ W0)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < m + d → forb r = true → ∃ h : ℕ, m ≤ h ∧ h < m + d ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT (m + d) d forb (w x))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < m + d → forb r = true → ∃ h : ℕ, m ≤ h ∧ h < m + d ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT (m + d) d forb (w x) ∧ w x ≤ exactMaxT (m + d) d (fun r => forb ((m + d - r) % (m + d))) (w y))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdel2 : 2 ≤ delta) (haR : aR ≤ aCap) (hbR : bR ≤ aCap)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (hu_min : ∀ v ∈ K, u_min ≤ u v)
    (hKphi : phi2 K u < D * bipEdgesIn R K)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ) (pen1 pen2 : Fin aR ⊕ Fin bR → ℕ)
    (hmono1 : checkMonoEnv W0 env1 = true) (hmono2 : checkMonoEnv W0 env2 = true)
    (hpw1 : ∀ v ∈ K, c_num ≤ u v + env1.getD (w v) 0 + pen1 v) (hpen1 : (∑ v ∈ K, pen1 v) ≤ B1)
    (hpw2 : ∀ v ∈ K, c_num ≤ u v + env2.getD (w v) 0 + pen2 v) (hpen2 : (∑ v ∈ K, pen2 v) ≤ B2)
    (hreq : req_max = 0 ∨ ∃ v ∈ K, req_max ≤ w v)
    (oj_ov : List ℕ) (hoj_ov_len : W0 < oj_ov.length)
    (hoj_ov_ok : ∀ x ∈ K, ∀ y ∈ K, R.Adj x y → w y ≤ oj_ov.getD (w x) W0)
    (hs_lt : min (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card < m)
    (stA_fn stY_fn oa_fn oj_raw_fn : ℕ → List ℕ)
    (zh_tbls : List (List ℕ)) (st2cA st2cY : ℕ → ℕ → List ℕ)
    (hzh_len : ∀ kk, 1 ≤ kk → kk < m → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_chk : ∀ kk, 1 ≤ kk → kk < m → checkSameTradeTable m d W0 kk 1 1 (zh_tbls.getD kk []) = true)
    (hst2c_len : ∀ a0 t0, t0 ≤ a0 → a0 < m → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 → W0 < (st2cA a0 t0).length ∧ W0 < (st2cY a0 t0).length)
    (hst2c_chk : ∀ a0 t0, t0 ≤ a0 → a0 < m → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      checkSameTradeTable m d W0 (t0 - 1) 1 (a0 - t0 + 1) (st2cA a0 t0) = true ∧
      checkSameTradeTable m d W0 (t0 - 1) 1 (a0 - t0 + 2) (st2cY a0 t0) = true)
    (hdwd_ok : ∀ s : ℕ, delta ≤ s → s < m →
      W0 < (stA_fn s).length ∧ W0 < (stY_fn s).length ∧ W0 < (oa_fn s).length ∧ W0 < (oj_raw_fn s).length ∧
      checkSameTradeTable m d W0 (delta - 1) 1 (s - (delta - 1)) (stA_fn s) = true ∧
      checkSameTradeTable m d W0 (delta - 1) 1 (s - (delta - 1) + 1) (stY_fn s) = true ∧
      checkOppTradeTable m d W0 (delta - 1) 2 (s - (delta - 1) + 1) false (oa_fn s) = true ∧
      checkOppTradeTable m d W0 (delta - 1) 2 (s - (delta - 1) + 1) true (oj_raw_fn s) = true)
    (hstage_ok : ∀ s big : ℕ, delta ≤ s → s < m → s ≤ big → big ≤ aCap →
      s = min (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card →
      big = max (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card →
      ∃ t1 sub, checkCase1PairWit s big delta W0 D c_num u_min req_max env1 B1 env2 B2
        (stA_fn s) (stY_fn s) (oa_fn s) (listMin (oj_raw_fn s) oj_ov) zh_tbls st2cA st2cY t1 sub = true) : False := by
  obtain ⟨H0, emb0, hadj0, hisL0, hH0b, hKcard0, hE0eq, hdegH0, _, _⟩ := extract_bip_sub R hRb K
  let aK := (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card
  let bK := (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card
  have hKL0 : (K.filter (·.isLeft)).card = aK :=
    Finset.card_bij (fun v hv => match v with | Sum.inl x => x | Sum.inr _ => False.elim (by have := (Finset.mem_filter.mp hv).2; cases this))
      (fun v hv => by rw [Finset.mem_filter] at hv ⊢; cases v with | inl x => exact ⟨Finset.mem_univ _, hv.1⟩ | inr _ => cases hv.2)
      (fun v1 h1 v2 h2 h => by rw [Finset.mem_filter] at h1 h2; cases v1 with | inl _ => (cases v2 with | inl _ => exact congrArg Sum.inl h | inr _ => cases h2.2) | inr _ => cases h1.2)
      (fun x hx => by rw [Finset.mem_filter] at hx; exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨hx.2, rfl⟩, rfl⟩)
  have hKR0 : (K.filter (·.isRight)).card = bK :=
    Finset.card_bij (fun v hv => match v with | Sum.inr y => y | Sum.inl _ => False.elim (by have := (Finset.mem_filter.mp hv).2; cases this))
      (fun v hv => by rw [Finset.mem_filter] at hv ⊢; cases v with | inr y => exact ⟨Finset.mem_univ _, hv.1⟩ | inl _ => cases hv.2)
      (fun v1 h1 v2 h2 h => by rw [Finset.mem_filter] at h1 h2; cases v1 with | inr _ => (cases v2 with | inr _ => exact congrArg Sum.inr h | inl _ => cases h2.2) | inl _ => cases h1.2)
      (fun y hy => by rw [Finset.mem_filter] at hy; exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨hy.2, rfl⟩, rfl⟩)
  have haK_le : aK ≤ aCap := ((Finset.card_le_univ _).trans (by simp)).trans haR
  have hbK_le : bK ≤ aCap := ((Finset.card_le_univ _).trans (by simp)).trans hbR
  have haK_pos : 0 < aK := by
    by_contra h0; obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by have := hKdeg v hv; omega : 0 < (K.filter (R.Adj v)).card)
    rw [Finset.mem_filter] at hq
    rcases hRb v q hq.2 with ⟨hl, _⟩ | ⟨_, hl⟩
    · cases v with | inl x => exact absurd (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩) (by omega) | inr _ => cases hl
    · cases q with | inl x => exact absurd (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1⟩⟩) (by omega) | inr _ => cases hl
  have hbK_pos : 0 < bK := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp haK_pos
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by have := hKdeg (Sum.inl x0) (Finset.mem_filter.mp hx0).2; omega : 0 < (K.filter (R.Adj (Sum.inl x0))).card)
    rw [Finset.mem_filter] at hq
    rcases hRb _ _ hq.2 with ⟨_, hr⟩ | ⟨hr, _⟩
    · cases q with | inl _ => cases hr | inr y => exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1⟩⟩
    · cases hr
  have haK_del : delta ≤ aK := by
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hbK_pos
    have hsub : K.filter (R.Adj (Sum.inr y0)) ⊆ K.filter (·.isLeft) := fun z hz => by
      rw [Finset.mem_filter] at hz ⊢; refine ⟨hz.1, ?_⟩; rcases hRb _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩; cases hl; exact hl
    exact (hKdeg _ (Finset.mem_filter.mp hy0).2).trans ((Finset.card_le_card hsub).trans_eq hKL0)
  have hbK_del : delta ≤ bK := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp haK_pos
    have hsub : K.filter (R.Adj (Sum.inl x0)) ⊆ K.filter (·.isRight) := fun z hz => by
      rw [Finset.mem_filter] at hz ⊢; refine ⟨hz.1, ?_⟩; rcases hRb _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩; exact hr; cases hr
    exact (hKdeg _ (Finset.mem_filter.mp hx0).2).trans ((Finset.card_le_card hsub).trans_eq hKR0)
  have hH0_2c := two_conn_of_iso emb0 hadj0 hKc hK2c
  have hbud1 := bud_of_pointwise_pen hpw1 hpen1
  have hbud2 := bud_of_pointwise_pen hpw2 hpen2
  have hoj_min : ∀ (s : ℕ) (hs1 : delta ≤ s) (hs2 : s < m) (x y : Fin aR ⊕ Fin bR), x ∈ K → y ∈ K → R.Adj x y →
      w y ≤ (oj_raw_fn s).getD (w x) 0 → w x ≤ (oj_raw_fn s).getD (w y) 0 →
      w y ≤ (listMin (oj_raw_fn s) oj_ov).getD (w x) W0 ∧ w x ≤ (listMin (oj_raw_fn s) oj_ov).getD (w y) W0 := by
    intro s hs1 hs2 x y hx hy hxy h1 h2
    have hdwd := hdwd_ok s hs1 hs2
    have heq1 : (listMin (oj_raw_fn s) oj_ov).getD (w x) W0 = min ((oj_raw_fn s).getD (w x) 0) (oj_ov.getD (w x) 0) := by
      have hwx := hw x
      have hlt : w x < (listMin (oj_raw_fn s) oj_ov).length := by rw [listMin_length]; exact lt_min (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ hlt, ← List.getD_eq_getElem (l := listMin (oj_raw_fn s) oj_ov) (d := 0) hlt]
      exact listMin_getD_le _ _ (w x) (by omega) (by omega)
    have heq2 : (listMin (oj_raw_fn s) oj_ov).getD (w y) W0 = min ((oj_raw_fn s).getD (w y) 0) (oj_ov.getD (w y) 0) := by
      have hwy := hw y
      have hlt : w y < (listMin (oj_raw_fn s) oj_ov).length := by rw [listMin_length]; exact lt_min (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ hlt, ← List.getD_eq_getElem (l := listMin (oj_raw_fn s) oj_ov) (d := 0) hlt]
      exact listMin_getD_le _ _ (w y) (by omega) (by omega)
    have hov1 : oj_ov.getD (w x) 0 = oj_ov.getD (w x) W0 := by have hwx := hw x; simp [List.getD, List.getElem?_eq_getElem (by omega : w x < oj_ov.length)]
    have hov2 : oj_ov.getD (w y) 0 = oj_ov.getD (w y) W0 := by have hwy := hw y; simp [List.getD, List.getElem?_eq_getElem (by omega : w y < oj_ov.length)]
    rw [heq1, heq2, hov1, hov2]
    exact ⟨le_min h1 (hoj_ov_ok x hx y hy hxy), le_min h2 (hoj_ov_ok y hy x hx hxy.symm)⟩
  by_cases hab : aK ≤ bK
  · have haK_lt : aK < m := by omega
    obtain ⟨t1, sub, hchk⟩ := hstage_ok aK bK haK_del haK_lt hab hbK_le (by omega) (by omega)
    have hdwd := hdwd_ok aK haK_del haK_lt
    have hphiH0 : phi2 Finset.univ (fun z => u (emb0 z).1) < D * bipEdgesIn H0 Finset.univ := by
      have heq : phi2 Finset.univ (fun z => u (emb0 z).1) = phi2 K u := by
        unfold phi2
        have hsum : (∑ z, u (emb0 z).1) = ∑ v ∈ K, u v :=
          Finset.sum_bij (fun z _ => (emb0 z).1) (fun z _ => (emb0 z).2) (fun _ _ _ _ h => emb0.injective (Subtype.ext h))
            (fun v hv => ⟨emb0.symm ⟨v, hv⟩, Finset.mem_univ _, congrArg Subtype.val (emb0.apply_symm_apply ⟨v, hv⟩)⟩) (fun _ _ => rfl)
        have himg : (Finset.univ.offDiag.image fun p => u (emb0 p.1).1 + u (emb0 p.2).1) = K.offDiag.image (fun p => u p.1 + u p.2) := by
          ext val; simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨z1, z2⟩, hne, rfl⟩; exact ⟨((emb0 z1).1, (emb0 z2).1), ⟨(emb0 z1).2, (emb0 z2).2, fun h => hne (emb0.injective (Subtype.ext h))⟩, rfl⟩
          · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩; refine ⟨(emb0.symm ⟨v1, hv1⟩, emb0.symm ⟨v2, hv2⟩), fun h => hne (congrArg Subtype.val (emb0.symm.injective h)), ?_⟩; simp only [emb0.apply_symm_apply]
        rw [hsum, himg]
      rw [heq, bipEdgesIn_univ_eq, ← hE0eq]; exact hKphi
    have hdegA0 : ∀ x : Fin aK, delta ≤ (Finset.univ.filter fun y : Fin bK => H0.Adj (Sum.inl x) (Sum.inr y)).card := fun x => by
      have h1 := hKdeg (emb0 (Sum.inl x)).1 (emb0 (Sum.inl x)).2; rw [← hdegH0 (Sum.inl x)] at h1
      have heq : (Finset.univ.filter fun q => H0.Adj (Sum.inl x) q).card = (Finset.univ.filter fun y : Fin bK => H0.Adj (Sum.inl x) (Sum.inr y)).card := by
        refine Finset.card_bij (fun q _ => match q with | Sum.inr y => y | Sum.inl _ => ⟨0, hbK_pos⟩) ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_filter] at hq ⊢; cases q with
          | inl _ => exfalso; rcases hH0b _ _ hq.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          | inr y => exact ⟨Finset.mem_univ _, hq.2⟩
        · intro q1 h1 q2 h2 h; rw [Finset.mem_filter] at h1 h2; cases q1 with
          | inl _ => exfalso; rcases hH0b _ _ h1.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h'
          | inr y1 => cases q2 with | inl _ => exfalso; rcases hH0b _ _ h2.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h' | inr y2 => exact congrArg Sum.inr h
        · intro y hy; rw [Finset.mem_filter] at hy; exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩
      omega
    have hdegB0 : ∀ y : Fin bK, delta ≤ (Finset.univ.filter fun x : Fin aK => H0.Adj (Sum.inl x) (Sum.inr y)).card := fun y => by
      have h1 := hKdeg (emb0 (Sum.inr y)).1 (emb0 (Sum.inr y)).2; rw [← hdegH0 (Sum.inr y)] at h1
      have heq : (Finset.univ.filter fun q => H0.Adj (Sum.inr y) q).card = (Finset.univ.filter fun x : Fin aK => H0.Adj (Sum.inl x) (Sum.inr y)).card := by
        refine Finset.card_bij (fun q _ => match q with | Sum.inl x => x | Sum.inr _ => ⟨0, haK_pos⟩) ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_filter] at hq ⊢; cases q with
          | inr _ => exfalso; rcases hH0b _ _ hq.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
          | inl x => exact ⟨Finset.mem_univ _, hq.2.symm⟩
        · intro q1 h1 q2 h2 h; rw [Finset.mem_filter] at h1 h2; cases q1 with
          | inr _ => exfalso; rcases hH0b _ _ h1.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h'
          | inl x1 => cases q2 with | inr _ => exfalso; rcases hH0b _ _ h2.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h' | inl x2 => exact congrArg Sum.inl h
        · intro x hx; rw [Finset.mem_filter] at hx; exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.symm⟩, rfl⟩
      omega
    exact close_case1_oriented_m (m := m) (d := d) (delta := delta) (W0 := W0) (D := D) (c_num := c_num) (u_min := u_min) (req_max := req_max)
      hghlm htz hw htrade_same htrade_opp emb0 hadj0 hH0b
      (fun x1 x2 => by rw [(hisL0 (Sum.inl x1)).mpr rfl, (hisL0 (Sum.inl x2)).mpr rfl])
      (fun y1 y2 => by
        have h1 : (emb0 (Sum.inr y1)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL0 (Sum.inr y1)).mp h; cases this
        have h2 : (emb0 (Sum.inr y2)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL0 (Sum.inr y2)).mp h; cases this
        rw [h1, h2])
      (fun x y => Or.inl ⟨(hisL0 (Sum.inl x)).mpr rfl, by cases h : (emb0 (Sum.inr y)).1; exfalso; have := (hisL0 (Sum.inr y)).mp (by rw [h]; rfl); cases this; rfl⟩)
      hdel2 haK_del haK_lt hab hH0_2c hdegA0 hdegB0 hu_min hphiH0
      env1 B1 env2 B2 (fun v _ => le_refl _) (fun v _ => le_refl _)
      (fun i j hij hj => mono_of_checkMonoEnv hmono1 hij hj) (fun i j hij hj => mono_of_checkMonoEnv hmono2 hij hj)
      hbud1 hbud2 hreq (stA_fn aK) (stY_fn aK) (oa_fn aK) (oj_raw_fn aK) (listMin (oj_raw_fn aK) oj_ov) zh_tbls st2cA st2cY
      hdwd.1 hdwd.2.1 hdwd.2.2.1 hdwd.2.2.2.1 hdwd.2.2.2.2.1 hdwd.2.2.2.2.2.1 hdwd.2.2.2.2.2.2.1 hdwd.2.2.2.2.2.2.2
      (fun x y hxy h1 h2 => hoj_min aK haK_del haK_lt _ _ (emb0 (Sum.inl x)).2 (emb0 (Sum.inr y)).2 ((hadj0 _ _).mp hxy) h1 h2)
      (fun kk hk1 hks => hzh_len kk hk1 (by omega)) (fun kk hk1 hks => hzh_chk kk hk1 (by omega))
      (fun a0 t0 h1 h2 h3 h4 => hst2c_len a0 t0 h1 (by omega) h3 h4) (fun a0 t0 h1 h2 h3 h4 => hst2c_chk a0 t0 h1 (by omega) h3 h4)
      t1 sub hchk
  · have hbK_lt : bK < m := by omega
    obtain ⟨t1, sub, hchk⟩ := hstage_ok bK aK hbK_del hbK_lt (by omega) haK_le (by omega) (by omega)
    have hdwd := hdwd_ok bK hbK_del hbK_lt
    let H1 : SimpleGraph (Fin bK ⊕ Fin aK) := H0.comap Sum.swap
    let eo1 : (Fin bK ⊕ Fin aK) ≃ (K : Set (Fin aR ⊕ Fin bR)) := (Equiv.sumComm (Fin bK) (Fin aK)).trans emb0
    have hadj1 : ∀ u v, H1.Adj u v ↔ R.Adj (eo1 u).1 (eo1 v).1 := fun u v => hadj0 u.swap v.swap
    have hH1b : ∀ u v, H1.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := fun u v h => by
      rcases hH0b _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases u <;> cases v <;> simp at h1 h2 ⊢
    let hsw : H0 ≃g H1 := { toEquiv := Equiv.sumComm _ _, map_rel_iff' := fun {u v} => by show H0.Adj u.swap.swap v.swap.swap ↔ H0.Adj u v; simp }
    have hH1_2c : H1.Connected ∧ ∀ v, (H1.induce {z | z ≠ v}).Connected := by
      haveI : Nonempty (Fin bK ⊕ Fin aK) := ⟨Sum.inl ⟨0, by omega⟩⟩
      refine ⟨⟨fun u v => by obtain ⟨P⟩ := hH0_2c.1 u.swap v.swap; exact ⟨(P.map hsw.toHom).copy (by simp [hsw]) (by simp [hsw])⟩⟩,
        fun v => by
          haveI : Nonempty ↑{z : Fin bK ⊕ Fin aK | z ≠ v} := by
            obtain ⟨⟨z, hz⟩⟩ := (hH0_2c.2 v.swap).nonempty
            exact ⟨⟨z.swap, fun h => hz (by rw [← h, Sum.swap_swap])⟩⟩
          exact ⟨fun ⟨u1, hu1⟩ ⟨u2, hu2⟩ => by
            obtain ⟨P⟩ := hH0_2c.2 v.swap ⟨u1.swap, fun h => hu1 ((Equiv.sumComm _ _).injective h)⟩ ⟨u2.swap, fun h => hu2 ((Equiv.sumComm _ _).injective h)⟩
            let hm : (H0.induce {z | z ≠ v.swap}) →g (H1.induce {z | z ≠ v}) :=
              { toFun := fun ⟨z, hz⟩ => ⟨z.swap, fun h => hz (by rw [← h, Sum.swap_swap])⟩, map_rel' := fun h => hsw.map_rel_iff.mpr h }
            exact ⟨(P.map hm).copy (Subtype.ext (Sum.swap_swap u1)) (Subtype.ext (Sum.swap_swap u2))⟩⟩⟩
    have hE1eq : bipEdgesIn H1 Finset.univ = bipEdgesIn R K := by
      rw [bipEdgesIn_univ_eq, hE0eq]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => by rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, hp.2.symm⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => by rw [Finset.mem_filter] at hp; exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.symm⟩, rfl⟩)
    have hphiH1 : phi2 Finset.univ (fun z => u (eo1 z).1) < D * bipEdgesIn H1 Finset.univ := by
      have heq : phi2 Finset.univ (fun z => u (eo1 z).1) = phi2 K u := by
        unfold phi2
        have hsum : (∑ z, u (eo1 z).1) = ∑ v ∈ K, u v :=
          Finset.sum_bij (fun z _ => (eo1 z).1) (fun z _ => (eo1 z).2) (fun _ _ _ _ h => eo1.injective (Subtype.ext h))
            (fun v hv => ⟨eo1.symm ⟨v, hv⟩, Finset.mem_univ _, congrArg Subtype.val (eo1.apply_symm_apply ⟨v, hv⟩)⟩) (fun _ _ => rfl)
        have himg : (Finset.univ.offDiag.image fun p => u (eo1 p.1).1 + u (eo1 p.2).1) = K.offDiag.image (fun p => u p.1 + u p.2) := by
          ext val; simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨z1, z2⟩, hne, rfl⟩; exact ⟨((eo1 z1).1, (eo1 z2).1), ⟨(eo1 z1).2, (eo1 z2).2, fun h => hne (eo1.injective (Subtype.ext h))⟩, rfl⟩
          · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩; refine ⟨(eo1.symm ⟨v1, hv1⟩, eo1.symm ⟨v2, hv2⟩), fun h => hne (congrArg Subtype.val (eo1.symm.injective h)), ?_⟩; simp only [eo1.apply_symm_apply]
        rw [hsum, himg]
      rw [heq, hE1eq]; exact hKphi
    have hdegA1 : ∀ x : Fin bK, delta ≤ (Finset.univ.filter fun y : Fin aK => H1.Adj (Sum.inl x) (Sum.inr y)).card := fun x => by
      have h1 := hKdeg (emb0 (Sum.inr x)).1 (emb0 (Sum.inr x)).2; rw [← hdegH0 (Sum.inr x)] at h1
      have heq : (Finset.univ.filter fun q => H0.Adj (Sum.inr x) q).card = (Finset.univ.filter fun y : Fin aK => H1.Adj (Sum.inl x) (Sum.inr y)).card := by
        refine Finset.card_bij (fun q _ => match q with | Sum.inl y => y | Sum.inr _ => ⟨0, haK_pos⟩) ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_filter] at hq ⊢; cases q with
          | inr _ => exfalso; rcases hH0b _ _ hq.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
          | inl y => exact ⟨Finset.mem_univ _, hq.2⟩
        · intro q1 h1 q2 h2 h; rw [Finset.mem_filter] at h1 h2; cases q1 with
          | inr _ => exfalso; rcases hH0b _ _ h1.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h'
          | inl y1 => cases q2 with | inr _ => exfalso; rcases hH0b _ _ h2.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h' | inl y2 => exact congrArg Sum.inl h
        · intro y hy; rw [Finset.mem_filter] at hy; exact ⟨Sum.inl y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩
      omega
    have hdegB1 : ∀ y : Fin aK, delta ≤ (Finset.univ.filter fun x : Fin bK => H1.Adj (Sum.inl x) (Sum.inr y)).card := fun y => by
      have h1 := hKdeg (emb0 (Sum.inl y)).1 (emb0 (Sum.inl y)).2; rw [← hdegH0 (Sum.inl y)] at h1
      have heq : (Finset.univ.filter fun q => H0.Adj (Sum.inl y) q).card = (Finset.univ.filter fun x : Fin bK => H1.Adj (Sum.inl x) (Sum.inr y)).card := by
        refine Finset.card_bij (fun q _ => match q with | Sum.inr x => x | Sum.inl _ => ⟨0, hbK_pos⟩) ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_filter] at hq ⊢; cases q with
          | inl _ => exfalso; rcases hH0b _ _ hq.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          | inr x => exact ⟨Finset.mem_univ _, hq.2.symm⟩
        · intro q1 h1 q2 h2 h; rw [Finset.mem_filter] at h1 h2; cases q1 with
          | inl _ => exfalso; rcases hH0b _ _ h1.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h'
          | inr x1 => cases q2 with | inl _ => exfalso; rcases hH0b _ _ h2.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h' | inr x2 => exact congrArg Sum.inr h
        · intro x hx; rw [Finset.mem_filter] at hx; exact ⟨Sum.inr x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.symm⟩, rfl⟩
      omega
    exact close_case1_oriented_m (m := m) (d := d) (delta := delta) (W0 := W0) (D := D) (c_num := c_num) (u_min := u_min) (req_max := req_max)
      hghlm htz hw htrade_same htrade_opp eo1 hadj1 hH1b
      (fun x1 x2 => by
        have h1 : (eo1 (Sum.inl x1)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL0 (Sum.inr x1)).mp h; cases this
        have h2 : (eo1 (Sum.inl x2)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL0 (Sum.inr x2)).mp h; cases this
        rw [h1, h2])
      (fun y1 y2 => by simp only [eo1, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr]; rw [(hisL0 (Sum.inl y1)).mpr rfl, (hisL0 (Sum.inl y2)).mpr rfl])
      (fun x y => Or.inr ⟨by simp only [eo1, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl]; cases h : (emb0 (Sum.inr x)).1; exfalso; have := (hisL0 (Sum.inr x)).mp (by rw [h]; rfl); cases this; rfl, by simp only [eo1, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr]; exact (hisL0 (Sum.inl y)).mpr rfl⟩)
      hdel2 hbK_del hbK_lt (by omega) hH1_2c hdegA1 hdegB1 hu_min hphiH1
      env1 B1 env2 B2 (fun v _ => le_refl _) (fun v _ => le_refl _)
      (fun i j hij hj => mono_of_checkMonoEnv hmono1 hij hj) (fun i j hij hj => mono_of_checkMonoEnv hmono2 hij hj)
      hbud1 hbud2 hreq (stA_fn bK) (stY_fn bK) (oa_fn bK) (oj_raw_fn bK) (listMin (oj_raw_fn bK) oj_ov) zh_tbls st2cA st2cY
      hdwd.1 hdwd.2.1 hdwd.2.2.1 hdwd.2.2.2.1 hdwd.2.2.2.2.1 hdwd.2.2.2.2.2.1 hdwd.2.2.2.2.2.2.1 hdwd.2.2.2.2.2.2.2
      (fun x y hxy h1 h2 => hoj_min bK hbK_del hbK_lt _ _ (eo1 (Sum.inl x)).2 (eo1 (Sum.inr y)).2 ((hadj1 _ _).mp hxy) h1 h2)
      (fun kk hk1 hks => hzh_len kk hk1 (by omega)) (fun kk hk1 hks => hzh_chk kk hk1 (by omega))
      (fun a0 t0 h1 h2 h3 h4 => hst2c_len a0 t0 h1 (by omega) h3 h4) (fun a0 t0 h1 h2 h3 h4 => hst2c_chk a0 t0 h1 (by omega) h3 h4)
      t1 sub hchk
private lemma close_case2_voss6 {aR bR : ℕ} (hjvz : JacksonVZ)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 6 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    {K : Finset (Fin aR ⊕ Fin bR)}
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hKdeg : ∀ v ∈ K, 4 ≤ (K.filter (R.Adj v)).card)
    (hmin6 : 6 ≤ min (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card) : False := by
  obtain ⟨H, emb, hadj, _, hHb, _, _, hdegH, _, _⟩ := extract_bip_sub R hRb K
  have hH2c := two_conn_of_iso emb hadj hKc hK2c
  have hdegA : ∀ x, 4 ≤ (Finset.univ.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card := fun x => by
    have h1 := hKdeg (emb (Sum.inl x)).1 (emb (Sum.inl x)).2; rw [← hdegH (Sum.inl x)] at h1
    have hle : (Finset.univ.filter fun q => H.Adj (Sum.inl x) q).card ≤ (Finset.univ.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card :=
      Finset.card_le_card_of_injOn (fun q => match q with | Sum.inr y => y | Sum.inl _ => ⟨0, by omega⟩)
        (fun q hq => by rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢; cases q with | inl _ => exfalso; rcases hHb _ _ hq.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h | inr y => exact ⟨Finset.mem_univ _, hq.2⟩)
        (fun q1 h1 q2 h2 h => by rw [Finset.mem_coe, Finset.mem_filter] at h1 h2; cases q1 with | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h' | inr _ => cases q2 with | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h' | inr _ => exact congrArg Sum.inr h)
    omega
  have hdegB : ∀ y, 4 ≤ (Finset.univ.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card := fun y => by
    have h1 := hKdeg (emb (Sum.inr y)).1 (emb (Sum.inr y)).2; rw [← hdegH (Sum.inr y)] at h1
    have hle : (Finset.univ.filter fun q => H.Adj (Sum.inr y) q).card ≤ (Finset.univ.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card :=
      Finset.card_le_card_of_injOn (fun q => match q with | Sum.inl x => x | Sum.inr _ => ⟨0, by omega⟩)
        (fun q hq => by rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢; cases q with | inr _ => exfalso; rcases hHb _ _ hq.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h | inl x => exact ⟨Finset.mem_univ _, hq.2.symm⟩)
        (fun q1 h1 q2 h2 h => by rw [Finset.mem_coe, Finset.mem_filter] at h1 h2; cases q1 with | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h' | inl _ => cases q2 with | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h' | inl _ => exact congrArg Sum.inl h)
    omega
  obtain ⟨k, hk6, hcyc⟩ := hjvz.2 6 _ _ (by omega) (by omega) (by omega) H hHb hH2c hdegA hdegB
  have hHR : H ⊑ R := ⟨⟨⟨fun z => (emb z).1, fun h => (hadj _ _).mp h⟩, fun _ _ h => emb.injective (Subtype.ext h)⟩⟩
  exact hRf k hk6 (hcyc.trans hHR)
private lemma m5_case2_star_bound {d aR bR : ℕ} (hm5 : LemmaM5_3)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 5 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 2)
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 5 + d → forb r = true → ∃ h : ℕ, 5 ≤ h ∧ h < 5 + d ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (5 + d - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT (5 + d) d forb (w x))
    (hst4 : checkSameTradeTable 5 d 2 4 1 1 [2, 0, 0] = true)
    {K : Finset (Fin aR ⊕ Fin bR)}
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hKdeg : ∀ v ∈ K, 3 ≤ (K.filter (R.Adj v)).card)
    (hmin5 : 5 ≤ min (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card) :
    let s := min (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card
    let big := max (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card
    bipEdgesIn R K = 3 * big ∧ 3 * (s - 2) ≤ big ∧ (∑ v ∈ K, w v) ≤ 2 * s + 2 * (s - 2) := by
  obtain ⟨H0, emb0, hadj0, hisL0, hH0b, _, hE0eq, hdegH0, _, _⟩ := extract_bip_sub R hRb K
  let aK := (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card
  let bK := (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card
  have hH0_2c := two_conn_of_iso emb0 hadj0 hKc hK2c
  have hH0_free : ∀ k : ℕ, 5 ≤ k → ¬ (cycleGraph (2 * k) ⊑ H0) := fun k hk hc =>
    hRf k hk (hc.trans ⟨⟨⟨fun z => (emb0 z).1, fun h => (hadj0 _ _).mp h⟩, fun _ _ h => emb0.injective (Subtype.ext h)⟩⟩)
  have hcore : ∀ {s big : ℕ} (H : SimpleGraph (Fin s ⊕ Fin big)) (eo : (Fin s ⊕ Fin big) ≃ (K : Set (Fin aR ⊕ Fin bR)))
      (hadj : ∀ u v, H.Adj u v ↔ R.Adj (eo u).1 (eo v).1)
      (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
      (hsideY : ∀ y1 y2 : Fin big, (eo (Sum.inr y1)).1.isLeft = (eo (Sum.inr y2)).1.isLeft)
      (hs5 : 5 ≤ s) (hsb : s ≤ big)
      (hH2c : H.Connected ∧ ∀ v, (H.induce {z | z ≠ v}).Connected)
      (hHfree : ∀ k : ℕ, 5 ≤ k → ¬ (cycleGraph (2 * k) ⊑ H))
      (hHdeg : ∀ v, 3 ≤ (Finset.univ.filter fun q => H.Adj v q).card)
      (hEeq : (Finset.univ.filter fun p : Fin s × Fin big => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card = bipEdgesIn R K),
      bipEdgesIn R K = 3 * big ∧ 3 * (s - 2) ≤ big ∧ (∑ v ∈ K, w v) ≤ 2 * s + 2 * (s - 2) := by
    intro s big H eo hadj hHb hsideY hs5 hsb hH2c hHfree hHdeg hEeq
    obtain ⟨hE3, h3s, _, _, _, star, _, _, _, _, hstar_p⟩ := hm5 s big hs5 hsb H hHb hH2c hHfree hHdeg
    refine ⟨hEeq.symm.trans hE3, h3s, ?_⟩
    have hsumK : (∑ v ∈ K, w v) = (∑ x : Fin s, w (eo (Sum.inl x)).1) + ∑ y : Fin big, w (eo (Sum.inr y)).1 := by
      have h1 : (∑ v ∈ K, w v) = ∑ z : Fin s ⊕ Fin big, w (eo z).1 := by
        symm; exact Finset.sum_bij (fun z _ => (eo z).1) (fun z _ => (eo z).2) (fun _ _ _ _ h => eo.injective (Subtype.ext h))
          (fun v hv => ⟨eo.symm ⟨v, hv⟩, Finset.mem_univ _, congrArg Subtype.val (eo.apply_symm_apply ⟨v, hv⟩)⟩) (fun _ _ => rfl)
      rw [h1, Fintype.sum_sum_type]
    have hA : (∑ x : Fin s, w (eo (Sum.inl x)).1) ≤ 2 * s := by
      calc (∑ x : Fin s, w (eo (Sum.inl x)).1) ≤ ∑ _ : Fin s, 2 := Finset.sum_le_sum fun x _ => hw _
        _ = 2 * s := by simp [mul_comm]
    have hY : (∑ y : Fin big, w (eo (Sum.inr y)).1) ≤ 2 * (s - 2) := by
      have hfib : (∑ y : Fin big, w (eo (Sum.inr y)).1) = ∑ i : Fin (s - 2), ∑ y ∈ Finset.univ.filter (fun y : Fin big => star y = i), w (eo (Sum.inr y)).1 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := star) (fun _ _ => Finset.mem_univ _)]
      rw [hfib]
      calc (∑ i : Fin (s - 2), ∑ y ∈ Finset.univ.filter (fun y : Fin big => star y = i), w (eo (Sum.inr y)).1)
          ≤ ∑ _ : Fin (s - 2), 2 := Finset.sum_le_sum fun i _ => by
            let B := Finset.univ.filter (fun y : Fin big => star y = i)
            by_cases hne : (B.filter fun y => 1 ≤ w (eo (Sum.inr y)).1).Nonempty
            · obtain ⟨y0, hy0⟩ := hne; rw [Finset.mem_filter] at hy0
              have hzero : ∀ y ∈ B, y ≠ y0 → w (eo (Sum.inr y)).1 = 0 := by
                intro y hy hne'
                have hst := same_trade_of_table hw hsame [2, 0, 0] hst4 (fun h => hne'.symm (Sum.inr.inj (eo.injective (Subtype.ext h))))
                  (hsideY y0 y) (by have := hw (eo (Sum.inr y0)).1; simp; omega) 1 (le_refl _) (le_refl _) (by omega) fun j hj => by
                    obtain ⟨P, hPp, hPl⟩ := hstar_p y0 y hne'.symm ((Finset.mem_filter.mp hy0.1).2.trans (Finset.mem_filter.mp hy).2.symm) (1 + j) (by omega) (by omega)
                    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
                have := hw (eo (Sum.inr y0)).1; interval_cases h : w (eo (Sum.inr y0)).1 <;> simp [h] at hst <;> omega
              rw [← Finset.add_sum_erase B _ hy0.1, Finset.sum_eq_zero (fun y hy => hzero y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)), add_zero]
              exact hw _
            · rw [Finset.sum_eq_zero fun y hy => by by_contra hpos; exact hne ⟨y, Finset.mem_filter.mpr ⟨hy, by omega⟩⟩]; omega
        _ = 2 * (s - 2) := by simp [mul_comm]
    omega
  by_cases hab : aK ≤ bK
  · have hs : min aK bK = aK := min_eq_left hab; have hb : max aK bK = bK := max_eq_right hab
    change bipEdgesIn R K = 3 * max aK bK ∧ 3 * (min aK bK - 2) ≤ max aK bK ∧ (∑ v ∈ K, w v) ≤ 2 * min aK bK + 2 * (min aK bK - 2)
    rw [hs, hb]
    exact hcore H0 emb0 hadj0 hH0b
      (fun y1 y2 => by
        have h1 : (emb0 (Sum.inr y1)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL0 (Sum.inr y1)).mp h; cases this
        have h2 : (emb0 (Sum.inr y2)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL0 (Sum.inr y2)).mp h; cases this
        rw [h1, h2])
      (by omega) hab hH0_2c hH0_free (fun v => by rw [hdegH0 v]; exact hKdeg (emb0 v).1 (emb0 v).2) hE0eq.symm
  · have hs : min aK bK = bK := min_eq_right (by omega); have hb : max aK bK = aK := max_eq_left (by omega)
    change bipEdgesIn R K = 3 * max aK bK ∧ 3 * (min aK bK - 2) ≤ max aK bK ∧ (∑ v ∈ K, w v) ≤ 2 * min aK bK + 2 * (min aK bK - 2)
    rw [hs, hb]
    let H1 : SimpleGraph (Fin bK ⊕ Fin aK) := H0.comap Sum.swap
    let eo1 : (Fin bK ⊕ Fin aK) ≃ (K : Set (Fin aR ⊕ Fin bR)) := (Equiv.sumComm (Fin bK) (Fin aK)).trans emb0
    have hH1b : ∀ u v, H1.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := fun u v h => by
      rcases hH0b _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases u <;> cases v <;> simp at h1 h2 ⊢
    let hsw : H0 ≃g H1 := { toEquiv := Equiv.sumComm _ _, map_rel_iff' := fun {u v} => by show H0.Adj u.swap.swap v.swap.swap ↔ H0.Adj u v; simp }
    have hH1_2c : H1.Connected ∧ ∀ v, (H1.induce {z | z ≠ v}).Connected := by
      haveI : Nonempty (Fin bK ⊕ Fin aK) := ⟨Sum.inl ⟨0, by omega⟩⟩
      refine ⟨⟨fun u v => by obtain ⟨P⟩ := hH0_2c.1 u.swap v.swap; exact ⟨(P.map hsw.toHom).copy (by simp [hsw]) (by simp [hsw])⟩⟩,
        fun v => by
          haveI : Nonempty ↑{z : Fin bK ⊕ Fin aK | z ≠ v} := by
            obtain ⟨⟨z, hz⟩⟩ := (hH0_2c.2 v.swap).nonempty
            exact ⟨⟨z.swap, fun h => hz (by rw [← h, Sum.swap_swap])⟩⟩
          exact ⟨fun ⟨u1, hu1⟩ ⟨u2, hu2⟩ => by
            obtain ⟨P⟩ := hH0_2c.2 v.swap ⟨u1.swap, fun h => hu1 ((Equiv.sumComm _ _).injective h)⟩ ⟨u2.swap, fun h => hu2 ((Equiv.sumComm _ _).injective h)⟩
            let hm : (H0.induce {z | z ≠ v.swap}) →g (H1.induce {z | z ≠ v}) :=
              { toFun := fun ⟨z, hz⟩ => ⟨z.swap, fun h => hz (by rw [← h, Sum.swap_swap])⟩, map_rel' := fun h => hsw.map_rel_iff.mpr h }
            exact ⟨(P.map hm).copy (Subtype.ext (Sum.swap_swap u1)) (Subtype.ext (Sum.swap_swap u2))⟩⟩⟩
    have hH1_free : ∀ k : ℕ, 5 ≤ k → ¬ (cycleGraph (2 * k) ⊑ H1) := fun k hk ⟨e⟩ =>
      hH0_free k hk ⟨⟨hsw.symm.toHom.comp e.toHom, hsw.symm.injective.comp e.injective⟩⟩
    have hH1_deg : ∀ v, 3 ≤ (Finset.univ.filter fun q => H1.Adj v q).card := fun v => by
      have h1 := hKdeg (emb0 v.swap).1 (emb0 v.swap).2; rw [← hdegH0 v.swap] at h1
      have heq : (Finset.univ.filter fun q => H0.Adj v.swap q).card = (Finset.univ.filter fun q => H1.Adj v q).card :=
        Finset.card_bij (fun q _ => q.swap) (fun q hq => by rw [Finset.mem_filter] at hq ⊢; exact ⟨Finset.mem_univ _, by show H0.Adj v.swap q.swap.swap; simpa using hq.2⟩)
          (fun _ _ _ _ h => (Equiv.sumComm _ _).injective h) (fun q hq => by rw [Finset.mem_filter] at hq; exact ⟨q.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩, Sum.swap_swap q⟩)
      omega
    have hE1eq : (Finset.univ.filter fun p : Fin bK × Fin aK => H1.Adj (Sum.inl p.1) (Sum.inr p.2)).card = bipEdgesIn R K := by
      rw [hE0eq]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => by rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, hp.2.symm⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => by rw [Finset.mem_filter] at hp; exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.symm⟩, rfl⟩)
    exact hcore H1 eo1 (fun u v => hadj0 u.swap v.swap) hH1b
      (fun y1 y2 => by simp only [eo1, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr]; rw [(hisL0 (Sum.inl y1)).mpr rfl, (hisL0 (Sum.inl y2)).mpr rfl])
      (by omega) (by omega) hH1_2c hH1_free hH1_deg hE1eq
private abbrev W2 := ℕ × ℕ × List (ℕ × ℕ × ℕ)
private lemma wit_of_list_all {P : W2 → Bool}
    {wits : List W2} (hall : wits.all P = true)
    (lo hi big : ℕ) (hlo : lo ≤ big) (hhi : big ≤ hi)
    (hcov : (List.range (hi + 1 - lo)).all (fun i => wits.any fun w => w.1 == lo + i) = true) :
    ∃ t1 sub, P (big, t1, sub) = true := by
  have h1 := List.all_eq_true.mp hcov (big - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (big - lo) = big by omega, List.any_eq_true] at h1
  obtain ⟨⟨b, t1, sub⟩, hmem, hbeq⟩ := h1; have hbe : b = big := beq_iff_eq.mp hbeq; subst hbe
  exact ⟨t1, sub, List.all_eq_true.mp hall (b, t1, sub) hmem⟩
lemma ok_zh_len_5_2_2 (kk : ℕ) (hk1 : 1 ≤ kk) (hkm : kk < 5) :
    2 < (zhTbls_5_2_2.getD kk []).length ∧ kk < zhTbls_5_2_2.length := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;> decide
lemma ok_zh_chk_5_2_2 (kk : ℕ) (hk1 : 1 ≤ kk) (hkm : kk < 5) :
    sTT 5 2 2 kk 1 1 (zhTbls_5_2_2.getD kk []) = true := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact s10
  · exact s11
  · exact s12
  · exact s2
lemma ok_st2c_len_5_2_2 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ham : a0 < 5) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    2 < (st2cA_5_2_2 a0 t0).length ∧ 2 < (st2cY_5_2_2 a0 t0).length := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 := by omega
  rcases ha with rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl <;> decide
lemma ok_st2c_chk_5_2_2 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ham : a0 < 5) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    sTT 5 2 2 (t0 - 1) 1 (a0 - t0 + 1) (st2cA_5_2_2 a0 t0) = true ∧
    sTT 5 2 2 (t0 - 1) 1 (a0 - t0 + 2) (st2cY_5_2_2 a0 t0) = true := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 := by omega
  rcases ha with rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl
    · exact ⟨s10, s13⟩
  · have ht : t0 = 3 := by omega
    rcases ht with rfl
    · exact ⟨s11, s14⟩
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s14, s15⟩
    · exact ⟨s12, s16⟩
lemma ok_zh_len_5_3_2 (kk : ℕ) (hk1 : 1 ≤ kk) (hkm : kk < 5) :
    2 < (zhTbls_5_3_2.getD kk []).length ∧ kk < zhTbls_5_3_2.length := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;> decide
lemma ok_zh_chk_5_3_2 (kk : ℕ) (hk1 : 1 ≤ kk) (hkm : kk < 5) :
    sTT 5 3 2 kk 1 1 (zhTbls_5_3_2.getD kk []) = true := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact s17
  · exact s18
  · exact s19
  · exact s3
lemma ok_st2c_len_5_3_2 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ham : a0 < 5) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    2 < (st2cA_5_3_2 a0 t0).length ∧ 2 < (st2cY_5_3_2 a0 t0).length := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 := by omega
  rcases ha with rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl <;> decide
lemma ok_st2c_chk_5_3_2 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ham : a0 < 5) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    sTT 5 3 2 (t0 - 1) 1 (a0 - t0 + 1) (st2cA_5_3_2 a0 t0) = true ∧
    sTT 5 3 2 (t0 - 1) 1 (a0 - t0 + 2) (st2cY_5_3_2 a0 t0) = true := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 := by omega
  rcases ha with rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl
    · exact ⟨s17, s20⟩
  · have ht : t0 = 3 := by omega
    rcases ht with rfl
    · exact ⟨s18, s21⟩
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s21, s22⟩
    · exact ⟨s19, s23⟩
lemma ok_zh_len_6_1_2 (kk : ℕ) (hk1 : 1 ≤ kk) (hkm : kk < 6) :
    2 < (zhTbls_6_1_2.getD kk []).length ∧ kk < zhTbls_6_1_2.length := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
lemma ok_zh_chk_6_1_2 (kk : ℕ) (hk1 : 1 ≤ kk) (hkm : kk < 6) :
    sTT 6 1 2 kk 1 1 (zhTbls_6_1_2.getD kk []) = true := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact s35
  · exact s36
  · exact s37
  · exact s38
  · exact s39
lemma ok_st2c_len_6_1_2 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ham : a0 < 6) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    2 < (st2cA_6_1_2 a0 t0).length ∧ 2 < (st2cY_6_1_2 a0 t0).length := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 := by omega
  rcases ha with rfl | rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl <;> decide
  · have ht : t0 = 4 ∨ t0 = 5 := by omega
    rcases ht with rfl | rfl <;> decide
lemma ok_st2c_chk_6_1_2 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ham : a0 < 6) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    sTT 6 1 2 (t0 - 1) 1 (a0 - t0 + 1) (st2cA_6_1_2 a0 t0) = true ∧
    sTT 6 1 2 (t0 - 1) 1 (a0 - t0 + 2) (st2cY_6_1_2 a0 t0) = true := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 := by omega
  rcases ha with rfl | rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl
    · exact ⟨s35, s40⟩
  · have ht : t0 = 3 := by omega
    rcases ht with rfl
    · exact ⟨s36, s41⟩
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s41, s42⟩
    · exact ⟨s37, s43⟩
  · have ht : t0 = 4 ∨ t0 = 5 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s43, s44⟩
    · exact ⟨s38, s45⟩
lemma ok_zh_len_6_1_3 (kk : ℕ) (hk1 : 1 ≤ kk) (hkm : kk < 6) :
    3 < (zhTbls_6_1_3.getD kk []).length ∧ kk < zhTbls_6_1_3.length := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
lemma ok_zh_chk_6_1_3 (kk : ℕ) (hk1 : 1 ≤ kk) (hkm : kk < 6) :
    sTT 6 1 3 kk 1 1 (zhTbls_6_1_3.getD kk []) = true := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact s4
  · exact s8
  · exact s9
  · exact s5
  · exact s6
lemma ok_st2c_len_6_1_3 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ham : a0 < 6) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    3 < (st2cA_6_1_3 a0 t0).length ∧ 3 < (st2cY_6_1_3 a0 t0).length := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 := by omega
  rcases ha with rfl | rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl <;> decide
  · have ht : t0 = 4 ∨ t0 = 5 := by omega
    rcases ht with rfl | rfl <;> decide
lemma ok_st2c_chk_6_1_3 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ham : a0 < 6) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    sTT 6 1 3 (t0 - 1) 1 (a0 - t0 + 1) (st2cA_6_1_3 a0 t0) = true ∧
    sTT 6 1 3 (t0 - 1) 1 (a0 - t0 + 2) (st2cY_6_1_3 a0 t0) = true := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 := by omega
  rcases ha with rfl | rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl
    · exact ⟨s4, s47⟩
  · have ht : t0 = 3 := by omega
    rcases ht with rfl
    · exact ⟨s8, s48⟩
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s48, s49⟩
    · exact ⟨s9, s50⟩
  · have ht : t0 = 4 ∨ t0 = 5 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s50, s7⟩
    · exact ⟨s5, s51⟩
lemma ok_zh_len_6_2_2 (kk : ℕ) (hk1 : 1 ≤ kk) (hkm : kk < 6) :
    2 < (zhTbls_6_2_2.getD kk []).length ∧ kk < zhTbls_6_2_2.length := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
lemma ok_zh_chk_6_2_2 (kk : ℕ) (hk1 : 1 ≤ kk) (hkm : kk < 6) :
    sTT 6 2 2 kk 1 1 (zhTbls_6_2_2.getD kk []) = true := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact s24
  · exact s25
  · exact s26
  · exact s27
  · exact s28
lemma ok_st2c_len_6_2_2 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ham : a0 < 6) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    2 < (st2cA_6_2_2 a0 t0).length ∧ 2 < (st2cY_6_2_2 a0 t0).length := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 := by omega
  rcases ha with rfl | rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl <;> decide
  · have ht : t0 = 4 ∨ t0 = 5 := by omega
    rcases ht with rfl | rfl <;> decide
lemma ok_st2c_chk_6_2_2 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ham : a0 < 6) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    sTT 6 2 2 (t0 - 1) 1 (a0 - t0 + 1) (st2cA_6_2_2 a0 t0) = true ∧
    sTT 6 2 2 (t0 - 1) 1 (a0 - t0 + 2) (st2cY_6_2_2 a0 t0) = true := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 := by omega
  rcases ha with rfl | rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl
    · exact ⟨s24, s29⟩
  · have ht : t0 = 3 := by omega
    rcases ht with rfl
    · exact ⟨s25, s30⟩
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s30, s31⟩
    · exact ⟨s26, s32⟩
  · have ht : t0 = 4 ∨ t0 = 5 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s32, s33⟩
    · exact ⟨s27, s34⟩
def stA_5_2_2_3 (s : ℕ) : List ℕ := match s with
  | 3 => [2, 2, 2]
  | 4 => [2, 2, 2]
  | _ => [2, 2, 2]
def stY_5_2_2_3 (s : ℕ) : List ℕ := match s with
  | 3 => [2, 2, 2]
  | 4 => [2, 2, 2]
  | _ => [2, 2, 2]
def oa_5_2_2_3 (s : ℕ) : List ℕ := match s with
  | 3 => [2, 2, 1]
  | 4 => [2, 2, 1]
  | _ => [2, 2, 2]
def ojRaw_5_2_2_3 (s : ℕ) : List ℕ := match s with
  | 3 => [2, 2, 1]
  | 4 => [2, 2, 1]
  | _ => [2, 2, 2]
lemma ok_dwd_5_2_2_3 (s : ℕ) (hs1 : 3 ≤ s) (hsm : s < 5) :
    2 < (stA_5_2_2_3 s).length ∧ 2 < (stY_5_2_2_3 s).length ∧ 2 < (oa_5_2_2_3 s).length ∧ 2 < (ojRaw_5_2_2_3 s).length ∧
    sTT 5 2 2 (3 - 1) 1 (s - (3 - 1)) (stA_5_2_2_3 s) = true ∧
    sTT 5 2 2 (3 - 1) 1 (s - (3 - 1) + 1) (stY_5_2_2_3 s) = true ∧
    oTT 5 2 2 (3 - 1) 2 (s - (3 - 1) + 1) false (oa_5_2_2_3 s) = true ∧
    oTT 5 2 2 (3 - 1) 2 (s - (3 - 1) + 1) true (ojRaw_5_2_2_3 s) = true := by
  have hs : s = 3 ∨ s = 4 := by omega
  rcases hs with rfl | rfl
  · exact ⟨by decide, by decide, by decide, by decide, s11, s14, o4, o5⟩
  · exact ⟨by decide, by decide, by decide, by decide, s14, s15, o6, o7⟩
def ojOv_b522 : List ℕ := [2, 2, 2]
def chk_b522 (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 3 2 10000 44285 24285 0 [0, 10000, 20000] 0 [0, 10000, 20000] 0 (stA_5_2_2_3 s) (stY_5_2_2_3 s) (oa_5_2_2_3 s) (listMin (ojRaw_5_2_2_3 s) ojOv_b522) zhTbls_5_2_2 st2cA_5_2_2 st2cY_5_2_2 w.2.1 w.2.2
lemma w0_0_b522 : ([(3, 0, []), (4, 0, []), (5, 0, []), (6, 3, []), (7, 3, []), (8, 3, []), (9, 3, []), (10, 3, []), (11, 3, []), (12, 3, [])] : List W2).all (chk_b522 3) = true := by decide
lemma w1_0_b522 : ([(4, 0, []), (5, 3, []), (6, 3, []), (7, 3, []), (8, 3, []), (9, 3, []), (10, 3, []), (11, 3, []), (12, 3, [])] : List W2).all (chk_b522 4) = true := by decide
lemma ok_stage_b522 (s big : ℕ) (hs1 : 3 ≤ s) (hsm : s < 5) (hsb : s ≤ big) (hba : big ≤ 12) :
    ∃ t1 sub, chk_b522 s (big, t1, sub) = true := by
  have hs : s = 3 ∨ s = 4 := by omega
  rcases hs with rfl | rfl
  · exact wit_of_list_all w0_0_b522 3 12 big (by omega) (by omega) (by decide)
  · exact wit_of_list_all w1_0_b522 4 12 big (by omega) (by omega) (by decide)
def stA_5_3_2_3 (s : ℕ) : List ℕ := match s with
  | 3 => [2, 2, 2]
  | 4 => [2, 2, 2]
  | _ => [2, 2, 2]
def stY_5_3_2_3 (s : ℕ) : List ℕ := match s with
  | 3 => [2, 2, 2]
  | 4 => [2, 2, 2]
  | _ => [2, 2, 2]
def oa_5_3_2_3 (s : ℕ) : List ℕ := match s with
  | 3 => [2, 2, 1]
  | 4 => [2, 2, 1]
  | _ => [2, 2, 2]
def ojRaw_5_3_2_3 (s : ℕ) : List ℕ := match s with
  | 3 => [2, 2, 1]
  | 4 => [2, 2, 1]
  | _ => [2, 2, 2]
lemma ok_dwd_5_3_2_3 (s : ℕ) (hs1 : 3 ≤ s) (hsm : s < 5) :
    2 < (stA_5_3_2_3 s).length ∧ 2 < (stY_5_3_2_3 s).length ∧ 2 < (oa_5_3_2_3 s).length ∧ 2 < (ojRaw_5_3_2_3 s).length ∧
    sTT 5 3 2 (3 - 1) 1 (s - (3 - 1)) (stA_5_3_2_3 s) = true ∧
    sTT 5 3 2 (3 - 1) 1 (s - (3 - 1) + 1) (stY_5_3_2_3 s) = true ∧
    oTT 5 3 2 (3 - 1) 2 (s - (3 - 1) + 1) false (oa_5_3_2_3 s) = true ∧
    oTT 5 3 2 (3 - 1) 2 (s - (3 - 1) + 1) true (ojRaw_5_3_2_3 s) = true := by
  have hs : s = 3 ∨ s = 4 := by omega
  rcases hs with rfl | rfl
  · exact ⟨by decide, by decide, by decide, by decide, s18, s21, o8, o9⟩
  · exact ⟨by decide, by decide, by decide, by decide, s21, s22, o10, o11⟩
def ojOv_b532 : List ℕ := [2, 2, 2]
def chk_b532 (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 3 2 10000 49473 29473 0 [0, 10000, 20000] 0 [0, 10000, 20000] 0 (stA_5_3_2_3 s) (stY_5_3_2_3 s) (oa_5_3_2_3 s) (listMin (ojRaw_5_3_2_3 s) ojOv_b532) zhTbls_5_3_2 st2cA_5_3_2 st2cY_5_3_2 w.2.1 w.2.2
lemma w0_0_b532 : ([(3, 0, []), (4, 0, []), (5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 0, []), (11, 0, [])] : List W2).all (chk_b532 3) = true := by decide
lemma w1_0_b532 : ([(4, 0, []), (5, 0, []), (6, 0, []), (7, 0, []), (8, 3, []), (9, 3, []), (10, 3, []), (11, 3, [])] : List W2).all (chk_b532 4) = true := by decide
lemma ok_stage_b532 (s big : ℕ) (hs1 : 3 ≤ s) (hsm : s < 5) (hsb : s ≤ big) (hba : big ≤ 11) :
    ∃ t1 sub, chk_b532 s (big, t1, sub) = true := by
  have hs : s = 3 ∨ s = 4 := by omega
  rcases hs with rfl | rfl
  · exact wit_of_list_all w0_0_b532 3 11 big (by omega) (by omega) (by decide)
  · exact wit_of_list_all w1_0_b532 4 11 big (by omega) (by omega) (by decide)
def stA_6_2_2_4 (s : ℕ) : List ℕ := match s with
  | 4 => [2, 2, 2]
  | 5 => [2, 2, 2]
  | _ => [2, 2, 2]
def stY_6_2_2_4 (s : ℕ) : List ℕ := match s with
  | 4 => [2, 2, 2]
  | 5 => [2, 2, 2]
  | _ => [2, 2, 2]
def oa_6_2_2_4 (s : ℕ) : List ℕ := match s with
  | 4 => [2, 2, 1]
  | 5 => [2, 2, 1]
  | _ => [2, 2, 2]
def ojRaw_6_2_2_4 (s : ℕ) : List ℕ := match s with
  | 4 => [2, 2, 1]
  | 5 => [2, 2, 1]
  | _ => [2, 2, 2]
lemma ok_dwd_6_2_2_4 (s : ℕ) (hs1 : 4 ≤ s) (hsm : s < 6) :
    2 < (stA_6_2_2_4 s).length ∧ 2 < (stY_6_2_2_4 s).length ∧ 2 < (oa_6_2_2_4 s).length ∧ 2 < (ojRaw_6_2_2_4 s).length ∧
    sTT 6 2 2 (4 - 1) 1 (s - (4 - 1)) (stA_6_2_2_4 s) = true ∧
    sTT 6 2 2 (4 - 1) 1 (s - (4 - 1) + 1) (stY_6_2_2_4 s) = true ∧
    oTT 6 2 2 (4 - 1) 2 (s - (4 - 1) + 1) false (oa_6_2_2_4 s) = true ∧
    oTT 6 2 2 (4 - 1) 2 (s - (4 - 1) + 1) true (ojRaw_6_2_2_4 s) = true := by
  have hs : s = 4 ∨ s = 5 := by omega
  rcases hs with rfl | rfl
  · exact ⟨by decide, by decide, by decide, by decide, s26, s32, o12, o13⟩
  · exact ⟨by decide, by decide, by decide, by decide, s32, s33, o14, o15⟩
def ojOv_b622 : List ℕ := [2, 2, 2]
def chk_b622 (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 4 2 10000 53703 33703 0 [0, 10000, 20000] 0 [0, 10000, 20000] 0 (stA_6_2_2_4 s) (stY_6_2_2_4 s) (oa_6_2_2_4 s) (listMin (ojRaw_6_2_2_4 s) ojOv_b622) zhTbls_6_2_2 st2cA_6_2_2 st2cY_6_2_2 w.2.1 w.2.2
lemma w0_0_b622 : ([(4, 0, []), (5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 0, []), (11, 0, []), (12, 0, []), (13, 0, []), (14, 4, []), (15, 4, [])] : List W2).all (chk_b622 4) = true := by decide
lemma w1_0_b622 : ([(5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 4, []), (10, 4, []), (11, 4, []), (12, 4, []), (13, 4, []), (14, 4, []), (15, 4, [])] : List W2).all (chk_b622 5) = true := by decide
lemma ok_stage_b622 (s big : ℕ) (hs1 : 4 ≤ s) (hsm : s < 6) (hsb : s ≤ big) (hba : big ≤ 15) :
    ∃ t1 sub, chk_b622 s (big, t1, sub) = true := by
  have hs : s = 4 ∨ s = 5 := by omega
  rcases hs with rfl | rfl
  · exact wit_of_list_all w0_0_b622 4 15 big (by omega) (by omega) (by decide)
  · exact wit_of_list_all w1_0_b622 5 15 big (by omega) (by omega) (by decide)
def stA_6_1_2_4 (s : ℕ) : List ℕ := match s with
  | 4 => [2, 2, 2]
  | 5 => [2, 2, 2]
  | _ => [2, 2, 2]
def stY_6_1_2_4 (s : ℕ) : List ℕ := match s with
  | 4 => [2, 2, 2]
  | 5 => [2, 2, 2]
  | _ => [2, 2, 2]
def oa_6_1_2_4 (s : ℕ) : List ℕ := match s with
  | 4 => [2, 2, 1]
  | 5 => [2, 2, 1]
  | _ => [2, 2, 2]
def ojRaw_6_1_2_4 (s : ℕ) : List ℕ := match s with
  | 4 => [2, 2, 1]
  | 5 => [2, 2, 1]
  | _ => [2, 2, 2]
lemma ok_dwd_6_1_2_4 (s : ℕ) (hs1 : 4 ≤ s) (hsm : s < 6) :
    2 < (stA_6_1_2_4 s).length ∧ 2 < (stY_6_1_2_4 s).length ∧ 2 < (oa_6_1_2_4 s).length ∧ 2 < (ojRaw_6_1_2_4 s).length ∧
    sTT 6 1 2 (4 - 1) 1 (s - (4 - 1)) (stA_6_1_2_4 s) = true ∧
    sTT 6 1 2 (4 - 1) 1 (s - (4 - 1) + 1) (stY_6_1_2_4 s) = true ∧
    oTT 6 1 2 (4 - 1) 2 (s - (4 - 1) + 1) false (oa_6_1_2_4 s) = true ∧
    oTT 6 1 2 (4 - 1) 2 (s - (4 - 1) + 1) true (ojRaw_6_1_2_4 s) = true := by
  have hs : s = 4 ∨ s = 5 := by omega
  rcases hs with rfl | rfl
  · exact ⟨by decide, by decide, by decide, by decide, s37, s43, o16, o17⟩
  · exact ⟨by decide, by decide, by decide, by decide, s43, s44, o18, o19⟩
def ojOv_b612_lo : List ℕ := [2, 2, 2]
def chk_b612_lo (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 4 2 10000 51034 31034 0 [0, 10000, 20000] 0 [0, 10000, 20000] 0 (stA_6_1_2_4 s) (stY_6_1_2_4 s) (oa_6_1_2_4 s) (listMin (ojRaw_6_1_2_4 s) ojOv_b612_lo) zhTbls_6_1_2 st2cA_6_1_2 st2cY_6_1_2 w.2.1 w.2.2
lemma w0_0_b612_lo : ([(4, 0, []), (5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 4, []), (11, 4, []), (12, 4, []), (13, 4, []), (14, 4, []), (15, 4, []), (16, 4, [])] : List W2).all (chk_b612_lo 4) = true := by decide
lemma w1_0_b612_lo : ([(5, 0, []), (6, 0, []), (7, 4, []), (8, 4, []), (9, 4, []), (10, 4, []), (11, 4, []), (12, 4, []), (13, 4, []), (14, 4, []), (15, 4, []), (16, 4, [])] : List W2).all (chk_b612_lo 5) = true := by decide
lemma ok_stage_b612_lo (s big : ℕ) (hs1 : 4 ≤ s) (hsm : s < 6) (hsb : s ≤ big) (hba : big ≤ 16) :
    ∃ t1 sub, chk_b612_lo s (big, t1, sub) = true := by
  have hs : s = 4 ∨ s = 5 := by omega
  rcases hs with rfl | rfl
  · exact wit_of_list_all w0_0_b612_lo 4 16 big (by omega) (by omega) (by decide)
  · exact wit_of_list_all w1_0_b612_lo 5 16 big (by omega) (by omega) (by decide)
def stA_6_1_2_3 (s : ℕ) : List ℕ := match s with
  | 3 => [2, 2, 2]
  | 4 => [2, 2, 2]
  | 5 => [2, 2, 2]
  | _ => [2, 2, 2]
def stY_6_1_2_3 (s : ℕ) : List ℕ := match s with
  | 3 => [2, 2, 2]
  | 4 => [2, 2, 2]
  | 5 => [2, 2, 2]
  | _ => [2, 2, 2]
def oa_6_1_2_3 (s : ℕ) : List ℕ := match s with
  | 3 => [2, 2, 2]
  | 4 => [2, 2, 2]
  | 5 => [2, 2, 2]
  | _ => [2, 2, 2]
def ojRaw_6_1_2_3 (s : ℕ) : List ℕ := match s with
  | 3 => [2, 2, 2]
  | 4 => [2, 2, 2]
  | 5 => [2, 2, 2]
  | _ => [2, 2, 2]
lemma ok_dwd_6_1_2_3 (s : ℕ) (hs1 : 3 ≤ s) (hsm : s < 6) :
    2 < (stA_6_1_2_3 s).length ∧ 2 < (stY_6_1_2_3 s).length ∧ 2 < (oa_6_1_2_3 s).length ∧ 2 < (ojRaw_6_1_2_3 s).length ∧
    sTT 6 1 2 (3 - 1) 1 (s - (3 - 1)) (stA_6_1_2_3 s) = true ∧
    sTT 6 1 2 (3 - 1) 1 (s - (3 - 1) + 1) (stY_6_1_2_3 s) = true ∧
    oTT 6 1 2 (3 - 1) 2 (s - (3 - 1) + 1) false (oa_6_1_2_3 s) = true ∧
    oTT 6 1 2 (3 - 1) 2 (s - (3 - 1) + 1) true (ojRaw_6_1_2_3 s) = true := by
  have hs : s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases hs with rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide, by decide, s36, s41, o20, o21⟩
  · exact ⟨by decide, by decide, by decide, by decide, s41, s42, o22, o23⟩
  · exact ⟨by decide, by decide, by decide, by decide, s42, s46, o24, o25⟩
def ojOv_b612_hi_k1 : List ℕ := [2, 1, 0]
def chk_b612_hi_k1 (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 3 2 10000 49999 29999 0 [0, 10000, 20000] 0 [0, 10000, 20000] 0 (stA_6_1_2_3 s) (stY_6_1_2_3 s) (oa_6_1_2_3 s) (listMin (ojRaw_6_1_2_3 s) ojOv_b612_hi_k1) zhTbls_6_1_2 st2cA_6_1_2 st2cY_6_1_2 w.2.1 w.2.2
lemma w0_0_b612_hi_k1 : ([(3, 0, []), (4, 0, []), (5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 0, []), (11, 0, []), (12, 0, []), (13, 0, []), (14, 0, []), (15, 0, []), (16, 0, [])] : List W2).all (chk_b612_hi_k1 3) = true := by decide
lemma w1_0_b612_hi_k1 : ([(4, 0, []), (5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 3, []), (11, 3, []), (12, 3, []), (13, 3, []), (14, 3, []), (15, 3, []), (16, 3, [])] : List W2).all (chk_b612_hi_k1 4) = true := by decide
lemma w2_0_b612_hi_k1 : ([(5, 0, []), (6, 0, []), (7, 0, []), (8, 3, []), (9, 3, []), (10, 3, []), (11, 3, []), (12, 3, []), (13, 3, []), (14, 3, []), (15, 3, []), (16, 3, [])] : List W2).all (chk_b612_hi_k1 5) = true := by decide
lemma ok_stage_b612_hi_k1 (s big : ℕ) (hs1 : 3 ≤ s) (hsm : s < 6) (hsb : s ≤ big) (hba : big ≤ 16) :
    ∃ t1 sub, chk_b612_hi_k1 s (big, t1, sub) = true := by
  have hs : s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases hs with rfl | rfl | rfl
  · exact wit_of_list_all w0_0_b612_hi_k1 3 16 big (by omega) (by omega) (by decide)
  · exact wit_of_list_all w1_0_b612_hi_k1 4 16 big (by omega) (by omega) (by decide)
  · exact wit_of_list_all w2_0_b612_hi_k1 5 16 big (by omega) (by omega) (by decide)
def ojOv_b612_hi_k2 : List ℕ := [2, 1, 0]
def chk_b612_hi_k2 (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 4 2 10000 49999 30001 0 [62, 10000, 19998] 0 [0, 10000, 19998] 62 (stA_6_1_2_4 s) (stY_6_1_2_4 s) (oa_6_1_2_4 s) (listMin (ojRaw_6_1_2_4 s) ojOv_b612_hi_k2) zhTbls_6_1_2 st2cA_6_1_2 st2cY_6_1_2 w.2.1 w.2.2
lemma w0_0_b612_hi_k2 : ([(4, 0, []), (5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 0, []), (10, 4, []), (11, 4, []), (12, 4, []), (13, 4, []), (14, 4, []), (15, 4, []), (16, 4, [])] : List W2).all (chk_b612_hi_k2 4) = true := by decide
lemma w1_0_b612_hi_k2 : ([(5, 0, []), (6, 0, []), (7, 0, []), (8, 4, []), (9, 4, []), (10, 4, []), (11, 4, []), (12, 4, []), (13, 4, []), (14, 4, []), (15, 4, []), (16, 4, [])] : List W2).all (chk_b612_hi_k2 5) = true := by decide
lemma ok_stage_b612_hi_k2 (s big : ℕ) (hs1 : 4 ≤ s) (hsm : s < 6) (hsb : s ≤ big) (hba : big ≤ 16) :
    ∃ t1 sub, chk_b612_hi_k2 s (big, t1, sub) = true := by
  have hs : s = 4 ∨ s = 5 := by omega
  rcases hs with rfl | rfl
  · exact wit_of_list_all w0_0_b612_hi_k2 4 16 big (by omega) (by omega) (by decide)
  · exact wit_of_list_all w1_0_b612_hi_k2 5 16 big (by omega) (by omega) (by decide)
def stA_6_1_3_4 (s : ℕ) : List ℕ := match s with
  | 4 => [3, 2, 2, 0]
  | 5 => [3, 2, 2, 0]
  | _ => [3, 3, 3, 3]
def stY_6_1_3_4 (s : ℕ) : List ℕ := match s with
  | 4 => [3, 2, 2, 0]
  | 5 => [3, 2, 2, 0]
  | _ => [3, 3, 3, 3]
def oa_6_1_3_4 (s : ℕ) : List ℕ := match s with
  | 4 => [3, 2, 1, 0]
  | 5 => [3, 2, 1, 0]
  | _ => [3, 3, 3, 3]
def ojRaw_6_1_3_4 (s : ℕ) : List ℕ := match s with
  | 4 => [3, 2, 1, 0]
  | 5 => [3, 2, 1, 0]
  | _ => [3, 3, 3, 3]
lemma ok_dwd_6_1_3_4 (s : ℕ) (hs1 : 4 ≤ s) (hsm : s < 6) :
    3 < (stA_6_1_3_4 s).length ∧ 3 < (stY_6_1_3_4 s).length ∧ 3 < (oa_6_1_3_4 s).length ∧ 3 < (ojRaw_6_1_3_4 s).length ∧
    sTT 6 1 3 (4 - 1) 1 (s - (4 - 1)) (stA_6_1_3_4 s) = true ∧
    sTT 6 1 3 (4 - 1) 1 (s - (4 - 1) + 1) (stY_6_1_3_4 s) = true ∧
    oTT 6 1 3 (4 - 1) 2 (s - (4 - 1) + 1) false (oa_6_1_3_4 s) = true ∧
    oTT 6 1 3 (4 - 1) 2 (s - (4 - 1) + 1) true (ojRaw_6_1_3_4 s) = true := by
  have hs : s = 4 ∨ s = 5 := by omega
  rcases hs with rfl | rfl
  · exact ⟨by decide, by decide, by decide, by decide, s9, s50, o26, o27⟩
  · exact ⟨by decide, by decide, by decide, by decide, s50, s7, o2, o3⟩
def ojOv_b613_b1 : List ℕ := [3, 3, 3, 3]
def chk_b613_b1 (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 4 3 3000 15413 9413 0 [1000, 4000, 6000, 6000] 0 [1000, 4000, 6000, 6000] 0 (stA_6_1_3_4 s) (stY_6_1_3_4 s) (oa_6_1_3_4 s) (listMin (ojRaw_6_1_3_4 s) ojOv_b613_b1) zhTbls_6_1_3 st2cA_6_1_3 st2cY_6_1_3 w.2.1 w.2.2
lemma w0_0_b613_b1 : ([(4, 0, []), (5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 4, []), (10, 4, []), (11, 4, []), (12, 4, []), (13, 4, []), (14, 4, []), (15, 4, []), (16, 4, [])] : List W2).all (chk_b613_b1 4) = true := by decide
lemma w1_0_b613_b1 : ([(5, 0, []), (6, 0, []), (7, 4, []), (8, 4, []), (9, 4, []), (10, 4, []), (11, 4, []), (12, 4, []), (13, 4, []), (14, 4, []), (15, 4, []), (16, 4, [])] : List W2).all (chk_b613_b1 5) = true := by decide
lemma ok_stage_b613_b1 (s big : ℕ) (hs1 : 4 ≤ s) (hsm : s < 6) (hsb : s ≤ big) (hba : big ≤ 16) :
    ∃ t1 sub, chk_b613_b1 s (big, t1, sub) = true := by
  have hs : s = 4 ∨ s = 5 := by omega
  rcases hs with rfl | rfl
  · exact wit_of_list_all w0_0_b613_b1 4 16 big (by omega) (by omega) (by decide)
  · exact wit_of_list_all w1_0_b613_b1 5 16 big (by omega) (by omega) (by decide)
def ojOv_b613_b2b : List ℕ := [3, 3, 3, 3]
def chk_b613_b2b (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 4 3 2000 10068 6068 0 [1000, 2000, 4000, 4000] 0 [1000, 2000, 4000, 4000] 0 (stA_6_1_3_4 s) (stY_6_1_3_4 s) (oa_6_1_3_4 s) (listMin (ojRaw_6_1_3_4 s) ojOv_b613_b2b) zhTbls_6_1_3 st2cA_6_1_3 st2cY_6_1_3 w.2.1 w.2.2
lemma w0_0_b613_b2b : ([(4, 0, []), (5, 0, []), (6, 0, []), (7, 0, []), (8, 0, []), (9, 4, []), (10, 4, []), (11, 4, []), (12, 4, []), (13, 4, []), (14, 4, []), (15, 4, []), (16, 4, [])] : List W2).all (chk_b613_b2b 4) = true := by decide
lemma w1_0_b613_b2b : ([(5, 0, []), (6, 0, []), (7, 4, []), (8, 4, []), (9, 4, []), (10, 4, []), (11, 4, []), (12, 4, [])] : List W2).all (chk_b613_b2b 5) = true := by decide
lemma ok_stage_b613_b2b (s big : ℕ) (hs1 : 4 ≤ s) (hsm : s < 6) (hsb : s ≤ big) (hba : big ≤ 16) (hnot : ¬ (s = 5 ∧ 13 ≤ big)) :
    ∃ t1 sub, chk_b613_b2b s (big, t1, sub) = true := by
  have hs : s = 4 ∨ s = 5 := by omega
  rcases hs with rfl | rfl
  · exact wit_of_list_all w0_0_b613_b2b 4 16 big (by omega) (by omega) (by decide)
  · exact wit_of_list_all w1_0_b613_b2b 5 12 big (by omega) (by omega) (by decide)
lemma k_complete_paths {s big : ℕ} {G : SimpleGraph (Fin s ⊕ Fin big)}
    (S_A : Finset (Fin s)) (S_Y : Finset (Fin big))
    (hfull : ∀ x ∈ S_A, ∀ y ∈ S_Y, G.Adj (Sum.inl x) (Sum.inr y))
    (x1 x2 : Fin s) (hx1 : x1 ∈ S_A) (hx2 : x2 ∈ S_A) (hne : x1 ≠ x2)
    (j : ℕ) (hj1 : 1 ≤ j) (hjA : j + 1 ≤ S_A.card) (hjY : j ≤ S_Y.card) :
    ∃ P : G.Walk (Sum.inl x1) (Sum.inl x2), P.IsPath ∧ P.length = 2 * j := by
  have hA_rem : j - 1 ≤ ((S_A.erase x1).erase x2).card := by
    have h1 := Finset.card_erase_of_mem hx1
    have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hx2⟩)
    omega
  obtain ⟨A0, hA0_sub, hA0_c⟩ := Finset.exists_subset_card_eq hA_rem
  obtain ⟨Y0, hY0_sub, hY0_c⟩ := Finset.exists_subset_card_eq hjY
  let LA := A0.toList; let LY := Y0.toList
  have hLA_len : LA.length = j - 1 := by rw [Finset.length_toList, hA0_c]
  have hLY_len : LY.length = j := by rw [Finset.length_toList, hY0_c]
  have hLA_nd : LA.Nodup := A0.nodup_toList
  have hLY_nd : LY.Nodup := Y0.nodup_toList
  have hLA_mem : ∀ a ∈ LA, a ∈ S_A ∧ a ≠ x1 ∧ a ≠ x2 := fun a ha => by
    have hm := hA0_sub (Finset.mem_toList.mp ha)
    have h2 := Finset.mem_erase.mp hm; have h1 := Finset.mem_erase.mp h2.2
    exact ⟨h1.2, h1.1, h2.1⟩
  have hLY_mem : ∀ y ∈ LY, y ∈ S_Y := fun y hy => hY0_sub (Finset.mem_toList.mp hy)
  have hbuild : ∀ (k : ℕ) (as : List (Fin s)) (ys : List (Fin big)) (u v : Fin s),
      1 ≤ k → as.length = k - 1 → ys.length = k → as.Nodup → ys.Nodup →
      u ∈ S_A → v ∈ S_A → u ≠ v → (∀ a ∈ as, a ∈ S_A ∧ a ≠ u ∧ a ≠ v) → (∀ y ∈ ys, y ∈ S_Y) →
      ∃ P : G.Walk (Sum.inl u) (Sum.inl v), P.IsPath ∧ P.length = 2 * k ∧
        ∀ z ∈ P.support, (∃ a, z = Sum.inl a ∧ (a = u ∨ a = v ∨ a ∈ as)) ∨ (∃ y, z = Sum.inr y ∧ y ∈ ys) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ h; omega
    | succ k' ih =>
      intro as ys u v _ has hys hand ynd hu hv huv ham hym
      cases ys with
      | nil => simp at hys
      | cons y0 ys' =>
        cases k' with
        | zero =>
          refine ⟨Walk.cons (hfull u hu y0 (hym y0 (List.mem_cons_self)))
            (Walk.cons (hfull v hv y0 (hym y0 (List.mem_cons_self))).symm Walk.nil), ?_, rfl, ?_⟩
          · rw [Walk.isPath_def]; simp [huv]
          · intro z hz; simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl
            · exact Or.inl ⟨u, rfl, Or.inl rfl⟩
            · exact Or.inr ⟨y0, rfl, List.mem_cons_self⟩
            · exact Or.inl ⟨v, rfl, Or.inr (Or.inl rfl)⟩
        | succ k'' =>
          cases as with
          | nil => simp at has
          | cons a0 as' =>
            have ha0 := ham a0 (List.mem_cons_self)
            have hy0 := hym y0 (List.mem_cons_self)
            obtain ⟨P, hPp, hPl, hPsup⟩ := ih as' ys' a0 v (by omega) (by simp at has; omega) (by simp at hys; omega)
              (List.nodup_cons.mp hand).2 (List.nodup_cons.mp ynd).2 ha0.1 hv ha0.2.2
              (fun a ha => ⟨(ham a (List.mem_cons_of_mem _ ha)).1, fun h => (List.nodup_cons.mp hand).1 (h ▸ ha), (ham a (List.mem_cons_of_mem _ ha)).2.2⟩)
              (fun y hy => hym y (List.mem_cons_of_mem _ hy))
            have hu_not : Sum.inl u ∉ P.support := fun hm => by
              rcases hPsup _ hm with ⟨a, hae, hmem⟩ | ⟨_, h, _⟩
              · have he := Sum.inl.inj hae; subst he
                rcases hmem with h1 | h1 | h1
                · exact ha0.2.1 h1.symm
                · exact huv h1
                · exact (ham u (List.mem_cons_of_mem _ h1)).2.1 rfl
              · cases h
            have hy0_not : Sum.inr y0 ∉ P.support := fun hm => by
              rcases hPsup _ hm with ⟨_, h, _⟩ | ⟨y, hye, hmem⟩
              · cases h
              · exact (List.nodup_cons.mp ynd).1 (Sum.inr.inj hye ▸ hmem)
            let Q := Walk.cons (hfull u hu y0 hy0) (Walk.cons (hfull a0 ha0.1 y0 hy0).symm P)
            refine ⟨Q, ?_, by simp [Q, hPl]; omega, ?_⟩
            · rw [Walk.isPath_def]; simp only [Q, Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
              exact ⟨⟨by simp, hu_not⟩, hy0_not, hPp.support_nodup⟩
            · intro z hz; simp only [Q, Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | rfl | hm
              · exact Or.inl ⟨u, rfl, Or.inl rfl⟩
              · exact Or.inr ⟨y0, rfl, List.mem_cons_self⟩
              · rcases hPsup z hm with ⟨a, hae, hmem⟩ | ⟨y, hye, hmem⟩
                · rcases hmem with rfl | rfl | h'
                  · exact Or.inl ⟨a, hae, Or.inr (Or.inr (List.mem_cons_self))⟩
                  · exact Or.inl ⟨a, hae, Or.inr (Or.inl rfl)⟩
                  · exact Or.inl ⟨a, hae, Or.inr (Or.inr (List.mem_cons_of_mem _ h'))⟩
                · exact Or.inr ⟨y, hye, List.mem_cons_of_mem _ hmem⟩
  obtain ⟨P, hPp, hPl, _⟩ := hbuild j LA LY x1 x2 hj1 hLA_len hLY_len hLA_nd hLY_nd hx1 hx2 hne hLA_mem hLY_mem
  exact ⟨P, hPp, hPl⟩
lemma close_box_5_1_2 (hghlm : BipGHLM) (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig)
    {R : SimpleGraph (Fin 13 ⊕ Fin 12)} {w : Fin 13 ⊕ Fin 12 → ℕ} {eC : ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 5 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 2) (heC : eC ≤ 16)
    (hEdge : 19 * 18 ≤ 3 * (eC + bipEdgesIn R Finset.univ + ∑ v, w v))
    (hedge : ∀ x y, R.Adj x y → (edgeCKVal 5 (w x) (w y) = 0 → False) ∧ eC ≤ edgeCKVal 5 (w x) (w y))
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 6 → forb r = true → ∃ h : ℕ, 5 ≤ h ∧ h < 6 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (6 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 6 1 forb (w x))
    (hopp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 6 → forb r = true → ∃ h : ℕ, 5 ≤ h ∧ h < 6 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (6 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 6 1 forb (w x) ∧ w x ≤ exactMaxT 6 1 (fun r => forb ((6 - r) % 6)) (w y)) : False := by
  have hphi_core : ∃ c_num : ℕ, 97 ≤ c_num ∧ phi1 Finset.univ (fun v => c_num - 24 * w v) ≤ 24 * bipEdgesIn R Finset.univ := by
    by_cases he14 : eC ≤ 14
    · refine ⟨98, by omega, ?_⟩
      let u : Fin 13 ⊕ Fin 12 → ℕ := fun v => 98 - 24 * w v
      have hsum : (∑ v : Fin 13 ⊕ Fin 12, u v) + 24 * (∑ v, w v) = 25 * 98 := by
        calc (∑ v, u v) + 24 * (∑ v, w v) = ∑ v, (u v + 24 * w v) := by rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          _ = ∑ _v : Fin 13 ⊕ Fin 12, 98 := Finset.sum_congr rfl fun v _ => by dsimp only [u]; have := hw v; omega
          _ = 25 * 98 := by simp
      have hmax : 50 ≤ (Finset.univ.image u).max.getD 0 := by
        obtain ⟨M, hM⟩ := Finset.max_of_nonempty (Finset.univ_nonempty.image u)
        rw [hM]; dsimp only [Option.getD]
        exact (by dsimp only [u]; have := hw (Sum.inl 0); omega : 50 ≤ u (Sum.inl 0)).trans (Finset.le_max_of_eq (Finset.mem_image_of_mem u (Finset.mem_univ _)) hM)
      unfold phi1
      change (∑ v, u v) - (Finset.univ.image u).max.getD 0 ≤ 24 * bipEdgesIn R Finset.univ
      omega
    · refine ⟨97, by omega, ?_⟩
      have hsw_le : (∑ v : Fin 13 ⊕ Fin 12, w v) ≤ 50 := by
        calc (∑ v, w v) ≤ ∑ _ : Fin 13 ⊕ Fin 12, 2 := Finset.sum_le_sum fun v _ => hw v
          _ = 50 := by simp
      have he_pos : 0 < bipEdgesIn R Finset.univ := by omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp he_pos; rw [Finset.mem_filter] at hp
      have hed := (hedge (Sum.inl p.1) (Sum.inr p.2) hp.2.2.2).2
      have hv1 : ∃ v0 : Fin 13 ⊕ Fin 12, w v0 ≤ 1 := by
        by_contra hall
        have h1 : w (Sum.inl p.1) = 2 := by have := hw (Sum.inl p.1); by_contra hne; exact hall ⟨Sum.inl p.1, by omega⟩
        have h2 : w (Sum.inr p.2) = 2 := by have := hw (Sum.inr p.2); by_contra hne; exact hall ⟨Sum.inr p.2, by omega⟩
        rw [h1, h2] at hed; have : edgeCKVal 5 2 2 = 14 := by decide
        omega
      obtain ⟨v0, hv0⟩ := hv1
      let u : Fin 13 ⊕ Fin 12 → ℕ := fun v => 97 - 24 * w v
      have hsum : (∑ v : Fin 13 ⊕ Fin 12, u v) + 24 * (∑ v, w v) = 25 * 97 := by
        calc (∑ v, u v) + 24 * (∑ v, w v) = ∑ v, (u v + 24 * w v) := by rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          _ = ∑ _v : Fin 13 ⊕ Fin 12, 97 := Finset.sum_congr rfl fun v _ => by dsimp only [u]; have := hw v; omega
          _ = 25 * 97 := by simp
      have hmax : 73 ≤ (Finset.univ.image u).max.getD 0 := by
        obtain ⟨M, hM⟩ := Finset.max_of_nonempty (Finset.univ_nonempty.image u)
        rw [hM]; dsimp only [Option.getD]
        exact (by dsimp only [u]; omega : 73 ≤ u v0).trans (Finset.le_max_of_eq (Finset.mem_image_of_mem u (Finset.mem_univ _)) hM)
      unfold phi1
      change (∑ v, u v) - (Finset.univ.image u).max.getD 0 ≤ 24 * bipEdgesIn R Finset.univ
      omega
  obtain ⟨c_num, hc97, hphi0⟩ := hphi_core
  let u : Fin 13 ⊕ Fin 12 → ℕ := fun v => c_num - 24 * w v
  obtain ⟨K, hK3, hKc, hK2c, hKphi, hKdeg⟩ :=
    htp.1 24 13 12 (c_num - 48) (by omega) (by omega) (by omega) R hRb u
      (fun v => by dsimp only [u]; have := hw v; omega) hphi0
  have hdeg3 : ∀ v ∈ K, 3 ≤ (K.filter (R.Adj v)).card := fun v hv => by have := hKdeg v hv; omega
  have hphi_K : (K.card - 1) * c_num ≤ 24 * (bipEdgesIn R K + ∑ v ∈ K, w v) := by
    unfold phi1 at hKphi
    have hsum : (∑ v ∈ K, u v) + 24 * (∑ v ∈ K, w v) = K.card * c_num := by
      calc (∑ v ∈ K, u v) + 24 * (∑ v ∈ K, w v) = ∑ v ∈ K, (u v + 24 * w v) := by rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        _ = ∑ _v ∈ K, c_num := Finset.sum_congr rfl fun v _ => by dsimp only [u]; have := hw v; omega
        _ = K.card * c_num := by simp
    have hmax : (K.image u).max.getD 0 ≤ c_num := by
      cases hM : (K.image u).max with
      | bot => dsimp only [Option.getD]; omega
      | coe M => dsimp only [Option.getD]; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_max hM); dsimp only [u]; omega
    have hmul : (K.card - 1) * c_num + c_num = K.card * c_num := by
      have : K.card - 1 + 1 = K.card := by omega
      calc _ = (K.card - 1 + 1) * c_num := by ring
        _ = K.card * c_num := by rw [this]
    omega
  obtain ⟨H0, emb0, hadj0, hisL0, hH0b, hKcard0, hE0eq, hdegH0, _, _⟩ := extract_bip_sub R hRb K
  let aK := (Finset.univ.filter fun x : Fin 13 => Sum.inl x ∈ K).card
  let bK := (Finset.univ.filter fun y : Fin 12 => Sum.inr y ∈ K).card
  have hKL0 : (K.filter (·.isLeft)).card = aK :=
    Finset.card_bij (fun v hv => match v with | Sum.inl x => x | Sum.inr _ => False.elim (by have := (Finset.mem_filter.mp hv).2; cases this))
      (fun v hv => by rw [Finset.mem_filter] at hv ⊢; cases v with | inl x => exact ⟨Finset.mem_univ _, hv.1⟩ | inr _ => cases hv.2)
      (fun v1 h1 v2 h2 h => by rw [Finset.mem_filter] at h1 h2; cases v1 with | inl _ => (cases v2 with | inl _ => exact congrArg Sum.inl h | inr _ => cases h2.2) | inr _ => cases h1.2)
      (fun x hx => by rw [Finset.mem_filter] at hx; exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨hx.2, rfl⟩, rfl⟩)
  have hKR0 : (K.filter (·.isRight)).card = bK :=
    Finset.card_bij (fun v hv => match v with | Sum.inr y => y | Sum.inl _ => False.elim (by have := (Finset.mem_filter.mp hv).2; cases this))
      (fun v hv => by rw [Finset.mem_filter] at hv ⊢; cases v with | inr y => exact ⟨Finset.mem_univ _, hv.1⟩ | inl _ => cases hv.2)
      (fun v1 h1 v2 h2 h => by rw [Finset.mem_filter] at h1 h2; cases v1 with | inr _ => (cases v2 with | inr _ => exact congrArg Sum.inr h | inl _ => cases h2.2) | inl _ => cases h1.2)
      (fun y hy => by rw [Finset.mem_filter] at hy; exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨hy.2, rfl⟩, rfl⟩)
  have haK_le : aK ≤ 13 := (Finset.card_le_univ _).trans (by simp)
  have hbK_le : bK ≤ 12 := (Finset.card_le_univ _).trans (by simp)
  have hKcard_eq : K.card = aK + bK := by omega
  have haK_pos : 0 < aK := by
    by_contra h0; obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by have := hdeg3 v hv; omega : 0 < (K.filter (R.Adj v)).card)
    rw [Finset.mem_filter] at hq
    rcases hRb v q hq.2 with ⟨hl, _⟩ | ⟨_, hl⟩
    · cases v with | inl x => exact absurd (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩) (by omega) | inr _ => cases hl
    · cases q with | inl x => exact absurd (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1⟩⟩) (by omega) | inr _ => cases hl
  have hbK_pos : 0 < bK := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp haK_pos
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by have := hdeg3 (Sum.inl x0) (Finset.mem_filter.mp hx0).2; omega : 0 < (K.filter (R.Adj (Sum.inl x0))).card)
    rw [Finset.mem_filter] at hq
    rcases hRb _ _ hq.2 with ⟨_, hr⟩ | ⟨hr, _⟩
    · cases q with | inl _ => cases hr | inr y => exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1⟩⟩
    · cases hr
  have haK_del : 3 ≤ aK := by
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hbK_pos
    have hsub : K.filter (R.Adj (Sum.inr y0)) ⊆ K.filter (·.isLeft) := fun z hz => by
      rw [Finset.mem_filter] at hz ⊢; refine ⟨hz.1, ?_⟩; rcases hRb _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩; cases hl; exact hl
    exact (hdeg3 _ (Finset.mem_filter.mp hy0).2).trans ((Finset.card_le_card hsub).trans_eq hKL0)
  have hbK_del : 3 ≤ bK := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp haK_pos
    have hsub : K.filter (R.Adj (Sum.inl x0)) ⊆ K.filter (·.isRight) := fun z hz => by
      rw [Finset.mem_filter] at hz ⊢; refine ⟨hz.1, ?_⟩; rcases hRb _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩; exact hr; cases hr
    exact (hdeg3 _ (Finset.mem_filter.mp hx0).2).trans ((Finset.card_le_card hsub).trans_eq hKR0)
  by_cases hmin5 : 5 ≤ min aK bK
  · obtain ⟨hE3, h3s, hsw⟩ := m5_case2_star_bound (d := 1) hm5 hRb hRf hw hsame s1 hKc hK2c hdeg3 hmin5
    have hsum_ab : min aK bK + max aK bK = K.card := by omega
    have h1 : (K.card - 1) * 97 ≤ (K.card - 1) * c_num := Nat.mul_le_mul_left _ hc97
    omega
  · -- Case I: min(aK, bK) in {3, 4}! Use 4-bucket bound on oriented (s, big)!
    have hcore_c1 : ∀ {s big : ℕ} (H : SimpleGraph (Fin s ⊕ Fin big)) (eo : (Fin s ⊕ Fin big) ≃ (K : Set (Fin 13 ⊕ Fin 12)))
        (hadj : ∀ u v, H.Adj u v ↔ R.Adj (eo u).1 (eo v).1)
        (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
        (hsideY : ∀ y1 y2 : Fin big, (eo (Sum.inr y1)).1.isLeft = (eo (Sum.inr y2)).1.isLeft)
        (hsideOpp : ∀ (x : Fin s) (y : Fin big), ((eo (Sum.inl x)).1.isLeft ∧ (eo (Sum.inr y)).1.isRight) ∨ ((eo (Sum.inl x)).1.isRight ∧ (eo (Sum.inr y)).1.isLeft))
        (hs3 : 3 ≤ s) (hs4 : s ≤ 4) (hsb : s ≤ big) (hbig13 : big ≤ 13)
        (hH2c : H.Connected ∧ ∀ v, (H.induce {z | z ≠ v}).Connected)
        (hdegH : ∀ v, 3 ≤ (Finset.univ.filter fun q => H.Adj v q).card)
        (hEeq : (Finset.univ.filter fun p : Fin s × Fin big => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card = bipEdgesIn R K), False := by
      intro s big H eo hadj hHb hsideY hsideOpp hs3 hs4 hsb hbig13 hH2c hdegH hEeq
      have hK_sb : K.card = s + big := by have := Fintype.card_congr eo; simp at this; omega
      have hphi_97 : (s + big - 1) * 97 ≤ 24 * (bipEdgesIn R K + ∑ v ∈ K, w v) :=
        (Nat.mul_le_mul_left _ hc97).trans (by rw [← hK_sb]; exact hphi_K)
      have hdegB : ∀ y : Fin big, 3 ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card := fun y => by
        have h1 := hdegH (Sum.inr y)
        have hle : (Finset.univ.filter fun q => H.Adj (Sum.inr y) q).card ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card :=
          Finset.card_le_card_of_injOn (fun q => match q with | Sum.inl x => x | Sum.inr _ => ⟨0, by omega⟩)
            (fun q hq => by rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢; cases q with | inr _ => exfalso; rcases hHb _ _ hq.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h | inl x => exact ⟨Finset.mem_univ _, hq.2.symm⟩)
            (fun q1 h1 q2 h2 h => by rw [Finset.mem_coe, Finset.mem_filter] at h1 h2; cases q1 with | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h' | inl _ => (cases q2 with | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h' | inl _ => exact congrArg Sum.inl h))
        omega
      have hsumK : (∑ v ∈ K, w v) = (∑ x : Fin s, w (eo (Sum.inl x)).1) + ∑ y : Fin big, w (eo (Sum.inr y)).1 := by
        have h1 : (∑ v ∈ K, w v) = ∑ z : Fin s ⊕ Fin big, w (eo z).1 := by
          symm; exact Finset.sum_bij (fun z _ => (eo z).1) (fun z _ => (eo z).2) (fun _ _ _ _ h => eo.injective (Subtype.ext h))
            (fun v hv => ⟨eo.symm ⟨v, hv⟩, Finset.mem_univ _, congrArg Subtype.val (eo.apply_symm_apply ⟨v, hv⟩)⟩) (fun _ _ => rfl)
        rw [h1, Fintype.sum_sum_type]
      have hE_sum : bipEdgesIn R K = ∑ y : Fin big, (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card := by
        rw [← hEeq, Finset.card_eq_sum_ones]
        have : (Finset.univ.filter fun p : Fin s × Fin big => H.Adj (Sum.inl p.1) (Sum.inr p.2)) =
            Finset.univ.biUnion (fun y : Fin big => (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).image (fun x => (x, y))) := by
          ext ⟨x, y⟩; simp
        rw [this, Finset.sum_biUnion (fun y1 _ y2 _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by simp at h1 h2; obtain ⟨_, _, ha1⟩ := h1; obtain ⟨_, _, ha2⟩ := h2; exact hne (congrArg Prod.snd (ha1.trans ha2.symm)))]
        refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h), Finset.card_eq_sum_ones]
      have hmask4 : ∀ (m0 m3 : Finset (Fin 4)), 3 ≤ m0.card → 3 ≤ m3.card →
          ∃ a1 a2 : Fin 4, a1 ≠ a2 ∧ a1 ∈ m0 ∧ a2 ∈ m0 ∧ a1 ∈ m3 ∧ a2 ∈ m3 := by
        intro m0 m3 h0 h3
        have h12 : 2 ≤ (m0 ∩ m3).card := by
          have hun := Finset.card_union_add_card_inter m0 m3
          have hle : (m0 ∪ m3).card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
          omega
        obtain ⟨a1, h1, a2, h2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (m0 ∩ m3).card)
        exact ⟨a1, a2, hne, (Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2).2⟩
      have hmask6 : ∀ (m0 m3 m4 : Finset (Fin 4)), 3 ≤ m0.card → 3 ≤ m3.card → 3 ≤ m4.card →
          ∃ a1 a2 a3 : Fin 4, a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧ a1 ∈ m0 ∧ a3 ∈ m0 ∧ a1 ∈ m3 ∧ a2 ∈ m3 ∧ a2 ∈ m4 ∧ a3 ∈ m4 := by
        intro m0 m3 m4 h0 h3 h4
        have h03 : 2 ≤ (m0 ∩ m3).card := by have := Finset.card_union_add_card_inter m0 m3; have : (m0 ∪ m3).card ≤ 4 := (Finset.card_le_univ _).trans (by simp); omega
        have h34 : 2 ≤ (m3 ∩ m4).card := by have := Finset.card_union_add_card_inter m3 m4; have : (m3 ∪ m4).card ≤ 4 := (Finset.card_le_univ _).trans (by simp); omega
        have h04 : 2 ≤ (m0 ∩ m4).card := by have := Finset.card_union_add_card_inter m0 m4; have : (m0 ∪ m4).card ≤ 4 := (Finset.card_le_univ _).trans (by simp); omega
        by_cases hout : ∃ a2 ∈ m3 ∩ m4, a2 ∉ m0
        · obtain ⟨a2, ha2, ha2n⟩ := hout
          obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by omega : 0 < (m0 ∩ m3).card)
          have h3p : 0 < ((m0 ∩ m4).erase a1).card := by by_cases h : a1 ∈ m0 ∩ m4; rw [Finset.card_erase_of_mem h]; omega; rw [Finset.erase_eq_of_notMem h]; omega
          obtain ⟨a3, ha3⟩ := Finset.card_pos.mp h3p
          have h31 : a3 ≠ a1 := (Finset.mem_erase.mp ha3).1
          have ha3' := Finset.mem_inter.mp (Finset.mem_erase.mp ha3).2
          have ha1' := Finset.mem_inter.mp ha1; have ha2' := Finset.mem_inter.mp ha2
          exact ⟨a1, a2, a3, fun h => ha2n (h ▸ ha1'.1), h31.symm, fun h => ha2n (h.symm ▸ ha3'.1), ha1'.1, ha3'.1, ha1'.2, ha2'.1, ha2'.2, ha3'.2⟩
        · push_neg at hout
          by_cases h34_3 : 3 ≤ (m3 ∩ m4).card
          · obtain ⟨a1, h1, a2, h2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (m3 ∩ m4).card)
            obtain ⟨a3, h3f⟩ := Finset.card_pos.mp (show 0 < (((m3 ∩ m4).erase a1).erase a2).card by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, h2⟩), Finset.card_erase_of_mem h1]; omega)
            have h32 : a3 ≠ a2 := (Finset.mem_erase.mp h3f).1
            have h31 : a3 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp h3f).2).1
            have h3m := (Finset.mem_erase.mp (Finset.mem_erase.mp h3f).2).2
            exact ⟨a1, a2, a3, h12, h31.symm, h32.symm, hout a1 h1, hout a3 h3m, (Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h2).2, (Finset.mem_inter.mp h3m).2⟩
          · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (m3 ∩ m4).card)
            have h3d : 0 < (m3 \ m4).card := by have := Finset.card_sdiff_add_card_inter m3 m4; omega
            have h4d : 0 < (m4 \ m3).card := by have := Finset.card_sdiff_add_card_inter m4 m3; rw [Finset.inter_comm] at this; omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp h3d; obtain ⟨y, hy⟩ := Finset.card_pos.mp h4d
            have hx' := Finset.mem_sdiff.mp hx; have hy' := Finset.mem_sdiff.mp hy
            have hxu : x ≠ u := fun h => hx'.2 (h ▸ (Finset.mem_inter.mp hu).2)
            have hxv : x ≠ v := fun h => hx'.2 (h ▸ (Finset.mem_inter.mp hv).2)
            have hyu : y ≠ u := fun h => hy'.2 (h ▸ (Finset.mem_inter.mp hu).1)
            have hyv : y ≠ v := fun h => hy'.2 (h ▸ (Finset.mem_inter.mp hv).1)
            by_cases hx0 : x ∈ m0
            · exact ⟨x, u, v, hxu, hxv, huv, hx0, hout v hv, hx'.1, (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hv).2⟩
            · have hy0 : y ∈ m0 := by
                by_contra hny
                have hsub : m0 ⊆ (Finset.univ.erase x).erase y := fun z hz => Finset.mem_erase.mpr ⟨fun h => hny (h ▸ hz), Finset.mem_erase.mpr ⟨fun h => hx0 (h ▸ hz), Finset.mem_univ z⟩⟩
                have hc := Finset.card_le_card hsub
                have hxy : y ≠ x := fun h => hy'.2 (h ▸ hx'.1)
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ y⟩), Finset.card_erase_of_mem (Finset.mem_univ x)] at hc; simp at hc; omega
              exact ⟨u, v, y, huv, hyu.symm, hyv.symm, hout u hu, hy0, (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2, hy'.1⟩
      have hmask8 : ∀ (m3 m4 m5 : Finset (Fin 4)) (c3 : Fin 4), (∀ x : Fin 4, x ≠ c3 → x ∈ m3) → 3 ≤ m4.card → 3 ≤ m5.card → c3 ∈ m5 →
          ∃ a0 a1 a2 a3 : Fin 4, a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
            a0 ∈ m3 ∧ a1 ∈ m3 ∧ a1 ∈ m4 ∧ a2 ∈ m4 ∧ a2 ∈ m5 ∧ a3 ∈ m5 := by
        intro m3 m4 m5 c3 hm3 h4 h5 hc3
        have h45 : 2 ≤ (m4 ∩ m5).card := by
          have hun := Finset.card_union_add_card_inter m4 m5
          have hle : (m4 ∪ m5).card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
          omega
        have ha2_pos : 0 < ((m4 ∩ m5).erase c3).card := by
          by_cases h : c3 ∈ m4 ∩ m5
          · rw [Finset.card_erase_of_mem h]; omega
          · rw [Finset.erase_eq_of_notMem h]; omega
        obtain ⟨a2, ha2f⟩ := Finset.card_pos.mp ha2_pos
        have ha2c : a2 ≠ c3 := (Finset.mem_erase.mp ha2f).1
        have ha24 : a2 ∈ m4 := (Finset.mem_inter.mp (Finset.mem_erase.mp ha2f).2).1
        have ha25 : a2 ∈ m5 := (Finset.mem_inter.mp (Finset.mem_erase.mp ha2f).2).2
        have ha1_pos : 0 < ((m4.erase a2).erase c3).card := by
          have h1 : 2 ≤ (m4.erase a2).card := by rw [Finset.card_erase_of_mem ha24]; omega
          by_cases h : c3 ∈ m4.erase a2
          · rw [Finset.card_erase_of_mem h]; omega
          · rw [Finset.erase_eq_of_notMem h]; omega
        obtain ⟨a1, ha1f⟩ := Finset.card_pos.mp ha1_pos
        have ha1c : a1 ≠ c3 := (Finset.mem_erase.mp ha1f).1
        have ha12 : a1 ≠ a2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha1f).2).1
        have ha14 : a1 ∈ m4 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha1f).2).2
        have ha0_pos : 0 < (((Finset.univ.erase c3).erase a2).erase a1).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha12, Finset.mem_erase.mpr ⟨ha1c, Finset.mem_univ a1⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha2c, Finset.mem_univ a2⟩),
              Finset.card_erase_of_mem (Finset.mem_univ c3)]
          simp
        obtain ⟨a0, ha0f⟩ := Finset.card_pos.mp ha0_pos
        have ha01 : a0 ≠ a1 := (Finset.mem_erase.mp ha0f).1
        have ha02 : a0 ≠ a2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha0f).2).1
        have ha0c : a0 ≠ c3 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha0f).2).2).1
        exact ⟨a0, a1, a2, c3, ha01, ha02, ha0c, ha12, ha1c, ha2c, hm3 a0 ha0c, hm3 a1 ha1c, ha14, ha24, ha25, hc3⟩
      by_cases hs3_eq : s = 3
      · subst hs3_eq
        have hfull : ∀ (x : Fin 3) (y : Fin big), H.Adj (Sum.inl x) (Sum.inr y) := fun x y => by
          have hc := hdegB y
          have heq : (Finset.univ.filter fun x' : Fin 3 => H.Adj (Sum.inl x') (Sum.inr y)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by have := Finset.card_le_univ (Finset.univ.filter fun x' : Fin 3 => H.Adj (Sum.inl x') (Sum.inr y)); simp at this ⊢; omega)
          have hmx : x ∈ Finset.univ.filter (fun x' : Fin 3 => H.Adj (Sum.inl x') (Sum.inr y)) := by rw [heq]; exact Finset.mem_univ x
          exact (Finset.mem_filter.mp hmx).2
        have hE_le : bipEdgesIn R K ≤ 3 * big := by
          rw [hE_sum]
          calc _ ≤ ∑ _ : Fin big, 3 := Finset.sum_le_sum fun _ _ => (Finset.card_le_univ _).trans (by simp)
            _ = 3 * big := by simp [mul_comm]
        have hA_le : (∑ x : Fin 3, w (eo (Sum.inl x)).1) ≤ 6 := by
          calc _ ≤ ∑ _ : Fin 3, 2 := Finset.sum_le_sum fun _ _ => hw _
            _ = 6 := by simp
        by_cases hbig3 : big = 3
        · subst hbig3
          have hpair33 : ∀ (x : Fin 3) (y : Fin 3), w (eo (Sum.inl x)).1 = 2 → w (eo (Sum.inr y)).1 ≤ 1 := by
            intro x y hwx
            have hP : ∀ j : ℕ, j < 2 → ∃ P : H.Walk (Sum.inl x) (Sum.inr y), P.IsPath ∧ P.length = 2 * (2 + j) - 1 := by
              intro j hj
              let x1 : Fin 3 := ⟨(x.1 + 1) % 3, by omega⟩
              let x2 : Fin 3 := ⟨(x.1 + 2) % 3, by omega⟩
              let y1 : Fin 3 := ⟨(y.1 + 1) % 3, by omega⟩
              let y2 : Fin 3 := ⟨(y.1 + 2) % 3, by omega⟩
              have hx1n : x1 ≠ x := fun h => by have := congrArg Fin.val h; dsimp only [x1] at this; omega
              have hx2n : x2 ≠ x := fun h => by have := congrArg Fin.val h; dsimp only [x2] at this; omega
              have hx21 : x2 ≠ x1 := fun h => by have := congrArg Fin.val h; dsimp only [x1, x2] at this; omega
              have hy1n : y1 ≠ y := fun h => by have := congrArg Fin.val h; dsimp only [y1] at this; omega
              have hy2n : y2 ≠ y := fun h => by have := congrArg Fin.val h; dsimp only [y2] at this; omega
              have hy21 : y2 ≠ y1 := fun h => by have := congrArg Fin.val h; dsimp only [y1, y2] at this; omega
              interval_cases j
              · refine ⟨Walk.cons (hfull x y1) (Walk.cons (hfull x1 y1).symm (Walk.cons (hfull x1 y) Walk.nil)), ?_, rfl⟩
                rw [Walk.isPath_def]; simp [hx1n, hx1n.symm, hy1n, hy1n.symm]
              · refine ⟨Walk.cons (hfull x y1) (Walk.cons (hfull x1 y1).symm (Walk.cons (hfull x1 y2) (Walk.cons (hfull x2 y2).symm (Walk.cons (hfull x2 y) Walk.nil)))), ?_, rfl⟩
                rw [Walk.isPath_def]; simp [hx1n, hx1n.symm, hx2n, hx2n.symm, hx21, hx21.symm, hy1n, hy1n.symm, hy2n, hy2n.symm, hy21, hy21.symm]
            have ho : w (eo (Sum.inr y)).1 ≤ [2, 2, 1].getD (w (eo (Sum.inl x)).1) 0 := by
              rcases hsideOpp x y with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
              · exact (opp_trade_of_table hw hopp [2, 2, 1] o1 hxl hyr (by have := hw (eo (Sum.inl x)).1; simp; omega) (by have := hw (eo (Sum.inr y)).1; simp; omega) (fun _ => (hadj _ _).mp (hfull x y)) 2 (le_refl _) (le_refl _) (by omega) fun j hj => by
                  obtain ⟨P, hPp, hPl⟩ := hP j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩).1
              · exact (opp_trade_of_table hw hopp [2, 2, 1] o1 hyl hxr (by have := hw (eo (Sum.inr y)).1; simp; omega) (by have := hw (eo (Sum.inl x)).1; simp; omega) (fun _ => ((hadj _ _).mp (hfull x y)).symm) 2 (le_refl _) (le_refl _) (by omega) fun j hj => by
                  obtain ⟨P, hPp, hPl⟩ := hP j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q.reverse, hQp.reverse, by simp [hQl, hPl]⟩).2
            rw [hwx] at ho; simp at ho; omega
          have htot9 : (∑ x : Fin 3, w (eo (Sum.inl x)).1) + (∑ y : Fin 3, w (eo (Sum.inr y)).1) ≤ 9 := by
            by_cases h2 : ∃ x0 : Fin 3, w (eo (Sum.inl x0)).1 = 2
            · obtain ⟨x0, hx0⟩ := h2
              have hY3 : (∑ y : Fin 3, w (eo (Sum.inr y)).1) ≤ 3 := by
                calc _ ≤ ∑ _ : Fin 3, 1 := Finset.sum_le_sum fun y _ => hpair33 x0 y hx0
                  _ = 3 := by simp
              omega
            · have hA3 : (∑ x : Fin 3, w (eo (Sum.inl x)).1) ≤ 3 := by
                calc _ ≤ ∑ _ : Fin 3, 1 := Finset.sum_le_sum fun x _ => by have := hw (eo (Sum.inl x)).1; by_contra hgt; exact h2 ⟨x, by omega⟩
                  _ = 3 := by simp
              have hY6 : (∑ y : Fin 3, w (eo (Sum.inr y)).1) ≤ 6 := by
                calc _ ≤ ∑ _ : Fin 3, 2 := Finset.sum_le_sum fun _ _ => hw _
                  _ = 6 := by simp
              omega
          omega
        · have hbig4 : 4 ≤ big := by omega
          have hY_le : (∑ y : Fin big, w (eo (Sum.inr y)).1) ≤ big + 1 := by
            by_cases h2 : ∃ y0 : Fin big, w (eo (Sum.inr y0)).1 = 2
            · obtain ⟨y0, hy0⟩ := h2
              have hoth : ∀ y : Fin big, y ≠ y0 → w (eo (Sum.inr y)).1 ≤ 1 := by
                intro y hy
                have hP : ∀ j : ℕ, j < 3 → ∃ P : R.Walk (eo (Sum.inr y0)).1 (eo (Sum.inr y)).1, P.IsPath ∧ P.length = 2 * (1 + j) := by
                  intro j hj
                  let Hsw : SimpleGraph (Fin big ⊕ Fin 3) := H.comap Sum.swap
                  obtain ⟨P, hPp, hPl⟩ := k_complete_paths (G := Hsw) Finset.univ Finset.univ (fun b _ a _ => (hfull a b).symm) y0 y (Finset.mem_univ _) (Finset.mem_univ _) hy.symm (1 + j) (by omega) (by simp; omega) (by simp; omega)
                  let swH : Hsw →g H := { toFun := Sum.swap, map_rel' := fun h => h }
                  have hP'p : (P.map swH).IsPath := hPp.map (fun u v h => by change Sum.swap u = Sum.swap v at h; cases u <;> cases v <;> simp at h ⊢ <;> exact h)
                  obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj (P.map swH) hP'p
                  exact ⟨Q.copy (congrArg (fun z => (eo z).1) (show swH (Sum.inl y0) = Sum.inr y0 from rfl)) (congrArg (fun z => (eo z).1) (show swH (Sum.inl y) = Sum.inr y from rfl)), by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, Walk.length_map, hPl]⟩
                have hst := same_trade_of_table hw hsame [2, 1, 0] s0 (fun h => hy.symm (Sum.inr.inj (eo.injective (Subtype.ext h))))
                  (hsideY y0 y) (by have := hw (eo (Sum.inr y0)).1; simp; omega) 1 (le_refl _) (le_refl _) (by omega) hP
                rw [hy0] at hst; simp at hst; omega
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y0), hy0]
              have h1 : (∑ y ∈ Finset.univ.erase y0, w (eo (Sum.inr y)).1) ≤ (Finset.univ.erase y0).card * 1 := by
                calc _ ≤ ∑ _ ∈ Finset.univ.erase y0, 1 := Finset.sum_le_sum fun y hy => hoth y (Finset.ne_of_mem_erase hy)
                  _ = _ := by simp
              rw [Finset.card_erase_of_mem (Finset.mem_univ y0)] at h1; simp at h1; omega
            · calc _ ≤ ∑ _ : Fin big, 1 := Finset.sum_le_sum fun y _ => by have := hw (eo (Sum.inr y)).1; by_contra hgt; exact h2 ⟨y, by omega⟩
                _ = big := by simp
                _ ≤ big + 1 := by omega
          omega
      · have hs4_eq : s = 4 := by omega
        subst hs4_eq
        have hoa_H : ∀ (x : Fin 4) (y : Fin big), w (eo (Sum.inr y)).1 ≤ 2 ∧ (w (eo (Sum.inl x)).1 = 2 → w (eo (Sum.inr y)).1 ≤ 1) := by
          intro x y; refine ⟨hw _, fun hwx => ?_⟩
          obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c (by omega) hdegH (by omega) (Sum.inl x) (Sum.inr y) (by simp)
          obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
          have hodd : ℓ % 2 = 1 := by have hpar := bip_walk_parity hHb P0; have hne0 : ℓ % 2 ≠ 0 := (by intro h0; have := hpar.mpr (by rw [hP0l]; omega); simp at this); omega
          obtain ⟨Pmax, hPmp, hPml⟩ := hPex 1 (by omega)
          have hwl := (walk_len_le_two_sides hHb Pmax hPmp).2.2 (by simp)
          let l0 := (ℓ + 1) / 2
          have ho : w (eo (Sum.inr y)).1 ≤ [2, 2, 1].getD (w (eo (Sum.inl x)).1) 0 := by
            rcases hsideOpp x y with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
            · exact (opp_trade_of_table hw hopp [2, 2, 1] o0 hxl hyr (by have := hw (eo (Sum.inl x)).1; simp; omega) (by have := hw (eo (Sum.inr y)).1; simp; omega) (fun h => by cases h) l0 (by omega) (by omega) (by omega) fun j hj => by
                obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩).1
            · exact (opp_trade_of_table hw hopp [2, 2, 1] o0 hyl hxr (by have := hw (eo (Sum.inr y)).1; simp; omega) (by have := hw (eo (Sum.inl x)).1; simp; omega) (fun h => by cases h) l0 (by omega) (by omega) (by omega) fun j hj => by
                obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q.reverse, hQp.reverse, by simp [hQl, hPl]; omega⟩).2
          rw [hwx] at ho; exact ho
        by_cases hbig4 : big = 4
        · subst hbig4
          have hE16 : bipEdgesIn R K ≤ 16 := by
            rw [hE_sum]
            calc _ ≤ ∑ _ : Fin 4, 4 := Finset.sum_le_sum fun _ _ => (Finset.card_le_univ _).trans (by simp)
              _ = 16 := by simp
          have hsw12 : (∑ v ∈ K, w v) ≤ 12 := by
            rw [hsumK]
            by_cases hx2 : ∃ x : Fin 4, w (eo (Sum.inl x)).1 = 2
            · obtain ⟨x0, hx0⟩ := hx2
              have hA : (∑ x : Fin 4, w (eo (Sum.inl x)).1) ≤ 8 := by
                calc _ ≤ ∑ _ : Fin 4, 2 := Finset.sum_le_sum fun _ _ => hw _
                  _ = 8 := by simp
              have hY : (∑ y : Fin 4, w (eo (Sum.inr y)).1) ≤ 4 := by
                calc _ ≤ ∑ _ : Fin 4, 1 := Finset.sum_le_sum fun y _ => (hoa_H x0 y).2 hx0
                  _ = 4 := by simp
              omega
            · have hA : (∑ x : Fin 4, w (eo (Sum.inl x)).1) ≤ 4 := by
                calc _ ≤ ∑ _ : Fin 4, 1 := Finset.sum_le_sum fun x _ => by have := hw (eo (Sum.inl x)).1; by_contra h; exact hx2 ⟨x, by omega⟩
                  _ = 4 := by simp
              have hY : (∑ y : Fin 4, w (eo (Sum.inr y)).1) ≤ 8 := by
                calc _ ≤ ∑ _ : Fin 4, 2 := Finset.sum_le_sum fun _ _ => hw _
                  _ = 8 := by simp
              omega
          omega
        · have hbig5 : 5 ≤ big := by omega
          let Nof : Fin big → Finset (Fin 4) := fun y => Finset.univ.filter fun x : Fin 4 => H.Adj (Sum.inl x) (Sum.inr y)
          let B4 : Finset (Fin big) := Finset.univ.filter fun y => (Nof y).card = 4
          let Bmiss : Fin 4 → Finset (Fin big) := fun i => (Finset.univ \ B4).filter fun y => i ∉ Nof y
          have hB4_le : B4.card ≤ big := (Finset.card_le_univ _).trans (by simp)
          have hE_d4 : bipEdgesIn R K = 3 * big + B4.card := by
            change bipEdgesIn R K = ∑ y : Fin big, (Nof y).card at hE_sum
            rw [hE_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin big => (Nof y).card = 4)]
            have h1 : (∑ y ∈ B4, (Nof y).card) = 4 * B4.card := by
              calc _ = ∑ _ ∈ B4, 4 := Finset.sum_congr rfl fun y hy => (Finset.mem_filter.mp hy).2
                _ = 4 * B4.card := by simp [mul_comm]
            have h2 : (∑ y ∈ Finset.univ.filter (fun y : Fin big => ¬ ((Nof y).card = 4)), (Nof y).card) = 3 * (Finset.univ.filter (fun y : Fin big => ¬ ((Nof y).card = 4))).card := by
              calc _ = ∑ _ ∈ Finset.univ.filter (fun y : Fin big => ¬ ((Nof y).card = 4)), 3 := Finset.sum_congr rfl fun y hy => by have h3 : 3 ≤ (Nof y).card := hdegB y; have hle : (Nof y).card ≤ 4 := (Finset.card_le_univ _).trans (by simp); have hne := (Finset.mem_filter.mp hy).2; omega
                _ = _ := by simp [mul_comm]
            have hsp : B4.card + (Finset.univ.filter fun y : Fin big => ¬ ((Nof y).card = 4)).card = big := by
              have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin big))) (p := fun y => (Nof y).card = 4); simpa using this
            dsimp only [B4] at h1 hsp ⊢; omega
          have hB4_sum : (∑ y ∈ B4, w (eo (Sum.inr y)).1) ≤ 2 := by
            have hpair4 : ∀ y1 ∈ B4, ∀ y2 ∈ B4, y1 ≠ y2 → w (eo (Sum.inr y1)).1 ≥ 1 → w (eo (Sum.inr y2)).1 = 0 := by
              intro y1 hy1 y2 hy2 hne hw1
              have hN1 : ∀ a : Fin 4, H.Adj (Sum.inl a) (Sum.inr y1) := fun a => by
                have hmem : a ∈ Nof y1 := by rw [Finset.eq_univ_of_card (Nof y1) (by simpa using (Finset.mem_filter.mp hy1).2)]; exact Finset.mem_univ a
                exact (Finset.mem_filter.mp hmem).2
              have hN2 : ∀ a : Fin 4, H.Adj (Sum.inl a) (Sum.inr y2) := fun a => by
                have hmem : a ∈ Nof y2 := by rw [Finset.eq_univ_of_card (Nof y2) (by simpa using (Finset.mem_filter.mp hy2).2)]; exact Finset.mem_univ a
                exact (Finset.mem_filter.mp hmem).2
              have hrem : 3 ≤ ((Finset.univ.erase y1).erase y2).card := by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y2⟩), Finset.card_erase_of_mem (Finset.mem_univ y1)]; simp; omega
              obtain ⟨Y3, hY3sub, hY3c⟩ := Finset.exists_subset_card_eq hrem
              obtain ⟨y3, hy3, y4, hy4, h34⟩ := Finset.one_lt_card.mp (by omega : 1 < Y3.card)
              obtain ⟨y5, hy5⟩ := Finset.card_pos.mp (show 0 < ((Y3.erase y3).erase y4).card by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h34.symm, hy4⟩), Finset.card_erase_of_mem hy3]; omega)
              have h54 : y5 ≠ y4 := (Finset.mem_erase.mp hy5).1; have h53 : y5 ≠ y3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy5).2).1; have hy5Y : y5 ∈ Y3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy5).2).2
              have hne12 : ∀ y ∈ Y3, y ≠ y1 ∧ y ≠ y2 := fun y hy => by have hm := hY3sub hy; exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1⟩
              have hP : ∀ j : ℕ, j < 4 → ∃ P : R.Walk (eo (Sum.inr y1)).1 (eo (Sum.inr y2)).1, P.IsPath ∧ P.length = 2 * (1 + j) := by
                intro j hj; have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
                rcases hj4 with rfl | rfl | rfl | rfl
                · let P : H.Walk (Sum.inr y1) (Sum.inr y2) := Walk.cons (hN1 0).symm (Walk.cons (hN2 0) Walk.nil)
                  obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P (by rw [Walk.isPath_def]; simp [P, hne]); exact ⟨Q, hQp, by rw [hQl]; rfl⟩
                · obtain ⟨a1, a2, ha12, _, _, h31, h32⟩ := hmask4 Finset.univ (Nof y3) (by simp) (hdegB y3)
                  let P : H.Walk (Sum.inr y1) (Sum.inr y2) := Walk.cons (hN1 a1).symm (Walk.cons (Finset.mem_filter.mp h31).2 (Walk.cons (Finset.mem_filter.mp h32).2.symm (Walk.cons (hN2 a2) Walk.nil)))
                  obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P (by rw [Walk.isPath_def]; simp [P, hne, ha12, (hne12 y3 hy3).1.symm, (hne12 y3 hy3).2]); exact ⟨Q, hQp, by rw [hQl]; rfl⟩
                · obtain ⟨a1, a2, a3, ha12, ha13, ha23, _, _, h31, h32, h42, h43⟩ := hmask6 Finset.univ (Nof y3) (Nof y4) (by simp) (hdegB y3) (hdegB y4)
                  let P : H.Walk (Sum.inr y1) (Sum.inr y2) := Walk.cons (hN1 a1).symm (Walk.cons (Finset.mem_filter.mp h31).2 (Walk.cons (Finset.mem_filter.mp h32).2.symm (Walk.cons (Finset.mem_filter.mp h42).2 (Walk.cons (Finset.mem_filter.mp h43).2.symm (Walk.cons (hN2 a3) Walk.nil)))))
                  obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P (by rw [Walk.isPath_def]; simp [P, hne, ha12, ha13, ha23, h34, (hne12 y3 hy3).1.symm, (hne12 y3 hy3).2, (hne12 y4 hy4).1.symm, (hne12 y4 hy4).2]); exact ⟨Q, hQp, by rw [hQl]; rfl⟩
                · have hex_c3 : ∃ c3 : Fin 4, (∀ x : Fin 4, x ≠ c3 → x ∈ Nof y3) ∧ ∃ y5' : Fin big, y5' ≠ y1 ∧ y5' ≠ y2 ∧ y5' ≠ y3 ∧ c3 ∈ Nof y5' := by
                    by_cases hu : Nof y3 = Finset.univ
                    · obtain ⟨c3, hc3⟩ := Finset.card_pos.mp (by have : 3 ≤ (Nof y5).card := hdegB y5; omega : 0 < (Nof y5).card)
                      exact ⟨c3, fun x _ => hu.symm ▸ Finset.mem_univ x, y5, (hne12 y5 hy5Y).1, (hne12 y5 hy5Y).2, h53, hc3⟩
                    · obtain ⟨c3, hc3_not⟩ : ∃ c : Fin 4, c ∉ Nof y3 := by by_contra hall; push_neg at hall; exact hu (Finset.eq_univ_iff_forall.mpr hall)
                      have hc3_m3 : ∀ x : Fin 4, x ≠ c3 → x ∈ Nof y3 := fun x hxc => by
                        by_contra hxm
                        have hsub : Nof y3 ⊆ (Finset.univ.erase c3).erase x := fun z hz =>
                          Finset.mem_erase.mpr ⟨fun h => hxm (h ▸ hz), Finset.mem_erase.mpr ⟨fun h => hc3_not (h ▸ hz), Finset.mem_univ z⟩⟩
                        have hcard := Finset.card_le_card hsub
                        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxc, Finset.mem_univ x⟩), Finset.card_erase_of_mem (Finset.mem_univ c3)] at hcard
                        have : 3 ≤ (Nof y3).card := hdegB y3; simp at hcard; omega
                      have hdeg_c3 : 3 ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl c3) (Sum.inr y)).card := by
                        have h1 := hdegH (Sum.inl c3)
                        have hle : (Finset.univ.filter fun q => H.Adj (Sum.inl c3) q).card ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl c3) (Sum.inr y)).card :=
                          Finset.card_le_card_of_injOn (fun q => match q with | Sum.inr y => y | Sum.inl _ => ⟨0, by omega⟩)
                            (fun q hq => by rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢; cases q with | inl _ => exfalso; rcases hHb _ _ hq.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h | inr y => exact ⟨Finset.mem_univ _, hq.2⟩)
                            (fun q1 h1 q2 h2 h => by rw [Finset.mem_coe, Finset.mem_filter] at h1 h2; cases q1 with | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h' | inr _ => (cases q2 with | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h' | inr _ => exact congrArg Sum.inr h))
                        omega
                      have hpos : 0 < (((Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl c3) (Sum.inr y)).erase y1).erase y2).card := by
                        have hy1m : y1 ∈ Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl c3) (Sum.inr y) := Finset.mem_filter.mpr ⟨Finset.mem_univ y1, hN1 c3⟩
                        have hy2m : y2 ∈ Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl c3) (Sum.inr y) := Finset.mem_filter.mpr ⟨Finset.mem_univ y2, hN2 c3⟩
                        have h1 : 2 ≤ ((Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl c3) (Sum.inr y)).erase y1).card := by
                          rw [Finset.card_erase_of_mem hy1m]; omega
                        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hy2m⟩)]; omega
                      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
                      have hz2 : z ≠ y2 := (Finset.mem_erase.mp hz).1
                      have hz1 : z ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
                      have hza : H.Adj (Sum.inl c3) (Sum.inr z) := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2
                      have hzc : c3 ∈ Nof z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hza⟩
                      exact ⟨c3, hc3_m3, z, hz1, hz2, fun h => hc3_not (h ▸ hzc), hzc⟩
                  obtain ⟨c3, hc3_m3, y5', h5'1, h5'2, h5'3, hc3_5'⟩ := hex_c3
                  have h4'_pos : 0 < ((((Finset.univ.erase y1).erase y2).erase y3).erase y5').card := by
                    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h5'3, Finset.mem_erase.mpr ⟨h5'2, Finset.mem_erase.mpr ⟨h5'1, Finset.mem_univ y5'⟩⟩⟩),
                        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(hne12 y3 hy3).2, Finset.mem_erase.mpr ⟨(hne12 y3 hy3).1, Finset.mem_univ y3⟩⟩),
                        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y2⟩),
                        Finset.card_erase_of_mem (Finset.mem_univ y1)]
                    simp; omega
                  obtain ⟨y4', hy4'⟩ := Finset.card_pos.mp h4'_pos
                  have h4'5 : y4' ≠ y5' := (Finset.mem_erase.mp hy4').1
                  have h4'3 : y4' ≠ y3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy4').2).1
                  have h4'2 : y4' ≠ y2 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy4').2).2).1
                  have h4'1 : y4' ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy4').2).2).2).1
                  obtain ⟨a0, a1, a2, a3, ha01, ha02, ha03, ha12, ha13, ha23, h30, h31, h41, h42, h52, h53⟩ := hmask8 (Nof y3) (Nof y4') (Nof y5') c3 hc3_m3 (hdegB y4') (hdegB y5') hc3_5'
                  let P : H.Walk (Sum.inr y1) (Sum.inr y2) := Walk.cons (hN1 a0).symm (Walk.cons (Finset.mem_filter.mp h30).2 (Walk.cons (Finset.mem_filter.mp h31).2.symm (Walk.cons (Finset.mem_filter.mp h41).2 (Walk.cons (Finset.mem_filter.mp h42).2.symm (Walk.cons (Finset.mem_filter.mp h52).2 (Walk.cons (Finset.mem_filter.mp h53).2.symm (Walk.cons (hN2 a3) Walk.nil)))))))
                  obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P (by rw [Walk.isPath_def]; simp [P, hne, ha01, ha02, ha03, ha12, ha13, ha23, h4'3.symm, h5'3.symm, h4'5, (hne12 y3 hy3).1.symm, (hne12 y3 hy3).2, h4'1.symm, h4'2, h5'1.symm, h5'2]); exact ⟨Q, hQp, by rw [hQl]; rfl⟩
              have hst := same_trade_of_table hw hsame [2, 0, 0] s1 (fun h => hne (Sum.inr.inj (eo.injective (Subtype.ext h))))
                (hsideY y1 y2) (by have := hw (eo (Sum.inr y1)).1; simp; omega) 1 (le_refl _) (le_refl _) (by omega) hP
              have := hw (eo (Sum.inr y1)).1; interval_cases h : w (eo (Sum.inr y1)).1 <;> simp at hst <;> omega
            by_cases hpos : ∃ y0 ∈ B4, 1 ≤ w (eo (Sum.inr y0)).1
            · obtain ⟨y0, hy0, hw0⟩ := hpos
              rw [← Finset.add_sum_erase B4 _ hy0, Finset.sum_eq_zero fun y hy => hpair4 y0 hy0 y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm hw0, add_zero]
              exact hw _
            · rw [Finset.sum_eq_zero fun y hy => by by_contra hp; exact hpos ⟨y, hy, by omega⟩]; omega
          have hBi_sum : ∀ i : Fin 4, (∑ y ∈ Bmiss i, w (eo (Sum.inr y)).1) ≤ (Bmiss i).card + 1 := by
            intro i
            by_cases h2 : ∃ y0 ∈ Bmiss i, w (eo (Sum.inr y0)).1 = 2
            · obtain ⟨y0, hy0, hw0⟩ := h2
              have hoth : ∀ y ∈ Bmiss i, y ≠ y0 → w (eo (Sum.inr y)).1 ≤ 1 := by
                intro y hy hne
                let A0 : Finset (Fin 4) := Finset.univ.erase i
                have hA0c : A0.card = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
                have hsubA : ∀ z ∈ Bmiss i, ∀ a ∈ A0, H.Adj (Sum.inl a) (Sum.inr z) := fun z hz a ha => by
                  have hz' := Finset.mem_filter.mp hz; have hne4 := (Finset.mem_sdiff.mp hz'.1).2
                  have hc3 : (Nof z).card = 3 := by have h3 : 3 ≤ (Nof z).card := hdegB z; have hle : (Nof z).card ≤ 4 := (Finset.card_le_univ _).trans (by simp); simp [B4] at hne4; omega
                  have hsub : Nof z ⊆ A0 := fun x hx => Finset.mem_erase.mpr ⟨fun h => hz'.2 (h ▸ hx), Finset.mem_univ x⟩
                  have ha' : a ∈ Nof z := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm ▸ ha
                  exact (Finset.mem_filter.mp ha').2
                have hrem : 2 ≤ ((Finset.univ.erase y0).erase y).card := by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩), Finset.card_erase_of_mem (Finset.mem_univ y0)]; simp; omega
                obtain ⟨Y2, hY2sub, hY2c⟩ := Finset.exists_subset_card_eq hrem
                obtain ⟨y3, hy3, y4, hy4, h34⟩ := Finset.one_lt_card.mp (by omega : 1 < Y2.card)
                have hne12 : ∀ z ∈ Y2, z ≠ y0 ∧ z ≠ y := fun z hz => by have hm := hY2sub hz; exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1⟩
                have hP : ∀ j : ℕ, j < 3 → ∃ P : R.Walk (eo (Sum.inr y0)).1 (eo (Sum.inr y)).1, P.IsPath ∧ P.length = 2 * (1 + j) := by
                  intro j hj; have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
                  rcases hj3 with rfl | rfl | rfl
                  · obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by omega : 0 < A0.card)
                    let P : H.Walk (Sum.inr y0) (Sum.inr y) := Walk.cons (hsubA y0 hy0 a1 ha1).symm (Walk.cons (hsubA y hy a1 ha1) Walk.nil)
                    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P (by rw [Walk.isPath_def]; simp [P, hne.symm]); exact ⟨Q, hQp, by rw [hQl]; rfl⟩
                  · obtain ⟨a1, a2, ha12, h01, h02, h31, h32⟩ := hmask4 A0 (Nof y3) (by omega) (hdegB y3)
                    let P : H.Walk (Sum.inr y0) (Sum.inr y) := Walk.cons (hsubA y0 hy0 a1 h01).symm (Walk.cons (Finset.mem_filter.mp h31).2 (Walk.cons (Finset.mem_filter.mp h32).2.symm (Walk.cons (hsubA y hy a2 h02) Walk.nil)))
                    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P (by rw [Walk.isPath_def]; simp [P, hne.symm, ha12, (hne12 y3 hy3).1.symm, (hne12 y3 hy3).2]); exact ⟨Q, hQp, by rw [hQl]; rfl⟩
                  · obtain ⟨a1, a2, a3, ha12, ha13, ha23, h01, h03, h31, h32, h42, h43⟩ := hmask6 A0 (Nof y3) (Nof y4) (by omega) (hdegB y3) (hdegB y4)
                    let P : H.Walk (Sum.inr y0) (Sum.inr y) := Walk.cons (hsubA y0 hy0 a1 h01).symm (Walk.cons (Finset.mem_filter.mp h31).2 (Walk.cons (Finset.mem_filter.mp h32).2.symm (Walk.cons (Finset.mem_filter.mp h42).2 (Walk.cons (Finset.mem_filter.mp h43).2.symm (Walk.cons (hsubA y hy a3 h03) Walk.nil)))))
                    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P (by rw [Walk.isPath_def]; simp [P, hne.symm, ha12, ha13, ha23, h34, (hne12 y3 hy3).1.symm, (hne12 y3 hy3).2, (hne12 y4 hy4).1.symm, (hne12 y4 hy4).2]); exact ⟨Q, hQp, by rw [hQl]; rfl⟩
                have hst := same_trade_of_table hw hsame [2, 1, 0] s0 (fun h => hne.symm (Sum.inr.inj (eo.injective (Subtype.ext h))))
                  (hsideY y0 y) (by have := hw (eo (Sum.inr y0)).1; simp; omega) 1 (le_refl _) (le_refl _) (by omega) hP
                rw [hw0] at hst; simp at hst; omega
              rw [← Finset.add_sum_erase (Bmiss i) _ hy0, hw0]
              have h1 : (∑ y ∈ (Bmiss i).erase y0, w (eo (Sum.inr y)).1) ≤ ((Bmiss i).erase y0).card * 1 := by
                calc _ ≤ ∑ _ ∈ (Bmiss i).erase y0, 1 := Finset.sum_le_sum fun y hy => hoth y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
                  _ = _ := by simp
              have hpos : 1 ≤ (Bmiss i).card := Finset.card_pos.mpr ⟨y0, hy0⟩
              rw [Finset.card_erase_of_mem hy0] at h1; simp at h1; omega
            · calc _ ≤ ∑ _ ∈ Bmiss i, 1 := Finset.sum_le_sum fun y hy => by have := hw (eo (Sum.inr y)).1; by_contra hgt; exact h2 ⟨y, hy, by omega⟩
                _ = (Bmiss i).card := by simp
                _ ≤ (Bmiss i).card + 1 := by omega
          have hdisj_B : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint Bmiss := fun i _ j _ hij =>
            Finset.disjoint_left.mpr fun y hyi hyj => by
              have hi' := Finset.mem_filter.mp hyi; have hj' := Finset.mem_filter.mp hyj; have hne4 := (Finset.mem_sdiff.mp hi'.1).2; simp [B4] at hne4
              have hc3 : (Nof y).card = 3 := by have h3 : 3 ≤ (Nof y).card := hdegB y; have hle : (Nof y).card ≤ 4 := (Finset.card_le_univ _).trans (by simp); omega
              have hsub : Nof y ⊆ (Finset.univ.erase i).erase j := fun x hx => Finset.mem_erase.mpr ⟨fun h => hj'.2 (h ▸ hx), Finset.mem_erase.mpr ⟨fun h => hi'.2 (h ▸ hx), Finset.mem_univ x⟩⟩
              have hle2 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), Finset.card_erase_of_mem (Finset.mem_univ i)] at hle2; simp at hle2; omega
          have hun_B : Finset.univ \ B4 = Finset.univ.biUnion Bmiss := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, Bmiss, Finset.mem_filter]
            constructor
            · intro hnot4; have hc3 : (Nof y).card < 4 := by have hle : (Nof y).card ≤ 4 := (Finset.card_le_univ _).trans (by simp); simp [B4] at hnot4; omega
              obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (Finset.univ \ Nof y).card by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp; omega)
              exact ⟨i, ⟨hnot4, (Finset.mem_sdiff.mp hi).2⟩⟩
            · rintro ⟨_, hnot4, _⟩; exact hnot4
          have hsum_rem : (∑ y ∈ Finset.univ \ B4, w (eo (Sum.inr y)).1) ≤ (big - B4.card) + 4 := by
            rw [hun_B, Finset.sum_biUnion hdisj_B]
            have hcard_sum : (∑ i : Fin 4, (Bmiss i).card) = big - B4.card := by rw [← Finset.card_biUnion hdisj_B, ← hun_B, Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
            calc _ ≤ ∑ i : Fin 4, ((Bmiss i).card + 1) := Finset.sum_le_sum fun i _ => hBi_sum i
              _ = (∑ i : Fin 4, (Bmiss i).card) + 4 := by rw [Finset.sum_add_distrib]; simp
              _ = big - B4.card + 4 := by rw [hcard_sum]
          have hY_tot : (∑ y : Fin big, w (eo (Sum.inr y)).1) ≤ (big - B4.card) + 6 := by rw [← Finset.sum_sdiff (Finset.subset_univ B4), add_comm]; omega
          by_cases hx2 : ∃ x0 : Fin 4, w (eo (Sum.inl x0)).1 = 2
          · obtain ⟨x0, hx0⟩ := hx2
            have hA8 : (∑ x : Fin 4, w (eo (Sum.inl x)).1) ≤ 8 := by
              calc _ ≤ ∑ _ : Fin 4, 2 := Finset.sum_le_sum fun _ _ => hw _
                _ = 8 := by simp
            have hY_2 : (∑ y : Fin big, w (eo (Sum.inr y)).1) ≤ (big - B4.card) + 2 := by
              rw [← Finset.sum_sdiff (Finset.subset_univ B4), add_comm]
              have hrem1 : (∑ y ∈ Finset.univ \ B4, w (eo (Sum.inr y)).1) ≤ big - B4.card := by
                calc _ ≤ ∑ _ ∈ Finset.univ \ B4, 1 := Finset.sum_le_sum fun y _ => (hoa_H x0 y).2 hx0
                  _ = (Finset.univ \ B4).card := by simp
                  _ = big - B4.card := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
              omega
            omega
          · have hA4 : (∑ x : Fin 4, w (eo (Sum.inl x)).1) ≤ 4 := by
              calc _ ≤ ∑ _ : Fin 4, 1 := Finset.sum_le_sum fun x _ => by have := hw (eo (Sum.inl x)).1; by_contra h; exact hx2 ⟨x, by omega⟩
                _ = 4 := by simp
            omega
    have hH0_2c := two_conn_of_iso emb0 hadj0 hKc hK2c
    by_cases hab : aK ≤ bK
    · exact hcore_c1 H0 emb0 hadj0 hH0b
        (fun y1 y2 => by
          have h1 : (emb0 (Sum.inr y1)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL0 (Sum.inr y1)).mp h; cases this
          have h2 : (emb0 (Sum.inr y2)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL0 (Sum.inr y2)).mp h; cases this
          rw [h1, h2])
        (fun x y => Or.inl ⟨(hisL0 (Sum.inl x)).mpr rfl, by cases h : (emb0 (Sum.inr y)).1; exfalso; have := (hisL0 (Sum.inr y)).mp (by rw [h]; rfl); cases this; rfl⟩)
        haK_del (by omega) hab (by omega) hH0_2c (fun v => by rw [hdegH0 v]; exact hdeg3 (emb0 v).1 (emb0 v).2) hE0eq.symm
    · let H1 : SimpleGraph (Fin bK ⊕ Fin aK) := H0.comap Sum.swap
      let eo1 : (Fin bK ⊕ Fin aK) ≃ (K : Set (Fin 13 ⊕ Fin 12)) := (Equiv.sumComm (Fin bK) (Fin aK)).trans emb0
      have hH1b : ∀ u v, H1.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := fun u v h => by rcases hH0b _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases u <;> cases v <;> simp at h1 h2 ⊢
      let hsw : H0 ≃g H1 := { toEquiv := Equiv.sumComm _ _, map_rel_iff' := fun {u v} => by show H0.Adj u.swap.swap v.swap.swap ↔ H0.Adj u v; simp }
      have hH1_2c : H1.Connected ∧ ∀ v, (H1.induce {z | z ≠ v}).Connected := by
        haveI : Nonempty (Fin bK ⊕ Fin aK) := ⟨Sum.inl ⟨0, hbK_pos⟩⟩
        refine ⟨⟨fun u v => by obtain ⟨P⟩ := hH0_2c.1 u.swap v.swap; exact ⟨(P.map hsw.toHom).copy (by simp [hsw]) (by simp [hsw])⟩⟩,
          fun v => by
            haveI : Nonempty ↑{z : Fin bK ⊕ Fin aK | z ≠ v} := by
              obtain ⟨⟨z, hz⟩⟩ := (hH0_2c.2 v.swap).nonempty
              exact ⟨⟨z.swap, fun h => hz (by rw [← h, Sum.swap_swap])⟩⟩
            exact ⟨fun ⟨u1, hu1⟩ ⟨u2, hu2⟩ => by
              obtain ⟨P⟩ := hH0_2c.2 v.swap ⟨u1.swap, fun h => hu1 ((Equiv.sumComm _ _).injective h)⟩ ⟨u2.swap, fun h => hu2 ((Equiv.sumComm _ _).injective h)⟩
              let hm : (H0.induce {z | z ≠ v.swap}) →g (H1.induce {z | z ≠ v}) := { toFun := fun ⟨z, hz⟩ => ⟨z.swap, fun h => hz (by rw [← h, Sum.swap_swap])⟩, map_rel' := fun h => hsw.map_rel_iff.mpr h }
              exact ⟨(P.map hm).copy (Subtype.ext (Sum.swap_swap u1)) (Subtype.ext (Sum.swap_swap u2))⟩⟩⟩
      have hH1_deg : ∀ v, 3 ≤ (Finset.univ.filter fun q => H1.Adj v q).card := fun v => by
        have h1 := hdeg3 (emb0 v.swap).1 (emb0 v.swap).2; rw [← hdegH0 v.swap] at h1
        have heq : (Finset.univ.filter fun q => H0.Adj v.swap q).card = (Finset.univ.filter fun q => H1.Adj v q).card :=
          Finset.card_bij (fun q _ => q.swap) (fun q hq => by rw [Finset.mem_filter] at hq ⊢; exact ⟨Finset.mem_univ _, by show H0.Adj v.swap q.swap.swap; simpa using hq.2⟩)
            (fun _ _ _ _ h => (Equiv.sumComm _ _).injective h) (fun q hq => by rw [Finset.mem_filter] at hq; exact ⟨q.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩, Sum.swap_swap q⟩)
        omega
      have hE1eq : (Finset.univ.filter fun p : Fin bK × Fin aK => H1.Adj (Sum.inl p.1) (Sum.inr p.2)).card = bipEdgesIn R K := by
        rw [hE0eq]; refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => by rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, hp.2.symm⟩)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (fun p hp => by rw [Finset.mem_filter] at hp; exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.symm⟩, rfl⟩)
      exact hcore_c1 H1 eo1 (fun u v => hadj0 u.swap v.swap) hH1b
        (fun y1 y2 => by simp only [eo1, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr]; rw [(hisL0 (Sum.inl y1)).mpr rfl, (hisL0 (Sum.inl y2)).mpr rfl])
        (fun x y => Or.inr ⟨by simp only [eo1, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl]; cases h : (emb0 (Sum.inr x)).1; exfalso; have := (hisL0 (Sum.inr x)).mp (by rw [h]; rfl); cases this; rfl, by simp only [eo1, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr]; exact (hisL0 (Sum.inl y)).mpr rfl⟩)
        hbK_del (by omega) (by omega) (by omega) hH1_2c hH1_deg hE1eq
lemma close_m5_1shot {d eC_max T0 c1 u1 : ℕ}
    (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (htz : TradeoffAndZipperEngines) (hm5 : LemmaM5_3)
    {R : SimpleGraph (Fin (14 - d) ⊕ Fin (13 - d))} {w : Fin (14 - d) ⊕ Fin (13 - d) → ℕ} {eC : ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 5 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 2) (heC : eC ≤ eC_max)
    (hEdge : 19 * 18 ≤ 3 * (eC + bipEdgesIn R Finset.univ + ∑ v, w v))
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 5 + d → forb r = true → ∃ h : ℕ, 5 ≤ h ∧ h < 5 + d ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (5 + d - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT (5 + d) d forb (w x))
    (hopp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 5 + d → forb r = true → ∃ h : ℕ, 5 ≤ h ∧ h < 5 + d ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (5 + d - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT (5 + d) d forb (w x) ∧ w x ≤ exactMaxT (5 + d) d (fun r => forb ((5 + d - r) % (5 + d))) (w y))
    (hd : 1 ≤ d) (hd3 : d ≤ 3) (hT0 : T0 + eC_max ≤ 114) (hu1_eq : u1 = c1 - 20000) (hu1_ge : 20000 ≤ u1)
    (harith : ((14 - d) + (13 - d) - 2) * c1 + 40000 < T0 * 10000)
    (hc2_m5 : 44000 ≤ c1)
    (hst4 : checkSameTradeTable 5 d 2 4 1 1 [2, 0, 0] = true)
    (oj_ov : List ℕ) (hoj_len : 2 < oj_ov.length) (hoj_all : ∀ a ≤ 2, oj_ov.getD a 2 = 2)
    (stA_fn stY_fn oa_fn oj_raw_fn : ℕ → List ℕ) (zh_tbls : List (List ℕ)) (st2cA st2cY : ℕ → ℕ → List ℕ)
    (hzh_len : ∀ kk, 1 ≤ kk → kk < 5 → 2 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_chk : ∀ kk, 1 ≤ kk → kk < 5 → checkSameTradeTable 5 d 2 kk 1 1 (zh_tbls.getD kk []) = true)
    (hst2c_len : ∀ a0 t0, t0 ≤ a0 → a0 < 5 → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 → 2 < (st2cA a0 t0).length ∧ 2 < (st2cY a0 t0).length)
    (hst2c_chk : ∀ a0 t0, t0 ≤ a0 → a0 < 5 → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      checkSameTradeTable 5 d 2 (t0 - 1) 1 (a0 - t0 + 1) (st2cA a0 t0) = true ∧
      checkSameTradeTable 5 d 2 (t0 - 1) 1 (a0 - t0 + 2) (st2cY a0 t0) = true)
    (hdwd_ok : ∀ s : ℕ, 3 ≤ s → s < 5 →
      2 < (stA_fn s).length ∧ 2 < (stY_fn s).length ∧ 2 < (oa_fn s).length ∧ 2 < (oj_raw_fn s).length ∧
      sTT 5 d 2 2 1 (s - 2) (stA_fn s) = true ∧ sTT 5 d 2 2 1 (s - 2 + 1) (stY_fn s) = true ∧
      oTT 5 d 2 2 2 (s - 2 + 1) false (oa_fn s) = true ∧ oTT 5 d 2 2 2 (s - 2 + 1) true (oj_raw_fn s) = true)
    (hstage_ok : ∀ s big : ℕ, 3 ≤ s → s < 5 → s ≤ big → big ≤ 14 - d →
      ∃ t1 sub, checkCase1PairWit s big 3 2 10000 c1 u1 0 [0, 10000, 20000] 0 [0, 10000, 20000] 0
        (stA_fn s) (stY_fn s) (oa_fn s) (listMin (oj_raw_fn s) oj_ov) zh_tbls st2cA st2cY t1 sub = true) : False := by
  let u : Fin (14 - d) ⊕ Fin (13 - d) → ℕ := fun v => c1 - 10000 * w v
  have hphi0 : phi2 Finset.univ u < 10000 * bipEdgesIn R Finset.univ := phi2_init_lt (T0 := T0) hw (by omega) (by omega) (by omega) harith
  obtain ⟨K, _, hK4, hKc, hK2c, _, hKphi, hKdeg⟩ :=
    top2_subcore_on_K ht2 hRb (D := 10000) (u_min := u1) (by omega) (by omega) Finset.univ (by simp; omega) u
      (fun v _ => by dsimp only [u]; have := hw v; omega) hphi0
  have hdeg3 : ∀ v ∈ K, 3 ≤ (K.filter (R.Adj v)).card := fun v hv => by have := hKdeg v hv; omega
  by_cases hs : min (Finset.univ.filter fun x : Fin (14 - d) => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin (13 - d) => Sum.inr y ∈ K).card < 5
  · exact close_case1_top2_box_m (m := 5) (aCap := 14 - d) (d := d) (delta := 3) (W0 := 2) (D := 10000) (c_num := c1) (u_min := u1) (req_max := 0)
      hghlm htz hRb hw hsame hopp hK4 hKc hK2c (by omega) (le_refl _) (by omega) hdeg3
      (fun v _ => by dsimp only [u]; have := hw v; omega) hKphi
      [0, 10000, 20000] 0 [0, 10000, 20000] 0 (fun _ => 0) (fun _ => 0) (by decide) (by decide)
      (fun v _ => by dsimp only [u]; have := hw v; interval_cases w v <;> simp <;> omega) (by simp)
      (fun v _ => by dsimp only [u]; have := hw v; interval_cases w v <;> simp <;> omega) (by simp)
      (Or.inl rfl) oj_ov hoj_len (fun x _ y _ _ => by rw [hoj_all (w x) (hw x)]; exact hw y)
      hs stA_fn stY_fn oa_fn oj_raw_fn zh_tbls st2cA st2cY hzh_len hzh_chk hst2c_len hst2c_chk hdwd_ok (fun s big h1 h2 h3 h4 _ _ => hstage_ok s big h1 h2 h3 h4)
  · obtain ⟨hE3, h3s, hsw⟩ := m5_case2_star_bound (d := d) hm5 hRb hRf hw hsame hst4 hKc hK2c hdeg3 (by omega)
    have hKcard : K.card = (Finset.univ.filter fun x : Fin (14 - d) => Sum.inl x ∈ K).card + (Finset.univ.filter fun y : Fin (13 - d) => Sum.inr y ∈ K).card := by
      obtain ⟨_, _, _, _, _, hKc', _, _, _, _⟩ := extract_bip_sub R hRb K; exact hKc'
    have hphi_lb : (K.card - 2) * c1 ≤ 10000 * (bipEdgesIn R K + ∑ v ∈ K, w v) := by
      unfold phi2 at hKphi
      have hsum : (∑ v ∈ K, u v) + 10000 * (∑ v ∈ K, w v) = K.card * c1 := by
        calc _ = ∑ v ∈ K, (u v + 10000 * w v) := by rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          _ = ∑ _v ∈ K, c1 := Finset.sum_congr rfl fun v _ => by dsimp only [u]; have := hw v; omega
          _ = K.card * c1 := by simp
      have hmax : (K.offDiag.image fun p => u p.1 + u p.2).max.getD 0 ≤ 2 * c1 := by
        cases hM : (K.offDiag.image fun p => u p.1 + u p.2).max with
        | bot => dsimp only [Option.getD]; omega
        | coe M => dsimp only [Option.getD]; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_max hM); dsimp only [u]; omega
      have hmul : (K.card - 2) * c1 + 2 * c1 = K.card * c1 := by
        have : K.card - 2 + 2 = K.card := by omega
        calc _ = (K.card - 2 + 2) * c1 := by ring
          _ = K.card * c1 := by rw [this]
      omega
    have hsb_sum : min (Finset.univ.filter fun x : Fin (14 - d) => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin (13 - d) => Sum.inr y ∈ K).card +
        max (Finset.univ.filter fun x : Fin (14 - d) => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin (13 - d) => Sum.inr y ∈ K).card = K.card := by omega
    have h1 : (K.card - 2) * 44000 ≤ (K.card - 2) * c1 := Nat.mul_le_mul_left _ hc2_m5
    omega
lemma close_box_6_2_2 (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin 15 ⊕ Fin 14)} {w : Fin 15 ⊕ Fin 14 → ℕ} {eC : ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 6 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 2) (heC : eC ≤ 20)
    (hEdge : 23 * 22 ≤ 3 * (eC + bipEdgesIn R Finset.univ + ∑ v, w v))
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 8 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 8 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (8 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 8 2 forb (w x))
    (hopp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 8 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 8 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (8 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 8 2 forb (w x) ∧ w x ≤ exactMaxT 8 2 (fun r => forb ((8 - r) % 8)) (w y)) : False := by
  let u : Fin 15 ⊕ Fin 14 → ℕ := fun v => 53703 - 10000 * w v
  have hphi0 : phi2 Finset.univ u < 10000 * bipEdgesIn R Finset.univ := phi2_init_lt (T0 := 149) hw (by omega) (by omega) (by omega) (by omega)
  obtain ⟨K, _, hK4, hKc, hK2c, _, hKphi, hKdeg⟩ :=
    top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 33703) (by omega) (by omega) Finset.univ (by simp) u (fun v _ => by dsimp only [u]; have := hw v; omega) hphi0
  have hdeg4 : ∀ v ∈ K, 4 ≤ (K.filter (R.Adj v)).card := fun v hv => by have := hKdeg v hv; omega
  by_cases hs : min (Finset.univ.filter fun x : Fin 15 => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin 14 => Sum.inr y ∈ K).card < 6
  · exact close_case1_top2_box_m (m := 6) (aCap := 15) (d := 2) (delta := 4) (W0 := 2) (D := 10000) (c_num := 53703) (u_min := 33703) (req_max := 0)
      hghlm htz hRb hw hsame hopp hK4 hKc hK2c (by omega) (by omega) (by omega) hdeg4
      (fun v _ => by dsimp only [u]; have := hw v; omega) hKphi
      [0, 10000, 20000] 0 [0, 10000, 20000] 0 (fun _ => 0) (fun _ => 0) (by decide) (by decide)
      (fun v _ => by dsimp only [u]; have := hw v; interval_cases w v <;> simp <;> omega) (by simp)
      (fun v _ => by dsimp only [u]; have := hw v; interval_cases w v <;> simp <;> omega) (by simp)
      (Or.inl rfl) ojOv_b622 (by decide) (fun x _ y _ _ => by have := hw x; have := hw y; interval_cases w x <;> simp [ojOv_b622] <;> omega)
      hs stA_6_2_2_4 stY_6_2_2_4 oa_6_2_2_4 ojRaw_6_2_2_4 zhTbls_6_2_2 st2cA_6_2_2 st2cY_6_2_2
      ok_zh_len_6_2_2 ok_zh_chk_6_2_2 ok_st2c_len_6_2_2 ok_st2c_chk_6_2_2 ok_dwd_6_2_2_4 (fun s big h1 h2 h3 h4 _ _ => ok_stage_b622 s big h1 h2 h3 h4)
  · exact close_case2_voss6 hjvz hRb hRf hKc hK2c hdeg4 (by omega)
lemma edge_bipghlm_l0_le6 {aR bR delta : ℕ} (hghlm : BipGHLM)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 6 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdel3 : 3 ≤ delta) (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    {x y : Fin aR ⊕ Fin bR} (hx : x ∈ K) (hy : y ∈ K) (hxy : R.Adj x y) :
    ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + delta - 2 ≤ 5 ∧
      ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
  obtain ⟨H, emb, hadj, hisL, hHb, hKcard, _, hdegH, _, _⟩ := extract_bip_sub R hRb K
  have hH2c := two_conn_of_iso emb hadj hKc hK2c
  let ux := emb.symm ⟨x, hx⟩; let uy := emb.symm ⟨y, hy⟩
  have hne : ux ≠ uy := fun h => hxy.ne (congrArg Subtype.val (emb.symm.injective h))
  obtain ⟨ℓ, hℓ2, hpaths⟩ := bipghlm_in_2conn (delta := delta) hghlm H hHb hH2c (by omega) (fun v => by rw [hdegH v]; exact hKdeg (emb v).1 (emb v).2) (by omega) ux uy hne
  have hdiff : ux.isLeft ≠ uy.isLeft := by
    have h1 := hisL ux; have h2 := hisL uy; rw [emb.apply_symm_apply] at h1 h2
    rcases hRb x y hxy with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
    · intro h; have := h2.mpr (h ▸ (h1.mp hxl)); cases y <;> simp at this hyr
    · intro h; have := h1.mpr (h.symm ▸ (h2.mp hyl)); cases x <;> simp at this hxr
  obtain ⟨P0, _, hP0l⟩ := hpaths 0 (by omega)
  have hodd : ℓ % 2 = 1 := by have hpar := bip_walk_parity hHb P0; simp [hP0l] at hpar; cases hux : ux.isLeft <;> cases huy : uy.isLeft <;> simp [hux, huy] at hdiff hpar <;> omega
  let l0 := (ℓ + 1) / 2
  have hlift : ∀ j, j < delta - 1 → ∃ Q : R.Walk x y, Q.IsPath ∧ Q.length = 2 * (l0 + j) - 1 := by
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths j hj; obtain ⟨Q0, hQ0p, hQ0l⟩ := lift_walk_emb emb hadj P hPp
    let Q := Q0.copy (congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)) (congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩))
    exact ⟨Q, by rw [Walk.isPath_def, Walk.support_copy]; exact hQ0p.support_nodup, by rw [Walk.length_copy, hQ0l, hPl]; omega⟩
  have hl0_hi : l0 + delta - 2 ≤ 5 := by
    by_contra hgt; obtain ⟨Q, hQp, hQl⟩ := hlift (delta - 2) (by omega)
    exact hRf (l0 + (delta - 2)) (by omega) (cycle_of_path_and_adj hxy (l0 + (delta - 2)) (by omega) Q hQp hQl)
  exact ⟨l0, by omega, hl0_hi, hlift⟩
lemma close_box_6_1_2 (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin 16 ⊕ Fin 15)} {w : Fin 16 ⊕ Fin 15 → ℕ} {eC : ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 6 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 2) (heC : eC ≤ 20)
    (hEdge : 23 * 22 ≤ 3 * (eC + bipEdgesIn R Finset.univ + ∑ v, w v))
    (hcross : ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 5 →
      (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) →
      eC ≤ crossGhlmCKVal 6 delta (w x) (w y))
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 7 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 7 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 7 1 forb (w x))
    (hopp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 7 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 7 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 7 1 forb (w x) ∧ w x ≤ exactMaxT 7 1 (fun r => forb ((7 - r) % 7)) (w y)) : False := by
  by_cases h17 : eC ≤ 17
  · let u : Fin 16 ⊕ Fin 15 → ℕ := fun v => 51034 - 10000 * w v
    have hphi0 : phi2 Finset.univ u < 10000 * bipEdgesIn R Finset.univ := phi2_init_lt (T0 := 152) hw (by omega) (by omega) (by omega) (by omega)
    obtain ⟨K, _, hK4, hKc, hK2c, _, hKphi, hKdeg⟩ :=
      top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 31034) (by omega) (by omega) Finset.univ (by simp) u (fun v _ => by dsimp only [u]; have := hw v; omega) hphi0
    have hdeg4 : ∀ v ∈ K, 4 ≤ (K.filter (R.Adj v)).card := fun v hv => by have := hKdeg v hv; omega
    by_cases hs : min (Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ K).card < 6
    · exact close_case1_top2_box_m (m := 6) (aCap := 16) (d := 1) (delta := 4) (W0 := 2) (D := 10000) (c_num := 51034) (u_min := 31034) (req_max := 0)
        hghlm htz hRb hw hsame hopp hK4 hKc hK2c (by omega) (by omega) (by omega) hdeg4
        (fun v _ => by dsimp only [u]; have := hw v; omega) hKphi
        [0, 10000, 20000] 0 [0, 10000, 20000] 0 (fun _ => 0) (fun _ => 0) (by decide) (by decide)
        (fun v _ => by dsimp only [u]; have := hw v; interval_cases w v <;> simp <;> omega) (by simp)
        (fun v _ => by dsimp only [u]; have := hw v; interval_cases w v <;> simp <;> omega) (by simp)
        (Or.inl rfl) ojOv_b612_lo (by decide) (fun x _ y _ _ => by have := hw x; have := hw y; interval_cases w x <;> simp [ojOv_b612_lo] <;> omega)
        hs stA_6_1_2_4 stY_6_1_2_4 oa_6_1_2_4 ojRaw_6_1_2_4 zhTbls_6_1_2 st2cA_6_1_2 st2cY_6_1_2
        ok_zh_len_6_1_2 ok_zh_chk_6_1_2 ok_st2c_len_6_1_2 ok_st2c_chk_6_1_2 ok_dwd_6_1_2_4 (fun s big h1 h2 h3 h4 _ _ => ok_stage_b612_lo s big h1 h2 h3 h4)
    · exact close_case2_voss6 hjvz hRb hRf hKc hK2c hdeg4 (by omega)
  · let u1 : Fin 16 ⊕ Fin 15 → ℕ := fun v => 49999 - 10000 * w v
    have hphi0 : phi2 Finset.univ u1 < 10000 * bipEdgesIn R Finset.univ := phi2_init_lt (T0 := 149) hw (by omega) (by omega) (by omega) (by omega)
    obtain ⟨K1, _, hK14, hK1c, hK12c, _, hK1phi, hK1deg⟩ :=
      top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 29999) (by omega) (by omega) Finset.univ (by simp) u1 (fun v _ => by dsimp only [u1]; have := hw v; omega) hphi0
    have hdeg3 : ∀ v ∈ K1, 3 ≤ (K1.filter (R.Adj v)).card := fun v hv => by have := hK1deg v hv; omega
    have hoj_k1 : ∀ x ∈ K1, ∀ y ∈ K1, R.Adj x y → w y ≤ ojOv_b612_hi_k1.getD (w x) 2 := by
      intro x hx y hy hxy
      obtain ⟨l0, hl02, hl0hi, hps⟩ := edge_bipghlm_l0_le6 hghlm hRb hRf hK14 hK1c hK12c (by omega) hdeg3 hx hy hxy
      have hc := hcross 3 (by omega) (by omega) x y hxy l0 hl02 hl0hi fun ell h1 h2 => by obtain ⟨P, hPp, hPl⟩ := hps (ell - l0) (by omega); exact ⟨P, hPp, by omega⟩
      have hwx := hw x; have hwy := hw y
      interval_cases h1 : w x <;> interval_cases h2 : w y <;> first | (dsimp only [ojOv_b612_hi_k1]; decide) | (exfalso; have hlt : eC ≤ 17 := hc.trans (by decide); omega)
    by_cases hs1 : min (Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ K1).card (Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ K1).card < 6
    · exact close_case1_top2_box_m (m := 6) (aCap := 16) (d := 1) (delta := 3) (W0 := 2) (D := 10000) (c_num := 49999) (u_min := 29999) (req_max := 0)
        hghlm htz hRb hw hsame hopp hK14 hK1c hK12c (by omega) (by omega) (by omega) hdeg3
        (fun v _ => by dsimp only [u1]; have := hw v; omega) hK1phi
        [0, 10000, 20000] 0 [0, 10000, 20000] 0 (fun _ => 0) (fun _ => 0) (by decide) (by decide)
        (fun v _ => by dsimp only [u1]; have := hw v; interval_cases w v <;> simp <;> omega) (by simp)
        (fun v _ => by dsimp only [u1]; have := hw v; interval_cases w v <;> simp <;> omega) (by simp)
        (Or.inl rfl) ojOv_b612_hi_k1 (by decide) hoj_k1
        hs1 stA_6_1_2_3 stY_6_1_2_3 oa_6_1_2_3 ojRaw_6_1_2_3 zhTbls_6_1_2 st2cA_6_1_2 st2cY_6_1_2
        ok_zh_len_6_1_2 ok_zh_chk_6_1_2 ok_st2c_len_6_1_2 ok_st2c_chk_6_1_2 ok_dwd_6_1_2_3 (fun s big h1 h2 h3 h4 _ _ => ok_stage_b612_hi_k1 s big h1 h2 h3 h4)
    · -- Budget jump: S_hi = {v in K1 | w v = 2}, N = {v in K1 | w v = 0}, def=2, sur=62, B=62 -> delta=4=voss6!
      let S_hi := K1.filter fun v => w v = 2
      let N := K1.filter fun v => w v = 0
      by_cases hSne : S_hi.Nonempty
      · obtain ⟨x0, hx0⟩ := hSne; have hx0' := Finset.mem_filter.mp hx0
        have hN3 : 3 ≤ N.card := by
          have hsub : K1.filter (R.Adj x0) ⊆ N := fun y hy => by
            rw [Finset.mem_filter] at hy ⊢; refine ⟨hy.1, ?_⟩
            have := hoj_k1 x0 hx0'.1 y hy.1 hy.2; rw [hx0'.2] at this; simp [ojOv_b612_hi_k1] at this; omega
          exact (hdeg3 x0 hx0'.1).trans (Finset.card_le_card hsub)
        have hS31 : S_hi.card ≤ 31 := (Finset.card_le_univ _).trans (by simp)
        obtain ⟨u2, hu2_min, hu2_le, hu2_N, hu2_eq, hu2_sum, hu2_phi⟩ :=
          exists_u2_budget_jump_top2 K1 S_hi N (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (Finset.disjoint_left.mpr fun v h1 h2 => by rw [Finset.mem_filter] at h1 h2; omega)
            u1 30001 49937 2 62 (by omega)
            (fun v hv => by dsimp only [u1]; rw [(Finset.mem_filter.mp hv).2]; try omega)
            (fun v hv => by dsimp only [u1]; rw [(Finset.mem_filter.mp hv).2]; try omega)
            (fun v hv hne => by dsimp only [u1]; have := hw v; have : w v ≠ 2 := fun h => hne (Finset.mem_filter.mpr ⟨hv, h⟩); omega)
            (by omega) (by omega)
        obtain ⟨K2, hK2sub, hK24, hK2c, hK22c, _, hK2phi, hK2deg⟩ :=
          top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 30001) (by omega) (by omega) K1 (by omega) u2 hu2_min (lt_of_le_of_lt hu2_phi hK1phi)
        have hdeg4 : ∀ v ∈ K2, 4 ≤ (K2.filter (R.Adj v)).card := fun v hv => by have := hK2deg v hv; omega
        by_cases hs2 : min (Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ K2).card (Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ K2).card < 6
        · exact close_case1_top2_box_m (m := 6) (aCap := 16) (d := 1) (delta := 4) (W0 := 2) (D := 10000) (c_num := 49999) (u_min := 30001) (req_max := 0)
            hghlm htz hRb hw hsame hopp hK24 hK2c hK22c (by omega) (by omega) (by omega) hdeg4
            (fun v hv => hu2_min v (hK2sub hv)) hK2phi
            [62, 10000, 19998] 0 [0, 10000, 19998] 62 (fun _ => 0) (fun v => u1 v - u2 v) (by decide) (by decide)
            (fun v hv => by
              have hv1 := hK2sub hv; have hwm := hu2_min v hv1; have := hw v
              interval_cases h : w v
              · have hN := (hu2_N v hv1 (Finset.mem_filter.mpr ⟨hv1, h⟩)).1; dsimp only [u1] at hN; rw [h] at hN; simp; omega
              · have hE := hu2_eq v hv1 (fun hm => by have := (Finset.mem_filter.mp hm).2; omega) (fun hm => by have := (Finset.mem_filter.mp hm).2; omega); dsimp only [u1] at hE; rw [h] at hE; simp; omega
              · simp; omega)
            (by simp)
            (fun v hv => by
              have hv1 := hK2sub hv; have hwm := hu2_min v hv1; have := hw v
              interval_cases h : w v
              · dsimp only [u1]; rw [h]; simp; omega
              · dsimp only [u1]; rw [h]; simp; omega
              · simp; omega)
            ((Finset.sum_le_sum_of_subset hK2sub).trans (hu2_sum.trans (by omega)))
            (Or.inl rfl) ojOv_b612_hi_k2 (by decide) (fun x hx y hy hxy => hoj_k1 x (hK2sub hx) y (hK2sub hy) hxy)
            hs2 stA_6_1_2_4 stY_6_1_2_4 oa_6_1_2_4 ojRaw_6_1_2_4 zhTbls_6_1_2 st2cA_6_1_2 st2cY_6_1_2
            ok_zh_len_6_1_2 ok_zh_chk_6_1_2 ok_st2c_len_6_1_2 ok_st2c_chk_6_1_2 ok_dwd_6_1_2_4 (fun s big h1 h2 h3 h4 _ _ => ok_stage_b612_hi_k2 s big h1 h2 h3 h4)
        · exact close_case2_voss6 hjvz hRb hRf hK2c hK22c hdeg4 (by omega)
      · -- No w = 2 vertex in K1 => u1 >= 39999 everywhere on K1 => K2 has delta = 4 = voss6!
        obtain ⟨K2, hK2sub, hK24, hK2c, hK22c, _, hK2phi, hK2deg⟩ :=
          top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 30001) (by omega) (by omega) K1 (by omega) u1
            (fun v hv => by dsimp only [u1]; have := hw v; have hne2 : w v ≠ 2 := fun h => hSne ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩⟩; omega) hK1phi
        have hdeg4 : ∀ v ∈ K2, 4 ≤ (K2.filter (R.Adj v)).card := fun v hv => by have := hK2deg v hv; omega
        by_cases hs2 : min (Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ K2).card (Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ K2).card < 6
        · exact close_case1_top2_box_m (m := 6) (aCap := 16) (d := 1) (delta := 4) (W0 := 2) (D := 10000) (c_num := 49999) (u_min := 30001) (req_max := 0)
            hghlm htz hRb hw hsame hopp hK24 hK2c hK22c (by omega) (by omega) (by omega) hdeg4
            (fun v hv => by dsimp only [u1]; have := hw v; have hne2 : w v ≠ 2 := fun h => hSne ⟨v, Finset.mem_filter.mpr ⟨hK2sub hv, h⟩⟩; omega) hK2phi
            [62, 10000, 19998] 0 [0, 10000, 19998] 62 (fun _ => 0) (fun _ => 0) (by decide) (by decide)
            (fun v hv => by dsimp only [u1]; have := hw v; have hne2 : w v ≠ 2 := fun h => hSne ⟨v, Finset.mem_filter.mpr ⟨hK2sub hv, h⟩⟩; interval_cases w v <;> simp <;> omega) (by simp)
            (fun v hv => by dsimp only [u1]; have := hw v; have hne2 : w v ≠ 2 := fun h => hSne ⟨v, Finset.mem_filter.mpr ⟨hK2sub hv, h⟩⟩; interval_cases w v <;> simp <;> omega) (by simp)
            (Or.inl rfl) ojOv_b612_hi_k2 (by decide) (fun x hx y hy hxy => hoj_k1 x (hK2sub hx) y (hK2sub hy) hxy)
            hs2 stA_6_1_2_4 stY_6_1_2_4 oa_6_1_2_4 ojRaw_6_1_2_4 zhTbls_6_1_2 st2cA_6_1_2 st2cY_6_1_2
            ok_zh_len_6_1_2 ok_zh_chk_6_1_2 ok_st2c_len_6_1_2 ok_st2c_chk_6_1_2 ok_dwd_6_1_2_4 (fun s big h1 h2 h3 h4 _ _ => ok_stage_b612_hi_k2 s big h1 h2 h3 h4)
        · exact close_case2_voss6 hjvz hRb hRf hK2c hK22c hdeg4 (by omega)
lemma j1_cherry_613 {R : SimpleGraph (Fin 16 ⊕ Fin 15)} {w : Fin 16 ⊕ Fin 15 → ℕ}
    (hw : ∀ v, w v ≤ 3)
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 7 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 7 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 7 1 forb (w x))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (S : Finset (Fin 16 ⊕ Fin 15)) (D ds k_deg nbr_cap : ℕ)
    (hdeg3 : ∀ v ∈ S, w v = 3 → k_deg ≤ (S.filter (R.Adj v)).card)
    (hnbr : ∀ x ∈ S, w x = 3 → ∀ y ∈ S, R.Adj x y → w y ≤ nbr_cap)
    (hnbr_lt : nbr_cap < 3)
    (hk_ds : k_deg * ds ≤ 3 * D) :
    ∃ we : Fin 16 ⊕ Fin 15 → ℕ,
      (∑ v ∈ S, we v) = D * ∑ v ∈ S, w v ∧
      (∀ v ∈ S, we v ≤ if w v = 3 then 3 * D - k_deg * ds else if w v ≤ nbr_cap then D * w v + ds else D * w v) := by
  let E := S.filter fun v => w v = 3
  have hE_sub : E ⊆ S := Finset.filter_subset _ _
  have hno_share : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Disjoint (S.filter (R.Adj x)) (S.filter (R.Adj y)) := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]; intro z hzx hzy
    rw [Finset.mem_filter] at hzx hzy
    have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
    have hs : x.isLeft = y.isLeft := by
      rcases hRb x z hzx.2 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases hRb y z hzy.2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
      · rw [h1, h2]
      · cases z <;> simp at h1' h2'
      · cases z <;> simp at h1' h2'
      · cases x <;> cases y <;> simp at h1 h2 ⊢
    have hP : ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 :=
      ⟨Walk.cons hzx.2 (Walk.cons hzy.2.symm Walk.nil), by rw [Walk.isPath_def]; simp [hzx.2.ne, hxy, hzy.2.ne.symm], rfl⟩
    have hst := same_trade_of_table hw hsame [3, 3, 3, 2] s4 hxy hs (by have := hw x; simp; omega) 1 (le_refl _) (le_refl _) (by omega) fun j hj => by
      have : j = 0 := by omega
      subst this; exact hP
    rw [hx'.2, hy'.2] at hst; simp at hst
  let N0 : Fin 16 ⊕ Fin 15 → Finset (Fin 16 ⊕ Fin 15) := fun x =>
    if hx : x ∈ E then Classical.choose (Finset.exists_subset_card_eq (hdeg3 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)) else ∅
  have hN0_sub : ∀ x ∈ E, N0 x ⊆ S.filter (R.Adj x) := fun x hx => by
    dsimp only [N0]; rw [dif_pos hx]; exact (Classical.choose_spec (Finset.exists_subset_card_eq (hdeg3 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2))).1
  have hN0_card : ∀ x ∈ E, (N0 x).card = k_deg := fun x hx => by
    dsimp only [N0]; rw [dif_pos hx]; exact (Classical.choose_spec (Finset.exists_subset_card_eq (hdeg3 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2))).2
  let N_all := E.biUnion N0
  have hNall_sub : N_all ⊆ S := by
    intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨x, hx, hxv⟩
    exact (Finset.mem_filter.mp (hN0_sub x hx hxv)).1
  have hNall_disj : Disjoint E N_all := by
    rw [Finset.disjoint_left]; intro v hvE hvN
    rcases Finset.mem_biUnion.mp hvN with ⟨x, hx, hxv⟩
    have hxv' := Finset.mem_filter.mp (hN0_sub x hx hxv)
    have hx' := Finset.mem_filter.mp hx; have hv' := Finset.mem_filter.mp hvE
    have := hnbr x hx'.1 hx'.2 v hxv'.1 hxv'.2; omega
  have hNall_card : N_all.card = E.card * k_deg := by
    rw [Finset.card_biUnion (fun x hx y hy hxy => Disjoint.mono (hN0_sub x hx) (hN0_sub y hy) (hno_share x hx y hy hxy))]
    rw [Finset.sum_congr rfl fun x hx => hN0_card x hx, Finset.sum_const, smul_eq_mul]
  let we : Fin 16 ⊕ Fin 15 → ℕ := fun v =>
    if v ∈ E then 3 * D - k_deg * ds else if v ∈ N_all then D * w v + ds else D * w v
  refine ⟨we, ?_, ?_⟩
  · have hsum_E : ∑ v ∈ E, we v = E.card * (3 * D - k_deg * ds) := by
      calc ∑ v ∈ E, we v = ∑ _v ∈ E, (3 * D - k_deg * ds) := Finset.sum_congr rfl fun v hv => by dsimp only [we]; rw [if_pos hv]
        _ = E.card * (3 * D - k_deg * ds) := by simp
    have hsum_N : ∑ v ∈ N_all, we v = (∑ v ∈ N_all, D * w v) + N_all.card * ds := by
      have : ∀ v ∈ N_all, we v = D * w v + ds := fun v hv => by
        dsimp only [we]; rw [if_neg (Finset.disjoint_right.mp hNall_disj hv), if_pos hv]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsum_R : ∑ v ∈ S \ (E ∪ N_all), we v = ∑ v ∈ S \ (E ∪ N_all), D * w v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' := Finset.mem_sdiff.mp hv
      have h1 : v ∉ E := fun h => hv'.2 (Finset.mem_union_left _ h)
      have h2 : v ∉ N_all := fun h => hv'.2 (Finset.mem_union_right _ h)
      dsimp only [we]; rw [if_neg h1, if_neg h2]
    have hEU_sub : E ∪ N_all ⊆ S := Finset.union_subset hE_sub hNall_sub
    have hpart : ∑ v ∈ S, we v = (∑ v ∈ E, we v) + (∑ v ∈ N_all, we v) + ∑ v ∈ S \ (E ∪ N_all), we v := by
      rw [← Finset.sum_union hNall_disj, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hEU_sub]
    have hpart_w : D * ∑ v ∈ S, w v = (∑ v ∈ E, D * w v) + (∑ v ∈ N_all, D * w v) + ∑ v ∈ S \ (E ∪ N_all), D * w v := by
      rw [Finset.mul_sum, ← Finset.sum_union hNall_disj, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hEU_sub]
    have hDw_E : ∑ v ∈ E, D * w v = E.card * (3 * D) := by
      calc ∑ v ∈ E, D * w v = ∑ _v ∈ E, (3 * D) := Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]; ring
        _ = E.card * (3 * D) := by simp
    rw [hpart, hpart_w, hsum_E, hsum_N, hsum_R, hDw_E, hNall_card]
    have hsub_add : E.card * (3 * D - k_deg * ds) + E.card * k_deg * ds = E.card * (3 * D) := by
      calc E.card * (3 * D - k_deg * ds) + E.card * k_deg * ds
          = E.card * ((3 * D - k_deg * ds) + k_deg * ds) := by ring
        _ = E.card * (3 * D) := by rw [Nat.sub_add_cancel hk_ds]
    omega
  · intro v hv
    dsimp only [we]
    by_cases hvE : v ∈ E
    · rw [if_pos hvE, if_pos (Finset.mem_filter.mp hvE).2]
    · rw [if_neg hvE]
      have hne3 : w v ≠ 3 := fun h => hvE (Finset.mem_filter.mpr ⟨hv, h⟩)
      rw [if_neg hne3]
      by_cases hvN : v ∈ N_all
      · rw [if_pos hvN]
        rcases Finset.mem_biUnion.mp hvN with ⟨x, hx, hxv⟩
        have hxv' := Finset.mem_filter.mp (hN0_sub x hx hxv)
        have hx' := Finset.mem_filter.mp hx
        have hle := hnbr x hx'.1 hx'.2 v hxv'.1 hxv'.2
        rw [if_pos hle]
      · rw [if_neg hvN]; split_ifs <;> omega
lemma complete_bip_paths_613 {R : SimpleGraph (Fin 16 ⊕ Fin 15)}
    (A B : Finset (Fin 16 ⊕ Fin 15)) (hdisj : Disjoint A B)
    (hadj : ∀ x ∈ A, ∀ y ∈ B, R.Adj x y) :
    ∀ k : ℕ, 1 ≤ k → k ≤ A.card → k + 1 ≤ B.card →
      ∀ y1 ∈ B, ∀ y2 ∈ B, y1 ≠ y2 →
        ∃ P : R.Walk y1 y2, P.IsPath ∧ P.length = 2 * k ∧ ∀ v ∈ P.support, v ∈ A ∪ B := by
  intro k
  induction k generalizing A B with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hA hB y1 hy1 y2 hy2 hne
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      refine ⟨Walk.cons (hadj x hx y1 hy1).symm (Walk.cons (hadj x hx y2 hy2) Walk.nil), ?_, rfl, ?_⟩
      · rw [Walk.isPath_def]; simp [hne, (hadj x hx y1 hy1).ne.symm, (hadj x hx y2 hy2).ne]
      · intro v hv; simp at hv; rcases hv with rfl | rfl | rfl
        · exact Finset.mem_union_right _ hy1
        · exact Finset.mem_union_left _ hx
        · exact Finset.mem_union_right _ hy2
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hB2 : 0 < ((B.erase y1).erase y2).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hy2⟩), Finset.card_erase_of_mem hy1]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hB2
      have hzy2 : z ≠ y2 := (Finset.mem_erase.mp hz).1
      have hz1 := Finset.mem_erase.mp (Finset.mem_erase.mp hz).2
      have hzy1 : z ≠ y1 := hz1.1
      have hzB : z ∈ B := hz1.2
      have hA' : k ≤ (A.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
      have hB' : k + 1 ≤ (B.erase y1).card := by rw [Finset.card_erase_of_mem hy1]; omega
      have hdisj' : Disjoint (A.erase x) (B.erase y1) := Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdisj
      have hadj' : ∀ a ∈ A.erase x, ∀ b ∈ B.erase y1, R.Adj a b := fun a ha b hb => hadj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      obtain ⟨Q, hQp, hQl, hQsup⟩ := ih (A.erase x) (B.erase y1) hdisj' hadj' (by omega) hA' hB' z (Finset.mem_erase.mpr ⟨hzy1, hzB⟩) y2 (Finset.mem_erase.mpr ⟨hne.symm, hy2⟩) hzy2
      have hxQ : x ∉ Q.support := fun h => by
        have := hQsup x h; rcases Finset.mem_union.mp this with h1 | h2
        · exact (Finset.mem_erase.mp h1).1 rfl
        · exact Finset.disjoint_left.mp hdisj hx (Finset.mem_of_mem_erase h2)
      have hy1Q : y1 ∉ Q.support := fun h => by
        have := hQsup y1 h; rcases Finset.mem_union.mp this with h1 | h2
        · exact Finset.disjoint_right.mp hdisj hy1 (Finset.mem_of_mem_erase h1)
        · exact (Finset.mem_erase.mp h2).1 rfl
      refine ⟨Walk.cons (hadj x hx y1 hy1).symm (Walk.cons (hadj x hx z hzB) Q), ?_, ?_, ?_⟩
      · rw [Walk.isPath_def] at hQp ⊢
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨(hadj x hx y1 hy1).ne.symm, hy1Q⟩, hxQ, hQp⟩
      · simp [hQl]; omega
      · intro v hv; simp only [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | rfl | hQ
        · exact Finset.mem_union_right _ hy1
        · exact Finset.mem_union_left _ hx
        · rcases Finset.mem_union.mp (hQsup v hQ) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase h1)
          · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h2)
lemma paths_len8_5_big_613 {R : SimpleGraph (Fin 16 ⊕ Fin 15)}
    (S5 B : Finset (Fin 16 ⊕ Fin 15)) (hdisj : Disjoint S5 B)
    (hS5 : S5.card = 5) (hB13 : 13 ≤ B.card) (hB16 : B.card ≤ 16)
    (hdegB : ∀ y ∈ B, 4 ≤ (S5.filter (R.Adj y)).card)
    (y1 y2 : Fin 16 ⊕ Fin 15) (hy1 : y1 ∈ B) (hy2 : y2 ∈ B) (hne : y1 ≠ y2) :
    ∀ j : ℕ, j < 4 → ∃ P : R.Walk y1 y2, P.IsPath ∧ P.length = 2 * (1 + j) := by
  let miss : (Fin 16 ⊕ Fin 15) → ℕ := fun x => (B.filter fun y => ¬ R.Adj x y).card
  have hsum_miss : ∑ x ∈ S5, miss x ≤ B.card := by
    have hswap : ∑ x ∈ S5, (B.filter fun y => ¬ R.Adj x y).card = ∑ y ∈ B, (S5.filter fun x => ¬ R.Adj y x).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      have : R.Adj x y ↔ R.Adj y x := R.adj_comm x y
      simp [this]
    rw [hswap]
    have h1 : ∀ y ∈ B, (S5.filter fun x => ¬ R.Adj y x).card ≤ 1 := fun y hy => by
      have htot := Finset.card_filter_add_card_filter_not (s := S5) (p := R.Adj y)
      have := hdegB y hy; omega
    calc ∑ y ∈ B, (S5.filter fun x => ¬ R.Adj y x).card ≤ ∑ _y ∈ B, 1 := Finset.sum_le_sum h1
      _ = B.card := by simp
  obtain ⟨xmax, hxmax, hxmax_ge⟩ := Finset.exists_max_image S5 miss (Finset.card_pos.mp (by omega))
  let S4 := S5.erase xmax
  have hS4_card : S4.card = 4 := by rw [Finset.card_erase_of_mem hxmax, hS5]
  have hcn3 : ∀ x1 ∈ S4, ∀ x2 ∈ S4, x1 ≠ x2 → 3 ≤ (((B.erase y1).erase y2).filter fun z => R.Adj x1 z ∧ R.Adj x2 z).card := by
    intro x1 hx1 x2 hx2 hx12
    have h1 : x1 ∈ S5 := Finset.mem_of_mem_erase hx1
    have h2 : x2 ∈ S5 := Finset.mem_of_mem_erase hx2
    have h1m : x1 ≠ xmax := (Finset.mem_erase.mp hx1).1
    have h2m : x2 ≠ xmax := (Finset.mem_erase.mp hx2).1
    have hsub3 : ({x1, x2, xmax} : Finset _) ⊆ S5 := by
      intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> assumption
    have h3 : miss x1 + miss x2 + miss xmax ≤ B.card := by
      have hsum3 := Finset.sum_le_sum_of_subset (f := miss) hsub3
      rw [Finset.sum_insert (by simp [hx12, h1m]), Finset.sum_insert (by simp [h2m]), Finset.sum_singleton] at hsum3
      omega
    have hm1 := hxmax_ge x1 h1; have hm2 := hxmax_ge x2 h2
    have hm12 : miss x1 + miss x2 ≤ 2 * B.card / 3 := by omega
    let B' := (B.erase y1).erase y2
    have hB' : B'.card = B.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hy2⟩), Finset.card_erase_of_mem hy1]; omega
    have hcompl : B' \ (B'.filter fun z => R.Adj x1 z ∧ R.Adj x2 z) ⊆ (B.filter fun z => ¬ R.Adj x1 z) ∪ (B.filter fun z => ¬ R.Adj x2 z) := by
      intro z hz; rw [Finset.mem_sdiff, Finset.mem_filter] at hz
      have hzB : z ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz.1)
      have hna : ¬ (R.Adj x1 z ∧ R.Adj x2 z) := fun h => hz.2 ⟨hz.1, h⟩
      by_cases h1a : R.Adj x1 z
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzB, fun h2a => hna ⟨h1a, h2a⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzB, h1a⟩)
    have hcard_diff := Finset.card_le_card hcompl
    have hunion := Finset.card_union_le (B.filter fun z => ¬ R.Adj x1 z) (B.filter fun z => ¬ R.Adj x2 z)
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun z => R.Adj x1 z ∧ R.Adj x2 z) B')
    dsimp only [miss] at hm12
    change 3 ≤ (B'.filter fun z => R.Adj x1 z ∧ R.Adj x2 z).card
    omega
  have hS4_y1 : 3 ≤ (S4.filter (R.Adj y1)).card := by
    have hsub : S5.filter (R.Adj y1) ⊆ insert xmax (S4.filter (R.Adj y1)) := by
      intro v hv; rw [Finset.mem_filter] at hv
      by_cases hvm : v = xmax
      · rw [hvm]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvm, hv.1⟩, hv.2⟩)
    have := Finset.card_le_card hsub; have := Finset.card_insert_le xmax (S4.filter (R.Adj y1)); have := hdegB y1 hy1; omega
  have hS4_y2 : 3 ≤ (S4.filter (R.Adj y2)).card := by
    have hsub : S5.filter (R.Adj y2) ⊆ insert xmax (S4.filter (R.Adj y2)) := by
      intro v hv; rw [Finset.mem_filter] at hv
      by_cases hvm : v = xmax
      · rw [hvm]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvm, hv.1⟩, hv.2⟩)
    have := Finset.card_le_card hsub; have := Finset.card_insert_le xmax (S4.filter (R.Adj y2)); have := hdegB y2 hy2; omega
  obtain ⟨x1, hx1f⟩ := Finset.card_pos.mp (by omega : 0 < (S4.filter (R.Adj y1)).card)
  have hx1 : x1 ∈ S4 := (Finset.mem_filter.mp hx1f).1
  have hy1x1 : R.Adj y1 x1 := (Finset.mem_filter.mp hx1f).2
  have h4_ne : 0 < ((S4.filter (R.Adj y2)).erase x1).card := by
    have := Finset.card_erase_le (s := S4.filter (R.Adj y2)) (a := x1)
    by_cases h : x1 ∈ S4.filter (R.Adj y2)
    · rw [Finset.card_erase_of_mem h]; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  obtain ⟨x4, hx4f⟩ := Finset.card_pos.mp h4_ne
  have hx41 : x4 ≠ x1 := (Finset.mem_erase.mp hx4f).1
  have hx4 : x4 ∈ S4 := (Finset.mem_filter.mp (Finset.mem_erase.mp hx4f).2).1
  have hy2x4 : R.Adj y2 x4 := (Finset.mem_filter.mp (Finset.mem_erase.mp hx4f).2).2
  have hrem2 : ((S4.erase x1).erase x4).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx41, hx4⟩), Finset.card_erase_of_mem hx1, hS4_card]
  obtain ⟨x2, hx2f⟩ := Finset.card_pos.mp (by omega : 0 < ((S4.erase x1).erase x4).card)
  have hx24 : x2 ≠ x4 := (Finset.mem_erase.mp hx2f).1
  have hx21 : x2 ≠ x1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx2f).2).1
  have hx2 : x2 ∈ S4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx2f).2).2
  have hrem1 : (((S4.erase x1).erase x4).erase x2).card = 1 := by
    rw [Finset.card_erase_of_mem hx2f, hrem2]
  obtain ⟨x3, hx3f⟩ := Finset.card_pos.mp (by omega : 0 < (((S4.erase x1).erase x4).erase x2).card)
  have hx32 : x3 ≠ x2 := (Finset.mem_erase.mp hx3f).1
  have hx34 : x3 ≠ x4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx3f).2).1
  have hx31 : x3 ≠ x1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx3f).2).2).1
  have hx3 : x3 ∈ S4 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx3f).2).2).2
  have hxS5 : ∀ x ∈ S4, x ∈ S5 := fun x hx => Finset.mem_of_mem_erase hx
  have hne_SB : ∀ x ∈ S4, ∀ y ∈ B, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hdisj (hxS5 x hx) (h ▸ hy)
  intro j hj
  interval_cases j
  · -- j = 0 (length 2)
    have h12 : 0 < (S5.filter fun x => R.Adj y1 x ∧ R.Adj y2 x).card := by
      have hun := Finset.card_union_add_card_inter (S5.filter (R.Adj y1)) (S5.filter (R.Adj y2))
      have hsub : (S5.filter (R.Adj y1)) ∪ (S5.filter (R.Adj y2)) ⊆ S5 := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard_u := Finset.card_le_card hsub
      have hinter : (S5.filter (R.Adj y1)) ∩ (S5.filter (R.Adj y2)) = S5.filter fun x => R.Adj y1 x ∧ R.Adj y2 x := by ext v; simp [and_left_comm, and_assoc]
      rw [hinter] at hun; have := hdegB y1 hy1; have := hdegB y2 hy2; omega
    obtain ⟨xc, hxc⟩ := Finset.card_pos.mp h12
    have hxc' := Finset.mem_filter.mp hxc
    exact ⟨Walk.cons hxc'.2.1 (Walk.cons hxc'.2.2.symm Walk.nil),
      by rw [Walk.isPath_def]; simp [hne, hxc'.2.1.ne, hxc'.2.2.ne.symm], rfl⟩
  · -- j = 1 (length 4): y1 - x1 - z1 - x4 - y2
    obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by have := hcn3 x1 hx1 x4 hx4 hx41.symm; omega : 0 < (((B.erase y1).erase y2).filter fun z => R.Adj x1 z ∧ R.Adj x4 z).card)
    have hz1' := Finset.mem_filter.mp hz1
    have hz1y2 : z1 ≠ y2 := (Finset.mem_erase.mp hz1'.1).1
    have hz1y1 : z1 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1'.1).2).1
    have hz1B : z1 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1'.1).2).2
    refine ⟨Walk.cons hy1x1 (Walk.cons hz1'.2.1 (Walk.cons hz1'.2.2.symm (Walk.cons hy2x4.symm Walk.nil))), ?_, rfl⟩
    rw [Walk.isPath_def]; simp [hne, hz1y1.symm, hz1y2, hx41.symm,
      (hne_SB x1 hx1 y1 hy1).symm, (hne_SB x1 hx1 z1 hz1B), (hne_SB x1 hx1 y2 hy2),
      (hne_SB x4 hx4 y1 hy1).symm, (hne_SB x4 hx4 z1 hz1B).symm, (hne_SB x4 hx4 y2 hy2)]
  · -- j = 2 (length 6): y1 - x1 - z1 - x2 - z2 - x4 - y2
    obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by have := hcn3 x1 hx1 x2 hx2 hx21.symm; omega : 0 < (((B.erase y1).erase y2).filter fun z => R.Adj x1 z ∧ R.Adj x2 z).card)
    have hz1' := Finset.mem_filter.mp hz1
    have hz1y2 : z1 ≠ y2 := (Finset.mem_erase.mp hz1'.1).1
    have hz1y1 : z1 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1'.1).2).1
    have hz1B : z1 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1'.1).2).2
    have h2pos : 0 < ((((B.erase y1).erase y2).filter fun z => R.Adj x2 z ∧ R.Adj x4 z).erase z1).card := by
      have := hcn3 x2 hx2 x4 hx4 hx24
      by_cases h : z1 ∈ ((B.erase y1).erase y2).filter fun z => R.Adj x2 z ∧ R.Adj x4 z
      · rw [Finset.card_erase_of_mem h]; omega
      · rw [Finset.erase_eq_of_notMem h]; omega
    obtain ⟨z2, hz2⟩ := Finset.card_pos.mp h2pos
    have hz21 : z2 ≠ z1 := (Finset.mem_erase.mp hz2).1
    have hz2' := Finset.mem_filter.mp (Finset.mem_erase.mp hz2).2
    have hz2y2 : z2 ≠ y2 := (Finset.mem_erase.mp hz2'.1).1
    have hz2y1 : z2 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2'.1).2).1
    have hz2B : z2 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2'.1).2).2
    refine ⟨Walk.cons hy1x1 (Walk.cons hz1'.2.1 (Walk.cons hz1'.2.2.symm (Walk.cons hz2'.2.1 (Walk.cons hz2'.2.2.symm (Walk.cons hy2x4.symm Walk.nil))))), ?_, rfl⟩
    rw [Walk.isPath_def]; simp [hne, hz1y1.symm, hz1y2, hz2y1.symm, hz2y2, hz21.symm, hx21.symm, hx41.symm, hx24,
      (hne_SB x1 hx1 y1 hy1).symm, (hne_SB x1 hx1 z1 hz1B), (hne_SB x1 hx1 z2 hz2B), (hne_SB x1 hx1 y2 hy2),
      (hne_SB x2 hx2 y1 hy1).symm, (hne_SB x2 hx2 z1 hz1B).symm, (hne_SB x2 hx2 z2 hz2B), (hne_SB x2 hx2 y2 hy2),
      (hne_SB x4 hx4 y1 hy1).symm, (hne_SB x4 hx4 z1 hz1B).symm, (hne_SB x4 hx4 z2 hz2B).symm, (hne_SB x4 hx4 y2 hy2)]
  · -- j = 3 (length 8): y1 - x1 - z1 - x2 - z2 - x3 - z3 - x4 - y2
    obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by have := hcn3 x1 hx1 x2 hx2 hx21.symm; omega : 0 < (((B.erase y1).erase y2).filter fun z => R.Adj x1 z ∧ R.Adj x2 z).card)
    have hz1' := Finset.mem_filter.mp hz1
    have hz1y2 : z1 ≠ y2 := (Finset.mem_erase.mp hz1'.1).1
    have hz1y1 : z1 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1'.1).2).1
    have hz1B : z1 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1'.1).2).2
    have h2pos : 0 < ((((B.erase y1).erase y2).filter fun z => R.Adj x2 z ∧ R.Adj x3 z).erase z1).card := by
      have := hcn3 x2 hx2 x3 hx3 hx32.symm
      by_cases h : z1 ∈ ((B.erase y1).erase y2).filter fun z => R.Adj x2 z ∧ R.Adj x3 z
      · rw [Finset.card_erase_of_mem h]; omega
      · rw [Finset.erase_eq_of_notMem h]; omega
    obtain ⟨z2, hz2⟩ := Finset.card_pos.mp h2pos
    have hz21 : z2 ≠ z1 := (Finset.mem_erase.mp hz2).1
    have hz2' := Finset.mem_filter.mp (Finset.mem_erase.mp hz2).2
    have hz2y2 : z2 ≠ y2 := (Finset.mem_erase.mp hz2'.1).1
    have hz2y1 : z2 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2'.1).2).1
    have hz2B : z2 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2'.1).2).2
    have h3pos : 0 < (((((B.erase y1).erase y2).filter fun z => R.Adj x3 z ∧ R.Adj x4 z).erase z1).erase z2).card := by
      have := hcn3 x3 hx3 x4 hx4 hx34
      have h_e1 : (((B.erase y1).erase y2).filter fun z => R.Adj x3 z ∧ R.Adj x4 z).card - 1 ≤ ((((B.erase y1).erase y2).filter fun z => R.Adj x3 z ∧ R.Adj x4 z).erase z1).card := Finset.pred_card_le_card_erase
      have h_e2 : ((((B.erase y1).erase y2).filter fun z => R.Adj x3 z ∧ R.Adj x4 z).erase z1).card - 1 ≤ (((((B.erase y1).erase y2).filter fun z => R.Adj x3 z ∧ R.Adj x4 z).erase z1).erase z2).card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨z3, hz3⟩ := Finset.card_pos.mp h3pos
    have hz32 : z3 ≠ z2 := (Finset.mem_erase.mp hz3).1
    have hz31 : z3 ≠ z1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz3).2).1
    have hz3' := Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz3).2).2
    have hz3y2 : z3 ≠ y2 := (Finset.mem_erase.mp hz3'.1).1
    have hz3y1 : z3 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz3'.1).2).1
    have hz3B : z3 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hz3'.1).2).2
    refine ⟨Walk.cons hy1x1 (Walk.cons hz1'.2.1 (Walk.cons hz1'.2.2.symm (Walk.cons hz2'.2.1 (Walk.cons hz2'.2.2.symm (Walk.cons hz3'.2.1 (Walk.cons hz3'.2.2.symm (Walk.cons hy2x4.symm Walk.nil))))))), ?_, rfl⟩
    rw [Walk.isPath_def]; simp [hne, hz1y1.symm, hz1y2, hz2y1.symm, hz2y2, hz21.symm, hz3y1.symm, hz3y2, hz31.symm, hz32.symm,
      hx21.symm, hx31.symm, hx41.symm, hx32.symm, hx24, hx34,
      (hne_SB x1 hx1 y1 hy1).symm, (hne_SB x1 hx1 z1 hz1B), (hne_SB x1 hx1 z2 hz2B), (hne_SB x1 hx1 z3 hz3B), (hne_SB x1 hx1 y2 hy2),
      (hne_SB x2 hx2 y1 hy1).symm, (hne_SB x2 hx2 z1 hz1B).symm, (hne_SB x2 hx2 z2 hz2B), (hne_SB x2 hx2 z3 hz3B), (hne_SB x2 hx2 y2 hy2),
      (hne_SB x3 hx3 y1 hy1).symm, (hne_SB x3 hx3 z1 hz1B).symm, (hne_SB x3 hx3 z2 hz2B).symm, (hne_SB x3 hx3 z3 hz3B), (hne_SB x3 hx3 y2 hy2),
      (hne_SB x4 hx4 y1 hy1).symm, (hne_SB x4 hx4 z1 hz1B).symm, (hne_SB x4 hx4 z2 hz2B).symm, (hne_SB x4 hx4 z3 hz3B).symm, (hne_SB x4 hx4 y2 hy2)]
lemma close_b613_5_big {R : SimpleGraph (Fin 16 ⊕ Fin 15)} {w we : Fin 16 ⊕ Fin 15 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hw : ∀ v, w v ≤ 3)
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 7 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 7 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 7 1 forb (w x))
    (K S5 B : Finset (Fin 16 ⊕ Fin 15))
    (hKeq : K = S5 ∪ B) (hdisj : Disjoint S5 B)
    (hS5_side : ∀ x ∈ S5, ∀ x' ∈ S5, x.isLeft = x'.isLeft)
    (hB_side : ∀ y ∈ B, ∀ y' ∈ B, y.isLeft = y'.isLeft)
    (hSB_opp : ∀ x ∈ S5, ∀ y ∈ B, x.isLeft ≠ y.isLeft)
    (hS5 : S5.card = 5) (hB13 : 13 ≤ B.card) (hB16 : B.card ≤ 16)
    (hdeg4 : ∀ v ∈ K, 4 ≤ (K.filter (R.Adj v)).card)
    (hwe : ∀ v ∈ K, we v ≤ if w v = 3 then 4000 else if w v ≤ 0 then 1000 else 2000 * w v)
    (hoj : ∀ x ∈ K, ∀ y ∈ K, R.Adj x y → w y ≤ [3, 2, 1, 0].getD (w x) 3)
    (hphi : phi2 K (fun v => 10068 - we v) < 2000 * bipEdgesIn R K) : False := by
  have hdegB : ∀ y ∈ B, 4 ≤ (S5.filter (R.Adj y)).card := fun y hy => by
    have hsub : K.filter (R.Adj y) ⊆ S5.filter (R.Adj y) := by
      intro x hx; rw [Finset.mem_filter] at hx ⊢
      refine ⟨?_, hx.2⟩
      rw [hKeq] at hx; rcases Finset.mem_union.mp hx.1 with h1 | h2
      · exact h1
      · exfalso; have hside := hB_side y hy x h2
        rcases hRb y x hx.2 with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> cases y <;> cases x <;> simp at hside hl hr
    exact (hdeg4 y (hKeq ▸ Finset.mem_union_right _ hy)).trans (Finset.card_le_card hsub)
  have hwe_le4 : ∀ v ∈ K, we v ≤ 4000 := fun v hv => by have h1 := hwe v hv; have := hw v; split_ifs at h1 <;> omega
  have hphi_lb : 10068 * (B.card + 3) < 2000 * bipEdgesIn R K + ∑ v ∈ K, we v := by
    have hmax : (K.offDiag.image (fun p => (10068 - we p.1) + (10068 - we p.2))).max.getD 0 ≤ 2 * 10068 := by
      cases hm : (K.offDiag.image (fun p => (10068 - we p.1) + (10068 - we p.2))).max with
      | bot => dsimp only [Option.getD]; omega
      | coe m =>
        dsimp only [Option.getD]
        have hmem := Finset.mem_of_max hm
        rcases Finset.mem_image.mp hmem with ⟨p, _, rfl⟩
        omega
    have hsum : (∑ v ∈ K, (10068 - we v)) + ∑ v ∈ K, we v = K.card * 10068 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (by have := hwe_le4 v hv; omega), Finset.sum_const, smul_eq_mul]
    have hKcard : K.card = 5 + B.card := by rw [hKeq, Finset.card_union_of_disjoint hdisj, hS5]
    rw [hKcard] at hsum; unfold phi2 at hphi; dsimp only at hphi; omega
  have he_eq : bipEdgesIn R K = ∑ y ∈ B, (S5.filter (R.Adj y)).card := by
    have hpart : ∀ x : Fin 16, ∀ y : Fin 15, (Sum.inl x ∈ K ∧ Sum.inr y ∈ K ∧ R.Adj (Sum.inl x) (Sum.inr y)) ↔
        ((Sum.inl x ∈ S5 ∧ Sum.inr y ∈ B) ∨ (Sum.inl x ∈ B ∧ Sum.inr y ∈ S5)) ∧ R.Adj (Sum.inl x) (Sum.inr y) := by
      intro x y; constructor
      · rintro ⟨hx, hy, hadj⟩; refine ⟨?_, hadj⟩
        rw [hKeq] at hx hy
        rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
        · exfalso; have := hS5_side _ hx1 _ hy1; simp at this
        · exact Or.inl ⟨hx1, hy2⟩
        · exact Or.inr ⟨hx2, hy1⟩
        · exfalso; have := hB_side _ hx2 _ hy2; simp at this
      · rintro ⟨⟨hx1, hy2⟩ | ⟨hx2, hy1⟩, hadj⟩
        · exact ⟨hKeq ▸ Finset.mem_union_left _ hx1, hKeq ▸ Finset.mem_union_right _ hy2, hadj⟩
        · exact ⟨hKeq ▸ Finset.mem_union_right _ hx2, hKeq ▸ Finset.mem_union_left _ hy1, hadj⟩
    have hsum_deg : ∑ y ∈ B, (S5.filter (R.Adj y)).card = (B.biUnion fun y => (S5.filter (R.Adj y)).map ⟨fun x => (x, y), fun _ _ h => (Prod.mk.inj h).1⟩).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun y _ => by rw [Finset.card_map]
      · intro y1 _ y2 _ hne; show Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hp2 with ⟨_, _, h2⟩
        exact hne (Prod.mk.inj h2).2.symm
    rw [hsum_deg]; unfold bipEdgesIn
    refine Finset.card_bij (fun p _ => if Sum.inl p.1 ∈ S5 then (Sum.inl p.1, Sum.inr p.2) else (Sum.inr p.2, Sum.inl p.1)) ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_filter] at hp
      have hp' := (hpart p.1 p.2).mp hp.2
      rcases hp'.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos h1]; exact Finset.mem_biUnion.mpr ⟨Sum.inr p.2, h2, Finset.mem_map.mpr ⟨Sum.inl p.1, Finset.mem_filter.mpr ⟨h1, hp'.2.symm⟩, rfl⟩⟩
      · have hns : Sum.inl p.1 ∉ S5 := Finset.disjoint_right.mp hdisj h1
        rw [if_neg hns]; exact Finset.mem_biUnion.mpr ⟨Sum.inl p.1, h1, Finset.mem_map.mpr ⟨Sum.inr p.2, Finset.mem_filter.mpr ⟨h2, hp'.2⟩, rfl⟩⟩
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_filter] at hp1 hp2
      have h1 := (hpart p1.1 p1.2).mp hp1.2; have h2 := (hpart p2.1 p2.2).mp hp2.2
      split_ifs at heq with ha hb
      · exact Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inr.inj (Prod.mk.inj heq).2)
      · exfalso; have := (Prod.mk.inj heq).1; cases this
      · exfalso; have := (Prod.mk.inj heq).1; cases this
      · exact Prod.ext (Sum.inl.inj (Prod.mk.inj heq).2) (Sum.inr.inj (Prod.mk.inj heq).1)
    · intro q hq; rcases Finset.mem_biUnion.mp hq with ⟨y, hyB, hqm⟩
      rcases Finset.mem_map.mp hqm with ⟨x, hxS, rfl⟩
      have hxS' := Finset.mem_filter.mp hxS
      have hopp := hSB_opp x hxS'.1 y hyB
      cases x with
      | inl i =>
        cases y with
        | inl j => simp at hopp
        | inr j =>
          refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpart i j).mpr ⟨Or.inl ⟨hxS'.1, hyB⟩, hxS'.2.symm⟩⟩, ?_⟩
          dsimp only; rw [if_pos hxS'.1]
          rfl
      | inr j =>
        cases y with
        | inl i =>
          refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpart i j).mpr ⟨Or.inr ⟨hyB, hxS'.1⟩, hxS'.2⟩⟩, ?_⟩
          dsimp only; rw [if_neg (Finset.disjoint_right.mp hdisj hyB)]
          rfl
        | inr i => simp at hopp
  have hB_k4 : ∀ y1 ∈ B, ∀ y2 ∈ B, y1 ≠ y2 → w y2 ≤ [3, 1, 0, 0].getD (w y1) 3 := fun y1 hy1 y2 hy2 hne => by
    have h1 := same_trade_of_table hw hsame [3, 1, 0, 0] s5 hne (hB_side y1 hy1 y2 hy2) (by have := hw y1; simp; omega) 1 (le_refl _) (le_refl _) (by omega)
      (paths_len8_5_big_613 S5 B hdisj hS5 hB13 hB16 hdegB y1 y2 hy1 hy2 hne)
    have hwy1 := hw y1; interval_cases h : w y1 <;> simp [h] at h1 ⊢ <;> omega
  have hsumK : ∑ v ∈ K, we v = (∑ x ∈ S5, we x) + ∑ y ∈ B, we y := by
    rw [hKeq, Finset.sum_union hdisj]
  by_cases hBhi : ∃ y0 ∈ B, 2 ≤ w y0
  · rcases hBhi with ⟨y0, hy0B, hy0w⟩
    have hB_rest : ∀ y ∈ B.erase y0, we y ≤ 1000 := fun y hy => by
      have hne := (Finset.mem_erase.mp hy).1; have hyB := (Finset.mem_erase.mp hy).2
      have hk := hB_k4 y0 hy0B y hyB hne.symm
      have hw0 := hw y0; have : w y = 0 := by interval_cases w y0 <;> simp at hk <;> omega
      have hwy := hwe y (hKeq ▸ Finset.mem_union_right _ hyB); rw [this] at hwy; simp at hwy; omega
    have hsumB : ∑ y ∈ B, we y ≤ 1000 * B.card + 3000 := by
      have h1 : ∑ y ∈ B, we y = we y0 + ∑ y ∈ B.erase y0, we y := (Finset.add_sum_erase B we hy0B).symm
      have h2 : ∑ y ∈ B.erase y0, we y ≤ ∑ _y ∈ B.erase y0, 1000 := Finset.sum_le_sum hB_rest
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hy0B] at h2
      have := hwe_le4 y0 (hKeq ▸ Finset.mem_union_right _ hy0B); omega
    have hS5_adj : ∀ x ∈ S5.filter (R.Adj y0), we x ≤ 2000 := fun x hx => by
      have hx' := Finset.mem_filter.mp hx
      have ho := hoj y0 (hKeq ▸ Finset.mem_union_right _ hy0B) x (hKeq ▸ Finset.mem_union_left _ hx'.1) hx'.2
      have hw0 := hw y0; have hwx1 : w x ≤ 1 := by interval_cases w y0 <;> simp at ho <;> omega
      have hwx := hwe x (hKeq ▸ Finset.mem_union_left _ hx'.1)
      split_ifs at hwx <;> omega
    have hsumS5 : ∑ x ∈ S5, we x ≤ 12000 := by
      let N := S5.filter (R.Adj y0)
      have hNsub : N ⊆ S5 := Finset.filter_subset _ _
      have hN4 : 4 ≤ N.card := hdegB y0 hy0B
      have hN5 : N.card ≤ 5 := (Finset.card_le_card hNsub).trans hS5.le
      have h1 : ∑ x ∈ S5, we x = (∑ x ∈ N, we x) + ∑ x ∈ S5 \ N, we x := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hNsub]
      have h2 : ∑ x ∈ N, we x ≤ N.card * 2000 := by
        calc ∑ x ∈ N, we x ≤ ∑ _x ∈ N, 2000 := Finset.sum_le_sum hS5_adj
          _ = N.card * 2000 := by simp
      have h3 : ∑ x ∈ S5 \ N, we x ≤ (S5 \ N).card * 4000 :=
        (Finset.sum_le_sum fun x hx => hwe_le4 x (hKeq ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1)).trans (by simp)
      have hsd : (S5 \ N).card + N.card = 5 := by rw [Finset.card_sdiff_add_card_eq_card hNsub, hS5]
      omega
    have he_le : bipEdgesIn R K ≤ 5 * B.card := by
      rw [he_eq]; calc ∑ y ∈ B, (S5.filter (R.Adj y)).card ≤ ∑ _y ∈ B, 5 := Finset.sum_le_sum fun y _ => (Finset.card_le_card (Finset.filter_subset _ _)).trans hS5.le
        _ = 5 * B.card := by simp [mul_comm]
    omega
  · -- All y in B have w y <= 1!
    push_neg at hBhi
    have hB_le2 : ∀ y ∈ B, we y ≤ 2000 := fun y hy => by
      have h1 := hBhi y hy; have h2 := hwe y (hKeq ▸ Finset.mem_union_right _ hy)
      split_ifs at h2 <;> omega
    let Bfull := B.filter fun y => (S5.filter (R.Adj y)).card = 5
    have hBf_sub : Bfull ⊆ B := Finset.filter_subset _ _
    have hB_deg_le5 : ∀ y ∈ B, (S5.filter (R.Adj y)).card ≤ 5 := fun y _ => (Finset.card_le_card (Finset.filter_subset _ _)).trans hS5.le
    by_cases hBf6 : Bfull.card ≤ 5
    · have he_le : bipEdgesIn R K ≤ 4 * B.card + 5 := by
        rw [he_eq]
        have h1 : ∑ y ∈ B, (S5.filter (R.Adj y)).card = (∑ y ∈ Bfull, (S5.filter (R.Adj y)).card) + ∑ y ∈ B \ Bfull, (S5.filter (R.Adj y)).card := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBf_sub]
        have h2 : ∑ y ∈ Bfull, (S5.filter (R.Adj y)).card ≤ Bfull.card * 5 := (Finset.sum_le_sum fun y hy => hB_deg_le5 y (hBf_sub hy)).trans (by simp)
        have h3 : ∑ y ∈ B \ Bfull, (S5.filter (R.Adj y)).card ≤ (B \ Bfull).card * 4 := by
          calc ∑ y ∈ B \ Bfull, (S5.filter (R.Adj y)).card ≤ ∑ _y ∈ B \ Bfull, 4 := Finset.sum_le_sum fun y hy => by
                have hy' := Finset.mem_sdiff.mp hy
                have hne5 : (S5.filter (R.Adj y)).card ≠ 5 := fun h => hy'.2 (Finset.mem_filter.mpr ⟨hy'.1, h⟩)
                have := hB_deg_le5 y hy'.1; omega
            _ = (B \ Bfull).card * 4 := by simp
        have hsd := Finset.card_sdiff_add_card_eq_card hBf_sub; omega
      have hsumB : ∑ y ∈ B, we y ≤ 2000 * B.card := (Finset.sum_le_sum hB_le2).trans (by simp [mul_comm])
      have hsumS5 : ∑ x ∈ S5, we x ≤ 20000 := (Finset.sum_le_sum fun x hx => hwe_le4 x (hKeq ▸ Finset.mem_union_left _ hx)).trans (by simp [hS5])
      omega
    · -- Bfull.card >= 6: K_{5, Bfull} gives zh[5] = [3, 0, 0, 0] on Bfull AND st_613_k4 = [3, 1, 0, 0] on S5!
      have hadj_full : ∀ x ∈ S5, ∀ y ∈ Bfull, R.Adj x y := fun x hx y hy => by
        have hy' := Finset.mem_filter.mp hy
        have heq : S5.filter (R.Adj y) = S5 := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hy'.2, hS5])
        have hx' : x ∈ S5.filter (R.Adj y) := heq.symm ▸ hx
        exact (Finset.mem_filter.mp hx').2.symm
      have hBf_k5 : ∀ y1 ∈ Bfull, ∀ y2 ∈ Bfull, y1 ≠ y2 → w y2 ≤ [3, 0, 0, 0].getD (w y1) 0 := fun y1 hy1 y2 hy2 hne =>
        same_trade_of_table hw hsame [3, 0, 0, 0] s6 hne (hB_side y1 (hBf_sub hy1) y2 (hBf_sub hy2)) (by have := hw y1; simp; omega) 1 (le_refl _) (le_refl _) (by omega) fun j hj => by
          obtain ⟨P, hP, hPl, _⟩ := complete_bip_paths_613 S5 Bfull (Disjoint.mono_right hBf_sub hdisj) hadj_full (j + 1) (by omega) (by omega) (by omega) y1 hy1 y2 hy2 hne
          exact ⟨P, hP, by omega⟩
      have hS5_k4 : ∀ x1 ∈ S5, ∀ x2 ∈ S5, x1 ≠ x2 → w x2 ≤ [3, 1, 0, 0].getD (w x1) 0 := fun x1 hx1 x2 hx2 hne =>
        same_trade_of_table hw hsame [3, 1, 0, 0] s5 hne (hS5_side x1 hx1 x2 hx2) (by have := hw x1; simp; omega) 1 (le_refl _) (le_refl _) (by omega) fun j hj => by
          obtain ⟨P, hP, hPl, _⟩ := complete_bip_paths_613 Bfull S5 (Disjoint.mono_right hBf_sub hdisj).symm (fun y hy x hx => (hadj_full x hx y hy).symm) (j + 1) (by omega) (by omega) (by omega) x1 hx1 x2 hx2 hne
          exact ⟨P, hP, by omega⟩
      have hsumS5 : ∑ x ∈ S5, we x ≤ 10000 := by
        by_cases hShi : ∃ x0 ∈ S5, 2 ≤ w x0
        · rcases hShi with ⟨x0, hx0, hx0w⟩
          have h1 : ∑ x ∈ S5, we x = we x0 + ∑ x ∈ S5.erase x0, we x := (Finset.add_sum_erase S5 we hx0).symm
          have h2 : ∑ x ∈ S5.erase x0, we x ≤ (S5.erase x0).card * 1000 := by
            calc ∑ x ∈ S5.erase x0, we x ≤ ∑ _x ∈ S5.erase x0, 1000 := Finset.sum_le_sum fun x hx => by
                  have hk := hS5_k4 x0 hx0 x (Finset.mem_of_mem_erase hx) (Finset.mem_erase.mp hx).1.symm
                  have hw0 := hw x0; have : w x = 0 := by interval_cases w x0 <;> simp at hk <;> omega
                  have hwx := hwe x (hKeq ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase hx)); split_ifs at hwx <;> omega
              _ = (S5.erase x0).card * 1000 := by simp
          have := hwe_le4 x0 (hKeq ▸ Finset.mem_union_left _ hx0); rw [Finset.card_erase_of_mem hx0, hS5] at h2; omega
        · push_neg at hShi
          calc ∑ x ∈ S5, we x ≤ ∑ _x ∈ S5, 2000 := Finset.sum_le_sum fun x hx => by
                have h1 := hShi x hx; have h2 := hwe x (hKeq ▸ Finset.mem_union_left _ hx)
                split_ifs at h2 <;> omega
            _ = 10000 := by simp [hS5]
      have hsum_Bf : ∑ y ∈ Bfull, we y ≤ Bfull.card * 1000 + 1000 := by
        by_cases hB1 : ∃ y0 ∈ Bfull, 1 ≤ w y0
        · rcases hB1 with ⟨y0, hy0, hy0w⟩
          have h1 : ∑ y ∈ Bfull, we y = we y0 + ∑ y ∈ Bfull.erase y0, we y := (Finset.add_sum_erase Bfull we hy0).symm
          have h2 : ∑ y ∈ Bfull.erase y0, we y ≤ (Bfull.erase y0).card * 1000 := by
            calc ∑ y ∈ Bfull.erase y0, we y ≤ ∑ _y ∈ Bfull.erase y0, 1000 := Finset.sum_le_sum fun y hy => by
                  have hk := hBf_k5 y0 hy0 y (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1.symm
                  have hw0 := hBhi y0 (hBf_sub hy0); have : w y0 = 1 := by omega
                  rw [this] at hk; simp at hk
                  have hwy := hwe y (hKeq ▸ Finset.mem_union_right _ (hBf_sub (Finset.mem_of_mem_erase hy))); split_ifs at hwy <;> omega
              _ = (Bfull.erase y0).card * 1000 := by simp
          have := hB_le2 y0 (hBf_sub hy0); rw [Finset.card_erase_of_mem hy0] at h2; omega
        · push_neg at hB1
          calc ∑ y ∈ Bfull, we y ≤ ∑ _y ∈ Bfull, 1000 := Finset.sum_le_sum fun y hy => by
                have h1 : w y = 0 := by have := hB1 y hy; omega
                have h2 := hwe y (hKeq ▸ Finset.mem_union_right _ (hBf_sub hy)); split_ifs at h2 <;> omega
            _ ≤ Bfull.card * 1000 + 1000 := by simp
      have htot_B : 2000 * bipEdgesIn R K + ∑ y ∈ B, we y ≤ 11000 * B.card + 1000 := by
        rw [he_eq]
        have h1 : ∑ y ∈ B, (S5.filter (R.Adj y)).card = (∑ y ∈ Bfull, (S5.filter (R.Adj y)).card) + ∑ y ∈ B \ Bfull, (S5.filter (R.Adj y)).card := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBf_sub]
        have h2 : ∑ y ∈ B, we y = (∑ y ∈ Bfull, we y) + ∑ y ∈ B \ Bfull, we y := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBf_sub]
        have h3 : ∑ y ∈ Bfull, (S5.filter (R.Adj y)).card ≤ Bfull.card * 5 := (Finset.sum_le_sum fun y hy => hB_deg_le5 y (hBf_sub hy)).trans (by simp)
        have h4 : ∑ y ∈ B \ Bfull, (S5.filter (R.Adj y)).card ≤ (B \ Bfull).card * 4 := by
          calc ∑ y ∈ B \ Bfull, (S5.filter (R.Adj y)).card ≤ ∑ _y ∈ B \ Bfull, 4 := Finset.sum_le_sum fun y hy => by
                have hy' := Finset.mem_sdiff.mp hy
                have hne5 : (S5.filter (R.Adj y)).card ≠ 5 := fun h => hy'.2 (Finset.mem_filter.mpr ⟨hy'.1, h⟩)
                have := hB_deg_le5 y hy'.1; omega
            _ = (B \ Bfull).card * 4 := by simp
        have h5 : ∑ y ∈ B \ Bfull, we y ≤ (B \ Bfull).card * 2000 := (Finset.sum_le_sum fun y hy => hB_le2 y (Finset.mem_sdiff.mp hy).1).trans (by simp)
        have hsd := Finset.card_sdiff_add_card_eq_card hBf_sub; omega
      omega
lemma close_box_6_1_3 (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ) (htz : TradeoffAndZipperEngines) (htp : Top1PeelAndKonig)
    {R : SimpleGraph (Fin 16 ⊕ Fin 15)} {w : Fin 16 ⊕ Fin 15 → ℕ} {eC : ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 6 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 3) (heC : eC ≤ 19) (hsum : 506 ≤ 3 * (eC + bipEdgesIn R Finset.univ + ∑ v, w v))
    (hedgeCK : ∀ x y, R.Adj x y → (edgeCKVal 6 (w x) (w y) = 0 → False) ∧ eC ≤ edgeCKVal 6 (w x) (w y))
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 7 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 7 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (7 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 7 1 forb (w x))
    (hopp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 7 → forb r = true → ∃ h : ℕ, 6 ≤ h ∧ h < 7 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (7 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 7 1 forb (w x) ∧ w x ≤ exactMaxT 7 1 (fun r => forb ((7 - r) % 7)) (w y)) : False := by
  by_cases heC16 : eC ≤ 16
  · -- Branch 1: eC <= 16 -> T0 = 153, F14-Exact p = 5 -> j1_cherry_613 (D=3000, ds=1000, k_deg=3, nbr_cap=1) -> b613_b1 (delta=4=voss6)!
    obtain ⟨S, hS2, hStot, hSdeg⟩ := htp.2.1 16 15 3 5 153 (by omega) R hRb w hw (by omega) (by omega)
    have hS31 : S.card ≤ 31 := (Finset.card_le_univ _).trans (by simp)
    have hnbr1 : ∀ x ∈ S, w x = 3 → ∀ y ∈ S, R.Adj x y → w y ≤ 1 := fun x _ hx y _ hxy => by
      have hck := (hedgeCK x y hxy).1
      have hwy := hw y; rw [hx] at hck
      interval_cases h : w y <;> simp [edgeCKVal, h] at hck <;> omega
    obtain ⟨we, hwe_sum, hwe_pt⟩ := j1_cherry_613 hw hsame hRb S 3000 1000 3 1
      (fun v hv hv3 => by have := hSdeg v hv; omega) hnbr1 (by omega) (by omega)
    let u : Fin 16 ⊕ Fin 15 → ℕ := fun v => 15413 - we v
    have hu_min : ∀ v ∈ S, 9413 ≤ u v := fun v hv => by
      dsimp only [u]; have h1 := hwe_pt v hv; have h2 := hw v; split_ifs at h1 <;> omega
    have hSphi : phi2 S u < 3000 * bipEdgesIn R S :=
      phi2_on_S_lt (M_eff := 6000) hS2 (fun v hv => by have := hu_min v hv; dsimp only [u] at this; omega) (by omega) (by omega)
    have hS3 : 3 ≤ S.card := by
      by_contra hlt
      obtain ⟨_, _, _, _, _, hSc, hSe, _, _, _⟩ := extract_bip_sub R hRb S
      have hEb : bipEdgesIn R S ≤ (Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ S).card * (Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ S).card := by
        rw [hSe]; exact (Finset.card_le_univ _).trans (by simp)
      have hwb : (∑ v ∈ S, w v) ≤ S.card * 3 := (Finset.sum_le_sum fun v _ => hw v).trans (by simp)
      have hab : (Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ S).card * (Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ S).card ≤ 1 := by
        have ha : (Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ S).card ≤ 2 := by omega
        have hb : (Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ S).card ≤ 2 := by omega
        interval_cases (Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ S).card <;> interval_cases (Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ S).card <;> omega
      omega
    obtain ⟨K, hKsub, hK4, hKc, hK2c, _, hKphi, hKdeg⟩ :=
      top2_subcore_on_K ht2 hRb (D := 3000) (u_min := 9413) (by omega) (by omega) S hS3 u hu_min hSphi
    have hdeg4 : ∀ v ∈ K, 4 ≤ (K.filter (R.Adj v)).card := fun v hv => by have := hKdeg v hv; omega
    by_cases hs : min (Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ K).card < 6
    · exact close_case1_top2_box_m (m := 6) (aCap := 16) (d := 1) (delta := 4) (W0 := 3) (D := 3000) (c_num := 15413) (u_min := 9413) (req_max := 0)
        hghlm htz hRb hw hsame hopp hK4 hKc hK2c (by omega) (by omega) (by omega) hdeg4
        (fun v hv => hu_min v (hKsub hv)) hKphi
        [1000, 4000, 6000, 6000] 0 [1000, 4000, 6000, 6000] 0 (fun _ => 0) (fun _ => 0) (by decide) (by decide)
        (fun v hv => by dsimp only [u]; have h1 := hwe_pt v (hKsub hv); have h2 := hw v; interval_cases h : w v <;> simp [h] at h1 ⊢ <;> omega) (by simp)
        (fun v hv => by dsimp only [u]; have h1 := hwe_pt v (hKsub hv); have h2 := hw v; interval_cases h : w v <;> simp [h] at h1 ⊢ <;> omega) (by simp)
        (Or.inl rfl) [3, 3, 3, 3] (by decide) (fun x _ y _ _ => by have := hw x; have := hw y; interval_cases w x <;> simp <;> omega)
        hs stA_6_1_3_4 stY_6_1_3_4 oa_6_1_3_4 ojRaw_6_1_3_4 zhTbls_6_1_3 st2cA_6_1_3 st2cY_6_1_3
        ok_zh_len_6_1_3 ok_zh_chk_6_1_3 ok_st2c_len_6_1_3 ok_st2c_chk_6_1_3 ok_dwd_6_1_3_4 (fun s big h1 h2 h3 h4 _ _ => ok_stage_b613_b1 s big h1 h2 h3 h4)
    · exact close_case2_voss6 hjvz hRb hRf hKc hK2c hdeg4 (by omega)
  · -- Branch 2: 17 <= eC <= 19 -> T0 = 150, F14-Exact p = 4 -> j1_cherry_613 (D=2000, ds=1000, k_deg=2, nbr_cap=0) -> b613_b2b + close_b613_5_big!
    obtain ⟨S, hS2, hStot, hSdeg⟩ := htp.2.1 16 15 3 4 150 (by omega) R hRb w hw (by omega) (by omega)
    have hS31 : S.card ≤ 31 := (Finset.card_le_univ _).trans (by simp)
    have hnbr0 : ∀ x ∈ S, w x = 3 → ∀ y ∈ S, R.Adj x y → w y ≤ 0 := fun x _ hx y _ hxy => by
      have hck := hedgeCK x y hxy; have hwy := hw y; rw [hx] at hck
      interval_cases h : w y <;> simp [edgeCKVal, h] at hck <;> omega
    obtain ⟨we, hwe_sum, hwe_pt⟩ := j1_cherry_613 hw hsame hRb S 2000 1000 2 0
      (fun v hv hv3 => by have := hSdeg v hv; omega) hnbr0 (by omega) (by omega)
    let u : Fin 16 ⊕ Fin 15 → ℕ := fun v => 10068 - we v
    have hu_min : ∀ v ∈ S, 6068 ≤ u v := fun v hv => by
      dsimp only [u]; have h1 := hwe_pt v hv; have h2 := hw v; split_ifs at h1 <;> omega
    have hSphi : phi2 S u < 2000 * bipEdgesIn R S :=
      phi2_on_S_lt (M_eff := 4000) hS2 (fun v hv => by have := hu_min v hv; dsimp only [u] at this; omega) (by omega) (by omega)
    have hS3 : 3 ≤ S.card := by
      by_contra hlt
      obtain ⟨_, _, _, _, _, hSc, hSe, _, _, _⟩ := extract_bip_sub R hRb S
      have hEb : bipEdgesIn R S ≤ (Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ S).card * (Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ S).card := by
        rw [hSe]; exact (Finset.card_le_univ _).trans (by simp)
      have hwb : (∑ v ∈ S, w v) ≤ S.card * 3 := (Finset.sum_le_sum fun v _ => hw v).trans (by simp)
      have hab : (Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ S).card * (Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ S).card ≤ 1 := by
        have ha : (Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ S).card ≤ 2 := by omega
        have hb : (Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ S).card ≤ 2 := by omega
        interval_cases (Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ S).card <;> interval_cases (Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ S).card <;> omega
      omega
    obtain ⟨K, hKsub, hK4, hKc, hK2c, _, hKphi, hKdeg⟩ :=
      top2_subcore_on_K ht2 hRb (D := 2000) (u_min := 6068) (by omega) (by omega) S hS3 u hu_min hSphi
    have hdeg4 : ∀ v ∈ K, 4 ≤ (K.filter (R.Adj v)).card := fun v hv => by have := hKdeg v hv; omega
    by_cases hs : min (Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ K).card < 6
    · set KA := Finset.univ.filter fun x : Fin 16 => Sum.inl x ∈ K
      set KY := Finset.univ.filter fun y : Fin 15 => Sum.inr y ∈ K
      by_cases hskip : min KA.card KY.card = 5 ∧ 13 ≤ max KA.card KY.card
      · have hoj_raw : ∀ x ∈ K, ∀ y ∈ K, R.Adj x y → w y ≤ [3, 2, 1, 0].getD (w x) 3 := by
          intro x hx y hy hxy
          obtain ⟨l0, hl0, hl0_hi, hpaths⟩ := edge_bipghlm_l0_le6 hghlm hRb hRf hK4 hKc hK2c (by omega) hdeg4 hx hy hxy
          have h1 : w y ≤ ([3, 2, 1, 0]).getD (w x) 0 := by
            rcases hRb x y hxy with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
            · exact (opp_trade_of_table hw hopp [3, 2, 1, 0] o3 hxl hyr (by have := hw x; simp; omega) (by have := hw y; simp; omega) (fun _ => hxy) l0 hl0 (by omega) (by omega) hpaths).1
            · exact (opp_trade_of_table hw hopp [3, 2, 1, 0] o3 hyl hxr (by have := hw y; simp; omega) (by have := hw x; simp; omega) (fun _ => hxy.symm) l0 hl0 (by omega) (by omega) fun j hj => by
                obtain ⟨P, hPp, hPl⟩ := hpaths j hj; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩).2
          have hwx := hw x; interval_cases h : w x <;> simp [h] at h1 ⊢ <;> omega
        let KL := K.filter fun v => v.isLeft
        let KR := K.filter fun v => v.isRight
        have hKL_card : KL.card = KA.card := by
          refine Finset.card_bij (fun v _ => match v with | Sum.inl x => x | Sum.inr _ => ⟨0, by omega⟩) ?_ ?_ ?_
          · intro v hv; cases v with | inl x => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩ | inr y => simp [KL] at hv
          · intro v1 hv1 v2 hv2 heq; cases v1 <;> cases v2 <;> simp [KL] at hv1 hv2 heq <;> subst heq <;> rfl
          · intro x hx; exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩, rfl⟩
        have hKR_card : KR.card = KY.card := by
          refine Finset.card_bij (fun v _ => match v with | Sum.inr y => y | Sum.inl _ => ⟨0, by omega⟩) ?_ ?_ ?_
          · intro v hv; cases v with | inr y => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩ | inl x => simp [KR] at hv
          · intro v1 hv1 v2 hv2 heq; cases v1 <;> cases v2 <;> simp [KR] at hv1 hv2 heq <;> subst heq <;> rfl
          · intro y hy; exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩, rfl⟩
        have hK_union : K = KL ∪ KR := by ext v; cases v <;> simp [KL, KR]
        have hLR_disj : Disjoint KL KR := Finset.disjoint_left.mpr fun v h1 h2 => by cases v <;> simp [KL, KR] at h1 h2
        have hKA16 : KA.card ≤ 16 := (Finset.card_le_univ _).trans (by simp)
        have hKY15 : KY.card ≤ 15 := (Finset.card_le_univ _).trans (by simp)
        by_cases hA5 : KA.card = 5
        · exact close_b613_5_big hRb hw hsame K KL KR hK_union hLR_disj
            (fun x hx x' hx' => by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hx').2])
            (fun y hy y' hy' => by cases y <;> cases y' <;> simp [KR] at hy hy' ⊢)
            (fun x hx y hy => by cases x <;> cases y <;> simp [KL, KR] at hx hy ⊢)
            (by omega) (by omega) (by omega) hdeg4 (fun v hv => by have h := hwe_pt v (hKsub hv); have := hw v; interval_cases h' : w v <;> simp [h'] at h ⊢ <;> omega) hoj_raw hKphi
        · exact close_b613_5_big hRb hw hsame K KR KL (by rw [hK_union, Finset.union_comm]) hLR_disj.symm
            (fun y hy y' hy' => by cases y <;> cases y' <;> simp [KR] at hy hy' ⊢)
            (fun x hx x' hx' => by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hx').2])
            (fun y hy x hx => by cases y <;> cases x <;> simp [KL, KR] at hy hx ⊢)
            (by omega) (by omega) (by omega) hdeg4 (fun v hv => by have h := hwe_pt v (hKsub hv); have := hw v; interval_cases h' : w v <;> simp [h'] at h ⊢ <;> omega) hoj_raw hKphi
      · exact close_case1_top2_box_m (m := 6) (aCap := 16) (d := 1) (delta := 4) (W0 := 3) (D := 2000) (c_num := 10068) (u_min := 6068) (req_max := 0)
          hghlm htz hRb hw hsame hopp hK4 hKc hK2c (by omega) (by omega) (by omega) hdeg4
          (fun v hv => hu_min v (hKsub hv)) hKphi
          [1000, 2000, 4000, 4000] 0 [1000, 2000, 4000, 4000] 0 (fun _ => 0) (fun _ => 0) (by decide) (by decide)
          (fun v hv => by dsimp only [u]; have h1 := hwe_pt v (hKsub hv); have h2 := hw v; interval_cases h : w v <;> simp [h] at h1 ⊢ <;> omega) (by simp)
          (fun v hv => by dsimp only [u]; have h1 := hwe_pt v (hKsub hv); have h2 := hw v; interval_cases h : w v <;> simp [h] at h1 ⊢ <;> omega) (by simp)
          (Or.inl rfl) [3, 3, 3, 3] (by decide) (fun x _ y _ _ => by have := hw x; have := hw y; interval_cases w x <;> simp <;> omega)
          hs stA_6_1_3_4 stY_6_1_3_4 oa_6_1_3_4 ojRaw_6_1_3_4 zhTbls_6_1_3 st2cA_6_1_3 st2cY_6_1_3
          ok_zh_len_6_1_3 ok_zh_chk_6_1_3 ok_st2c_len_6_1_3 ok_st2c_chk_6_1_3 ok_dwd_6_1_3_4
          (fun s big hs_lo hs_hi hbig_lo hbig_hi hs_eq hbig_eq => by
            have hne : ¬ (s = 5 ∧ 13 ≤ big) := fun h => hskip (by dsimp only [KA, KY]; omega)
            exact ok_stage_b613_b2b s big hs_lo hs_hi hbig_lo hbig_hi hne)
    · exact close_case2_voss6 hjvz hRb hRf hKc hK2c hdeg4 (by omega)
private lemma close_R1_5_6 (ht2 : Top2CoreEngine) (_hfe : FiniteEngines) (hghlm : BipGHLM) (hjvz : JacksonVZ)
    (htz : TradeoffAndZipperEngines) (hm5 : LemmaM5_3) (htp : Top1PeelAndKonig) (_htm : TradeoffsAndTwoCycleMicro)
    (m : ℕ) (hm5' : 5 ≤ m) (hm6' : m ≤ 6) (hR1 : R1Micro m) : False := by
  rcases hR1 with ⟨d, hd1, hd7, W0, hW0, R, w, eC, hRb, hRf, hw, heC, hsum, hedgeCK, hcrossCK, hsame, hopp⟩
  have hW0_fast : W0 ≤ exactDmaxFast56 m d := hW0.trans (exactDmax_le_fast56 m d hm5' hm6' hd1 hd7)
  by_cases hsurv : survR1_56.contains (m, d, W0)
  · simp [survR1_56] at hsurv
    rcases hsurv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact close_box_5_1_2 hghlm hm5 htp hRb hRf hw (heC.trans (by decide)) hsum (hedgeCK rfl (by omega)) hsame hopp
    · exact close_m5_1shot (d := 2) (eC_max := 17) (T0 := 97) (c1 := 44285) (u1 := 24285)
        ht2 hghlm htz hm5 hRb hRf hw (heC.trans (by decide)) hsum hsame hopp (by omega) (by omega) (by omega) rfl (by omega) (by omega) (by omega)
        s2 ojOv_b522 (by decide) (fun a ha => by interval_cases a <;> decide)
        stA_5_2_2_3 stY_5_2_2_3 oa_5_2_2_3 ojRaw_5_2_2_3 zhTbls_5_2_2 st2cA_5_2_2 st2cY_5_2_2
        ok_zh_len_5_2_2 ok_zh_chk_5_2_2 ok_st2c_len_5_2_2 ok_st2c_chk_5_2_2 ok_dwd_5_2_2_3 ok_stage_b522
    · exact close_m5_1shot (d := 3) (eC_max := 16) (T0 := 98) (c1 := 49473) (u1 := 29473)
        ht2 hghlm htz hm5 hRb hRf hw (heC.trans (by decide)) hsum hsame hopp (by omega) (by omega) (by omega) rfl (by omega) (by omega) (by omega)
        s3 ojOv_b532 (by decide) (fun a ha => by interval_cases a <;> decide)
        stA_5_3_2_3 stY_5_3_2_3 oa_5_3_2_3 ojRaw_5_3_2_3 zhTbls_5_3_2 st2cA_5_3_2 st2cY_5_3_2
        ok_zh_len_5_3_2 ok_zh_chk_5_3_2 ok_st2c_len_5_3_2 ok_st2c_chk_5_3_2 ok_dwd_5_3_2_3 ok_stage_b532
    · exact close_box_6_1_2 ht2 hghlm hjvz htz hRb hRf hw (heC.trans (by decide)) hsum (hcrossCK rfl (by omega)) hsame hopp
    · exact close_box_6_1_3 ht2 hghlm hjvz htz htp hRb hRf hw (heC.trans (by decide)) hsum (hedgeCK rfl (by omega)) hsame hopp
    · exact close_box_6_2_2 ht2 hghlm hjvz htz hRb hRf hw (heC.trans (by decide)) hsum hsame hopp
  · -- Crude Jackson bound kills all non-surviving (m, d, W0)!
    have hchk := ok_nonSurvR1_56
    unfold checkNonSurvR1_56 at hchk
    have hm_mem : m ∈ ([5, 6] : List ℕ) := by interval_cases m <;> simp
    have h1 := List.all_eq_true.mp hchk m hm_mem
    have hd_mem : d - 1 ∈ List.range 7 := List.mem_range.mpr (by omega)
    have h2 := List.all_eq_true.mp h1 (d - 1) hd_mem
    have hd_eq : d - 1 + 1 = d := by omega
    rw [hd_eq] at h2
    have hW_mem : W0 ∈ List.range (exactDmaxFast56 m d + 1) := List.mem_range.mpr (by omega)
    have h3 := List.all_eq_true.mp h2 W0 hW_mem
    simp only [hsurv, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h3
    have heR : bipEdgesIn R Finset.univ ≤ jacksonBound m (3 * m - 1 - d) (3 * m - 2 - d) := by
      have hjb := hjvz.1 m (3 * m - 1 - d) (3 * m - 2 - d) (by omega) R hRb hRf
      rw [bipEdgesIn_univ_eq]; exact hjb
    have hsw : ∑ v : Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d), w v ≤ ((3 * m - 1 - d) + (3 * m - 2 - d)) * W0 := by
      calc ∑ v, w v ≤ ∑ _v : Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d), W0 := Finset.sum_le_sum fun v _ => hw v
        _ = ((3 * m - 1 - d) + (3 * m - 2 - d)) * W0 := by simp [Fintype.card_sum]
    omega
end Erdos556EvenH4R1H3R1H3
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 :=
  Erdos556EvenH4R1H3R1H3.close_R1_5_6
