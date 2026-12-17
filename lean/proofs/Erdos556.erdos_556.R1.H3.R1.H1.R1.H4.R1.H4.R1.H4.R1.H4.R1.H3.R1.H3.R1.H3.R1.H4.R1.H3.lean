import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1

namespace Erdos556EvenH4R1H3R1H4Split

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
  -- (1) Cyclic Gap-Partition Sumset Theorem (powering exact Gap-DP tradeoffs on `ZMod L`)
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
  -- (2) Theorem H3-4 Divisor-Kneser Window Cap (`kappaWin m d wa wb`)
  (∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
    let L := m + d
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      kappaWin m d S.card T.card ≤
        ((Finset.Icc 1 (m - 3)).filter (fun r => (r : ZMod L) ∈ D)).card) ∧
  -- (3) Unified Zipper-Hall & Dropped-Zipper-Hall Common-Neighbor Path Engine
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

private def Top1PeelAndKonig : Prop :=
  -- (1) Exact non-strict Top-1 Core (`F1-Exact`: `phi1 <= D * e` -> 2-connected core with strict `u_min < D * deg`)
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
  -- (2) Exact Integer-Floor Peeling (`F14-Exact`)
  (∀ (a b W0 p T0 : ℕ), 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ w : Fin a ⊕ Fin b → ℕ, (∀ v, w v ≤ W0) →
      T0 ≤ bipEdgesIn G Finset.univ + ∑ v : Fin a ⊕ Fin b, w v →
      (a + b - 2) * p + min p (1 + W0) + W0 < T0 →
      ∃ S : Finset (Fin a ⊕ Fin b), 2 ≤ S.card ∧
        T0 ≤ bipEdgesIn G S + (∑ v ∈ S, w v) + p * (a + b - S.card) ∧
        ∀ v ∈ S, p + 1 ≤ (S.filter (G.Adj v)).card + w v) ∧
  -- (3) Bipartite Konig Matching / Vertex-Cover Theorem
  (∀ (a b : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)),
    (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    ∃ (CA : Finset (Fin a)) (CY : Finset (Fin b)) (M : Finset (Fin a × Fin b)),
      (∀ e ∈ M, G.Adj (Sum.inl e.1) (Sum.inr e.2)) ∧
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2) ∧
      (∀ x : Fin a, ∀ y : Fin b, G.Adj (Sum.inl x) (Sum.inr y) → x ∈ CA ∨ y ∈ CY) ∧
      CA.card + CY.card = M.card) ∧
  -- (4) Iterative Degree Peeling for Case-I layers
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

private def Close714Helpers : Prop :=
  (Top2CoreEngine → JacksonVZ →
  ∀ {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w : Fin 19 ⊕ Fin 18 → ℕ} {u1 : Fin 19 ⊕ Fin 18 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) →
    (∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 1, 0, 0, 0].getD (w x) 0) →
    (∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 0, 0, 0, 0].getD (w x) 0) →
    ∀ (cn ds4 ds3 bonus : ℕ) (no22 : Bool),
      ((cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ no22 = false) ∨
       (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ no22 = true) ∨
       (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ no22 = true)) →
      ∀ {K1 S24 N0 E4 : Finset (Fin 19 ⊕ Fin 18)},
        (no22 = true → ∀ u v, R.Adj u v → u ∈ K1 → v ∈ K1 → w u = 2 → w v = 2 → False) →
        S24 ⊆ K1 → N0 ⊆ K1 → Disjoint S24 N0 → Disjoint E4 K1 →
        ((S24.card ≤ 3 * E4.card ∧ bonus = 0) ∨
         (cn = 59217 ∧ ((N0.card = 4 ∧ 11 ≤ S24.card ∧ 2 ≤ E4.card ∧ bonus = (S24.card - 8) * 3275) ∨
                        (N0.card = 5 ∧ 16 ≤ S24.card ∧ 4 ≤ E4.card ∧ bonus = (S24.card - 12) * 3275) ∨
                        (N0.card = 6 ∧ S24.card = 19 ∧ 6 ≤ E4.card ∧ bonus = 6550)))) →
        (((∀ a ∈ S24, a.isLeft) ∧ (∀ y ∈ N0, y.isRight) ∧ (∀ x ∈ E4, x.isRight)) ∨
         ((∀ a ∈ S24, a.isRight) ∧ (∀ y ∈ N0, y.isLeft) ∧ (∀ x ∈ E4, x.isLeft))) →
        (∀ a ∈ S24, ∀ y ∈ K1, R.Adj a y → y ∈ N0) →
        (∀ v ∈ K1, 4 ≤ (K1.filter (R.Adj v)).card) →
        (∀ v ∈ K1, w v ≤ 2) → (∀ v ∈ S24, w v = 2) → (∀ y ∈ N0, w y = 0) →
        (∀ y ∈ N0, cn ≤ u1 y) → (S24.card * (cn - 20000 - ds4) + bonus ≤ ∑ v ∈ S24, u1 v) →
        (∀ v ∈ K1 \ S24, (w v = 0 → cn - ds4 ≤ u1 v) ∧ (w v = 1 → cn - 10000 - ds4 ≤ u1 v) ∧ (w v = 2 → cn - 20000 - ds3 ≤ u1 v)) →
        (∀ v ∈ K1 \ S24, (∃ z ∈ K1, R.Adj v z ∧ w z = 2) → (w v = 0 → cn ≤ u1 v) ∧ (w v = 1 → cn - 10000 ≤ u1 v)) →
        (∀ v ∈ K1, u1 v ≤ cn) →
        phi2 K1 u1 < 10000 * bipEdgesIn R K1 →
        (N0.card - 2) * (cn - 40001) < S24.card * (40001 - (cn - 20000 - ds4)) → False) ∧
  (∀ {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w u1 u2 : Fin 19 ⊕ Fin 18 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ x y z, R.Adj x y → R.Adj y z → x ≠ z → w x + w z ≤ 4) →
    (∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 1, 0, 0, 0].getD (w x) 0) →
    ∀ (cn ds4 ds3 B0 B1 : ℕ),
      ((cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ B0 = 67474 ∧ B1 = 0) ∨
       (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ B0 = 72560 ∧ B1 = 0) ∨
       (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ B0 = 106824 ∧ B1 = 34104)) →
      ∀ {K2 S5 B N4 E4 S34 S24 S2r : Finset (Fin 19 ⊕ Fin 18)},
        K2 = S5 ∪ B → Disjoint S5 B → S5.card = 5 → 13 ≤ B.card → B.card ≤ 19 →
        ((∀ a ∈ S5, a.isLeft) ∧ (∀ y ∈ B, y.isRight) ∨ (∀ a ∈ S5, a.isRight) ∧ (∀ y ∈ B, y.isLeft)) →
        (∀ y ∈ B, 5 ≤ (S5.filter (R.Adj y)).card) →
        (∀ u ∈ K2, ∀ v ∈ K2, R.Adj u v → w u = 4 → w v = 0) →
        (∀ y ∈ N4, ∃ x, R.Adj x y ∧ w x = 4) →
        (∀ v ∈ K2, (w v = 0 → (if v ∈ N4 then cn - ds4 else cn - ds3) ≤ u1 v) ∧
                   (w v = 1 → (if v ∈ N4 then cn - 10000 - ds4 else cn - 10000 - ds3) ≤ u1 v)) →
        (∀ v ∈ K2, 40001 ≤ u2 v) → (∀ v ∈ K2, u2 v ≤ u1 v) → (∀ v ∈ K2, u2 v ≤ cn) →
        ((∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v)) + (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v)) ≤ B0 + B1) →
        (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v) ≤ B1) →
        (cn = 59217 → (∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v)) + (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v)) ≤ 10000 * S34.card + 4451 * S24.card + 1176 * S2r.card) →
        (cn = 59217 → ∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v) ≤ 1176 * S2r.card) →
        (cn = 59217 → S24.card ≤ 3 * E4.card) →
        (cn = 59217 → (K2.filter fun v => w v ≤ 1).card + S34.card + S24.card + S2r.card + E4.card ≤ 37) →
        (cn = 59217 → 4 * S34.card + S34.card + S24.card + S2r.card + E4.card + (K2.filter fun v => w v = 1).card ≤ 37) →
        phi2 K2 u2 < 10000 * bipEdgesIn R K2 → False) ∧
  (∀ {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w u1 u2 : Fin 19 ⊕ Fin 18 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ x y z, R.Adj x y → R.Adj y z → x ≠ z → w x + w z ≤ 4) →
    (∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 1, 0, 0, 0].getD (w x) 0) →
    (∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4, 0, 0, 0, 0].getD (w x) 0) →
    ∀ (cn ds4 ds3 B0 B1 : ℕ),
      ((cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ B0 = 72560 ∧ B1 = 0) ∨
       (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ B0 = 106824 ∧ B1 = 34104) ∨
       (cn = 58378 ∧ ds4 = 5815 ∧ ds3 = 544 ∧ B0 = 69951 ∧ B1 = 0)) →
      ∀ {K2 S6 B N4 E4 S34 S24 S2r : Finset (Fin 19 ⊕ Fin 18)},
        K2 = S6 ∪ B → Disjoint S6 B → S6.card = 6 → 9 ≤ B.card → B.card ≤ 19 →
        ((∀ a ∈ S6, a.isLeft) ∧ (∀ y ∈ B, y.isRight) ∨ (∀ a ∈ S6, a.isRight) ∧ (∀ y ∈ B, y.isLeft)) →
        (∀ y ∈ B, 5 ≤ (S6.filter (R.Adj y)).card) →
        (∀ a ∈ S6, 5 ≤ (B.filter (R.Adj a)).card) →
        (∀ y ∈ N4, ∃ x, R.Adj x y ∧ w x = 4) →
        (∀ v ∈ K2, (w v = 0 → (if v ∈ N4 then cn - ds4 else cn - ds3) ≤ u1 v) ∧
                   (w v = 1 → (if cn = 58378 then cn - 10000 - ds3 else if v ∈ N4 then cn - 10000 - ds4 else cn - 10000 - ds3) ≤ u1 v)) →
        (∀ v ∈ K2, 40001 ≤ u2 v) → (∀ v ∈ K2, u2 v ≤ u1 v) → (∀ v ∈ K2, u2 v ≤ cn) →
        ((∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v)) + (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v)) ≤ B0 + B1) →
        (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v) ≤ B1) →
        (cn = 59217 → (∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v)) + (∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v)) ≤ 10000 * S34.card + 4451 * S24.card + 1176 * S2r.card) →
        (cn = 59217 → ∑ v ∈ K2.filter (fun v => w v = 1), (u1 v - u2 v) ≤ 1176 * S2r.card) →
        (cn = 59217 → (K2.filter fun v => w v ≤ 1).card + S34.card + S24.card + S2r.card + E4.card ≤ 37 ∧ S24.card ≤ 3 * E4.card ∧ S34.card ≤ 7) →
        (cn = 58378 → ∑ v ∈ K2.filter (fun v => w v = 0), (u1 v - u2 v) ≤ 9993 * S34.card + 1623 * S24.card) →
        (cn = 58378 → ((K2.filter fun v => w v = 0) ∩ N4).card ≤ 2 * (E4.card + S34.card) ∧ 5 * S34.card + 3 * E4.card ≤ 37 ∧ (K2.filter fun v => w v = 0).card + E4.card + S34.card + S24.card ≤ 37) →
        (cn = 58378 → ∀ u ∈ K2, ∀ v ∈ K2, R.Adj u v → 2 ≤ w u → 2 ≤ w v → False) →
        phi2 K2 u2 < 10000 * bipEdgesIn R K2 → False)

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
private lemma cycle_of_path_and_adj {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (k : ℕ) (hk : 2 ≤ k)
    (P : G.Walk x y) (hP : P.IsPath) (hlen : P.length = 2 * k - 1) :
    cycleGraph (2 * k) ⊑ G := by
  haveI : NeZero (2 * k) := ⟨by omega⟩
  have hsup_len : P.support.length = 2 * k := by rw [Walk.length_support, hlen]; omega
  let f : Fin (2 * k) → V := fun i => P.getVert i.val
  have hfinj : Function.Injective f := by
    intro i j hij
    have hnd := hP.support_nodup
    have h1 : P.support[i.val]'(by omega) = P.support[j.val]'(by omega) := by
      rw [← Walk.getVert_eq_support_getElem P (by omega : i.val ≤ P.length),
          ← Walk.getVert_eq_support_getElem P (by omega : j.val ≤ P.length)]
      exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  have hf0 : f ⟨0,by omega⟩ = x := Walk.getVert_zero P
  have hflast : f ⟨2 * k - 1,by omega⟩ = y := by
    simp only [f, ← hlen]; exact Walk.getVert_length P
  refine ⟨⟨⟨f, ?_⟩,hfinj⟩⟩
  intro u v huv
  have h1val : (1 : Fin (2 * k)).val = 1 := by
    change 1 % (2 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
  have hstep : ∀ t : Fin (2 * k),G.Adj (f t) (f (t + 1)) := by
    intro t
    have htv : (t + 1).val = (t.val + 1) % (2 * k) := by
      rw [Fin.val_add, h1val]
    by_cases hlt : t.val + 1 < 2 * k
    · have ht1 : (t + 1).val = t.val + 1 := htv.trans (Nat.mod_eq_of_lt hlt)
      have h := Walk.adj_getVert_succ P (by omega : t.val < P.length)
      simpa only [f, ht1] using h
    · have hlast : t.val = 2 * k - 1 := by have := t.isLt; omega
      have ht0 : (t + 1).val = 0 := by rw [htv, show t.val + 1 = 2 * k by omega, Nat.mod_self]
      have ht_eq : t = ⟨2 * k - 1,by omega⟩ := Fin.ext hlast
      have ht1_eq : t + 1 = ⟨0,by omega⟩ := Fin.ext ht0
      have hft : f t = y := by rw [ht_eq]; exact hflast
      have hft1 : f (t + 1) = x := by rw [ht1_eq]; exact hf0
      rw [hft, hft1]; exact hxy.symm
  have hsub_add : ∀ a b : Fin (2 * k),(b - a).val = 1 → b = a + 1 := fun a b h => by
    have hba : b - a = 1 := Fin.ext (by rw [h, h1val])
    have : (b - a) + a = 1 + a := congrArg (· + a) hba
    simpa [sub_add_cancel, add_comm] using this
  rcases SimpleGraph.cycleGraph_adj'.mp huv with h | h
  · rw [hsub_add v u h]; exact (hstep v).symm
  · rw [hsub_add u v h]; exact hstep u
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
  exact ⟨P.map hom, hP.map hinj, Walk.length_map hom P⟩
private def checkDfreeTree (L d : ℕ) (dfC : List (List ℕ)) : ℕ → ℕ → Bool
  | 0,hi => if isDfreeMask L d hi then dfC.any (fun c => c.contains hi) else true
  | k + 1,hi =>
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
    ∀ (k hi : ℕ),k ≤ L → checkDfreeTree L d dfC k hi = true →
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
    rcases hchk with ⟨h0,h1⟩
    have hdiv : (mk >>> k) / 2 = hi := by rw [← shiftRight_succ_eq_div2,hmk]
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
private def eDegen (a b t : ℕ) : ℕ :=
  let n := a + b
  let d0 := t - 1
  if n ≤ 2 * d0 then (n / 2) * ((n + 1) / 2) else d0 * (n - d0)
private lemma peel_degen_bip {a b : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (t : ℕ) (ht : 1 ≤ t) :
    ∃ S : Finset (Fin a ⊕ Fin b),
      (∀ v ∈ S, t ≤ (S.filter (H.Adj v)).card) ∧
      (S.Nonempty → bipEdgesIn H Finset.univ ≤ bipEdgesIn H S + (t - 1) * (a + b - S.card)) ∧
      (S = ∅ → bipEdgesIn H Finset.univ ≤ eDegen a b t) := by
  have hrec : ∀ n : ℕ, ∀ U : Finset (Fin a ⊕ Fin b),U.card = n →
      ∃ S : Finset (Fin a ⊕ Fin b),S ⊆ U ∧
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
        let UA := Finset.univ.filter fun x : Fin a => inl x ∈ U
        let UB := Finset.univ.filter fun y : Fin b => inr y ∈ U
        have hsumU : UA.card + UB.card = U.card := by
          have h1 : (U.filter (fun v => v.isLeft = true)).card = UA.card := by
            symm
            refine card_bij (fun x _ => inl x) ?_ ?_ ?_
            · intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
            · intro x1 _ x2 _ heq; exact Sum.inl.inj heq
            · intro v hv; cases v with
              | inl x => exact ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).1⟩,rfl⟩
              | inr _ => simp at hv
          have h2 : (U.filter (fun v => !v.isLeft)).card = UB.card := by
            symm
            refine card_bij (fun y _ => inr y) ?_ ?_ ?_
            · intro y hy; exact mem_filter.mpr ⟨(mem_filter.mp hy).2,rfl⟩
            · intro y1 _ y2 _ heq; exact Sum.inr.inj heq
            · intro v hv; cases v with
              | inr y => exact ⟨y, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).1⟩,rfl⟩
              | inl _ => simp at hv
          have hpart := Finset.card_filter_add_card_filter_not (s := U) (p := fun v => v.isLeft = true)
          have heq2 : U.filter (fun v => ¬ (v.isLeft = true)) = U.filter (fun v => !v.isLeft) := by
            ext v; cases v <;> simp
          rw [heq2] at hpart; omega
        have he_le : bipEdgesIn H U ≤ UA.card * UB.card := by
          unfold bipEdgesIn
          calc (Finset.univ.filter fun p : Fin a × Fin b =>
                inl p.1 ∈ U ∧ inr p.2 ∈ U ∧ H.Adj (inl p.1) (inr p.2)).card
              ≤ (UA ×ˢ UB).card := card_le_card (fun p hp => by
                rw [mem_filter] at hp; rw [mem_product, mem_filter, mem_filter]
                exact ⟨⟨mem_univ _, hp.2.1⟩,⟨mem_univ _, hp.2.2.1⟩⟩)
            _ = UA.card * UB.card := card_product UA UB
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
        obtain ⟨v0,hv0,hdeg0⟩ := hall
        let U' := U.erase v0
        have hU'c : U'.card = n - 1 := by rw [card_erase_of_mem hv0,hUc]
        have hn_pos : 0 < n := by rw [← hUc]; exact card_pos.mpr ⟨v0,hv0⟩
        have hstep : bipEdgesIn H U ≤ bipEdgesIn H U' + (U.filter (H.Adj v0)).card := by
          unfold bipEdgesIn
          let E1 := Finset.univ.filter fun p : Fin a × Fin b =>
            inl p.1 ∈ U ∧ inr p.2 ∈ U ∧ H.Adj (inl p.1) (inr p.2)
          let E2 := Finset.univ.filter fun p : Fin a × Fin b =>
            inl p.1 ∈ U' ∧ inr p.2 ∈ U' ∧ H.Adj (inl p.1) (inr p.2)
          let E0 := E1 \ E2
          have hE2_sub : E2 ⊆ E1 := fun p hp => by
            rw [mem_filter] at hp ⊢
            exact ⟨hp.1,(erase_subset _ _ hp.2.1),(erase_subset _ _ hp.2.2.1),hp.2.2.2⟩
          have hE0_le : E0.card ≤ (U.filter (H.Adj v0)).card := by
            cases v0 with
            | inl x0 =>
              refine card_le_card_of_injOn (fun p => inr p.2) ?_ ?_
              · intro p hp; simp only [E0,E1,E2,Finset.mem_coe, mem_sdiff, mem_filter] at hp
                have hx0 : p.1 = x0 := by
                  by_contra hne
                  apply hp.2; refine ⟨mem_univ _, mem_erase.mpr ⟨fun h => hne (Sum.inl.inj h),hp.1.2.1⟩,?_, hp.1.2.2.2⟩
                  exact mem_erase.mpr ⟨(by intro h; cases h),hp.1.2.2.1⟩
                rw [hx0] at hp
                exact Finset.mem_coe.mpr (mem_filter.mpr ⟨hp.1.2.2.1,hp.1.2.2.2⟩)
              · intro p1 h1 p2 h2 heq
                simp only [E0,E1,E2,Finset.mem_coe, mem_sdiff, mem_filter] at h1 h2
                have hx1 : p1.1 = x0 := by
                  by_contra hne; apply h1.2
                  exact ⟨mem_univ _, mem_erase.mpr ⟨fun h => hne (Sum.inl.inj h),h1.1.2.1⟩,
                    mem_erase.mpr ⟨(by intro h; cases h),h1.1.2.2.1⟩,h1.1.2.2.2⟩
                have hx2 : p2.1 = x0 := by
                  by_contra hne; apply h2.2
                  exact ⟨mem_univ _, mem_erase.mpr ⟨fun h => hne (Sum.inl.inj h),h2.1.2.1⟩,
                    mem_erase.mpr ⟨(by intro h; cases h),h2.1.2.2.1⟩,h2.1.2.2.2⟩
                exact Prod.ext (hx1.trans hx2.symm) (Sum.inr.inj heq)
            | inr y0 =>
              refine card_le_card_of_injOn (fun p => inl p.1) ?_ ?_
              · intro p hp; simp only [E0,E1,E2,Finset.mem_coe, mem_sdiff, mem_filter] at hp
                have hy0 : p.2 = y0 := by
                  by_contra hne; apply hp.2
                  exact ⟨mem_univ _, mem_erase.mpr ⟨(by intro h; cases h),hp.1.2.1⟩,
                    mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h),hp.1.2.2.1⟩,hp.1.2.2.2⟩
                rw [hy0] at hp
                exact Finset.mem_coe.mpr (mem_filter.mpr ⟨hp.1.2.1,hp.1.2.2.2.symm⟩)
              · intro p1 h1 p2 h2 heq
                simp only [E0,E1,E2,Finset.mem_coe, mem_sdiff, mem_filter] at h1 h2
                have hy1 : p1.2 = y0 := by
                  by_contra hne; apply h1.2
                  exact ⟨mem_univ _, mem_erase.mpr ⟨(by intro h; cases h),h1.1.2.1⟩,
                    mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h),h1.1.2.2.1⟩,h1.1.2.2.2⟩
                have hy2 : p2.2 = y0 := by
                  by_contra hne; apply h2.2
                  exact ⟨mem_univ _, mem_erase.mpr ⟨(by intro h; cases h),h2.1.2.1⟩,
                    mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h),h2.1.2.2.1⟩,h2.1.2.2.2⟩
                exact Prod.ext (Sum.inl.inj heq) (hy1.trans hy2.symm)
          have hc := card_sdiff_add_card_eq_card hE2_sub
          change E1.card ≤ E2.card + (U.filter (H.Adj v0)).card
          change E0.card + E2.card = E1.card at hc; omega
        obtain ⟨S, hSU', hSdeg, hSne, hS0⟩ := ih (n - 1) (by omega) U' hU'c
        refine ⟨S, hSU'.trans (erase_subset _ _),hSdeg, ?_, ?_⟩
        · intro hne
          have h1 := hSne hne
          have hSU_c : S.card ≤ U'.card := card_le_card hSU'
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
              rw [hd1,hd2] at h1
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
private lemma two_conn_of_deg_gt_half {a b t : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (ht2 : 2 ≤ t) (htb : t ≤ b) (h2t : a + 2 ≤ 2 * t)
    (hdegA : ∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin b => H.Adj (inl x) (inr y)).card)
    (hdegB : ∀ y : Fin b, t ≤ (Finset.univ.filter fun x : Fin a => H.Adj (inl x) (inr y)).card) :
    H.Connected ∧ ∀ v : Fin a ⊕ Fin b, (H.induce {w | w ≠ v}).Connected := by
  have ha_pos : 0 < a := by
    have := hdegB ⟨0,by omega⟩
    have : (Finset.univ.filter fun x : Fin a => H.Adj (inl x) (inr ⟨0,by omega⟩)).card ≤ a :=
      (card_le_univ _).trans (by simp)
    omega
  have hcn_avoid : ∀ (y1 y2 : Fin b) (A0 : Finset (Fin a)),a - 1 ≤ A0.card →
      ∃ x ∈ A0,H.Adj (inl x) (inr y1) ∧ H.Adj (inl x) (inr y2) := by
    intro y1 y2 A0 hA0
    let N1 := A0.filter fun x => H.Adj (inl x) (inr y1)
    let N2 := A0.filter fun x => H.Adj (inl x) (inr y2)
    have hN1 : t - 1 ≤ N1.card := by
      have h1 := hdegB y1
      have hsub : (Finset.univ.filter fun x : Fin a => H.Adj (inl x) (inr y1)) ⊆ N1 ∪ (Finset.univ \ A0) := by
        intro x hx; rw [Finset.mem_union, mem_filter, mem_sdiff]
        by_cases hxA : x ∈ A0
        · exact Or.inl ⟨hxA, (mem_filter.mp hx).2⟩
        · exact Or.inr ⟨mem_univ _, hxA⟩
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      have hca : (Finset.univ \ A0).card ≤ 1 := by
        rw [card_sdiff_of_subset (Finset.subset_univ A0),card_univ, Fintype.card_fin]; omega
      omega
    have hN2 : t - 1 ≤ N2.card := by
      have h1 := hdegB y2
      have hsub : (Finset.univ.filter fun x : Fin a => H.Adj (inl x) (inr y2)) ⊆ N2 ∪ (Finset.univ \ A0) := by
        intro x hx; rw [Finset.mem_union, mem_filter, mem_sdiff]
        by_cases hxA : x ∈ A0
        · exact Or.inl ⟨hxA, (mem_filter.mp hx).2⟩
        · exact Or.inr ⟨mem_univ _, hxA⟩
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      have hca : (Finset.univ \ A0).card ≤ 1 := by
        rw [card_sdiff_of_subset (Finset.subset_univ A0),card_univ, Fintype.card_fin]; omega
      omega
    have hinter : 0 < (N1 ∩ N2).card := by
      have hu := Finset.card_union_add_card_inter N1 N2
      have hsub : N1 ∪ N2 ⊆ A0 := union_subset (filter_subset _ _) (filter_subset _ _)
      have hleA0 : (N1 ∪ N2).card ≤ A0.card := card_le_card hsub
      by_cases hA0a : A0.card = a
      · have hA0u : A0 = Finset.univ := Finset.eq_univ_of_card A0 (by simp [hA0a])
        have hN1' : t ≤ N1.card := by simpa [N1,hA0u] using hdegB y1
        have hN2' : t ≤ N2.card := by simpa [N2,hA0u] using hdegB y2
        omega
      · have : A0.card ≤ a - 1 := by
          have : A0.card ≤ a := (card_le_univ A0).trans (by simp); omega
        omega
    obtain ⟨x, hx⟩ := card_pos.mp hinter
    rw [Finset.mem_inter, mem_filter, mem_filter] at hx
    exact ⟨x, hx.1.1,hx.1.2,hx.2.2⟩
  constructor
  · haveI : Nonempty (Fin a ⊕ Fin b) := ⟨inl ⟨0,ha_pos⟩⟩
    refine ⟨fun u v => ?_⟩
    have hreachB : ∀ y1 y2 : Fin b, H.Reachable (inr y1) (inr y2) := fun y1 y2 => by
      obtain ⟨x, _, h1,h2⟩ := hcn_avoid y1 y2 Finset.univ (by simp)
      exact ⟨Walk.cons h1.symm (Walk.cons h2 Walk.nil)⟩
    have htoB : ∀ w : Fin a ⊕ Fin b, ∃ y : Fin b, H.Reachable w (inr y) := fun w => by
      cases w with
      | inr y => exact ⟨y, SimpleGraph.Reachable.refl _⟩
      | inl x =>
        obtain ⟨y, hy⟩ := card_pos.mp (by have := hdegA x; omega : 0 < (Finset.univ.filter fun y : Fin b => H.Adj (inl x) (inr y)).card)
        exact ⟨y, ⟨Walk.cons (mem_filter.mp hy).2 Walk.nil⟩⟩
    obtain ⟨y1,hy1⟩ := htoB u; obtain ⟨y2,hy2⟩ := htoB v
    exact hy1.trans ((hreachB y1 y2).trans hy2.symm)
  · intro v
    haveI : Nonempty ({w : Fin a ⊕ Fin b | w ≠ v} : Set (Fin a ⊕ Fin b)) := by
      cases v with
      | inl _ => exact ⟨⟨inr ⟨0,by omega⟩,by simp⟩⟩
      | inr _ => exact ⟨⟨inl ⟨0,ha_pos⟩,by simp⟩⟩
    refine ⟨fun ⟨u1,hu1⟩ ⟨u2,hu2⟩ => ?_⟩
    let A0 : Finset (Fin a) := Finset.univ.filter fun x => inl x ≠ v
    have hA0 : a - 1 ≤ A0.card := by
      cases v with
      | inr _ => simp [A0]
      | inl x0 =>
        have : A0 = Finset.univ.erase x0 := by ext x; simp [A0]
        rw [this, card_erase_of_mem (mem_univ _),card_univ, Fintype.card_fin]
    have hreachB : ∀ (y1 y2 : Fin b) (hy1 : inr y1 ≠ v) (hy2 : inr y2 ≠ v),
        (H.induce {w | w ≠ v}).Reachable ⟨inr y1,hy1⟩ ⟨inr y2,hy2⟩ := fun y1 y2 hy1 hy2 => by
      obtain ⟨x, hxA, h1,h2⟩ := hcn_avoid y1 y2 A0 hA0
      have hxne : inl x ≠ v := (mem_filter.mp hxA).2
      exact ⟨Walk.cons (G := H.induce {w | w ≠ v}) (u := ⟨inr y1,hy1⟩) (v := ⟨inl x, hxne⟩) h1.symm
        (Walk.cons (G := H.induce {w | w ≠ v}) (u := ⟨inl x, hxne⟩) (v := ⟨inr y2,hy2⟩) h2 Walk.nil)⟩
    have htoB : ∀ (w : Fin a ⊕ Fin b) (hw : w ≠ v),
        ∃ (y : Fin b) (hy : inr y ≠ v),(H.induce {q | q ≠ v}).Reachable ⟨w, hw⟩ ⟨inr y, hy⟩ := by
      intro w hw; cases w with
      | inr y => exact ⟨y, hw, SimpleGraph.Reachable.refl _⟩
      | inl x =>
        let Ny := (Finset.univ.filter fun y : Fin b => H.Adj (inl x) (inr y)).filter fun y => inr y ≠ v
        have hNy : 0 < Ny.card := by
          have h1 := hdegA x
          cases v with
          | inl _ =>
            have : Ny = Finset.univ.filter fun y : Fin b => H.Adj (inl x) (inr y) := by ext y; simp [Ny]
            rw [this]; omega
          | inr y0 =>
            have : Ny = (Finset.univ.filter fun y : Fin b => H.Adj (inl x) (inr y)).erase y0 := by
              ext y; simp [Ny, and_comm]
            rw [this]
            by_cases hm : y0 ∈ Finset.univ.filter fun y : Fin b => H.Adj (inl x) (inr y)
            · rw [card_erase_of_mem hm]; omega
            · rw [Finset.erase_eq_of_notMem hm]; omega
        obtain ⟨y, hy⟩ := card_pos.mp hNy
        rw [mem_filter, mem_filter] at hy
        exact ⟨y, hy.2,⟨Walk.cons (G := H.induce {q | q ≠ v}) (u := ⟨inl x, hw⟩) (v := ⟨inr y, hy.2⟩) hy.1.2 Walk.nil⟩⟩
    obtain ⟨y1,hy1,hr1⟩ := htoB u1 hu1
    obtain ⟨y2,hy2,hr2⟩ := htoB u2 hu2
    exact hr1.trans ((hreachB y1 y2 hy1 hy2).trans hr2.symm)
private lemma even_path_of_lists {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (y1 y2 : Fin b) (xs : List (Fin a)) (zs : List (Fin b))
    (hxs_ne : xs ≠ []) (hxs_nd : xs.Nodup) (hzs_nd : zs.Nodup)
    (hlen : zs.length + 1 = xs.length)
    (hy12 : y1 ≠ y2) (hy1z : y1 ∉ zs) (hy2z : y2 ∉ zs)
    (hfirst : H.Adj (inr y1) (inl (xs.head hxs_ne)))
    (hlast : H.Adj (inl (xs.getLast hxs_ne)) (inr y2))
    (hstep : ∀ i : ℕ, (hi : i < zs.length) →
      H.Adj (inl (xs[i]'(by omega))) (inr zs[i]) ∧
      H.Adj (inr zs[i]) (inl (xs[i + 1]'(by omega)))) :
    ∃ P : H.Walk (inr y1) (inr y2),P.IsPath ∧ P.length = 2 * xs.length := by
  have hgen : ∀ (ys : List (Fin a)) (ws : List (Fin b)) (u : Fin b),
      (hys : ys ≠ []) → ys.Nodup → ws.Nodup → (hlen' : ws.length + 1 = ys.length) →
      u ≠ y2 → u ∉ ws → y2 ∉ ws →
      H.Adj (inr u) (inl (ys.head hys)) →
      H.Adj (inl (ys.getLast hys)) (inr y2) →
      (∀ i : ℕ, (hi : i < ws.length) →
        H.Adj (inl (ys[i]'(by omega))) (inr ws[i]) ∧
        H.Adj (inr ws[i]) (inl (ys[i + 1]'(by omega)))) →
      ∃ P : H.Walk (inr u) (inr y2),P.IsPath ∧ P.length = 2 * ys.length ∧
        (∀ x, inl x ∈ P.support → x ∈ ys) ∧
        (∀ y, inr y ∈ P.support → y = u ∨ y = y2 ∨ y ∈ ws) := by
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
        refine ⟨Walk.cons hf (Walk.cons hl Walk.nil),?_, rfl, ?_, ?_⟩
        · simp [Walk.isPath_def, hu2]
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
          obtain ⟨P2,hP2p, hP2l, hP2A, hP2B⟩ := ih ws2 z (by simp) hys_nd.2 hws_nd.2
            (by simp only [List.length_cons] at hlen' ⊢; omega) hz_ne_y2 hws_nd.1 hy2w.2 h0.2
            (by simpa [List.getLast_cons] using hl)
            (fun i hi => by
              have hi' := hst (i + 1) (by simp; omega)
              simpa [List.getElem_cons_succ] using hi')
          let P1 : H.Walk (inl x) (inr y2) := Walk.cons h0.1 P2
          have hP1p : P1.IsPath := by
            dsimp only [P1]; rw [Walk.cons_isPath_iff]
            exact ⟨hP2p, fun hxmem => hys_nd.1 (hP2A x hxmem)⟩
          let P : H.Walk (inr u) (inr y2) := Walk.cons hf P1
          have hPp : P.IsPath := by
            dsimp only [P]; rw [Walk.cons_isPath_iff]
            refine ⟨hP1p, fun humem => ?_⟩
            simp only [P1,Walk.support_cons, List.mem_cons] at humem
            rcases humem with hbad | humem2
            · cases hbad
            · rcases hP2B u humem2 with h1 | h2 | h3
              · exact huw.1 h1
              · exact hu2 h2
              · exact huw.2 h3
          refine ⟨P, hPp, by simp only [P, P1,Walk.length_cons, hP2l, List.length_cons]; omega, ?_, ?_⟩
          · intro x' hx'; simp only [P, P1,Walk.support_cons, List.mem_cons] at hx'
            rcases hx' with h | h | h
            · cases h
            · rw [Sum.inl.inj h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem x (hP2A x' h)
          · intro y' hy'; simp only [P, P1,Walk.support_cons, List.mem_cons] at hy'
            rcases hy' with h | h | h
            · exact Or.inl (Sum.inr.inj h)
            · cases h
            · rcases hP2B y' h with rfl | rfl | hm
              · exact Or.inr (Or.inr List.mem_cons_self)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (List.mem_cons_of_mem z hm))
  obtain ⟨P, hPp, hPl, _, _⟩ := hgen xs zs y1 hxs_ne hxs_nd hzs_nd hlen hy12 hy1z hy2z hfirst hlast hstep
  exact ⟨P, hPp, hPl⟩
private lemma complete_bip_paths_right {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (SA : Finset (Fin a)) (SB : Finset (Fin b))
    (hcomp : ∀ x ∈ SA, ∀ y ∈ SB, H.Adj (inl x) (inr y))
    {y1 y2 : Fin b} (hy1 : y1 ∈ SB) (hy2 : y2 ∈ SB) (hy12 : y1 ≠ y2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ SA.card) (hkB : k ≤ SB.card - 1) :
    ∃ P : H.Walk (inr y1) (inr y2),P.IsPath ∧ P.length = 2 * k := by
  let xs := SA.toList.take k
  let zs := ((SB.erase y1).erase y2).toList.take (k - 1)
  have hxs_len : xs.length = k := by simp [xs, hkA]
  have hSB_er : k - 1 ≤ ((SB.erase y1).erase y2).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, hy2⟩),card_erase_of_mem hy1]; omega
  have hzs_len : zs.length = k - 1 := by simp [zs, hSB_er]
  have hxs_ne : xs ≠ [] := fun h => by rw [h] at hxs_len; simp at hxs_len; omega
  have hxs_mem : ∀ x ∈ xs, x ∈ SA := fun x hx => mem_toList.mp (List.mem_of_mem_take hx)
  have hzs_mem : ∀ z ∈ zs, z ∈ SB ∧ z ≠ y1 ∧ z ≠ y2 := fun z hz => by
    have h1 := mem_toList.mp (List.mem_of_mem_take hz)
    rw [mem_erase, mem_erase] at h1
    exact ⟨h1.2.2,h1.2.1,h1.1⟩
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
private lemma complete_bip_paths_left {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (SA : Finset (Fin a)) (SB : Finset (Fin b))
    (hcomp : ∀ x ∈ SA, ∀ y ∈ SB, H.Adj (inl x) (inr y))
    {x1 x2 : Fin a} (hx1 : x1 ∈ SA) (hx2 : x2 ∈ SA) (hx12 : x1 ≠ x2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ SA.card - 1) (hkB : k ≤ SB.card) :
    ∃ P : H.Walk (inl x1) (inl x2),P.IsPath ∧ P.length = 2 * k := by
  let H' : SimpleGraph (Fin b ⊕ Fin a) := H.comap Sum.swap
  obtain ⟨P, hPp, hPl⟩ := complete_bip_paths_right (H := H') SB SA (fun y hy x hx => (hcomp x hx y hy).symm)
    hx1 hx2 hx12 hk1 hkB hkA
  let hom : H' →g H := { toFun := Sum.swap, map_rel' := fun h => h }
  exact ⟨P.map hom, hPp.map (fun u v h => by change Sum.swap u = Sum.swap v at h; cases u <;> cases v <;> simp at h ⊢ <;> exact h),
    (Walk.length_map hom P).trans hPl⟩
private lemma zipper_q1 {a b : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (ha6 : 6 ≤ a) (hb : 2 * a - 1 ≤ b)
    (hdegA : ∀ x : Fin a, a - 1 ≤ (Finset.univ.filter fun y : Fin b => H.Adj (inl x) (inr y)).card)
    (hdegB : ∀ y : Fin b, a - 1 ≤ (Finset.univ.filter fun x : Fin a => H.Adj (inl x) (inr y)).card)
    {y1 y2 : Fin b} (hy12 : y1 ≠ y2)
    {k : ℕ} (hk1 : 1 ≤ k) (hka : k ≤ a - 1) :
    ∃ P : H.Walk (inr y1) (inr y2),P.IsPath ∧ P.length = 2 * k := by
  let Y' : Finset (Fin b) := (Finset.univ.erase y1).erase y2
  have hY'c : Y'.card = b - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ _),card_univ, Fintype.card_fin]; omega
  have hmiss_le1 : ∀ y : Fin b, (Finset.univ.filter fun x : Fin a => ¬ H.Adj (inl x) (inr y)).card ≤ 1 := by
    intro y
    have h1 := hdegB y
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a)))
      (p := fun x => H.Adj (inl x) (inr y))
    simp only [card_univ, Fintype.card_fin] at h2; omega
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    let N1 := Finset.univ.filter fun x : Fin a => H.Adj (inl x) (inr y1)
    let N2 := Finset.univ.filter fun x : Fin a => H.Adj (inl x) (inr y2)
    have hinter : 0 < (N1 ∩ N2).card := by
      have hu := Finset.card_union_add_card_inter N1 N2
      have hle : (N1 ∪ N2).card ≤ a := (card_le_univ _).trans (by simp)
      have h1 := hdegB y1; have h2 := hdegB y2; dsimp only [N1,N2] at hu hle ⊢; omega
    obtain ⟨x0,hx0⟩ := card_pos.mp hinter
    rw [Finset.mem_inter, mem_filter, mem_filter] at hx0
    exact ⟨Walk.cons hx0.1.2.symm (Walk.cons hx0.2.2 Walk.nil),
      by simp [Walk.isPath_def, hy12],rfl⟩
  have hk2 : 2 ≤ k := by omega
  let B : Fin a → Finset (Fin b) := fun x => Y'.filter fun z => ¬ H.Adj (inl x) (inr z)
  let bad : Fin a → ℕ := fun x => (B x).card
  have hB_disj : ∀ x1 x2 : Fin a, x1 ≠ x2 → Disjoint (B x1) (B x2) := by
    intro x1 x2 hne
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rw [mem_filter] at hz1 hz2
    have hsub : ({x1,x2} : Finset (Fin a)) ⊆ Finset.univ.filter fun x => ¬ H.Adj (inl x) (inr z) := by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hz1.2⟩
      · exact mem_filter.mpr ⟨mem_univ _, hz2.2⟩
    have hc := card_le_card hsub
    rw [card_pair hne] at hc
    have := hmiss_le1 z; omega
  have hsum_bad : (∑ x : Fin a, bad x) ≤ b - 2 := by
    have h1 : (Finset.univ.biUnion B).card = ∑ x : Fin a, bad x :=
      card_biUnion fun x1 _ x2 _ hne => hB_disj x1 x2 hne
    have h2 : Finset.univ.biUnion B ⊆ Y' := Finset.biUnion_subset.mpr fun x _ => filter_subset _ _
    have h3 := card_le_card h2
    omega
  have hbad_cap : ∀ x : Fin a, bad x ≤ (b - 2) - (a - 3) := by
    intro x
    have h1 := hdegA x
    let Good := Y'.filter fun z => H.Adj (inl x) (inr z)
    have hG_ge : a - 3 ≤ Good.card := by
      have hsub : (Finset.univ.filter fun z : Fin b => H.Adj (inl x) (inr z)) ⊆ Good ∪ {y1,y2} := by
        intro z hz; rw [Finset.mem_union, mem_filter, Finset.mem_insert, Finset.mem_singleton]
        by_cases h1z : z = y1
        · exact Or.inr (Or.inl h1z)
        · by_cases h2z : z = y2
          · exact Or.inr (Or.inr h2z)
          · exact Or.inl ⟨mem_erase.mpr ⟨h2z, mem_erase.mpr ⟨h1z, mem_univ _⟩⟩,(mem_filter.mp hz).2⟩
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      have hp : ({y1,y2} : Finset (Fin b)).card = 2 := card_pair hy12
      omega
    have hpart := Finset.card_filter_add_card_filter_not (s := Y') (p := fun z => H.Adj (inl x) (inr z))
    change Good.card + bad x = Y'.card at hpart
    omega
  have hneA : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨xm1,_, hxm1⟩ := exists_max_image Finset.univ bad hneA
  have hneA2 : (Finset.univ.erase xm1).Nonempty := card_pos.mp (by rw [card_erase_of_mem (mem_univ _),card_univ, Fintype.card_fin]; omega)
  obtain ⟨xm2,hxm2_mem, hxm2⟩ := exists_max_image (Finset.univ.erase xm1) bad hneA2
  have hxm12 : xm2 ≠ xm1 := (mem_erase.mp hxm2_mem).1
  have hpair_no1 : ∀ u v : Fin a, u ≠ v → u ≠ xm1 → v ≠ xm1 → 3 * (bad u + bad v) ≤ 2 * (b - 2) := by
    intro u v huv hu1 hv1
    have hsub : ({xm1,u, v} : Finset (Fin a)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum3 : bad xm1 + bad u + bad v ≤ b - 2 := by
      have hs := sum_le_sum_of_subset (f := bad) hsub
      rw [Finset.sum_insert (by simp [hu1.symm, hv1.symm]),sum_pair huv] at hs
      omega
    have h1 := hxm1 u (mem_univ u); have h2 := hxm1 v (mem_univ v)
    omega
  have hpair_no12 : ∀ u v : Fin a, u ≠ v → u ≠ xm1 → v ≠ xm1 → u ≠ xm2 → v ≠ xm2 → 2 * (bad u + bad v) ≤ b - 2 := by
    intro u v huv hu1 hv1 hu2 hv2
    have hsub : ({xm1,xm2,u, v} : Finset (Fin a)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum4 : bad xm1 + bad xm2 + bad u + bad v ≤ b - 2 := by
      have hs := sum_le_sum_of_subset (f := bad) hsub
      rw [Finset.sum_insert (by simp [hxm12.symm, hu1.symm, hv1.symm]),
          Finset.sum_insert (by simp [hu2.symm, hv2.symm]),sum_pair huv] at hs
      omega
    have h1 := hxm1 u (mem_univ u)
    have h2 := hxm2 v (mem_erase.mpr ⟨hv1,mem_univ v⟩)
    omega
  have hgreedy : ∀ (xs : List (Fin a)) (hxs_len : xs.length = k) (hxs_nd : xs.Nodup),
      (∀ i : ℕ, (hi : i + 1 < k) →
        (i = 0 ∧ (xs[0]'(by omega) = xm1) ∧ bad (xs[0]'(by omega)) + bad (xs[1]'(by omega)) < b - 2) ∨
        (xs[i]'(by omega) ≠ xm1 ∧ xs[i + 1]'(by omega) ≠ xm1)) →
      ∃ (zs : List (Fin b)) (hzs_len : zs.length = k - 1),zs.Nodup ∧
        (∀ z ∈ zs, z ∈ Y') ∧
        ∀ i : ℕ, (hi : i < zs.length) →
          H.Adj (inl (xs[i]'(by omega))) (inr zs[i]) ∧
          H.Adj (inr zs[i]) (inl (xs[i + 1]'(by omega))) := by
    intro xs hxs_len hxs_nd hcond
    let cap : Fin (k - 1) → Finset (Fin b) := fun i =>
      Y'.filter fun z => H.Adj (inl (xs[i.val]'(by omega))) (inr z) ∧
                         H.Adj (inl (xs[i.val + 1]'(by omega))) (inr z)
    have hcap_eq : ∀ i : Fin (k - 1),(b - 2) - bad (xs[i.val]'(by omega)) - bad (xs[i.val + 1]'(by omega)) ≤ (cap i).card := by
      intro i
      have hsub : Y' ⊆ cap i ∪ (B (xs[i.val]'(by omega)) ∪ B (xs[i.val + 1]'(by omega))) := by
        intro z hz; rw [Finset.mem_union, Finset.mem_union]
        by_cases h1 : H.Adj (inl (xs[i.val]'(by omega))) (inr z)
        · by_cases h2 : H.Adj (inl (xs[i.val + 1]'(by omega))) (inr z)
          · exact Or.inl (mem_filter.mpr ⟨hz, h1,h2⟩)
          · exact Or.inr (Or.inr (mem_filter.mpr ⟨hz, h2⟩))
        · exact Or.inr (Or.inl (mem_filter.mpr ⟨hz, h1⟩))
      have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      change Y'.card ≤ (cap i).card + (bad _ + bad _) at hc; omega
    let tier : Fin (k - 1) → ℕ := fun i =>
      if xs[i.val]'(by omega) = xm1 then 0
      else if xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2 then 1
      else 2
    let S0 := Finset.univ.filter fun i : Fin (k - 1) => tier i = 0
    let S1 := Finset.univ.filter fun i : Fin (k - 1) => tier i = 1
    have hS0_le : S0.card ≤ 1 := by
      have hsub : S0 ⊆ {⟨0,by omega⟩} := fun i hi => by
        rw [mem_filter] at hi; rw [Finset.mem_singleton]
        rcases hi with ⟨_, hi⟩; dsimp only [tier] at hi
        by_cases h1 : xs[i.val]'(by omega) = xm1
        · rcases hcond i.val (by omega) with ⟨h0,_, _⟩ | ⟨hne1,_⟩
          · exact Fin.ext h0
          · exact False.elim (hne1 h1)
        · rw [if_neg h1] at hi; split_ifs at hi <;> omega
      exact (card_le_card hsub).trans (by simp)
    have hS1_le : S1.card ≤ 2 := by
      by_cases hex : ∃ j : Fin k, xs[j.val]'(by omega) = xm2
      · obtain ⟨j, hj⟩ := hex
        have hsub : S1 ⊆ (Finset.univ.filter fun i : Fin (k - 1) => i.val = j.val ∨ i.val + 1 = j.val) := by
          intro i hi; rw [mem_filter] at hi ⊢; refine ⟨mem_univ _, ?_⟩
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
            rw [mem_filter] at hi; rw [Finset.mem_insert, Finset.mem_singleton]
            rcases hi.2 with h | h
            · exact Or.inl h
            · exact Or.inr (by omega)
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          exact (card_le_card hsub2).trans Finset.card_le_two
        exact (card_le_card hsub).trans hcard2
      · push_neg at hex
        have h0 : S1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
          rw [mem_filter] at hi; rcases hi with ⟨_, hi⟩; dsimp only [tier] at hi
          by_cases h1 : xs[i.val]'(by omega) = xm1
          · rw [if_pos h1] at hi; omega
          · rw [if_neg h1] at hi
            by_cases h2 : xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2
            · rcases h2 with h2a | h2b
              · exact hex ⟨i.val, by omega⟩ h2a
              · exact hex ⟨i.val + 1,by omega⟩ h2b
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
        · rcases hcond i.val (by omega) with ⟨h0,_, hlt⟩ | ⟨hne1,_⟩
          · have he0 : xs[i.val]'(by omega) = xs[0]'(by omega) := by congr 1
            have he1 : xs[i.val + 1]'(by omega) = xs[1]'(by omega) := by congr 1; omega
            rw [he0,he1] at hc; omega
          · exact False.elim (hne1 h1)
        · rw [if_neg h1] at ht0; split_ifs at ht0 <;> omega
      · dsimp only [tier] at ht1
        by_cases h1 : xs[i.val]'(by omega) = xm1
        · rw [if_pos h1] at ht1; omega
        · rw [if_neg h1] at ht1
          by_cases h2 : xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2
          · rcases hcond i.val (by omega) with ⟨h0,h1eq, _⟩ | ⟨hne1,hne2⟩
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
            rcases hcond i.val (by omega) with ⟨h0,h1eq, _⟩ | ⟨hne1,hne2⟩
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
        Finset.disjoint_left.mp hd01 (mem_toList.mp hx) (h ▸ mem_toList.mp hy)⟩,
        S2.nodup_toList, fun x hx y hy h => ?_⟩
      rw [List.mem_append] at hx
      rcases hx with hx0 | hx1
      · exact Finset.disjoint_left.mp hd02 (mem_toList.mp hx0) (h ▸ mem_toList.mp hy)
      · exact Finset.disjoint_left.mp hd12 (mem_toList.mp hx1) (h ▸ mem_toList.mp hy)
    have hord_all : ∀ i : Fin (k - 1),i ∈ ord := by
      intro i; dsimp only [ord]; rw [List.mem_append, List.mem_append]
      have ht : tier i = 0 ∨ tier i = 1 ∨ tier i = 2 := by dsimp only [tier]; split_ifs <;> omega
      rcases ht with h | h | h
      · exact Or.inl (Or.inl (mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, h⟩)))
      · exact Or.inl (Or.inr (mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, h⟩)))
      · exact Or.inr (mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, h⟩))
    have hord_len : ord.length = k - 1 := by
      have h1 : ord.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => List.mem_toFinset.mpr (hord_all i)
      have h2 := List.toFinset_card_of_nodup hord_nd
      rw [h1,card_univ, Fintype.card_fin] at h2; exact h2.symm
    have hord_cap : ∀ p : ℕ, (hp : p < ord.length) → p < (cap ord[p]).card := by
      intro p hp
      have hlen_ord : (S0.toList ++ S1.toList ++ S2.toList).length = k - 1 := hord_len
      dsimp only [ord] at hp ⊢
      by_cases h0 : p < S0.toList.length
      · have hm : (S0.toList ++ S1.toList ++ S2.toList)[p] ∈ S0 := by
          rw [List.getElem_append_left (by rw [List.length_append]; omega),List.getElem_append_left h0]
          exact mem_toList.mp (List.getElem_mem _)
        have ht0 := (mem_filter.mp hm).2
        have hlen0 : S0.toList.length = S0.card := Finset.length_toList S0
        have := (hcap_tier _).1 ht0; omega
      · by_cases h1 : p < S0.toList.length + S1.toList.length
        · have hm : (S0.toList ++ S1.toList ++ S2.toList)[p] ∈ S1 := by
            rw [List.getElem_append_left (by rw [List.length_append]; omega),List.getElem_append_right (by omega)]
            exact mem_toList.mp (List.getElem_mem _)
          have ht1 := (mem_filter.mp hm).2
          have hlen0 : S0.toList.length = S0.card := Finset.length_toList S0
          have hlen1 : S1.toList.length = S1.card := Finset.length_toList S1
          have := (hcap_tier _).2.1 ht1; omega
        · have hm : (S0.toList ++ S1.toList ++ S2.toList)[p] ∈ S2 := by
            rw [List.getElem_append_right (by rw [List.length_append]; omega)]
            exact mem_toList.mp (List.getElem_mem _)
          have ht2 := (mem_filter.mp hm).2
          have := (hcap_tier _).2.2 ht2; omega
    have hsdr : ∀ m : ℕ, (hm : m ≤ ord.length) →
        ∃ f : Fin m → Fin b, Function.Injective f ∧ ∀ p : Fin m, f p ∈ cap (ord[p.val]'(by omega)) := by
      intro m; induction m with
      | zero => intro _; exact ⟨fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
      | succ m ih =>
        intro hm
        obtain ⟨f0,hf0_inj, hf0_mem⟩ := ih (by omega)
        let used : Finset (Fin b) := Finset.univ.image f0
        have hused_le : used.card ≤ m := Finset.card_image_le.trans (by simp)
        have hpos : 0 < (cap (ord[m]'(by omega)) \ used).card := by
          have h1 := hord_cap m (by omega)
          have h2 := Finset.card_sdiff_add_card_inter (cap (ord[m]'(by omega))) used
          have h3 : (cap (ord[m]'(by omega)) ∩ used).card ≤ used.card := card_le_card Finset.inter_subset_right
          omega
        obtain ⟨z_new, hz_new⟩ := card_pos.mp hpos
        rw [mem_sdiff] at hz_new
        refine ⟨fun p => if h : p.val < m then f0 ⟨p.val, h⟩ else z_new, ?_, ?_⟩
        · intro p1 p2 heq
          by_cases h1 : p1.val < m <;> by_cases h2 : p2.val < m
          · simp only [dif_pos h1,dif_pos h2] at heq
            exact Fin.ext (by simpa using congrArg Fin.val (hf0_inj heq))
          · simp only [dif_pos h1,dif_neg h2] at heq
            exact False.elim (hz_new.2 (Finset.mem_image.mpr ⟨⟨p1.val, h1⟩,mem_univ _, heq⟩))
          · simp only [dif_neg h1,dif_pos h2] at heq
            exact False.elim (hz_new.2 (Finset.mem_image.mpr ⟨⟨p2.val, h2⟩,mem_univ _, heq.symm⟩))
          · exact Fin.ext (by omega)
        · intro p; by_cases h : p.val < m
          · simp only [dif_pos h]; exact hf0_mem ⟨p.val, h⟩
          · have hpm : p.val = m := by omega
            have hord_eq : ord[p.val]'(by omega) = ord[m]'(by omega) := by congr 1
            simp only [dif_neg h, hord_eq]; exact hz_new.1
    obtain ⟨f, hf_inj, hf_mem⟩ := hsdr ord.length (le_refl _)
    let posOf : Fin (k - 1) → Fin ord.length := fun i =>
      ⟨ord.idxOf i, List.idxOf_lt_length_iff.mpr (hord_all i)⟩
    have hpos_eq : ∀ i : Fin (k - 1),ord[(posOf i).val] = i := fun i => List.getElem_idxOf _
    have hpos_inj : Function.Injective posOf := fun i1 i2 h => by
      have := congrArg (fun p : Fin ord.length => ord[p.val]) h
      simpa only [hpos_eq] using this
    let zs : List (Fin b) := List.ofFn (fun i : Fin (k - 1) => f (posOf i))
    refine ⟨zs, by simp [zs],?_, ?_, ?_⟩
    · rw [List.nodup_ofFn]; exact hf_inj.comp hpos_inj
    · intro z hz; rw [List.mem_ofFn] at hz; obtain ⟨i, rfl⟩ := hz
      exact (mem_filter.mp (hf_mem (posOf i))).1
    · intro i hi
      have hik : i < k - 1 := by simp [zs] at hi; exact hi
      have hget : zs[i] = f (posOf ⟨i, hik⟩) := by simp [zs]
      rw [hget]
      have hm := hf_mem (posOf ⟨i, hik⟩)
      rw [hpos_eq] at hm
      have hmf := (mem_filter.mp hm).2
      exact ⟨hmf.1,hmf.2.symm⟩
  let A_no1 : Finset (Fin a) := Finset.univ.erase xm1
  have hAno1_c : A_no1.card = a - 1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ, Fintype.card_fin]
  by_cases hboth_miss : ∃ u ∈ A_no1,¬ H.Adj (inl u) (inr y1) ∧ ¬ H.Adj (inl u) (inr y2)
  · obtain ⟨u, huA, hu1,hu2⟩ := hboth_miss
    have hxm1_y1 : H.Adj (inl xm1) (inr y1) := by
      by_contra hno
      have hsub : ({u, xm1} : Finset (Fin a)) ⊆ Finset.univ.filter fun x => ¬ H.Adj (inl x) (inr y1) := by
        intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
      have := card_le_card hsub; rw [card_pair (mem_erase.mp huA).1] at this
      have := hmiss_le1 y1; omega
    have hS_adj : ∀ x ∈ A_no1.erase u, H.Adj (inl x) (inr y1) ∧ H.Adj (inl x) (inr y2) := by
      intro x hx; rw [mem_erase] at hx
      constructor
      · by_contra hno
        have hsub : ({u, x} : Finset (Fin a)) ⊆ Finset.univ.filter fun q => ¬ H.Adj (inl q) (inr y1) := by
          intro q hq; rw [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
        have := card_le_card hsub; rw [card_pair hx.1.symm] at this; have := hmiss_le1 y1; omega
      · by_contra hno
        have hsub : ({u, x} : Finset (Fin a)) ⊆ Finset.univ.filter fun q => ¬ H.Adj (inl q) (inr y2) := by
          intro q hq; rw [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
        have := card_le_card hsub; rw [card_pair hx.1.symm] at this; have := hmiss_le1 y2; omega
    let S := A_no1.erase u
    have hSc : S.card = a - 2 := by rw [card_erase_of_mem huA, hAno1_c]; omega
    have hSne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨x_min, hx_min_mem, hx_min⟩ := Finset.exists_min_image S bad hSne
    have hx_min_ne1 : x_min ≠ xm1 := (mem_erase.mp (mem_erase.mp hx_min_mem).2).1
    have hbad_pair0 : bad xm1 + bad x_min < b - 2 := by
      have h1 : S.card * bad x_min ≤ ∑ x ∈ S, bad x := by
        calc S.card * bad x_min = ∑ _ ∈ S, bad x_min := by simp
          _ ≤ ∑ x ∈ S, bad x := sum_le_sum hx_min
      have h2 : bad xm1 + ∑ x ∈ S, bad x ≤ b - 2 := by
        have hnot : xm1 ∉ S := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
        have hs := sum_le_sum_of_subset (f := bad) (Finset.subset_univ (insert xm1 S))
        rw [Finset.sum_insert hnot] at hs; omega
      have h3 := hbad_cap xm1
      have hSc4 : 4 ≤ S.card := by omega
      have h4x : 4 * bad x_min ≤ S.card * bad x_min := Nat.mul_le_mul_right _ hSc4
      omega
    let rest := (S.erase x_min).toList.take (k - 2)
    have hrest_len : rest.length = k - 2 := by
      have : k - 2 ≤ (S.erase x_min).card := by rw [card_erase_of_mem hx_min_mem, hSc]; omega
      simp [rest, this]
    let xs : List (Fin a) := xm1 :: x_min :: rest
    have hxs_len : xs.length = k := by simp [xs, hrest_len]; omega
    have hxs_nd : xs.Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun h => ?_, fun h => ?_, (S.erase x_min).nodup_toList.sublist (List.take_sublist _ _)⟩
      · rw [List.mem_cons] at h
        rcases h with heq | hmem
        · exact hx_min_ne1 heq.symm
        · exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_toList.mp (List.mem_of_mem_take hmem))).2).2).1 rfl
      · exact (mem_erase.mp (mem_toList.mp (List.mem_of_mem_take h))).1 rfl
    have hxs_memS : ∀ i : ℕ, (hi : 1 ≤ i) → (hi2 : i < k) → xs[i]'(by omega) ∈ S := by
      intro i hi hi2
      cases i with
      | zero => omega
      | succ j =>
        cases j with
        | zero => simp [xs, hx_min_mem]
        | succ j2 =>
          simp only [xs, List.getElem_cons_succ]
          exact (mem_erase.mp (mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _)))).2
    obtain ⟨zs, hzs_len, hzs_nd, hzs_Y', hzs_step⟩ := hgreedy xs hxs_len hxs_nd (fun i hi => by
      by_cases hi0 : i = 0
      · subst hi0; exact Or.inl ⟨rfl, by simp [xs],by simpa [xs] using hbad_pair0⟩
      · exact Or.inr ⟨fun h => (mem_erase.mp (mem_erase.mp (hxs_memS i (by omega) (by omega))).2).1 h,
                      fun h => (mem_erase.mp (mem_erase.mp (hxs_memS (i + 1) (by omega) (by omega))).2).1 h⟩)
    have hxs_ne : xs ≠ [] := by simp [xs]
    have hlast_in_S : xs.getLast hxs_ne ∈ S := by
      rw [List.getLast_eq_getElem]
      exact hxs_memS (xs.length - 1) (by omega) (by omega)
    obtain ⟨P, hPp, hPl⟩ := even_path_of_lists y1 y2 xs zs hxs_ne hxs_nd hzs_nd (by omega) hy12
      (fun h => (mem_erase.mp (mem_erase.mp (hzs_Y' y1 h)).2).1 rfl)
      (fun h => (mem_erase.mp (hzs_Y' y2 h)).1 rfl)
      (by simpa [xs] using hxm1_y1.symm)
      (hS_adj _ hlast_in_S).2
      (fun i hi => hzs_step i (by omega))
    exact ⟨P, hPp, by rw [hPl, hxs_len]⟩
  · push_neg at hboth_miss
    have hex_pair : ∃ x0 xlast : Fin a, x0 ∈ A_no1 ∧ xlast ∈ A_no1 ∧ x0 ≠ xlast ∧
        H.Adj (inl x0) (inr y1) ∧ H.Adj (inl xlast) (inr y2) := by
      let G1 := A_no1.filter fun x => H.Adj (inl x) (inr y1)
      let G2 := A_no1.filter fun x => H.Adj (inl x) (inr y2)
      have hG1 : a - 2 ≤ G1.card := by
        have hsub : A_no1 \ G1 ⊆ Finset.univ.filter fun x => ¬ H.Adj (inl x) (inr y1) := by
          intro x hx; rw [mem_sdiff, mem_filter] at hx
          exact mem_filter.mpr ⟨mem_univ _, fun h => hx.2 ⟨hx.1,h⟩⟩
        have hc := (card_le_card hsub).trans (hmiss_le1 y1)
        have hcs := card_sdiff_add_card_eq_card (filter_subset _ A_no1 : G1 ⊆ A_no1)
        dsimp only [G1] at hc hcs ⊢; omega
      have hG2 : a - 2 ≤ G2.card := by
        have hsub : A_no1 \ G2 ⊆ Finset.univ.filter fun x => ¬ H.Adj (inl x) (inr y2) := by
          intro x hx; rw [mem_sdiff, mem_filter] at hx
          exact mem_filter.mpr ⟨mem_univ _, fun h => hx.2 ⟨hx.1,h⟩⟩
        have hc := (card_le_card hsub).trans (hmiss_le1 y2)
        have hcs := card_sdiff_add_card_eq_card (filter_subset _ A_no1 : G2 ⊆ A_no1)
        dsimp only [G2] at hc hcs ⊢; omega
      obtain ⟨x0,hx0⟩ := card_pos.mp (by omega : 0 < G1.card)
      have hG2e : 0 < (G2.erase x0).card := by
        by_cases hm : x0 ∈ G2
        · rw [card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      obtain ⟨xl, hxl⟩ := card_pos.mp hG2e
      rw [mem_erase, mem_filter] at hxl
      rw [mem_filter] at hx0
      exact ⟨x0,xl, hx0.1,hxl.2.1,hxl.1.symm, hx0.2,hxl.2.2⟩
    obtain ⟨x0,xl, hx0A, hxlA, hx0l, hx0_y1,hxl_y2⟩ := hex_pair
    let mid := ((A_no1.erase x0).erase xl).toList.take (k - 2)
    have hmid_len : mid.length = k - 2 := by
      have : k - 2 ≤ ((A_no1.erase x0).erase xl).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hx0l.symm, hxlA⟩),card_erase_of_mem hx0A, hAno1_c]; omega
      simp [mid, this]
    let xs : List (Fin a) := x0 :: (mid ++ [xl])
    have hxs_len : xs.length = k := by simp [xs, hmid_len]; omega
    have hmid_mem : ∀ x ∈ mid, x ∈ A_no1 ∧ x ≠ x0 ∧ x ≠ xl := fun x hx => by
      have h := mem_toList.mp (List.mem_of_mem_take hx)
      rw [mem_erase, mem_erase] at h
      exact ⟨h.2.2,h.2.1,h.1⟩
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
      · rw [h]; exact (mem_erase.mp hx0A).1
      · rcases hm with hm | h
        · exact (mem_erase.mp (hmid_mem x hm).1).1
        · simp at h; rw [h]; exact (mem_erase.mp hxlA).1
    obtain ⟨zs, hzs_len, hzs_nd, hzs_Y', hzs_step⟩ := hgreedy xs hxs_len hxs_nd (fun i hi =>
      Or.inr ⟨hxs_no1 _ (List.getElem_mem _),hxs_no1 _ (List.getElem_mem _)⟩)
    have hxs_ne : xs ≠ [] := by simp [xs]
    have hlast_eq : xs.getLast hxs_ne = xl := by
      simp [xs, List.getLast_cons, List.getLast_append_singleton]
    obtain ⟨P, hPp, hPl⟩ := even_path_of_lists y1 y2 xs zs hxs_ne hxs_nd hzs_nd (by omega) hy12
      (fun h => (mem_erase.mp (mem_erase.mp (hzs_Y' y1 h)).2).1 rfl)
      (fun h => (mem_erase.mp (hzs_Y' y2 h)).1 rfl)
      (by simpa [xs] using hx0_y1.symm)
      (by rw [hlast_eq]; exact hxl_y2)
      (fun i hi => hzs_step i (by omega))
    exact ⟨P, hPp, by rw [hPl, hxs_len]⟩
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
            (if aS = 0 then [0] else if aS = s then [MA] else List.range (MA + 1)).all fun MSA =>
              let vA := sideABound s aS delta da MA MSA env stA stA_in ojMY
              (if b1 = 0 then [0] else if b1 = big then [MY] else List.range (MY + 1)).all fun M1 =>
                (if b2 = 0 then [0] else if b2 = b1 then [M1] else List.range (M1 + 1)).all fun M2 =>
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
  · have hPpos : P.card > 0 := card_pos.mpr hne
    rw [if_pos hPpos]
    obtain ⟨x0,hx0T, hx0M⟩ := hMex (hne.mono hPT)
    have hrest_bnd : ∀ x ∈ P, x ≠ x0 → cost x ≤ env.getD (min M (st.getD M 0)) 0 := fun x hx hne0 =>
      (hcost x).trans (hmono _ _ (le_min (hTmax x (hPT hx)) (hx0M ▸ hsame x0 hx0T x (hPT hx) hne0.symm)) (le_trans (min_le_left _ _) hM_le))
    by_cases hm : x0 ∈ P
    · rw [← Finset.add_sum_erase _ _ hm]
      have h1 : cost x0 ≤ env.getD M 0 := hx0M ▸ hcost x0
      have h2 : (∑ x ∈ P.erase x0,cost x) ≤ (P.erase x0).card * env.getD (min M (st.getD M 0)) 0 := by
        calc (∑ x ∈ P.erase x0,cost x) ≤ ∑ _ ∈ P.erase x0,env.getD (min M (st.getD M 0)) 0 :=
              sum_le_sum fun x hx => hrest_bnd x (mem_erase.mp hx).2 (mem_erase.mp hx).1
          _ = (P.erase x0).card * env.getD (min M (st.getD M 0)) 0 := by simp
      rw [card_erase_of_mem hm] at h2; omega
    · have hall : (∑ x ∈ P, cost x) ≤ P.card * env.getD (min M (st.getD M 0)) 0 := by
        calc (∑ x ∈ P, cost x) ≤ ∑ _ ∈ P, env.getD (min M (st.getD M 0)) 0 :=
              sum_le_sum fun x hx => hrest_bnd x hx (fun h => hm (h ▸ hx))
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
    rw [card_sdiff_of_subset (Finset.subset_univ D),card_univ]
  let Plo := (Finset.univ \ D) ∩ Nlo
  let Phi := (Finset.univ \ D) \ Nlo
  have hdisj : Disjoint Phi Plo := Finset.disjoint_left.mpr fun x h1 h2 =>
    (mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hunion : Phi ∪ Plo = Finset.univ \ D := by ext x; simp [Phi, Plo]; tauto
  have hsum_sp : (∑ x ∈ Finset.univ \ D, cost x) = (∑ x ∈ Phi, cost x) + (∑ x ∈ Plo, cost x) := by
    rw [← hunion, sum_union hdisj]
  have hcard_sp : Phi.card + Plo.card = n - D.card := by
    rw [← hPcard, ← hunion, card_union_of_disjoint hdisj]
  have hPhi_le : Phi.card ≤ n_hi := by
    refine le_min (by omega) ?_
    have h1 : Phi ⊆ Finset.univ \ Nlo := fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    have h2 := card_le_card h1
    rw [card_sdiff_of_subset (Finset.subset_univ Nlo),card_univ] at h2; omega
  have hPlo_bnd : (∑ x ∈ Plo, cost x) ≤ Plo.card * c_oj := by
    calc (∑ x ∈ Plo, cost x) ≤ ∑ _ ∈ Plo, c_oj := sum_le_sum fun x hx =>
          (hcost x).trans (hmono _ _ (le_min (hx0 x) (hNlo_w x (Finset.mem_inter.mp hx).2)) (le_trans (min_le_left _ _) (hw x0)))
      _ = Plo.card * c_oj := by simp
  have hPhi_bnd : (∑ x ∈ Phi, cost x) ≤
      if Phi.card > 0 then env.getD (w x0) 0 + (Phi.card - 1) * env.getD (min (w x0) (st.getD (w x0) 0)) 0 else 0 :=
    sum_subset_diff_le hcost hmono hw Finset.univ Phi (Finset.subset_univ _) (fun x1 _ x2 _ h => hsame x1 x2 h)
      (w x0) (hw x0) (fun x _ => hx0 x) (fun _ => ⟨x0,mem_univ _, rfl⟩)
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
      have h2 : (∑ x ∈ Plo.erase x0,cost x) ≤ (Plo.erase x0).card * min c_oj c_st := by
        calc (∑ x ∈ Plo.erase x0,cost x) ≤ ∑ _ ∈ Plo.erase x0,min c_oj c_st :=
              sum_le_sum fun x hx => hother x (mem_erase.mp hx).2 (mem_erase.mp hx).1
          _ = (Plo.erase x0).card * min c_oj c_st := by simp
      rw [card_erase_of_mem hm] at h2; omega
    · rw [if_neg hm]
      calc (∑ x ∈ Plo, cost x) ≤ ∑ _ ∈ Plo, min c_oj c_st :=
            sum_le_sum fun x hx => hother x hx (fun h => hm (h ▸ hx))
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
          calc (∑ x ∈ Phi, cost x) ≤ ∑ _ ∈ Phi, c_st := sum_le_sum fun x hx =>
                (hcost x).trans (hmono _ _ (le_min (hx0 x) (hsame x0 x (fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hm)))) (le_trans (min_le_left _ _) (hw x0)))
            _ = Phi.card * c_st := by simp
        rw [if_pos hm] at hPlo_sharp
        have hPlo_pos : 1 ≤ Plo.card := card_pos.mpr ⟨x0,hm⟩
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
private lemma sum_sideA_le_sideABound {s big delta W0 : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wA : Fin s → ℕ} {costA : Fin s → ℕ}
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (inl x) (inr y)).card)
    (env stA stA_in : List ℕ)
    (hcost : ∀ x : Fin s, costA x ≤ env.getD (wA x) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hwA : ∀ x, wA x ≤ W0)
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (SA : Finset (Fin s))
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (x0 : Fin s) (hx0 : ∀ x, wA x ≤ wA x0)
    (y0 : Fin big) (ojMY : ℕ)
    (hoj : ∀ x : Fin s, H.Adj (inl x) (inr y0) → wA x ≤ ojMY)
    (DA : Finset (Fin s)) :
    let MSA := if hne : SA.Nonempty then wA (Classical.choose (exists_max_image SA wA hne)) else 0
    (∑ x ∈ Finset.univ \ DA, costA x) ≤
      sideABound s SA.card delta DA.card (wA x0) MSA env stA stA_in ojMY := by
  intro MSA
  unfold sideABound; dsimp only []
  refine le_min ?_ ?_
  · let DA1 := SA ∩ DA
    let DA2 := (Finset.univ \ SA) ∩ DA
    have hDA_sum : DA1.card + DA2.card = DA.card := by
      have h1 : DA1 ∪ DA2 = DA := by ext x; simp [DA1,DA2]; tauto
      have h2 : Disjoint DA1 DA2 := Finset.disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      rw [← card_union_of_disjoint h2,h1]
    have hDA1_le : DA1.card ≤ min DA.card SA.card := le_min (card_le_card Finset.inter_subset_right) (card_le_card Finset.inter_subset_left)
    have hDA2_le : DA2.card ≤ s - SA.card := by
      have h2 := card_le_card (Finset.inter_subset_left : DA2 ⊆ Finset.univ \ SA)
      rw [card_sdiff_of_subset (Finset.subset_univ SA),card_univ, Fintype.card_fin] at h2; exact h2
    have hsplit : (∑ x ∈ Finset.univ \ DA, costA x) =
        (∑ x ∈ SA \ DA, costA x) + (∑ x ∈ (Finset.univ \ SA) \ DA, costA x) := by
      have hdisj : Disjoint (SA \ DA) ((Finset.univ \ SA) \ DA) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (mem_sdiff.mp h1).1
      rw [← sum_union hdisj]; congr 1; ext x; simp; tauto
    have hcard_in : (SA \ DA).card = SA.card - DA1.card := by
      have : SA \ DA = SA \ DA1 := by ext x; simp [DA1]
      rw [this, card_sdiff_of_subset Finset.inter_subset_left]
    have hcard_out : ((Finset.univ \ SA) \ DA).card = (s - SA.card) - DA2.card := by
      have : (Finset.univ \ SA) \ DA = (Finset.univ \ SA) \ DA2 := by ext x; simp [DA2]
      rw [this, card_sdiff_of_subset Finset.inter_subset_left, card_sdiff_of_subset (Finset.subset_univ SA),card_univ, Fintype.card_fin]
    have hMSA_le : MSA ≤ wA x0 := by
      dsimp only [MSA]; split_ifs with hne
      · exact hx0 _
      · omega
    have hin : (∑ x ∈ SA \ DA, costA x) ≤
        if SA.card - DA1.card > 0 then env.getD MSA 0 + (SA.card - DA1.card - 1) * env.getD (min MSA (stA_in.getD MSA 0)) 0 else 0 := by
      rw [← hcard_in]
      refine sum_subset_diff_le hcost hmono hwA SA (SA \ DA) sdiff_subset hsameSA MSA (hMSA_le.trans (hwA x0)) ?_ ?_
      · intro x hx; have hne : SA.Nonempty := ⟨x, hx⟩
        simp only [MSA, dif_pos hne]; exact (Classical.choose_spec (exists_max_image SA wA hne)).2 x hx
      · intro hne; exact ⟨Classical.choose (exists_max_image SA wA hne),
          (Classical.choose_spec (exists_max_image SA wA hne)).1,by simp [MSA, dif_pos hne]⟩
    have hout : (∑ x ∈ (Finset.univ \ SA) \ DA, costA x) ≤
        if (MSA = wA x0 ∧ SA.card > 0) ∨ (s - SA.card) - DA2.card = 0 then
          ((s - SA.card) - DA2.card) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0
        else env.getD (wA x0) 0 + ((s - SA.card) - DA2.card - 1) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0 := by
      by_cases hc : (MSA = wA x0 ∧ SA.card > 0) ∨ (s - SA.card) - DA2.card = 0
      · rw [if_pos hc]
        rcases hc with ⟨hMeq, hSApos⟩ | hrem0
        · have hSAne : SA.Nonempty := card_pos.mp hSApos
          let xs0 := Classical.choose (exists_max_image SA wA hSAne)
          have hxs0 := Classical.choose_spec (exists_max_image SA wA hSAne)
          have hxs0M : wA xs0 = wA x0 := by simpa [MSA, dif_pos hSAne, xs0] using hMeq
          calc (∑ x ∈ (Finset.univ \ SA) \ DA, costA x)
              ≤ ∑ _ ∈ (Finset.univ \ SA) \ DA, env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0 :=
                sum_le_sum fun x hx => (hcost x).trans (hmono _ _
                  (le_min (hx0 x) (hxs0M ▸ hsameA xs0 x (fun h => (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (h ▸ hxs0.1))))
                  (le_trans (min_le_left _ _) (hwA x0)))
            _ = ((s - SA.card) - DA2.card) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0 := by simp [hcard_out]
        · have h0 : (Finset.univ \ SA) \ DA = ∅ := card_eq_zero.mp (by omega)
          rw [h0]; simp [hrem0]
      · rw [if_neg hc]
        have hpos : ((Finset.univ \ SA) \ DA).card > 0 := by omega
        have h1 := sum_subset_diff_le hcost hmono hwA Finset.univ ((Finset.univ \ SA) \ DA) (Finset.subset_univ _)
          (fun x1 _ x2 _ h => hsameA x1 x2 h) (wA x0) (hwA x0) (fun x _ => hx0 x) (fun _ => ⟨x0,mem_univ _, rfl⟩)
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
      (Finset.univ.filter fun x : Fin s => H.Adj (inl x) (inr y0)) (hdegB y0) ojMY
      (fun x hx => hoj x (mem_filter.mp hx).2) DA
    simpa [Fintype.card_fin] using h
private lemma sum_sideY_le_sideYBoundTernary {s big delta W0 : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wY : Fin big → ℕ} {costY : Fin big → ℕ}
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (inl x) (inr y)).card)
    (env stY st1 st2 : List ℕ)
    (hcost : ∀ y : Fin big, costY y ≤ env.getD (wY y) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hwY : ∀ y, wY y ≤ W0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsame1 : ∀ y1 ∈ S1,∀ y2 ∈ S1,y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2 : ∀ y1 ∈ S2,∀ y2 ∈ S2,y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0)
    (y0 : Fin big) (hy0 : ∀ y, wY y ≤ wY y0)
    (x0 : Fin s) (ojMA : ℕ)
    (hoj : ∀ y : Fin big, H.Adj (inl x0) (inr y) → wY y ≤ ojMA)
    (DY : Finset (Fin big)) :
    let M1 := if hne : S1.Nonempty then wY (Classical.choose (exists_max_image S1 wY hne)) else 0
    let M2 := if hne : S2.Nonempty then wY (Classical.choose (exists_max_image S2 wY hne)) else 0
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
    have hd21 : Disjoint P2 P1 := Finset.disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (mem_sdiff.mp h1).1
    have hd20 : Disjoint P2 P0 := Finset.disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (hS21 (mem_sdiff.mp h1).1)
    have hd10 : Disjoint P1 P0 := Finset.disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (mem_sdiff.mp (mem_sdiff.mp h1).1).1
    have hsplit : (∑ y ∈ Finset.univ \ DY, costY y) = (∑ y ∈ P2,costY y) + (∑ y ∈ P1,costY y) + (∑ y ∈ P0,costY y) := by
      have hu : (P2 ∪ P1) ∪ P0 = Finset.univ \ DY := by
        ext y; simp only [P2,P1,P0,Finset.mem_union, mem_sdiff, mem_univ, true_and]
        by_cases h1 : y ∈ S1 <;> by_cases h2 : y ∈ S2 <;> by_cases hd : y ∈ DY <;> simp [h1,h2,hd] <;> try exact absurd (hS21 h2) h1
      rw [← hu, sum_union (Finset.disjoint_union_left.mpr ⟨hd20,hd10⟩),sum_union hd21]
    have hDY_sum : DY2.card + DY1.card + DY0.card = DY.card := by
      have hdA : Disjoint DY2 DY1 := Finset.disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      have hdB : Disjoint (DY2 ∪ DY1) DY0 := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (hS21 (Finset.mem_inter.mp h1).1),
         Finset.disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (mem_sdiff.mp (Finset.mem_inter.mp h1).1).1⟩
      have hu : (DY2 ∪ DY1) ∪ DY0 = DY := by
        ext y; simp only [DY2,DY1,DY0,Finset.mem_union, Finset.mem_inter, mem_sdiff, mem_univ, true_and]
        by_cases h1 : y ∈ S1 <;> by_cases h2 : y ∈ S2 <;> by_cases hd : y ∈ DY <;> simp [h1,h2,hd] <;> try exact absurd (hS21 h2) h1
      rw [← hu, card_union_of_disjoint hdB, card_union_of_disjoint hdA]
    have hc2 : P2.card = S2.card - DY2.card := by
      have : P2 = S2 \ DY2 := by ext y; simp [P2,DY2]
      rw [this, card_sdiff_of_subset Finset.inter_subset_left]
    have hc1 : P1.card = (S1.card - S2.card) - DY1.card := by
      have : P1 = (S1 \ S2) \ DY1 := by ext y; simp [P1,DY1]
      rw [this, card_sdiff_of_subset Finset.inter_subset_left, card_sdiff_of_subset hS21]
    have hc0 : P0.card = (big - S1.card) - DY0.card := by
      have : P0 = (Finset.univ \ S1) \ DY0 := by ext y; simp [P0,DY0]
      rw [this, card_sdiff_of_subset Finset.inter_subset_left, card_sdiff_of_subset (Finset.subset_univ S1),card_univ, Fintype.card_fin]
    have hM1_le : M1 ≤ wY y0 := by
      dsimp only [M1]; split_ifs with hne
      · exact hy0 _
      · omega
    have hM2_le : M2 ≤ M1 := by
      dsimp only [M2,M1]; split_ifs with h2 h1
      · exact (Classical.choose_spec (exists_max_image S1 wY h1)).2 _ (hS21 (Classical.choose_spec (exists_max_image S2 wY h2)).1)
      · exact False.elim (h1 (h2.mono hS21))
      · omega
      · omega
    have hb2 : (∑ y ∈ P2,costY y) ≤ if S2.card - DY2.card > 0 then env.getD M2 0 + (S2.card - DY2.card - 1) * env.getD (min M2 (st2.getD M2 0)) 0 else 0 := by
      rw [← hc2]
      refine sum_subset_diff_le hcost hmono hwY S2 P2 sdiff_subset hsame2 M2 (hM2_le.trans (hM1_le.trans (hwY y0))) ?_ ?_
      · intro y hy; have hne : S2.Nonempty := ⟨y, hy⟩
        simp only [M2,dif_pos hne]; exact (Classical.choose_spec (exists_max_image S2 wY hne)).2 y hy
      · intro hne; exact ⟨Classical.choose (exists_max_image S2 wY hne),
          (Classical.choose_spec (exists_max_image S2 wY hne)).1,by simp [M2,dif_pos hne]⟩
    have hb1 : (∑ y ∈ P1,costY y) ≤
        if (M2 = M1 ∧ S2.card > 0) ∨ (S1.card - S2.card) - DY1.card = 0 then
          ((S1.card - S2.card) - DY1.card) * env.getD (min M1 (st1.getD M1 0)) 0
        else env.getD M1 0 + ((S1.card - S2.card) - DY1.card - 1) * env.getD (min M1 (st1.getD M1 0)) 0 := by
      by_cases hc : (M2 = M1 ∧ S2.card > 0) ∨ (S1.card - S2.card) - DY1.card = 0
      · rw [if_pos hc]
        rcases hc with ⟨hMeq, hS2pos⟩ | hrem0
        · have hS2ne : S2.Nonempty := card_pos.mp hS2pos
          have hS1ne : S1.Nonempty := hS2ne.mono hS21
          let ys2 := Classical.choose (exists_max_image S2 wY hS2ne)
          have hys2 := Classical.choose_spec (exists_max_image S2 wY hS2ne)
          have hys2M : wY ys2 = M1 := by simpa [M2,dif_pos hS2ne, ys2] using hMeq
          calc (∑ y ∈ P1,costY y)
              ≤ ∑ _ ∈ P1,env.getD (min M1 (st1.getD M1 0)) 0 :=
                sum_le_sum fun y hy => (hcost y).trans (hmono _ _
                  (le_min (by simp only [M1,dif_pos hS1ne]; exact (Classical.choose_spec (exists_max_image S1 wY hS1ne)).2 y (mem_sdiff.mp (mem_sdiff.mp hy).1).1)
                          (hys2M ▸ hsame1 ys2 (hS21 hys2.1) y (mem_sdiff.mp (mem_sdiff.mp hy).1).1
                            (fun h => (mem_sdiff.mp (mem_sdiff.mp hy).1).2 (h ▸ hys2.1))))
                  (le_trans (min_le_left _ _) (hM1_le.trans (hwY y0))))
            _ = ((S1.card - S2.card) - DY1.card) * env.getD (min M1 (st1.getD M1 0)) 0 := by simp [hc1]
        · have h0 : P1 = ∅ := card_eq_zero.mp (by omega); rw [h0]; simp [hrem0]
      · rw [if_neg hc]
        have hP1pos : P1.card > 0 := by omega
        have hP1sub : P1 ⊆ S1 := sdiff_subset.trans sdiff_subset
        have h := sum_subset_diff_le hcost hmono hwY S1 P1 hP1sub hsame1 M1 (hM1_le.trans (hwY y0))
          (fun y hy => by have hne : S1.Nonempty := ⟨y, hy⟩; simp only [M1,dif_pos hne]; exact (Classical.choose_spec (exists_max_image S1 wY hne)).2 y hy)
          (fun hne => ⟨Classical.choose (exists_max_image S1 wY hne),(Classical.choose_spec (exists_max_image S1 wY hne)).1,by simp [M1,dif_pos hne]⟩)
        rw [if_pos hP1pos, hc1] at h; exact h
    have hb0 : (∑ y ∈ P0,costY y) ≤
        if (M1 = wY y0 ∧ S1.card > 0) ∨ (big - S1.card) - DY0.card = 0 then
          ((big - S1.card) - DY0.card) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0
        else env.getD (wY y0) 0 + ((big - S1.card) - DY0.card - 1) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0 := by
      by_cases hc : (M1 = wY y0 ∧ S1.card > 0) ∨ (big - S1.card) - DY0.card = 0
      · rw [if_pos hc]
        rcases hc with ⟨hMeq, hS1pos⟩ | hrem0
        · have hS1ne : S1.Nonempty := card_pos.mp hS1pos
          let ys1 := Classical.choose (exists_max_image S1 wY hS1ne)
          have hys1 := Classical.choose_spec (exists_max_image S1 wY hS1ne)
          have hys1M : wY ys1 = wY y0 := by simpa [M1,dif_pos hS1ne, ys1] using hMeq
          calc (∑ y ∈ P0,costY y)
              ≤ ∑ _ ∈ P0,env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0 :=
                sum_le_sum fun y hy => (hcost y).trans (hmono _ _
                  (le_min (hy0 y) (hys1M ▸ hsameY ys1 y (fun h => (mem_sdiff.mp (mem_sdiff.mp hy).1).2 (h ▸ hys1.1))))
                  (le_trans (min_le_left _ _) (hwY y0)))
            _ = ((big - S1.card) - DY0.card) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0 := by simp [hc0]
        · have h0 : P0 = ∅ := card_eq_zero.mp (by omega); rw [h0]; simp [hrem0]
      · rw [if_neg hc]
        have hP0pos : P0.card > 0 := by omega
        have h := sum_subset_diff_le hcost hmono hwY Finset.univ P0 (Finset.subset_univ _)
          (fun y1 _ y2 _ h => hsameY y1 y2 h) (wY y0) (hwY y0) (fun y _ => hy0 y) (fun _ => ⟨y0,mem_univ _, rfl⟩)
        rw [if_pos hP0pos, hc0] at h; exact h
    have hDY2_le : DY2.card ≤ min DY.card S2.card := le_min (card_le_card Finset.inter_subset_right) (card_le_card Finset.inter_subset_left)
    have hDY1_le : DY1.card ≤ min (DY.card - DY2.card) (S1.card - S2.card) := by
      refine le_min (by omega) ?_
      have h1 := card_le_card (Finset.inter_subset_left : DY1 ⊆ S1 \ S2)
      rw [card_sdiff_of_subset hS21] at h1; exact h1
    have hDY0_le : DY0.card ≤ big - S1.card := by
      have h1 := card_le_card (Finset.inter_subset_left : DY0 ⊆ Finset.univ \ S1)
      rw [card_sdiff_of_subset (Finset.subset_univ S1),card_univ, Fintype.card_fin] at h1; exact h1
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
    have hinner_mono : ∀ dy2 acc dy1,acc ≤ if (DY.card - dy2) - dy1 ≤ big - S1.card then max acc (body dy2 dy1) else acc := by
      intro dy2 acc dy1; dsimp only [body]
      by_cases h : (DY.card - dy2) - dy1 ≤ big - S1.card
      · simp only [if_pos h]; exact le_max_left _ _
      · simp only [if_neg h]; exact le_refl acc
    have houter_mono : ∀ acc dy2,acc ≤ (List.range (min (DY.card - dy2) (S1.card - S2.card) + 1)).foldl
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
            simp only [hd0,if_pos hDY0_le, if_pos rfl]; exact le_max_right _ _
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
      (Finset.univ.filter fun y : Fin big => H.Adj (inl x0) (inr y)) (hdegA x0) ojMA
      (fun y hy => hoj y (mem_filter.mp hy).2) DY
    simpa [Fintype.card_fin] using h
private lemma sum_cost_le_of_checkSwSplitTernary {s big delta W0 req_max cap : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wA : Fin s → ℕ} {wY : Fin big → ℕ} {costA : Fin s → ℕ} {costY : Fin big → ℕ}
    (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (inl x) (inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (inl x) (inr y)).card)
    (env stA stY oa oj_cap stA_in st1 st2 : List ℕ) (fullS : Bool)
    (hcostA : ∀ x, costA x ≤ env.getD (wA x) 0)
    (hcostY : ∀ y, costY y ≤ env.getD (wY y) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hwA : ∀ x, wA x ≤ W0) (hwY : ∀ y, wY y ≤ W0)
    (hreq : req_max = 0 ∨ (∃ x, req_max ≤ wA x) ∨ (∃ y, req_max ≤ wY y))
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (hopp : ∀ (x : Fin s) (y : Fin big),wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big),H.Adj (inl x) (inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (SA : Finset (Fin s)) (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (hsame1 : ∀ y1 ∈ S1,∀ y2 ∈ S1,y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2 : ∀ y1 ∈ S2,∀ y2 ∈ S2,y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0)
    (hfullS : fullS = true → ∀ x ∈ SA, ∀ y ∈ S2,H.Adj (inl x) (inr y))
    (DA : Finset (Fin s)) (DY : Finset (Fin big)) (hdrop2 : DA.card + DY.card = 2)
    (hchk : checkSwSplitTernaryLe s big SA.card S1.card S2.card delta W0 req_max fullS env stA stY oa oj_cap stA_in st1 st2 cap = true) :
    (∑ x ∈ Finset.univ \ DA, costA x) + (∑ y ∈ Finset.univ \ DY, costY y) ≤ cap := by
  have hneA : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0,hs_pos⟩,mem_univ _⟩
  have hneY : (Finset.univ : Finset (Fin big)).Nonempty := ⟨⟨0,hbig_pos⟩,mem_univ _⟩
  obtain ⟨x0,_, hx0⟩ := exists_max_image Finset.univ wA hneA
  obtain ⟨y0,_, hy0⟩ := exists_max_image Finset.univ wY hneY
  have hreqM : req_max ≤ max (wA x0) (wY y0) := by
    rcases hreq with rfl | ⟨x, hx⟩ | ⟨y, hy⟩
    · omega
    · exact le_trans hx (le_trans (hx0 x (mem_univ _)) (le_max_left _ _))
    · exact le_trans hy (le_trans (hy0 y (mem_univ _)) (le_max_right _ _))
  have hopp0 := hopp x0 y0
  let MSA := if hne : SA.Nonempty then wA (Classical.choose (exists_max_image SA wA hne)) else 0
  let M1 := if hne : S1.Nonempty then wY (Classical.choose (exists_max_image S1 wY hne)) else 0
  let M2 := if hne : S2.Nonempty then wY (Classical.choose (exists_max_image S2 wY hne)) else 0
  have hMSA_le : MSA ≤ wA x0 := by
    dsimp only [MSA]; split_ifs
    · exact hx0 _ (mem_univ _)
    · omega
  have hM1_le : M1 ≤ wY y0 := by
    dsimp only [M1]; split_ifs
    · exact hy0 _ (mem_univ _)
    · omega
  have hM2_le : M2 ≤ M1 := by
    dsimp only [M2,M1]; split_ifs with h2 h1
    · exact (Classical.choose_spec (exists_max_image S1 wY h1)).2 _ (hS21 (Classical.choose_spec (exists_max_image S2 wY h2)).1)
    · exact False.elim (h1 (h2.mono hS21))
    · omega
    · omega
  have hsumA := sum_sideA_le_sideABound hdegB env stA stA_in hcostA hmono hwA hsameA SA hsameSA x0 (fun x => hx0 x (mem_univ _))
    y0 (oj_cap.getD (wY y0) W0) (fun x hadj => (hoj x y0 hadj).2) DA
  have hsumY := sum_sideY_le_sideYBoundTernary hdegA env stY st1 st2 hcostY hmono hwY hsameY S1 S2 hS21 hsame1 hsame2
    y0 (fun y => hy0 y (mem_univ _)) x0 (oj_cap.getD (wA x0) W0) (fun y hadj => (hoj x0 y hadj).1) DY
  have hDA_le : DA.card ≤ min 2 s := le_min (by omega) ((card_le_univ DA).trans (by simp))
  have hDY_le : DY.card ≤ big := (card_le_univ DY).trans (by simp)
  have hDY_eq : 2 - DA.card = DY.card := by omega
  unfold checkSwSplitTernaryLe at hchk
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk (wA x0) (List.mem_range.mpr (by have := hwA x0; omega)))
    (wY y0) (List.mem_range.mpr (by have := hwY y0; omega))
  rw [if_pos ⟨hreqM, hopp0.1,hopp0.2⟩] at h1
  have h2 := List.all_eq_true.mp h1 DA.card (List.mem_range.mpr (by omega))
  rw [if_pos (by omega)] at h2
  have hMSA_mem : MSA ∈ (if SA.card = 0 then [0] else if SA.card = s then [wA x0] else List.range (wA x0 + 1)) := by
    by_cases h0 : SA.card = 0
    · rw [if_pos h0]; simp [MSA, card_eq_zero.mp h0]
    · rw [if_neg h0]
      by_cases hu : SA.card = s
      · rw [if_pos hu]; simp only [List.mem_singleton]
        have hSAu : SA = Finset.univ := Finset.eq_univ_of_card SA (by simp; omega)
        have hSAne : SA.Nonempty := card_pos.mp (by omega)
        have hge : wA x0 ≤ MSA := by
          dsimp only [MSA]; rw [dif_pos hSAne]
          exact (Classical.choose_spec (exists_max_image SA wA hSAne)).2 x0 (hSAu ▸ mem_univ x0)
        omega
      · rw [if_neg hu]; exact List.mem_range.mpr (by omega)
  have hM1_mem : M1 ∈ (if S1.card = 0 then [0] else if S1.card = big then [wY y0] else List.range (wY y0 + 1)) := by
    by_cases h0 : S1.card = 0
    · rw [if_pos h0]; simp [M1,card_eq_zero.mp h0]
    · rw [if_neg h0]
      by_cases hu : S1.card = big
      · rw [if_pos hu]; simp only [List.mem_singleton]
        have hS1u : S1 = Finset.univ := Finset.eq_univ_of_card S1 (by simp; omega)
        have hS1ne : S1.Nonempty := card_pos.mp (by omega)
        have hge : wY y0 ≤ M1 := by
          dsimp only [M1]; rw [dif_pos hS1ne]
          exact (Classical.choose_spec (exists_max_image S1 wY hS1ne)).2 y0 (hS1u ▸ mem_univ y0)
        omega
      · rw [if_neg hu]; exact List.mem_range.mpr (by omega)
  have hM2_mem : M2 ∈ (if S2.card = 0 then [0] else if S2.card = S1.card then [M1] else List.range (M1 + 1)) := by
    by_cases h0 : S2.card = 0
    · rw [if_pos h0]; simp [M2,card_eq_zero.mp h0]
    · rw [if_neg h0]
      by_cases heq : S2.card = S1.card
      · rw [if_pos heq]; simp only [List.mem_singleton]
        have hS2eq : S2 = S1 := Finset.eq_of_subset_of_card_le hS21 (by omega)
        subst hS2eq; rfl
      · rw [if_neg heq]; exact List.mem_range.mpr (by omega)
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h2 MSA hMSA_mem) M1 hM1_mem) M2 hM2_mem
  have hcond : (!fullS || SA.card = 0 || S2.card = 0 || (M2 ≤ oj_cap.getD MSA W0 ∧ MSA ≤ oj_cap.getD M2 W0)) = true := by
    by_cases hnf : (!fullS || SA.card = 0 || S2.card = 0) = true
    · rw [hnf]; rfl
    · have hfull_t : fullS = true := by cases fullS <;> simp at hnf ⊢
      simp only [hfull_t, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, not_or] at hnf
      have hSA_pos : 0 < SA.card := by omega
      have hS2_pos : 0 < S2.card := by omega
      have hSAne : SA.Nonempty := card_pos.mp hSA_pos
      have hS2ne : S2.Nonempty := card_pos.mp hS2_pos
      have hfull_oj : M2 ≤ oj_cap.getD MSA W0 ∧ MSA ≤ oj_cap.getD M2 W0 := by
        let xs0 := Classical.choose (exists_max_image SA wA hSAne)
        let ys2 := Classical.choose (exists_max_image S2 wY hS2ne)
        have hxs0 := (Classical.choose_spec (exists_max_image SA wA hSAne)).1
        have hys2 := (Classical.choose_spec (exists_max_image S2 wY hS2ne)).1
        have hadj := hfullS hfull_t xs0 hxs0 ys2 hys2
        simpa [MSA, M2,dif_pos hSAne, dif_pos hS2ne, xs0,ys2] using hoj xs0 ys2 hadj
      rw [Bool.or_eq_true]; exact Or.inr (decide_eq_true hfull_oj)
  rw [if_pos hcond, decide_eq_true_eq, hDY_eq] at h3
  exact (Nat.add_le_add hsumA hsumY).trans h3
private def zhMaxSGo (aS t b2 r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,lo, _ => lo
  | fuel + 1,lo, hi =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi + 1) / 2
      if zhCheckOk aS t b2 mid r then zhMaxSGo aS t b2 r fuel mid hi
      else zhMaxSGo aS t b2 r fuel lo (mid - 1)
private def zhMaxS (aS t b2 s1 r : ℕ) : ℕ :=
  if zhCheckOk aS t b2 s1 r then s1
  else zhMaxSGo aS t b2 r 7 0 s1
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
      if cur_hi < e_min || D * (cur_hi + ep) ≤ n_eff * u_min then (0,true)
      else if aS - r ≤ k_q1 then (cur_hi, true)
      else
        let s1 := aS * b2 - e_min
        let S_max := zhMaxS aS t b2 s1 r
        if b2 ≥ 2 && t ≥ 2 && zhCheckOk aS t b2 S_max r then
          let lo_e := max e_min (aS * b2 - S_max)
          if cur_hi < lo_e then (cur_hi, true)
          else if okInterval lo_e cur_hi (aS - r) then
            (if lo_e = 0 then 0 else lo_e - 1,true)
          else (cur_hi, false)
        else (cur_hi, true)
    let (h1,ok0) := go 0 e_max
    if !ok0 then false
    else
      let (h2,ok1) := go 1 h1
      if !ok1 then false
      else
        let (h3,ok2) := go 2 h2
        if !ok2 then false
        else
          if okInterval e_min h3 k_q1 then true
          else
            let s_cut := b2 / 3
            if s_cut < b2 && aS * b2 ≥ s_cut then
              let lo_fd := max e_min (aS * b2 - s_cut)
              okInterval lo_fd h3 k_q1 && okInterval e_min (if lo_fd = 0 then 0 else lo_fd - 1) k_q1
            else false
private def checkCase1PairCell (s big delta W0 D c_num u_min req_max : ℕ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap : List ℕ) (zh_tbls : List (List ℕ))
    (st2cA st2cY : ℕ → ℕ → List ℕ)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ)) (a1 b1 : ℕ) : Bool :=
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
            checkCase1PairCell s big delta W0 D c_num u_min req_max
              env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub a1 (bLo1 + ib1)
private lemma checkCase1PairWit_of_cells (s big delta W0 D c_num u_min req_max : ℕ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap : List ℕ) (zh_tbls : List (List ℕ))
    (st2cA st2cY : ℕ → ℕ → List ℕ)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ))
    (ht1 : ¬ (t1 < delta ∨ s < t1))
    (hemp : ((t1 == delta) ||
      (let ed1 := eDegen s big t1
       decide (D * ed1 ≤ (s + big - 2) * u_min) ||
       checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * ed1) ((s + big - 2) * c_num))) = true)
    (hcells : ∀ a1 b1,(if t1 = delta then s else t1) ≤ a1 → a1 ≤ s →
      (if t1 = delta then big else t1) ≤ b1 → b1 ≤ big →
      checkCase1PairCell s big delta W0 D c_num u_min req_max
        env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub a1 b1 = true) :
    checkCase1PairWit s big delta W0 D c_num u_min req_max
      env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub = true := by
  unfold checkCase1PairWit
  dsimp only
  by_cases h1 : D * (s * big) ≤ (s + big - 2) * u_min
  · simp [h1]
  · rw [if_neg h1]
    by_cases h2 : checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * (s * big)) ((s + big - 2) * c_num) = true
    · simp [h2]
    · rw [if_neg h2]
      have h3 : ¬ ((t1 < delta || s < t1) = true) := by
        intro h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h; exact ht1 h
      rw [if_neg h3]
      have h4 : ¬ ((!((t1 == delta) || (decide (D * eDegen s big t1 ≤ (s + big - 2) * u_min) ||
          checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * eDegen s big t1) ((s + big - 2) * c_num)))) = true) := by
        simp [hemp]
      rw [if_neg h4,List.all_eq_true]
      intro ia1 hia1
      rw [List.all_eq_true]
      intro ib1 hib1
      rw [List.mem_range] at hia1 hib1
      exact hcells _ _ (Nat.le_add_right _ _) (by omega) (Nat.le_add_right _ _) (by omega)
private lemma listMin_getD_le (a b : List ℕ) (i : ℕ) (ha : i < a.length) (hb : i < b.length) :
    (listMin a b).getD i 0 = min (a.getD i 0) (b.getD i 0) := by
  unfold listMin
  have hlt : i < min a.length b.length := lt_min ha hb
  have hlen : i < ((List.range (min a.length b.length)).map fun j => min (a.getD j 0) (b.getD j 0)).length := by
    simp [hlt]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_range]
private lemma listMin_length (a b : List ℕ) : (listMin a b).length = min a.length b.length := by
  unfold listMin; simp
private lemma extract_pair_sub {s big : ℕ} (H : SimpleGraph (Fin s ⊕ Fin big))
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (SA : Finset (Fin s)) (SB : Finset (Fin big)) :
    ∃ (HS : SimpleGraph (Fin SA.card ⊕ Fin SB.card))
      (eA : Fin SA.card ≃ {x : Fin s // x ∈ SA})
      (eB : Fin SB.card ≃ {y : Fin big // y ∈ SB}),
      (∀ u v, HS.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      (∀ (x : Fin SA.card) (y : Fin SB.card),HS.Adj (inl x) (inr y) ↔ H.Adj (inl (eA x).1) (inr (eB y).1)) ∧
      ((Finset.univ.filter fun p : Fin SA.card × Fin SB.card => HS.Adj (inl p.1) (inr p.2)).card =
        ((SA ×ˢ SB).filter fun p => H.Adj (inl p.1) (inr p.2)).card) ∧
      (∀ x : Fin SA.card, (Finset.univ.filter fun y : Fin SB.card => HS.Adj (inl x) (inr y)).card =
        (SB.filter fun y => H.Adj (inl (eA x).1) (inr y)).card) ∧
      (∀ y : Fin SB.card, (Finset.univ.filter fun x : Fin SA.card => HS.Adj (inl x) (inr y)).card =
        (SA.filter fun x => H.Adj (inl x) (inr (eB y).1)).card) ∧
      (∀ (x1 x2 : Fin SA.card) (P : HS.Walk (inl x1) (inl x2)),P.IsPath →
        ∃ Q : H.Walk (inl (eA x1).1) (inl (eA x2).1),Q.IsPath ∧ Q.length = P.length) ∧
      (∀ (y1 y2 : Fin SB.card) (P : HS.Walk (inr y1) (inr y2)),P.IsPath →
        ∃ Q : H.Walk (inr (eB y1).1) (inr (eB y2).1),Q.IsPath ∧ Q.length = P.length) := by
  let eA : Fin SA.card ≃ {x : Fin s // x ∈ SA} := SA.equivFin.symm
  let eB : Fin SB.card ≃ {y : Fin big // y ∈ SB} := SB.equivFin.symm
  let liftV : Fin SA.card ⊕ Fin SB.card → Fin s ⊕ Fin big := fun v => match v with
    | inl x => inl (eA x).1
    | inr y => inr (eB y).1
  have hlift_inj : Function.Injective liftV := by
    intro u v h; cases u <;> cases v <;> simp [liftV] at h
    · exact congrArg inl h
    · exact congrArg inr h
  let HS : SimpleGraph (Fin SA.card ⊕ Fin SB.card) :=
    { Adj := fun u v => H.Adj (liftV u) (liftV v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  let hom : HS →g H := { toFun := liftV, map_rel' := fun h => h }
  refine ⟨HS, eA, eB, ?_, fun _ _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h; have := hHb (liftV u) (liftV v) h; cases u <;> cases v <;> exact this
  · refine card_bij (fun p _ => ((eA p.1).1,(eB p.2).1)) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and, mem_product] at hp ⊢
      exact ⟨⟨(eA p.1).2,(eB p.2).2⟩,hp⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst h))) (eB.injective (Subtype.ext (congrArg Prod.snd h)))
    · intro q hq; rw [mem_filter, mem_product] at hq
      refine ⟨(eA.symm ⟨q.1,hq.1.1⟩,eB.symm ⟨q.2,hq.1.2⟩),mem_filter.mpr ⟨mem_univ _, ?_⟩,?_⟩
      · change H.Adj (inl (eA (eA.symm _)).1) (inr (eB (eB.symm _)).1)
        rw [eA.apply_symm_apply, eB.apply_symm_apply]; exact hq.2
      · exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _)) (congrArg Subtype.val (eB.apply_symm_apply _))
  · intro x
    refine card_bij (fun y _ => (eB y).1) ?_ ?_ ?_
    · intro y hy; rw [mem_filter] at hy ⊢; exact ⟨(eB y).2,hy.2⟩
    · intro y1 _ y2 _ h; exact eB.injective (Subtype.ext h)
    · intro y hy; rw [mem_filter] at hy
      refine ⟨eB.symm ⟨y, hy.1⟩,mem_filter.mpr ⟨mem_univ _, ?_⟩,congrArg Subtype.val (eB.apply_symm_apply _)⟩
      change H.Adj (inl (eA x).1) (inr (eB (eB.symm _)).1); rw [eB.apply_symm_apply]; exact hy.2
  · intro y
    refine card_bij (fun x _ => (eA x).1) ?_ ?_ ?_
    · intro x hx; rw [mem_filter] at hx ⊢; exact ⟨(eA x).2,hx.2⟩
    · intro x1 _ x2 _ h; exact eA.injective (Subtype.ext h)
    · intro x hx; rw [mem_filter] at hx
      refine ⟨eA.symm ⟨x, hx.1⟩,mem_filter.mpr ⟨mem_univ _, ?_⟩,congrArg Subtype.val (eA.apply_symm_apply _)⟩
      change H.Adj (inl (eA (eA.symm _)).1) (inr (eB y).1); rw [eA.apply_symm_apply]; exact hx.2
  · intro x1 x2 P hP; exact ⟨P.map hom, hP.map hlift_inj, Walk.length_map hom P⟩
  · intro y1 y2 P hP; exact ⟨P.map hom, hP.map hlift_inj, Walk.length_map hom P⟩
private lemma dual_kill {s big delta W0 D c_num req_max : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wA : Fin s → ℕ} {wY : Fin big → ℕ}
    {cost1A cost2A : Fin s → ℕ} {cost1Y cost2Y : Fin big → ℕ}
    (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (inl x) (inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (inl x) (inr y)).card)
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
    (hopp : ∀ (x : Fin s) (y : Fin big),wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big),H.Adj (inl x) (inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (SA : Finset (Fin s)) (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (hsame1 : ∀ y1 ∈ S1,∀ y2 ∈ S1,y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2 : ∀ y1 ∈ S2,∀ y2 ∈ S2,y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0)
    (hfullS : fullS = true → ∀ x ∈ SA, ∀ y ∈ S2,H.Adj (inl x) (inr y))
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
private lemma close_sblock_fast {s big t ep e_up delta W0 D c_num u_min req_max : ℕ}
    (htz : TradeoffAndZipperEngines)
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {wA : Fin s → ℕ} {wY : Fin big → ℕ}
    {cost1A cost2A : Fin s → ℕ} {cost1Y cost2Y : Fin big → ℕ}
    (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (inl x) (inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (inl x) (inr y)).card)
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
    (hopp : ∀ (x : Fin s) (y : Fin big),wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big),H.Adj (inl x) (inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (SA : Finset (Fin s)) (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (hsame1 : ∀ y1 ∈ S1,∀ y2 ∈ S1,y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2_base : ∀ y1 ∈ S2,∀ y2 ∈ S2,y1 ≠ y2 → wY y2 ≤ stY_base.getD (wY y1) 0)
    (hstAin_len : W0 < stA_in.length) (hstYb_len : W0 < stY_base.length)
    (hzh_tbl_len : ∀ kk, 1 ≤ kk → kk ≤ s → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_A : ∀ (kk : ℕ) (x1 x2 : Fin s),x1 ≠ x2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (inl x1) (inl x2),P.IsPath ∧ P.length = 2 * j) →
      wA x2 ≤ (zh_tbls.getD kk []).getD (wA x1) 0)
    (hzh_Y : ∀ (kk : ℕ) (y1 y2 : Fin big),y1 ≠ y2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (inr y1) (inr y2),P.IsPath ∧ P.length = 2 * j) →
      wY y2 ≤ (zh_tbls.getD kk []).getD (wY y1) 0)
    (ht1 : 1 ≤ t)
    (ht_degA : ∀ x ∈ SA, t ≤ (S2.filter fun y => H.Adj (inl x) (inr y)).card)
    (ht_degB : ∀ y ∈ S2,t ≤ (SA.filter fun x => H.Adj (inl x) (inr y)).card)
    (he_bound : bipEdgesIn H Finset.univ ≤ ((SA ×ˢ S2).filter fun p => H.Adj (inl p.1) (inr p.2)).card + ep)
    (he_up : ((SA ×ˢ S2).filter fun p => H.Adj (inl p.1) (inr p.2)).card ≤ e_up)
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
  let eS := ((SA ×ˢ S2).filter fun p => H.Adj (inl p.1) (inr p.2)).card
  have haS_le_s : aS ≤ s := (card_le_univ SA).trans (by simp)
  have heS_geA : aS * t ≤ eS := by
    have h1 : eS = ∑ x ∈ SA, (S2.filter fun y => H.Adj (inl x) (inr y)).card := by
      dsimp only [eS]; rw [card_filter, Finset.sum_product]
      refine sum_congr rfl fun x _ => (card_filter _ S2).symm
    rw [h1]; calc aS * t = ∑ _ ∈ SA, t := by simp [aS]
      _ ≤ ∑ x ∈ SA, (S2.filter fun y => H.Adj (inl x) (inr y)).card := sum_le_sum ht_degA
  have heS_geB : b2 * t ≤ eS := by
    have h1 : eS = ∑ y ∈ S2,(SA.filter fun x => H.Adj (inl x) (inr y)).card := by
      dsimp only [eS]; rw [card_filter, Finset.sum_product_right]
      refine sum_congr rfl fun y _ => (card_filter _ SA).symm
    rw [h1]; calc b2 * t = ∑ _ ∈ S2,t := by simp [b2]
      _ ≤ ∑ y ∈ S2,(SA.filter fun x => H.Adj (inl x) (inr y)).card := sum_le_sum ht_degB
  have heS_le_ab : eS ≤ aS * b2 := by
    calc eS ≤ (SA ×ˢ S2).card := card_le_card (filter_subset _ _)
      _ = aS * b2 := card_product SA S2
  have he_min_le : max (aS * t) (b2 * t) ≤ eS := max_le heS_geA heS_geB
  have he_le_max : eS ≤ min (aS * b2) e_up := le_min heS_le_ab he_up
  have hfull_adj : (t == aS) = true → ∀ x ∈ SA, ∀ y ∈ S2,H.Adj (inl x) (inr y) := by
    intro hf x hx y hy
    have hteq : t = aS := beq_iff_eq.mp hf
    have hd := ht_degB y hy; rw [hteq] at hd
    have hsub := filter_subset (fun x => H.Adj (inl x) (inr y)) SA
    have heq : SA.filter (fun x => H.Adj (inl x) (inr y)) = SA :=
      Finset.eq_of_subset_of_card_le hsub hd
    have hx' : x ∈ SA.filter (fun x => H.Adj (inl x) (inr y)) := heq.symm ▸ hx
    exact (mem_filter.mp hx').2
  have hzh_getD : ∀ (kk : ℕ) (fb : List ℕ),1 ≤ kk → kk ≤ s → zh_tbls.getD kk fb = zh_tbls.getD kk [] := by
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
        have := ht_degA x1 hx1; have hle := card_le_card (filter_subset (fun y => H.Adj (inl x1) (inr y)) S2); omega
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
  have hk_q1_paths : k_q1 = 0 ∨ (1 ≤ k_q1 ∧ ∀ y1 ∈ S2,∀ y2 ∈ S2,y1 ≠ y2 →
      ∀ j, 1 ≤ j → j ≤ k_q1 → ∃ P : H.Walk (inr y1) (inr y2),P.IsPath ∧ P.length = 2 * j) := by
    dsimp only [k_q1]; split_ifs with hc1 hc2
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc1
      by_cases ha0 : aS = 0
      · exact Or.inl ha0
      · right; refine ⟨by omega, fun y1 hy1 y2 hy2 hne j hj1 hj2 => ?_⟩
        exact complete_bip_paths_right SA S2 (hfull_adj hc1.1) hy1 hy2 hne hj1 hj2 (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      right; refine ⟨by omega, fun y1 hy1 y2 hy2 hne j hj1 hj2 => ?_⟩
      obtain ⟨HS, eA, eB, _, _, _, hdegHS_A, hdegHS_B, _, hliftY⟩ := extract_pair_sub H hHb SA S2
      let y1' := eB.symm ⟨y1,hy1⟩; let y2' := eB.symm ⟨y2,hy2⟩
      have hne' : y1' ≠ y2' := fun h => hne (congrArg Subtype.val (eB.symm.injective h))
      obtain ⟨P, hPp, hPl⟩ := zipper_q1 HS hc2.1.1 (by omega)
        (fun x => by rw [hdegHS_A x]; have := ht_degA (eA x).1 (eA x).2; omega)
        (fun y => by rw [hdegHS_B y]; have := ht_degB (eB y).1 (eB y).2; omega)
        hne' hj1 hj2
      obtain ⟨Q, hQp, hQl⟩ := hliftY y1' y2' P hPp
      have h1 : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1,hy1⟩)
      have h2 : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2,hy2⟩)
      exact ⟨Q.copy (congrArg inr h1) (congrArg inr h2),by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, hPl]⟩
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
      (kk = 0 ∨ (1 ≤ kk ∧ ∀ y1 ∈ S2,∀ y2 ∈ S2,y1 ≠ y2 →
        ∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (inr y1) (inr y2),P.IsPath ∧ P.length = 2 * j)) →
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
      have hsame2 : ∀ y1 ∈ S2,∀ y2 ∈ S2,y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0 := by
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
          let B_full := S2.filter fun y => ∀ x ∈ SA, H.Adj (inl x) (inr y)
          have hBf_card : b2 - (aS * b2 - lo_e) ≤ B_full.card := by
            have hmiss_sum : (S2 \ B_full).card ≤ aS * b2 - eS := by
              have heq_e : eS + ∑ y ∈ S2,(SA.filter fun x => ¬ H.Adj (inl x) (inr y)).card = aS * b2 := by
                have h1 : eS = ∑ y ∈ S2,(SA.filter fun x => H.Adj (inl x) (inr y)).card := by
                  dsimp only [eS]; rw [card_filter, Finset.sum_product_right]
                  refine sum_congr rfl fun y _ => (card_filter _ SA).symm
                rw [h1,← sum_add_distrib]
                have h2 : ∀ y ∈ S2,(SA.filter fun x => H.Adj (inl x) (inr y)).card +
                    (SA.filter fun x => ¬ H.Adj (inl x) (inr y)).card = aS := fun y _ =>
                  Finset.card_filter_add_card_filter_not (s := SA) _
                rw [sum_congr rfl h2,Finset.sum_const, smul_eq_mul, mul_comm]
              have hle : (S2 \ B_full).card ≤ ∑ y ∈ S2,(SA.filter fun x => ¬ H.Adj (inl x) (inr y)).card := by
                calc (S2 \ B_full).card = ∑ _ ∈ S2 \ B_full, 1 := by simp
                  _ ≤ ∑ y ∈ S2 \ B_full, (SA.filter fun x => ¬ H.Adj (inl x) (inr y)).card := by
                        refine sum_le_sum fun y hy => ?_
                        rw [mem_sdiff, mem_filter] at hy
                        have hnot : ¬ ∀ x ∈ SA, H.Adj (inl x) (inr y) := fun hall => hy.2 ⟨hy.1,hall⟩
                        push_neg at hnot; obtain ⟨x, hx, hna⟩ := hnot
                        exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hna⟩⟩
                  _ ≤ ∑ y ∈ S2,(SA.filter fun x => ¬ H.Adj (inl x) (inr y)).card :=
                        sum_le_sum_of_subset sdiff_subset
              omega
            have hcs := card_sdiff_of_subset (filter_subset _ S2 : B_full ⊆ S2)
            have hBf_le : B_full.card ≤ S2.card := card_le_card (filter_subset _ S2)
            dsimp only [b2,B_full] at hmiss_sum hcs hBf_le ⊢; omega
          obtain ⟨B_sub, hBsub_f, hBsub_c⟩ := Finset.exists_subset_card_eq hBf_card
          have hBsub_S2 : B_sub ⊆ S2 := hBsub_f.trans (filter_subset _ S2)
          have hBsub_S1 : B_sub ⊆ S1 := hBsub_S2.trans hS21
          have hcomp_f : ∀ x ∈ SA, ∀ y ∈ B_sub, H.Adj (inl x) (inr y) := fun x hx y hy =>
            (mem_filter.mp (hBsub_f hy)).2 x hx
          let bf := b2 - (aS * b2 - lo_e)
          let kf := min aS (bf - 1)
          let stf := listMin stY_base (zh_tbls.getD kf stY_base)
          let stAf := if aS ≥ 2 && bf ≥ aS - 1 then listMin stA_u (zh_tbls.getD (aS - 1) stA_u) else stA_u
          have hsame_Bsub : ∀ y1 ∈ B_sub, ∀ y2 ∈ B_sub, y1 ≠ y2 → wY y2 ≤ stf.getD (wY y1) 0 := by
            intro y1 hy1 y2 hy2 hne; dsimp only [stf]
            by_cases ha0 : aS = 0
            · have hkf0 : kf = 0 := by dsimp only [kf]; omega
              exfalso
              obtain ⟨y0,hy0⟩ := card_pos.mp (by omega : 0 < B_sub.card)
              have h1 := ht_degB y0 (hBsub_S2 hy0)
              have h2 : (SA.filter fun x => H.Adj (inl x) (inr y0)).card ≤ aS := card_le_card (filter_subset _ _)
              have hS_e : aS * b2 = 0 := by rw [ha0,zero_mul]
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
      if cur_hi < max (aS * t) (b2 * t) || D * (cur_hi + ep) ≤ (s + big - 2) * u_min then (0,true)
      else if aS - r ≤ k_q1 then (cur_hi, true)
      else
        let s1 := aS * b2 - max (aS * t) (b2 * t)
        let S_max := zhMaxS aS t b2 s1 r
        if b2 ≥ 2 && t ≥ 2 && zhCheckOk aS t b2 S_max r then
          let lo_e := max (max (aS * t) (b2 * t)) (aS * b2 - S_max)
          if cur_hi < lo_e then (cur_hi, true)
          else if okInterval lo_e cur_hi (aS - r) then
            (if lo_e = 0 then 0 else lo_e - 1,true)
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
                  let y1' := eB.symm ⟨y1,hy1⟩; let y2' := eB.symm ⟨y2,hy2⟩
                  have hne' : y1' ≠ y2' := fun h => hne (congrArg Subtype.val (eB.symm.injective h))
                  have hS_bound : aS * b2 ≤ (Finset.univ.filter fun p : Fin aS × Fin b2 => HS.Adj (inl p.1) (inr p.2)).card + S_max := by
                    rw [hHSe]; change aS * b2 ≤ eS + S_max; omega
                  obtain ⟨P, hPp, hPl⟩ := htz.2.2 aS b2 t S_max r hzh.2 HS hHSb
                    (fun x => by rw [hdegHS_A x]; exact ht_degA (eA x).1 (eA x).2)
                    (fun y => by rw [hdegHS_B y]; exact ht_degB (eB y).1 (eB y).2)
                    hS_bound y1' y2' hne' j hj1 hj2
                  obtain ⟨Q, hQp, hQl⟩ := hliftY y1' y2' P hPp
                  have h1 : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1,hy1⟩)
                  have h2 : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2,hy2⟩)
                  exact ⟨Q.copy (congrArg inr h1) (congrArg inr h2),by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, hPl]⟩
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
    simp only [hok0,Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hok1 : (go 1 (go 0 (min (aS * b2) e_up)).1).2 = true := by cases h : (go 1 _).2 <;> simp [h] at hchk ⊢
    have he2 : eS ≤ (go 1 (go 0 (min (aS * b2) e_up)).1).1 := hgo_sound 1 _ he1 hok1
    simp only [hok1,Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hok2 : (go 2 (go 1 (go 0 (min (aS * b2) e_up)).1).1).2 = true := by cases h : (go 2 _).2 <;> simp [h] at hchk ⊢
    have he3 : eS ≤ (go 2 (go 1 (go 0 (min (aS * b2) e_up)).1).1).1 := hgo_sound 2 _ he2 hok2
    simp only [hok2,Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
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
private lemma close_case1_pair_wit {s big delta W0 D c_num u_min req_max : ℕ}
    (hghlm : BipGHLM) (htz : TradeoffAndZipperEngines)
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {wA : Fin s → ℕ} {wY : Fin big → ℕ}
    {cost1A cost2A : Fin s → ℕ} {cost1Y cost2Y : Fin big → ℕ}
    (hdel2 : 2 ≤ delta) (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (inl x) (inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (inl x) (inr y)).card)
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
    (hopp : ∀ (x : Fin s) (y : Fin big),wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big),H.Adj (inl x) (inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (hstA_len : W0 < stA.length) (hstY_len : W0 < stY.length)
    (hst2c_len : ∀ a0 t0,t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      W0 < (st2cA a0 t0).length ∧ W0 < (st2cY a0 t0).length)
    (hzh_tbl_len : ∀ kk, 1 ≤ kk → kk ≤ s → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_A : ∀ (kk : ℕ) (x1 x2 : Fin s),x1 ≠ x2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (inl x1) (inl x2),P.IsPath ∧ P.length = 2 * j) →
      wA x2 ≤ (zh_tbls.getD kk []).getD (wA x1) 0)
    (hzh_Y : ∀ (kk : ℕ) (y1 y2 : Fin big),y1 ≠ y2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (inr y1) (inr y2),P.IsPath ∧ P.length = 2 * j) →
      wY y2 ≤ (zh_tbls.getD kk []).getD (wY y1) 0)
    (hst2c_A : ∀ (a0 t0 : ℕ) (x1 x2 : Fin s),x1 ≠ x2 → t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 + t0 - 2 ≤ a0 - 1 ∧
        ∀ j, j < t0 - 1 → ∃ P : H.Walk (inl x1) (inl x2),P.IsPath ∧ P.length = 2 * (l0 + j)) →
      wA x2 ≤ (st2cA a0 t0).getD (wA x1) 0)
    (hst2c_Y : ∀ (a0 t0 : ℕ) (y1 y2 : Fin big),y1 ≠ y2 → t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 + t0 - 2 ≤ a0 ∧
        ∀ j, j < t0 - 1 → ∃ P : H.Walk (inr y1) (inr y2),P.IsPath ∧ P.length = 2 * (l0 + j)) →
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
    calc (Finset.univ.filter fun p : Fin s × Fin big => H.Adj (inl p.1) (inr p.2)).card
        ≤ (Finset.univ : Finset (Fin s × Fin big)).card := card_le_univ _
      _ = s * big := by simp
  have h2c_upgrade : ∀ (SA : Finset (Fin s)) (SB : Finset (Fin big)) (t0 : ℕ),
      2 ≤ t0 → t0 ≤ SA.card → t0 ≤ SB.card → SA.card + 2 ≤ 2 * t0 →
      (∀ x ∈ SA, t0 ≤ (SB.filter fun y => H.Adj (inl x) (inr y)).card) →
      (∀ y ∈ SB, t0 ≤ (SA.filter fun x => H.Adj (inl x) (inr y)).card) →
      (∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ (st2cA SA.card t0).getD (wA x1) 0) ∧
      (∀ y1 ∈ SB, ∀ y2 ∈ SB, y1 ≠ y2 → wY y2 ≤ (st2cY SA.card t0).getD (wY y1) 0) := by
    intro SA SB t0 ht2 hta htb h2t hdA hdB
    have haS_le : SA.card ≤ s := (card_le_univ SA).trans (by simp)
    obtain ⟨HS, eA, eB, hHSb, _, _, hdegHS_A, hdegHS_B, hliftA, hliftB⟩ := extract_pair_sub H hHb SA SB
    have hHS2c := two_conn_of_deg_gt_half HS ht2 htb h2t
      (fun x => by rw [hdegHS_A x]; exact hdA (eA x).1 (eA x).2)
      (fun y => by rw [hdegHS_B y]; exact hdB (eB y).1 (eB y).2)
    have hHSdeg : ∀ v : Fin SA.card ⊕ Fin SB.card, t0 ≤ (Finset.univ.filter fun w => HS.Adj v w).card := by
      intro v; cases v with
      | inl x =>
        have heq : (Finset.univ.filter fun w => HS.Adj (inl x) w).card =
            (Finset.univ.filter fun y : Fin SB.card => HS.Adj (inl x) (inr y)).card := by
          refine card_bij (fun w _ => match w with | inr y => y | inl _ => ⟨0,by omega⟩) ?_ ?_ ?_
          · intro w hw; rw [mem_filter] at hw ⊢; cases w with
            | inl _ => exfalso; rcases hHSb _ _ hw.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
            | inr y => exact ⟨mem_univ _, hw.2⟩
          · intro w1 h1 w2 h2 h; rw [mem_filter] at h1 h2; cases w1 with
            | inl _ => exfalso; rcases hHSb _ _ h1.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
            | inr y1 => cases w2 with
              | inl _ => exfalso; rcases hHSb _ _ h2.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
              | inr y2 => exact congrArg inr h
          · intro y hy; rw [mem_filter] at hy; exact ⟨inr y, mem_filter.mpr ⟨mem_univ _, hy.2⟩,rfl⟩
        rw [heq, hdegHS_A x]; exact hdA (eA x).1 (eA x).2
      | inr y =>
        have heq : (Finset.univ.filter fun w => HS.Adj (inr y) w).card =
            (Finset.univ.filter fun x : Fin SA.card => HS.Adj (inl x) (inr y)).card := by
          refine card_bij (fun w _ => match w with | inl x => x | inr _ => ⟨0,by omega⟩) ?_ ?_ ?_
          · intro w hw; rw [mem_filter] at hw ⊢; cases w with
            | inr _ => exfalso; rcases hHSb _ _ hw.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
            | inl x => exact ⟨mem_univ _, hw.2.symm⟩
          · intro w1 h1 w2 h2 h; rw [mem_filter] at h1 h2; cases w1 with
            | inr _ => exfalso; rcases hHSb _ _ h1.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
            | inl x1 => cases w2 with
              | inr _ => exfalso; rcases hHSb _ _ h2.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
              | inl x2 => exact congrArg inl h
          · intro x hx; rw [mem_filter] at hx; exact ⟨inl x, mem_filter.mpr ⟨mem_univ _, hx.2.symm⟩,rfl⟩
        rw [heq, hdegHS_B y]; exact hdB (eB y).1 (eB y).2
    constructor
    · intro x1 hx1 x2 hx2 hne
      let x1' := eA.symm ⟨x1,hx1⟩; let x2' := eA.symm ⟨x2,hx2⟩
      have hne' : (inl x1' : Fin SA.card ⊕ Fin SB.card) ≠ inl x2' := fun h =>
        hne (congrArg Subtype.val (eA.symm.injective (Sum.inl.inj h)))
      obtain ⟨ℓ, hℓ2,hPex⟩ := bipghlm_in_2conn hghlm HS hHSb hHS2c ht2 hHSdeg (by omega) (inl x1') (inl x2') hne'
      have hev : ℓ % 2 = 0 := by obtain ⟨P0,_, hP0l⟩ := hPex 0 (by omega); have := (bip_walk_parity hHSb P0).mp rfl; rw [hP0l] at this; omega
      have hhi : ℓ / 2 + t0 - 2 ≤ SA.card - 1 := by
        obtain ⟨Pm, hPmp, hPml⟩ := hPex (t0 - 2) (by omega)
        have hwl := (walk_len_le_two_sides hHSb Pm hPmp).1 rfl rfl; omega
      refine hst2c_A SA.card t0 x1 x2 hne hta haS_le ht2 h2t ⟨ℓ / 2,by omega, hhi, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl⟩ := hPex j hj
      obtain ⟨Q, hQp, hQl⟩ := hliftA x1' x2' P hPp
      have h1 : (eA x1').1 = x1 := congrArg Subtype.val (eA.apply_symm_apply ⟨x1,hx1⟩)
      have h2 : (eA x2').1 = x2 := congrArg Subtype.val (eA.apply_symm_apply ⟨x2,hx2⟩)
      exact ⟨Q.copy (congrArg inl h1) (congrArg inl h2),by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, hPl]; omega⟩
    · intro y1 hy1 y2 hy2 hne
      let y1' := eB.symm ⟨y1,hy1⟩; let y2' := eB.symm ⟨y2,hy2⟩
      have hne' : (inr y1' : Fin SA.card ⊕ Fin SB.card) ≠ inr y2' := fun h =>
        hne (congrArg Subtype.val (eB.symm.injective (Sum.inr.inj h)))
      obtain ⟨ℓ, hℓ2,hPex⟩ := bipghlm_in_2conn hghlm HS hHSb hHS2c ht2 hHSdeg (by omega) (inr y1') (inr y2') hne'
      have hev : ℓ % 2 = 0 := by obtain ⟨P0,_, hP0l⟩ := hPex 0 (by omega); have := (bip_walk_parity hHSb P0).mp rfl; rw [hP0l] at this; omega
      have hhi : ℓ / 2 + t0 - 2 ≤ SA.card := by
        obtain ⟨Pm, hPmp, hPml⟩ := hPex (t0 - 2) (by omega)
        have hwl := (walk_len_le_two_sides hHSb Pm hPmp).2.1 rfl rfl; omega
      refine hst2c_Y SA.card t0 y1 y2 hne hta haS_le ht2 h2t ⟨ℓ / 2,by omega, hhi, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl⟩ := hPex j hj
      obtain ⟨Q, hQp, hQl⟩ := hliftB y1' y2' P hPp
      have h1 : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1,hy1⟩)
      have h2 : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2,hy2⟩)
      exact ⟨Q.copy (congrArg inr h1) (congrArg inr h2),by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, hPl]; omega⟩
  unfold checkCase1PairWit checkCase1PairCell at hchk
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
              (∀ x ∈ SA1,t1 ≤ (SB1.filter fun y => H.Adj (inl x) (inr y)).card) ∧
              (∀ y ∈ SB1,t1 ≤ (SA1.filter fun x => H.Adj (inl x) (inr y)).card) ∧
              bipEdgesIn H Finset.univ ≤ ((SA1 ×ˢ SB1).filter fun p => H.Adj (inl p.1) (inr p.2)).card +
                (t1 - 1) * (s + big - SA1.card - SB1.card) := by
          by_cases hteq : t1 = delta
          · subst hteq; right
            refine ⟨Finset.univ, Finset.univ, fun _ => by simp, ?_, ?_, ?_, ?_, ?_⟩
            · have := hdegB ⟨0,hbig_pos⟩; have hle : (Finset.univ.filter fun x : Fin s => H.Adj (inl x) (inr ⟨0,hbig_pos⟩)).card ≤ s := (card_le_univ _).trans (by simp); simp; omega
            · have := hdegA ⟨0,hs_pos⟩; have hle : (Finset.univ.filter fun y : Fin big => H.Adj (inl ⟨0,hs_pos⟩) (inr y)).card ≤ big := (card_le_univ _).trans (by simp); simp; omega
            · intro x _; exact hdegA x
            · intro y _; exact hdegB y
            · rw [bipEdgesIn_univ_eq]; simp [Finset.univ_product_univ]
          · obtain ⟨S, hSdeg, hSne, hS0⟩ := peel_degen_bip H hHb t1 (by omega)
            by_cases hSe : S = ∅
            · exact Or.inl ⟨hteq, hS0 hSe⟩
            · right
              have hSpos : S.Nonempty := nonempty_iff_ne_empty.mpr hSe
              let SA1 := Finset.univ.filter fun x : Fin s => inl x ∈ S
              let SB1 := Finset.univ.filter fun y : Fin big => inr y ∈ S
              have hScard : S.card = SA1.card + SB1.card := by
                have h1 := (extract_bip_sub H hHb S)
                obtain ⟨_, _, _, _, _, hc, _, _, _, _⟩ := h1; exact hc
              have hSe_eq : bipEdgesIn H S = ((SA1 ×ˢ SB1).filter fun p => H.Adj (inl p.1) (inr p.2)).card := by
                unfold bipEdgesIn; congr 1; ext ⟨x, y⟩; simp [SA1,SB1,and_assoc]
              have hdA1 : ∀ x ∈ SA1,t1 ≤ (SB1.filter fun y => H.Adj (inl x) (inr y)).card := by
                intro x hx; have hxS : inl x ∈ S := (mem_filter.mp hx).2
                have hd := hSdeg (inl x) hxS
                have heq : (S.filter (H.Adj (inl x))).card = (SB1.filter fun y => H.Adj (inl x) (inr y)).card := by
                  refine card_bij (fun z _ => match z with | inr y => y | inl _ => ⟨0,hbig_pos⟩) ?_ ?_ ?_
                  · intro z hz; rw [mem_filter] at hz ⊢; cases z with
                    | inl _ => exfalso; rcases hHb _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                    | inr y => exact ⟨mem_filter.mpr ⟨mem_univ _, hz.1⟩,hz.2⟩
                  · intro z1 h1 z2 h2 h; rw [mem_filter] at h1 h2; cases z1 with
                    | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                    | inr y1 => cases z2 with
                      | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                      | inr y2 => exact congrArg inr h
                  · intro y hy; rw [mem_filter] at hy; exact ⟨inr y, mem_filter.mpr ⟨(mem_filter.mp hy.1).2,hy.2⟩,rfl⟩
                omega
              have hdB1 : ∀ y ∈ SB1,t1 ≤ (SA1.filter fun x => H.Adj (inl x) (inr y)).card := by
                intro y hy; have hyS : inr y ∈ S := (mem_filter.mp hy).2
                have hd := hSdeg (inr y) hyS
                have heq : (S.filter (H.Adj (inr y))).card = (SA1.filter fun x => H.Adj (inl x) (inr y)).card := by
                  refine card_bij (fun z _ => match z with | inl x => x | inr _ => ⟨0,hs_pos⟩) ?_ ?_ ?_
                  · intro z hz; rw [mem_filter] at hz ⊢; cases z with
                    | inr _ => exfalso; rcases hHb _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                    | inl x => exact ⟨mem_filter.mpr ⟨mem_univ _, hz.1⟩,hz.2.symm⟩
                  · intro z1 h1 z2 h2 h; rw [mem_filter] at h1 h2; cases z1 with
                    | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                    | inl x1 => cases z2 with
                      | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                      | inl x2 => exact congrArg inl h
                  · intro x hx; rw [mem_filter] at hx; exact ⟨inl x, mem_filter.mpr ⟨(mem_filter.mp hx.1).2,hx.2.symm⟩,rfl⟩
                omega
              have hA1_ge : t1 ≤ SA1.card ∧ t1 ≤ SB1.card := by
                obtain ⟨v0,hv0⟩ := hSpos
                cases v0 with
                | inl x0 =>
                  have hx0 : x0 ∈ SA1 := mem_filter.mpr ⟨mem_univ _, hv0⟩
                  have hB : t1 ≤ SB1.card := (hdA1 x0 hx0).trans (card_le_card (filter_subset _ _))
                  obtain ⟨y0,hy0⟩ := card_pos.mp (by omega : 0 < SB1.card)
                  exact ⟨(hdB1 y0 hy0).trans (card_le_card (filter_subset _ _)),hB⟩
                | inr y0 =>
                  have hy0 : y0 ∈ SB1 := mem_filter.mpr ⟨mem_univ _, hv0⟩
                  have hA : t1 ≤ SA1.card := (hdB1 y0 hy0).trans (card_le_card (filter_subset _ _))
                  obtain ⟨x0,hx0⟩ := card_pos.mp (by omega : 0 < SA1.card)
                  exact ⟨hA, (hdA1 x0 hx0).trans (card_le_card (filter_subset _ _))⟩
              have he1 := hSne hSpos; rw [hSe_eq, hScard, Nat.sub_add_eq] at he1
              exact ⟨SA1,SB1,fun h => False.elim (hteq h),hA1_ge.1,hA1_ge.2,hdA1,hdB1,he1⟩
        let emp1_ok := (t1 == delta) ||
          (decide (D * eDegen s big t1 ≤ (s + big - 2) * u_min) ||
           checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * eDegen s big t1) ((s + big - 2) * c_num))
        have hemp1 : emp1_ok = true := by cases h : emp1_ok <;> simp [emp1_ok, h] at hchk ⊢
        rcases hex_L1 with ⟨htne, hed1⟩ | ⟨SA1,SB1,hfull_sz, hA1_ge, hB1_ge, hdA1,hdB1,he1_bnd⟩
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
          simp only [hemp1,Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          let a1 := SA1.card; let b1 := SB1.card
          have ha1_le : a1 ≤ s := (card_le_univ SA1).trans (by simp)
          have hb1_le : b1 ≤ big := (card_le_univ SB1).trans (by simp)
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
          dsimp only [aLo1,bLo1] at ha1e hb1e h1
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
          have hsameA1 : ∀ x1 ∈ SA1,∀ x2 ∈ SA1,x1 ≠ x2 → wA x2 ≤ stA1.getD (wA x1) 0 := by
            intro x1 hx1 x2 hx2 hne; dsimp only [stA1]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [listMin_getD_le _ _ (wA x1) (by have := hwA x1; omega)
                    (by have := hwA x1; have := (hst2c_len a1 t1 hA1_ge ha1_le hc.2 hc.1).1; omega)]
              exact le_min (hsameA x1 x2 hne) ((h2c_upgrade SA1 SB1 t1 hc.2 hA1_ge hB1_ge hc.1 hdA1 hdB1).1 x1 hx1 x2 hx2 hne)
            · exact hsameA x1 x2 hne
          have hsameY1_2c : ∀ y1 ∈ SB1,∀ y2 ∈ SB1,y1 ≠ y2 → wY y2 ≤ stY1_2c.getD (wY y1) 0 := by
            intro y1 hy1 y2 hy2 hne; dsimp only [stY1_2c]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                    (by have := hwY y1; have := (hst2c_len a1 t1 hA1_ge ha1_le hc.2 hc.1).2; omega)]
              exact le_min (hsameY y1 y2 hne) ((h2c_upgrade SA1 SB1 t1 hc.2 hA1_ge hB1_ge hc.1 hdA1 hdB1).2 y1 hy1 y2 hy2 hne)
            · exact hsameY y1 y2 hne
          let t2 := match sub.find? (fun p => p.1 == a1 && p.2.1 == b1) with | some p => p.2.2 | none => 0
          by_cases ht2_0 : t2 = 0
          · rw [if_pos ht2_0] at h1
            have he1_up : ((SA1 ×ˢ SB1).filter fun p => H.Adj (inl p.1) (inr p.2)).card ≤ a1 * b1 :=
              (card_le_card (filter_subset _ _)).trans_eq (card_product SA1 SB1)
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
              have hzh_getD : ∀ (kk : ℕ) (fb : List ℕ),1 ≤ kk → kk ≤ s → zh_tbls.getD kk fb = zh_tbls.getD kk [] := fun kk fb h1' h2' => by
                have hlt := (hzh_tbl_len kk h1' h2').2; rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt]
              have hstY1_len : W0 < stY1.length := by
                dsimp only [stY1]; split_ifs with hk
                · have hkle : k1_q1 ≤ s := by dsimp only [k1_q1]; split_ifs <;> omega
                  rw [listMin_length, hzh_getD k1_q1 stY1_2c hk hkle]
                  exact lt_min hstY1_2c_len (hzh_tbl_len k1_q1 hk hkle).1
                · exact hstY1_2c_len
              have hsameY1 : ∀ y1 ∈ SB1,∀ y2 ∈ SB1,y1 ≠ y2 → wY y2 ≤ stY1.getD (wY y1) 0 := by
                intro y1 hy1 y2 hy2 hne; dsimp only [stY1]; split_ifs with hk
                · have hkle : k1_q1 ≤ s := by dsimp only [k1_q1]; split_ifs <;> omega
                  rw [hzh_getD k1_q1 stY1_2c hk hkle,
                      listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                        (by have := hwY y1; have := (hzh_tbl_len k1_q1 hk hkle).1; omega)]
                  refine le_min (hsameY1_2c y1 hy1 y2 hy2 hne) (hzh_Y k1_q1 y1 y2 hne hk hkle fun j hj1 hj2 => ?_)
                  dsimp only [k1_q1] at hk hj2; split_ifs at hk hj2 with hc1 hc2
                  · rw [Bool.and_eq_true, decide_eq_true_eq] at hc1
                    have hcomp : ∀ x ∈ SA1,∀ y ∈ SB1,H.Adj (inl x) (inr y) := fun x hx y hy => by
                      have hteq : t1 = a1 := beq_iff_eq.mp hc1.1
                      have hd := hdB1 y hy; rw [hteq] at hd
                      have heq := Finset.eq_of_subset_of_card_le (filter_subset _ SA1) hd
                      have hx' : x ∈ SA1.filter (fun x => H.Adj (inl x) (inr y)) := heq.symm ▸ hx
                      exact (mem_filter.mp hx').2
                    exact complete_bip_paths_right SA1 SB1 hcomp hy1 hy2 hne hj1 hj2 (by omega)
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
                    obtain ⟨HS, eA, eB, _, _, _, hdegHS_A, hdegHS_B, _, hliftY⟩ := extract_pair_sub H hHb SA1 SB1
                    let y1' := eB.symm ⟨y1,hy1⟩; let y2' := eB.symm ⟨y2,hy2⟩
                    have hne' : y1' ≠ y2' := fun h => hne (congrArg Subtype.val (eB.symm.injective h))
                    obtain ⟨P, hPp, hPl⟩ := zipper_q1 HS hc2.1.1 (by omega)
                      (fun x => by rw [hdegHS_A x]; have := hdA1 (eA x).1 (eA x).2; omega)
                      (fun y => by rw [hdegHS_B y]; have := hdB1 (eB y).1 (eB y).2; omega)
                      hne' hj1 hj2
                    obtain ⟨Q, hQp, hQl⟩ := hliftY y1' y2' P hPp
                    have ha' : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1,hy1⟩)
                    have hb' : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2,hy2⟩)
                    exact ⟨Q.copy (congrArg inr ha') (congrArg inr hb'),by rw [Walk.isPath_def, Walk.support_copy]; exact hQp.support_nodup, by rw [Walk.length_copy, hQl, hPl]⟩
                  · omega
                · exact hsameY1_2c y1 hy1 y2 hy2 hne
              rw [Bool.and_eq_true] at h1
              rcases h1 with ⟨hemp2_chk, hall2⟩
              obtain ⟨HS1,eA1,eB1,hHS1b, hHS1adj, hHS1e, _, _, _, _⟩ := extract_pair_sub H hHb SA1 SB1
              obtain ⟨S2_raw, hS2deg, hS2ne, hS20⟩ := peel_degen_bip HS1 hHS1b t2 (by omega)
              by_cases hS2e : S2_raw = ∅
              · have hed2 : ((SA1 ×ˢ SB1).filter fun p => H.Adj (inl p.1) (inr p.2)).card ≤ eDegen a1 b1 t2 := by
                  rw [← hHS1e, ← bipEdgesIn_univ_eq]; exact hS20 hS2e
                exact close_sblock_fast htz hHb hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap
                  stA1 stY1 stY1 zh_tbls hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj
                  SA1 SB1 SB1 (Finset.Subset.refl SB1) hsameA1 hsameY1 hsameY1 hstA1_len hstY1_len hzh_tbl_len hzh_A hzh_Y
                  (by omega) hdA1 hdB1 he1_bnd hed2 DA DY hdrop2 humin_lt hrhs1 hrhs2 hemp2_chk
              · have hS2pos : S2_raw.Nonempty := nonempty_iff_ne_empty.mpr hS2e
                let SA2_raw := Finset.univ.filter fun x : Fin a1 => inl x ∈ S2_raw
                let SB2_raw := Finset.univ.filter fun y : Fin b1 => inr y ∈ S2_raw
                let SA2 : Finset (Fin s) := SA2_raw.image fun x => (eA1 x).1
                let SB2 : Finset (Fin big) := SB2_raw.image fun y => (eB1 y).1
                have hSA2_sub : SA2 ⊆ SA1 := fun x hx => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact (eA1 u).2
                have hSB2_sub : SB2 ⊆ SB1 := fun y hy => by obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy; exact (eB1 v).2
                have hSA2_c : SA2.card = SA2_raw.card := Finset.card_image_of_injective _ (fun u1 u2 h => eA1.injective (Subtype.ext h))
                have hSB2_c : SB2.card = SB2_raw.card := Finset.card_image_of_injective _ (fun v1 v2 h => eB1.injective (Subtype.ext h))
                have hS2_card : S2_raw.card = SA2.card + SB2.card := by
                  obtain ⟨_, _, _, _, _, hc, _, _, _, _⟩ := extract_bip_sub HS1 hHS1b S2_raw
                  rw [hSA2_c, hSB2_c]; exact hc
                have hdA2 : ∀ x ∈ SA2,t2 ≤ (SB2.filter fun y => H.Adj (inl x) (inr y)).card := by
                  intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
                  have huS : inl u ∈ S2_raw := (mem_filter.mp hu).2
                  have hd := hS2deg (inl u) huS
                  have heq : (S2_raw.filter (HS1.Adj (inl u))).card = (SB2.filter fun y => H.Adj (inl (eA1 u).1) (inr y)).card := by
                    refine card_bij (fun z _ => match z with | inr v => (eB1 v).1 | inl _ => ⟨0,hbig_pos⟩) ?_ ?_ ?_
                    · intro z hz; rw [mem_filter] at hz ⊢; cases z with
                      | inl _ => exfalso; rcases hHS1b _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                      | inr v => exact ⟨Finset.mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hz.1⟩),(hHS1adj u v).mp hz.2⟩
                    · intro z1 h1' z2 h2' h; rw [mem_filter] at h1' h2'; cases z1 with
                      | inl _ => exfalso; rcases hHS1b _ _ h1'.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                      | inr v1 => cases z2 with
                        | inl _ => exfalso; rcases hHS1b _ _ h2'.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                        | inr v2 => exact congrArg inr (eB1.injective (Subtype.ext h))
                    · intro y hy; rw [mem_filter] at hy; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy.1
                      exact ⟨inr v, mem_filter.mpr ⟨(mem_filter.mp hv).2,(hHS1adj u v).mpr hy.2⟩,rfl⟩
                  omega
                have hdB2 : ∀ y ∈ SB2,t2 ≤ (SA2.filter fun x => H.Adj (inl x) (inr y)).card := by
                  intro y hy; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
                  have hvS : inr v ∈ S2_raw := (mem_filter.mp hv).2
                  have hd := hS2deg (inr v) hvS
                  have heq : (S2_raw.filter (HS1.Adj (inr v))).card = (SA2.filter fun x => H.Adj (inl x) (inr (eB1 v).1)).card := by
                    refine card_bij (fun z _ => match z with | inl u => (eA1 u).1 | inr _ => ⟨0,hs_pos⟩) ?_ ?_ ?_
                    · intro z hz; rw [mem_filter] at hz ⊢; cases z with
                      | inr _ => exfalso; rcases hHS1b _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                      | inl u => exact ⟨Finset.mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hz.1⟩),(hHS1adj u v).mp hz.2.symm⟩
                    · intro z1 h1' z2 h2' h; rw [mem_filter] at h1' h2'; cases z1 with
                      | inr _ => exfalso; rcases hHS1b _ _ h1'.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                      | inl u1 => cases z2 with
                        | inr _ => exfalso; rcases hHS1b _ _ h2'.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                        | inl u2 => exact congrArg inl (eA1.injective (Subtype.ext h))
                    · intro x hx; rw [mem_filter] at hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx.1
                      exact ⟨inl u, mem_filter.mpr ⟨(mem_filter.mp hu).2,((hHS1adj u v).mpr hx.2).symm⟩,rfl⟩
                  omega
                have hA2_ge : t2 ≤ SA2.card ∧ t2 ≤ SB2.card := by
                  obtain ⟨v0,hv0⟩ := hS2pos; cases v0 with
                  | inl u0 =>
                    have hx0 : (eA1 u0).1 ∈ SA2 := Finset.mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hv0⟩)
                    have hB : t2 ≤ SB2.card := (hdA2 _ hx0).trans (card_le_card (filter_subset _ _))
                    obtain ⟨y0,hy0⟩ := card_pos.mp (by omega : 0 < SB2.card)
                    exact ⟨(hdB2 y0 hy0).trans (card_le_card (filter_subset _ _)),hB⟩
                  | inr v0 =>
                    have hy0 : (eB1 v0).1 ∈ SB2 := Finset.mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hv0⟩)
                    have hA : t2 ≤ SA2.card := (hdB2 _ hy0).trans (card_le_card (filter_subset _ _))
                    obtain ⟨x0,hx0⟩ := card_pos.mp (by omega : 0 < SA2.card)
                    exact ⟨hA, (hdA2 x0 hx0).trans (card_le_card (filter_subset _ _))⟩
                have hA2_le : SA2.card ≤ a1 := card_le_card hSA2_sub
                have hB2_le : SB2.card ≤ b1 := card_le_card hSB2_sub
                have hS2_edges : bipEdgesIn HS1 S2_raw = ((SA2 ×ˢ SB2).filter fun p => H.Adj (inl p.1) (inr p.2)).card := by
                  unfold bipEdgesIn
                  refine card_bij (fun p _ => ((eA1 p.1).1,(eB1 p.2).1)) ?_ ?_ ?_
                  · intro p hp; rw [mem_filter] at hp ⊢; rw [mem_product]
                    exact ⟨⟨Finset.mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hp.2.1⟩),
                            Finset.mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hp.2.2.1⟩)⟩,
                           (hHS1adj p.1 p.2).mp hp.2.2.2⟩
                  · intro p1 _ p2 _ h
                    exact Prod.ext (eA1.injective (Subtype.ext (congrArg Prod.fst h))) (eB1.injective (Subtype.ext (congrArg Prod.snd h)))
                  · intro q hq; rw [mem_filter, mem_product] at hq
                    obtain ⟨u, hu, hqu⟩ := Finset.mem_image.mp hq.1.1
                    obtain ⟨v, hv, hqv⟩ := Finset.mem_image.mp hq.1.2
                    refine ⟨(u, v),mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2,(mem_filter.mp hv).2,
                      (hHS1adj u v).mpr (by rw [hqu, hqv]; exact hq.2)⟩,Prod.ext hqu hqv⟩
                have he2_bnd : bipEdgesIn H Finset.univ ≤ ((SA2 ×ˢ SB2).filter fun p => H.Adj (inl p.1) (inr p.2)).card +
                    (ep1 + (t2 - 1) * (a1 + b1 - SA2.card - SB2.card)) := by
                  have hpeel := hS2ne hS2pos
                  rw [bipEdgesIn_univ_eq, hHS1e, hS2_edges, hS2_card] at hpeel
                  have hsub : a1 + b1 - (SA2.card + SB2.card) = a1 + b1 - SA2.card - SB2.card := by omega
                  rw [hsub] at hpeel
                  have h1 := Nat.add_le_add_right hpeel ep1
                  have := he1_bnd.trans h1
                  omega
                have he2_up : ((SA2 ×ˢ SB2).filter fun p => H.Adj (inl p.1) (inr p.2)).card ≤ SA2.card * SB2.card :=
                  (card_le_card (filter_subset _ _)).trans_eq (card_product SA2 SB2)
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
                have hsameA2 : ∀ x1 ∈ SA2,∀ x2 ∈ SA2,x1 ≠ x2 → wA x2 ≤ stA2.getD (wA x1) 0 := by
                  intro x1 hx1 x2 hx2 hne; dsimp only [stA2]; split_ifs with hc
                  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
                    rw [listMin_getD_le _ _ (wA x1) (by have := hwA x1; omega)
                          (by have := hwA x1; have := (hst2c_len SA2.card t2 hA2_ge.1 (by omega) hc.2 hc.1).1; omega)]
                    exact le_min (hsameA1 x1 (hSA2_sub hx1) x2 (hSA2_sub hx2) hne)
                      ((h2c_upgrade SA2 SB2 t2 hc.2 hA2_ge.1 hA2_ge.2 hc.1 hdA2 hdB2).1 x1 hx1 x2 hx2 hne)
                  · exact hsameA1 x1 (hSA2_sub hx1) x2 (hSA2_sub hx2) hne
                have hsameY2 : ∀ y1 ∈ SB2,∀ y2 ∈ SB2,y1 ≠ y2 → wY y2 ≤ stY2.getD (wY y1) 0 := by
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
private lemma top2_subcore_on_K {aR bR D u_min : ℕ}
    (ht2 : Top2CoreEngine)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hD : 1 ≤ D) (hu_2D : 2 * D ≤ u_min)
    (K : Finset (Fin aR ⊕ Fin bR)) (hK3 : 3 ≤ K.card)
    (u : Fin aR ⊕ Fin bR → ℕ)
    (hu_ge : ∀ v ∈ K, u_min ≤ u v)
    (hphi : phi2 K u < D * bipEdgesIn R K) :
    ∃ K' : Finset (Fin aR ⊕ Fin bR),K' ⊆ K ∧ 4 ≤ K'.card ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)),x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      phi2 K' u < D * bipEdgesIn R K' ∧
      ∀ v ∈ K', u_min < D * (K'.filter (R.Adj v)).card := by
  obtain ⟨H, emb, hadj, hisL, hHb, hKcard, hEeq, _, _, _⟩ := extract_bip_sub R hRb K
  let uH : Fin (Finset.univ.filter fun x : Fin aR => inl x ∈ K).card ⊕
           Fin (Finset.univ.filter fun y : Fin bR => inr y ∈ K).card → ℕ := fun z => u (emb z).1
  have hphiH : phi2 Finset.univ uH = phi2 K u := by
    unfold phi2
    have hsum : (∑ z : Fin _ ⊕ Fin _, uH z) = ∑ v ∈ K, u v :=
      Finset.sum_bij (fun z _ => (emb z).1) (fun z _ => (emb z).2)
        (fun _ _ _ _ h => emb.injective (Subtype.ext h))
        (fun v hv => ⟨emb.symm ⟨v, hv⟩,mem_univ _, congrArg Subtype.val (emb.apply_symm_apply ⟨v, hv⟩)⟩) (fun _ _ => rfl)
    have himg : (Finset.univ.offDiag.image fun p => uH p.1 + uH p.2) = K.offDiag.image (fun p => u p.1 + u p.2) := by
      ext val; simp only [Finset.mem_image, mem_offDiag, mem_univ, true_and]
      constructor
      · rintro ⟨⟨z1,z2⟩,hne, rfl⟩; exact ⟨((emb z1).1,(emb z2).1),⟨(emb z1).2,(emb z2).2,fun h => hne (emb.injective (Subtype.ext h))⟩,rfl⟩
      · rintro ⟨⟨v1,v2⟩,⟨hv1,hv2,hne⟩,rfl⟩; refine ⟨(emb.symm ⟨v1,hv1⟩,emb.symm ⟨v2,hv2⟩),fun h => hne (congrArg Subtype.val (emb.symm.injective h)),?_⟩; simp only [uH, emb.apply_symm_apply]
    rw [hsum, himg]
  have hphiH_lt : phi2 Finset.univ uH < D * bipEdgesIn H Finset.univ := by rw [hphiH, bipEdgesIn_univ_eq, ← hEeq]; exact hphi
  obtain ⟨S, hS4,hSc, hS2c, hS3c, hSphi, hSdeg⟩ :=
    ht2.1 D _ _ u_min hD hu_2D (by omega) H hHb uH (fun z => hu_ge (emb z).1 (emb z).2) hphiH_lt
  let K' : Finset (Fin aR ⊕ Fin bR) := S.image fun z => (emb z).1
  have hK'sub : K' ⊆ K := fun v hv => by obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv; exact (emb z).2
  have hinj_e : Function.Injective (fun z => (emb z).1) := fun _ _ h => emb.injective (Subtype.ext h)
  have hK'card : K'.card = S.card := Finset.card_image_of_injective S hinj_e
  let iso : H.induce (S : Set _) ≃g R.induce (K' : Set _) :=
    { toFun := fun z => ⟨(emb z.1).1,Finset.mem_image_of_mem _ z.2⟩
      invFun := fun v => ⟨emb.symm ⟨v.1,hK'sub (Finset.mem_coe.mp v.2)⟩,by
        obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp (Finset.mem_coe.mp v.2)
        have hz_eq : emb.symm ⟨v.1,hK'sub (Finset.mem_coe.mp v.2)⟩ = z := emb.injective (by rw [emb.apply_symm_apply]; exact Subtype.ext hzv.symm)
        rwa [hz_eq]⟩
      left_inv := fun z => Subtype.ext (emb.symm_apply_apply z.1)
      right_inv := fun v => by apply Subtype.ext; change (emb (emb.symm ⟨v.1,hK'sub (Finset.mem_coe.mp v.2)⟩)).1 = v.1; rw [emb.apply_symm_apply]
      map_rel_iff' := fun {z1 z2} => (hadj z1.1 z2.1).symm }
  have hphiK' : phi2 K' u = phi2 S uH := by
    unfold phi2
    have hsum : (∑ v ∈ K', u v) = ∑ z ∈ S, uH z := by rw [Finset.sum_image (fun _ _ _ _ h => hinj_e h)]
    have himg : (K'.offDiag.image fun p => u p.1 + u p.2) = S.offDiag.image (fun p => uH p.1 + uH p.2) := by
      ext val; simp only [Finset.mem_image, mem_offDiag]
      constructor
      · rintro ⟨⟨v1,v2⟩,⟨hv1,hv2,hne⟩,rfl⟩
        obtain ⟨z1,hz1,rfl⟩ := Finset.mem_image.mp hv1; obtain ⟨z2,hz2,rfl⟩ := Finset.mem_image.mp hv2
        exact ⟨(z1,z2),⟨hz1,hz2,fun h => hne (congrArg (fun t => (emb t).1) h)⟩,rfl⟩
      · rintro ⟨⟨z1,z2⟩,⟨hz1,hz2,hne⟩,rfl⟩
        exact ⟨((emb z1).1,(emb z2).1),⟨Finset.mem_image_of_mem _ hz1,Finset.mem_image_of_mem _ hz2,fun h => hne (hinj_e h)⟩,rfl⟩
    rw [hsum, himg]
  have hEK' : bipEdgesIn R K' = bipEdgesIn H S := by
    symm; unfold bipEdgesIn
    have haR_pos : 0 < aR := by
      by_cases h0 : (Finset.univ.filter fun x : Fin aR => inl x ∈ K).card = 0
      · exfalso; obtain ⟨z⟩ := hSc.nonempty; cases hz1 : z.1 with
        | inl x => exact absurd (card_pos.mpr ⟨x, mem_univ _⟩) (by simp [h0])
        | inr y => have hyS : inr y ∈ S := by rw [← hz1]; exact Finset.mem_coe.mp z.2
                   have h1 := hSdeg (inr y) hyS
                   obtain ⟨w, hw⟩ := card_pos.mp (by by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0,mul_zero] at h1; omega : 0 < (S.filter (H.Adj (inr y))).card)
                   rw [mem_filter] at hw; rcases hHb _ _ hw.2 with ⟨hl, _⟩ | ⟨_, hl⟩
                   · cases hl
                   · cases w with | inl x => exact absurd (card_pos.mpr ⟨x, mem_univ _⟩) (by simp [h0]) | inr _ => cases hl
      · obtain ⟨x, _⟩ := card_pos.mp (by omega : 0 < (Finset.univ.filter fun x : Fin aR => inl x ∈ K).card); exact Nat.pos_of_ne_zero (fun ha => Fin.elim0 (ha ▸ x))
    have hbR_pos : 0 < bR := by
      by_cases h0 : (Finset.univ.filter fun y : Fin bR => inr y ∈ K).card = 0
      · exfalso; obtain ⟨z⟩ := hSc.nonempty; cases hz1 : z.1 with
        | inr y => exact absurd (card_pos.mpr ⟨y, mem_univ _⟩) (by simp [h0])
        | inl x => have hxS : inl x ∈ S := by rw [← hz1]; exact Finset.mem_coe.mp z.2
                   have h1 := hSdeg (inl x) hxS
                   obtain ⟨w, hw⟩ := card_pos.mp (by by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0,mul_zero] at h1; omega : 0 < (S.filter (H.Adj (inl x))).card)
                   rw [mem_filter] at hw; rcases hHb _ _ hw.2 with ⟨_, hr⟩ | ⟨hr, _⟩
                   · cases w with | inr y => exact absurd (card_pos.mpr ⟨y, mem_univ _⟩) (by simp [h0]) | inl _ => cases hr
                   · cases hr
      · obtain ⟨y, _⟩ := card_pos.mp (by omega : 0 < (Finset.univ.filter fun y : Fin bR => inr y ∈ K).card); exact Nat.pos_of_ne_zero (fun hb => Fin.elim0 (hb ▸ y))
    let fA : Fin (Finset.univ.filter fun x : Fin aR => inl x ∈ K).card → Fin aR := fun x =>
      match (emb (inl x)).1 with | inl a => a | inr _ => ⟨0,haR_pos⟩
    let fY : Fin (Finset.univ.filter fun y : Fin bR => inr y ∈ K).card → Fin bR := fun y =>
      match (emb (inr y)).1 with | inr b => b | inl _ => ⟨0,hbR_pos⟩
    have hfA_eq : ∀ x, (emb (inl x)).1 = inl (fA x) := fun x => by
      dsimp only [fA]; cases h : (emb (inl x)).1 with
      | inl a => rfl
      | inr _ => exfalso; have := (hisL (inl x)).mpr rfl; rw [h] at this; cases this
    have hfY_eq : ∀ y, (emb (inr y)).1 = inr (fY y) := fun y => by
      dsimp only [fY]; cases h : (emb (inr y)).1 with
      | inr b => rfl
      | inl _ => exfalso; have := (hisL (inr y)).mp (by rw [h]; rfl); cases this
    refine card_bij (fun q _ => (fA q.1,fY q.2)) ?_ ?_ ?_
    · intro q hq; rw [mem_filter] at hq ⊢
      refine ⟨mem_univ _, ?_, ?_, ?_⟩
      · rw [← hfA_eq q.1]; exact Finset.mem_image_of_mem _ hq.2.1
      · rw [← hfY_eq q.2]; exact Finset.mem_image_of_mem _ hq.2.2.1
      · rw [← hfA_eq q.1,← hfY_eq q.2]; exact (hadj _ _).mp hq.2.2.2
    · intro q1 _ q2 _ h
      have h1 : inl (fA q1.1) = (inl (fA q2.1) : Fin aR ⊕ Fin bR) := congrArg inl (congrArg Prod.fst h)
      have h2 : inr (fY q1.2) = (inr (fY q2.2) : Fin aR ⊕ Fin bR) := congrArg inr (congrArg Prod.snd h)
      rw [← hfA_eq, ← hfA_eq] at h1; rw [← hfY_eq, ← hfY_eq] at h2
      exact Prod.ext (Sum.inl.inj (hinj_e h1)) (Sum.inr.inj (hinj_e h2))
    · intro p hp; rw [mem_filter] at hp
      obtain ⟨z1,hz1,hz1v⟩ := Finset.mem_image.mp hp.2.1; obtain ⟨z2,hz2,hz2v⟩ := Finset.mem_image.mp hp.2.2.1
      cases z1 with
      | inr y => exfalso; have := (hisL (inr y)).mp (by rw [hz1v]; rfl); cases this
      | inl x1 => cases z2 with
        | inl x => exfalso; have := (hisL (inl x)).mpr rfl; rw [hz2v] at this; cases this
        | inr y2 =>
          refine ⟨(x1,y2),mem_filter.mpr ⟨mem_univ _, hz1,hz2,(hadj _ _).mpr (by rw [hz1v, hz2v]; exact hp.2.2.2)⟩,?_⟩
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
      obtain ⟨⟨z, hz1,hz2⟩⟩ := (hS3c (iso.symm x) (iso.symm y) hxy').nonempty
      exact ⟨⟨iso z, fun h => hz1 ((iso.symm_apply_apply z).symm.trans (congrArg (fun q => iso.symm q) h)),fun h => hz2 ((iso.symm_apply_apply z).symm.trans (congrArg (fun q => iso.symm q) h))⟩⟩
    refine ⟨fun ⟨u, hu1,hu2⟩ ⟨v, hv1,hv2⟩ => ?_⟩
    obtain ⟨P⟩ := hS3c (iso.symm x) (iso.symm y) hxy'
      ⟨iso.symm u, fun h => hu1 (iso.symm.injective h),fun h => hu2 (iso.symm.injective h)⟩
      ⟨iso.symm v, fun h => hv1 (iso.symm.injective h),fun h => hv2 (iso.symm.injective h)⟩
    let hom : (H.induce (S : Set _)).induce {z | z ≠ iso.symm x ∧ z ≠ iso.symm y} →g (R.induce (K' : Set _)).induce {z | z ≠ x ∧ z ≠ y} :=
      { toFun := fun z => ⟨iso z.1,fun h => z.2.1 ((iso.symm_apply_apply z.1).symm.trans (congrArg (fun q => iso.symm q) h)),fun h => z.2.2 ((iso.symm_apply_apply z.1).symm.trans (congrArg (fun q => iso.symm q) h))⟩
        map_rel' := fun h => iso.map_rel_iff.mpr h }
    exact ⟨(P.map hom).copy (Subtype.ext (iso.apply_symm_apply u)) (Subtype.ext (iso.apply_symm_apply v))⟩
  · intro v hv; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv; have hdeg := hSdeg z hz
    have heq : (K'.filter (R.Adj (emb z).1)).card = (S.filter (H.Adj z)).card := by
      refine card_bij (fun w hw => emb.symm ⟨w, hK'sub (mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw; rw [mem_filter] at hw ⊢; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw.1
        rw [emb.symm_apply_apply]; exact ⟨hq, (hadj z q).mpr hw.2⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val (emb.symm.injective h)
      · intro q hq; rw [mem_filter] at hq
        exact ⟨(emb q).1,mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq.1,(hadj z q).mp hq.2⟩,emb.symm_apply_apply q⟩
    rw [heq]; exact hdeg
private lemma bud_of_pointwise_pen {V : Type*} [DecidableEq V]
    {K : Finset V} {u w pen : V → ℕ} {c B : ℕ} {env : List ℕ}
    (hpw : ∀ v ∈ K, c ≤ u v + env.getD (w v) 0 + pen v)
    (hpen : (∑ v ∈ K, pen v) ≤ B)
    (D2 : Finset V) (hsub : D2 ⊆ K) (hc : D2.card = 2) :
    (K.card - 2) * c ≤ (∑ v ∈ K \ D2,u v) + (∑ v ∈ K \ D2,env.getD (w v) 0) + B := by
  have hcard : (K \ D2).card = K.card - 2 := by rw [card_sdiff_of_subset hsub, hc]
  have hsum : (K.card - 2) * c ≤ (∑ v ∈ K \ D2,u v) + (∑ v ∈ K \ D2,env.getD (w v) 0) + (∑ v ∈ K \ D2,pen v) := by
    calc (K.card - 2) * c = ∑ _ ∈ K \ D2,c := by rw [Finset.sum_const, smul_eq_mul, hcard]
      _ ≤ ∑ v ∈ K \ D2,(u v + env.getD (w v) 0 + pen v) := sum_le_sum fun v hv => hpw v (mem_sdiff.mp hv).1
      _ = (∑ v ∈ K \ D2,u v) + (∑ v ∈ K \ D2,env.getD (w v) 0) + (∑ v ∈ K \ D2,pen v) := by rw [sum_add_distrib, sum_add_distrib]
  have hpen_le : (∑ v ∈ K \ D2,pen v) ≤ B := (sum_le_sum_of_subset sdiff_subset).trans hpen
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
    (hsideA : ∀ x1 x2 : Fin s, (eo (inl x1)).1.isLeft = (eo (inl x2)).1.isLeft)
    (hsideY : ∀ y1 y2 : Fin big, (eo (inr y1)).1.isLeft = (eo (inr y2)).1.isLeft)
    (hsideOpp : ∀ (x : Fin s) (y : Fin big),((eo (inl x)).1.isLeft ∧ (eo (inr y)).1.isRight) ∨ ((eo (inl x)).1.isRight ∧ (eo (inr y)).1.isLeft))
    (hdel2 : 2 ≤ delta) (hs_del : delta ≤ s) (hs_lt : s < m) (hs_big : s ≤ big)
    (hH2c : H.Connected ∧ ∀ v : Fin s ⊕ Fin big, (H.induce {z | z ≠ v}).Connected)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (inl x) (inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (inl x) (inr y)).card)
    {u cost1 cost2 : Fin aR ⊕ Fin bR → ℕ}
    (hu_min : ∀ v ∈ K, u_min ≤ u v)
    (hphiH : phi2 Finset.univ (fun z => u (eo z).1) < D * bipEdgesIn H Finset.univ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (hc1 : ∀ v ∈ K, cost1 v ≤ env1.getD (w v) 0) (hc2 : ∀ v ∈ K, cost2 v ≤ env2.getD (w v) 0)
    (hmono1 : ∀ i j, i ≤ j → j ≤ W0 → env1.getD i 0 ≤ env1.getD j 0)
    (hmono2 : ∀ i j, i ≤ j → j ≤ W0 → env2.getD i 0 ≤ env2.getD j 0)
    (hbud1 : ∀ D2 : Finset (Fin aR ⊕ Fin bR),D2 ⊆ K → D2.card = 2 → (K.card - 2) * c_num ≤ (∑ v ∈ K \ D2,u v) + (∑ v ∈ K \ D2,cost1 v) + B1)
    (hbud2 : ∀ D2 : Finset (Fin aR ⊕ Fin bR),D2 ⊆ K → D2.card = 2 → (K.card - 2) * c_num ≤ (∑ v ∈ K \ D2,u v) + (∑ v ∈ K \ D2,cost2 v) + B2)
    (hreq : req_max = 0 ∨ ∃ v ∈ K, req_max ≤ w v)
    (stA stY oa oj_raw oj_cap : List ℕ) (zh_tbls : List (List ℕ)) (st2cA st2cY : ℕ → ℕ → List ℕ)
    (hstA_len : W0 < stA.length) (hstY_len : W0 < stY.length) (hoa_len : W0 < oa.length) (hoj_raw_len : W0 < oj_raw.length)
    (hstA_chk : checkSameTradeTable m d W0 (delta - 1) 1 (s - (delta - 1)) stA = true)
    (hstY_chk : checkSameTradeTable m d W0 (delta - 1) 1 (s - (delta - 1) + 1) stY = true)
    (hoa_chk : checkOppTradeTable m d W0 (delta - 1) 2 (s - (delta - 1) + 1) false oa = true)
    (hoj_raw_chk : checkOppTradeTable m d W0 (delta - 1) 2 (s - (delta - 1) + 1) true oj_raw = true)
    (hoj_cap_ok : ∀ (x : Fin s) (y : Fin big),H.Adj (inl x) (inr y) →
      w (eo (inr y)).1 ≤ oj_raw.getD (w (eo (inl x)).1) 0 → w (eo (inl x)).1 ≤ oj_raw.getD (w (eo (inr y)).1) 0 →
      w (eo (inr y)).1 ≤ oj_cap.getD (w (eo (inl x)).1) W0 ∧ w (eo (inl x)).1 ≤ oj_cap.getD (w (eo (inr y)).1) W0)
    (hzh_len : ∀ kk, 1 ≤ kk → kk ≤ s → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_chk : ∀ kk, 1 ≤ kk → kk ≤ s → checkSameTradeTable m d W0 kk 1 1 (zh_tbls.getD kk []) = true)
    (hst2c_len : ∀ a0 t0,t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 → W0 < (st2cA a0 t0).length ∧ W0 < (st2cY a0 t0).length)
    (hst2c_chk : ∀ a0 t0,t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      checkSameTradeTable m d W0 (t0 - 1) 1 (a0 - t0 + 1) (st2cA a0 t0) = true ∧
      checkSameTradeTable m d W0 (t0 - 1) 1 (a0 - t0 + 2) (st2cY a0 t0) = true)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ))
    (hchk : checkCase1PairWit s big delta W0 D c_num u_min req_max env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub = true) : False := by
  have hKcard : K.card = s + big := by have := Fintype.card_congr eo; simp at this; omega
  have hdegH : ∀ v : Fin s ⊕ Fin big, delta ≤ (Finset.univ.filter fun q => H.Adj v q).card := by
    intro v; cases v with
    | inl x =>
      have heq : (Finset.univ.filter fun q => H.Adj (inl x) q).card = (Finset.univ.filter fun y : Fin big => H.Adj (inl x) (inr y)).card := by
        refine card_bij (fun q _ => match q with | inr y => y | inl _ => ⟨0,by omega⟩) ?_ ?_ ?_
        · intro q hq; rw [mem_filter] at hq ⊢; cases q with
          | inl _ => exfalso; rcases hHb _ _ hq.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
          | inr y => exact ⟨mem_univ _, hq.2⟩
        · intro q1 h1 q2 h2 h; rw [mem_filter] at h1 h2; cases q1 with
          | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
          | inr y1 => cases q2 with
            | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
            | inr y2 => exact congrArg inr h
        · intro y hy; rw [mem_filter] at hy; exact ⟨inr y, mem_filter.mpr ⟨mem_univ _, hy.2⟩,rfl⟩
      rw [heq]; exact hdegA x
    | inr y =>
      have heq : (Finset.univ.filter fun q => H.Adj (inr y) q).card = (Finset.univ.filter fun x : Fin s => H.Adj (inl x) (inr y)).card := by
        refine card_bij (fun q _ => match q with | inl x => x | inr _ => ⟨0,by omega⟩) ?_ ?_ ?_
        · intro q hq; rw [mem_filter] at hq ⊢; cases q with
          | inr _ => exfalso; rcases hHb _ _ hq.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
          | inl x => exact ⟨mem_univ _, hq.2.symm⟩
        · intro q1 h1 q2 h2 h; rw [mem_filter] at h1 h2; cases q1 with
          | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
          | inl x1 => cases q2 with
            | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
            | inl x2 => exact congrArg inl h
        · intro x hx; rw [mem_filter] at hx; exact ⟨inl x, mem_filter.mpr ⟨mem_univ _, hx.2.symm⟩,rfl⟩
      rw [heq]; exact hdegB y
  have hstA_prop : ∀ x1 x2 : Fin s, x1 ≠ x2 → w (eo (inl x2)).1 ≤ stA.getD (w (eo (inl x1)).1) 0 := by
    intro x1 x2 hne
    obtain ⟨ℓ, hℓ2,hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (inl x1) (inl x2) (fun h => hne (Sum.inl.inj h))
    obtain ⟨P0,_, hP0l⟩ := hPex 0 (by omega)
    have heven : ℓ % 2 = 0 := by have := (bip_walk_parity hHb P0).mp rfl; rw [hP0l] at this; omega
    obtain ⟨Pmax, hPmp, hPml⟩ := hPex (delta - 2) (by omega)
    have hwl := (walk_len_le_two_sides hHb Pmax hPmp).1 rfl rfl
    let l0 := ℓ / 2
    refine same_trade_of_table hw htrade_same stA hstA_chk (fun h => hne (Sum.inl.inj (eo.injective (Subtype.ext h)))) (hsideA x1 x2)
      (by have := hw (eo (inl x1)).1; omega) l0 (by omega) (by omega) (by omega) fun j hj => ?_
    obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp
    exact ⟨Q, hQp, by omega⟩
  have hstY_prop : ∀ y1 y2 : Fin big, y1 ≠ y2 → w (eo (inr y2)).1 ≤ stY.getD (w (eo (inr y1)).1) 0 := by
    intro y1 y2 hne
    obtain ⟨ℓ, hℓ2,hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (inr y1) (inr y2) (fun h => hne (Sum.inr.inj h))
    obtain ⟨P0,_, hP0l⟩ := hPex 0 (by omega)
    have heven : ℓ % 2 = 0 := by have := (bip_walk_parity hHb P0).mp rfl; rw [hP0l] at this; omega
    obtain ⟨Pmax, hPmp, hPml⟩ := hPex (delta - 2) (by omega)
    have hwl := (walk_len_le_two_sides hHb Pmax hPmp).2.1 rfl rfl
    let l0 := ℓ / 2
    refine same_trade_of_table hw htrade_same stY hstY_chk (fun h => hne (Sum.inr.inj (eo.injective (Subtype.ext h)))) (hsideY y1 y2)
      (by have := hw (eo (inr y1)).1; omega) l0 (by omega) (by omega) (by omega) fun j hj => ?_
    obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp
    exact ⟨Q, hQp, by omega⟩
  have hoa_prop : ∀ (x : Fin s) (y : Fin big),w (eo (inr y)).1 ≤ oa.getD (w (eo (inl x)).1) 0 ∧ w (eo (inl x)).1 ≤ oa.getD (w (eo (inr y)).1) 0 := by
    intro x y
    obtain ⟨ℓ, hℓ2,hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (inl x) (inr y) (by simp)
    obtain ⟨P0,_, hP0l⟩ := hPex 0 (by omega)
    have hodd : ℓ % 2 = 1 := by have hpar := bip_walk_parity hHb P0; have hne0 : ℓ % 2 ≠ 0 := (by intro h0; have := hpar.mpr (by rw [hP0l]; omega); simp at this); omega
    obtain ⟨Pmax, hPmp, hPml⟩ := hPex (delta - 2) (by omega)
    have hwl := (walk_len_le_two_sides hHb Pmax hPmp).2.2 (by simp)
    let l0 := (ℓ + 1) / 2
    rcases hsideOpp x y with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
    · exact opp_trade_of_table hw htrade_opp oa hoa_chk hxl hyr (by have := hw (eo (inl x)).1; omega) (by have := hw (eo (inr y)).1; omega) (fun h => by cases h) l0 (by omega) (by omega) (by omega) fun j hj => by
        obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
    · have h := opp_trade_of_table hw htrade_opp oa hoa_chk hyl hxr (by have := hw (eo (inr y)).1; omega) (by have := hw (eo (inl x)).1; omega) (fun h => by cases h) l0 (by omega) (by omega) (by omega) fun j hj => by
        obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q.reverse, hQp.reverse, by simp [hQl, hPl]; omega⟩
      exact ⟨h.2,h.1⟩
  have hoj_prop : ∀ (x : Fin s) (y : Fin big),H.Adj (inl x) (inr y) →
      w (eo (inr y)).1 ≤ oj_cap.getD (w (eo (inl x)).1) W0 ∧ w (eo (inl x)).1 ≤ oj_cap.getD (w (eo (inr y)).1) W0 := by
    intro x y hxy
    obtain ⟨ℓ, hℓ2,hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (inl x) (inr y) (by simp)
    obtain ⟨P0,_, hP0l⟩ := hPex 0 (by omega)
    have hodd : ℓ % 2 = 1 := by have hpar := bip_walk_parity hHb P0; have hne0 : ℓ % 2 ≠ 0 := (by intro h0; have := hpar.mpr (by rw [hP0l]; omega); simp at this); omega
    obtain ⟨Pmax, hPmp, hPml⟩ := hPex (delta - 2) (by omega)
    have hwl := (walk_len_le_two_sides hHb Pmax hPmp).2.2 (by simp)
    let l0 := (ℓ + 1) / 2
    have hraw : w (eo (inr y)).1 ≤ oj_raw.getD (w (eo (inl x)).1) 0 ∧ w (eo (inl x)).1 ≤ oj_raw.getD (w (eo (inr y)).1) 0 := by
      rcases hsideOpp x y with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
      · exact opp_trade_of_table hw htrade_opp oj_raw hoj_raw_chk hxl hyr (by have := hw (eo (inl x)).1; omega) (by have := hw (eo (inr y)).1; omega) (fun _ => (hadj _ _).mp hxy) l0 (by omega) (by omega) (by omega) fun j hj => by
          obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
      · have h := opp_trade_of_table hw htrade_opp oj_raw hoj_raw_chk hyl hxr (by have := hw (eo (inr y)).1; omega) (by have := hw (eo (inl x)).1; omega) (fun _ => ((hadj _ _).mp hxy).symm) l0 (by omega) (by omega) (by omega) fun j hj => by
          obtain ⟨P, hPp, hPl⟩ := hPex j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q.reverse, hQp.reverse, by simp [hQl, hPl]; omega⟩
        exact ⟨h.2,h.1⟩
    exact hoj_cap_ok x y hxy hraw.1 hraw.2
  let uH : Fin s ⊕ Fin big → ℕ := fun z => u (eo z).1
  have hne_od : (Finset.univ : Finset (Fin s ⊕ Fin big)).offDiag.Nonempty := by
    have h2 : 1 < (Finset.univ : Finset (Fin s ⊕ Fin big)).card := by simp; omega
    obtain ⟨z1,hz1,z2,hz2,hne⟩ := one_lt_card.mp h2
    exact ⟨(z1,z2),mem_offDiag.mpr ⟨hz1,hz2,hne⟩⟩
  obtain ⟨M, hM⟩ := max_of_nonempty (hne_od.image fun p => uH p.1 + uH p.2)
  have hmem := mem_of_max hM; rw [Finset.mem_image] at hmem
  obtain ⟨⟨z1,z2⟩,hp, hpeq⟩ := hmem; have hp' := mem_offDiag.mp hp; have hz12 : z1 ≠ z2 := hp'.2.2
  let D_H : Finset (Fin s ⊕ Fin big) := {z1,z2}
  let DA : Finset (Fin s) := Finset.univ.filter fun x => inl x ∈ D_H
  let DY : Finset (Fin big) := Finset.univ.filter fun y => inr y ∈ D_H
  let D2 : Finset (Fin aR ⊕ Fin bR) := {(eo z1).1,(eo z2).1}
  have hD_H_card : D_H.card = 2 := card_pair hz12
  have hdrop2 : DA.card + DY.card = 2 := by
    have heq : D_H.card = DA.card + DY.card := by
      have hdisj : Disjoint (DA.image inl) (DY.image inr) := Finset.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y, _, h⟩ := Finset.mem_image.mp h2; cases h
      have hun : D_H = DA.image inl ∪ DY.image inr := by ext z; cases z with | inl x => simp [DA] | inr y => simp [DY]
      rw [hun, card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_image_of_injective _ Sum.inr_injective]
    omega
  have hD2_sub : D2 ⊆ K := by intro v hv; simp only [D2,Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl; exact (eo z1).2; exact (eo z2).2
  have hD2_card : D2.card = 2 := card_pair (fun h => hz12 (eo.injective (Subtype.ext h)))
  have hsum_sdiff_eq : ∀ f : Fin aR ⊕ Fin bR → ℕ,
      (∑ v ∈ K \ D2,f v) = (∑ x ∈ Finset.univ \ DA, f (eo (inl x)).1) + (∑ y ∈ Finset.univ \ DY, f (eo (inr y)).1) := by
    intro f
    have h1 : (∑ v ∈ K \ D2,f v) = ∑ z ∈ Finset.univ \ D_H, f (eo z).1 := by
      symm; refine Finset.sum_bij (fun z _ => (eo z).1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro z hz; rw [mem_sdiff] at hz ⊢; refine ⟨(eo z).2,fun h => hz.2 ?_⟩
        simp only [D2,D_H, Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h; exact Or.inl (eo.injective (Subtype.ext h)); exact Or.inr (eo.injective (Subtype.ext h))
      · intro a _ b _ h; exact eo.injective (Subtype.ext h)
      · intro v hv; rw [mem_sdiff] at hv
        refine ⟨eo.symm ⟨v, hv.1⟩,mem_sdiff.mpr ⟨mem_univ _, fun h => hv.2 ?_⟩,congrArg Subtype.val (eo.apply_symm_apply ⟨v, hv.1⟩)⟩
        simp only [D2,D_H, Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h
        · left; exact congrArg Subtype.val ((eo.apply_symm_apply ⟨v, hv.1⟩).symm.trans (congrArg eo h))
        · right; exact congrArg Subtype.val ((eo.apply_symm_apply ⟨v, hv.1⟩).symm.trans (congrArg eo h))
    rw [h1]
    have hdisj : Disjoint ((Finset.univ \ DA).image inl) ((Finset.univ \ DY).image inr) :=
      Finset.disjoint_left.mpr fun z ha hb => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, _, h⟩ := Finset.mem_image.mp hb; cases h
    have hun : Finset.univ \ D_H = (Finset.univ \ DA).image inl ∪ (Finset.univ \ DY).image inr := by
      ext z; cases z with | inl x => simp [DA] | inr y => simp [DY]
    rw [hun, sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
  have hphi_eq_sdiff : phi2 Finset.univ uH = ∑ v ∈ K \ D2,u v := by
    have hsum_split : (∑ z : Fin s ⊕ Fin big, uH z) = (∑ z ∈ Finset.univ \ D_H, uH z) + (uH z1 + uH z2) := by
      rw [← sum_pair hz12,Finset.sum_sdiff (Finset.subset_univ D_H)]
    have hphi_val : phi2 Finset.univ uH = (∑ z : Fin s ⊕ Fin big, uH z) - (uH z1 + uH z2) := by unfold phi2; rw [hM, ← hpeq]; rfl
    have hsum_sdiff_u : (∑ z ∈ Finset.univ \ D_H, uH z) = ∑ v ∈ K \ D2,u v := by
      have h2 := hsum_sdiff_eq u
      have hdisj : Disjoint ((Finset.univ \ DA).image inl) ((Finset.univ \ DY).image inr) :=
        Finset.disjoint_left.mpr fun z ha hb => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, _, h⟩ := Finset.mem_image.mp hb; cases h
      have hun : Finset.univ \ D_H = (Finset.univ \ DA).image inl ∪ (Finset.univ \ DY).image inr := by
        ext z; cases z with | inl x => simp [DA] | inr y => simp [DY]
      rw [h2,hun, sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    omega
  have humin_lt : (s + big - 2) * u_min < D * bipEdgesIn H Finset.univ := by
    have h1 : (K.card - 2) * u_min ≤ ∑ v ∈ K \ D2,u v := by
      have hc : (K \ D2).card = K.card - 2 := by rw [card_sdiff_of_subset hD2_sub, hD2_card]
      calc (K.card - 2) * u_min = ∑ _ ∈ K \ D2,u_min := by rw [Finset.sum_const, smul_eq_mul, hc]
        _ ≤ ∑ v ∈ K \ D2,u v := sum_le_sum fun v hv => hu_min v (mem_sdiff.mp hv).1
    have hlt : ∑ v ∈ K \ D2,u v < D * bipEdgesIn H Finset.univ := by rw [← hphi_eq_sdiff]; exact hphiH
    rw [hKcard] at h1; omega
  have hrhs1 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ +
      (∑ x ∈ Finset.univ \ DA, cost1 (eo (inl x)).1) + (∑ y ∈ Finset.univ \ DY, cost1 (eo (inr y)).1) + B1 := by
    have h1 := hbud1 D2 hD2_sub hD2_card
    have hlt : ∑ v ∈ K \ D2,u v < D * bipEdgesIn H Finset.univ := by rw [← hphi_eq_sdiff]; exact hphiH
    rw [hKcard, hsum_sdiff_eq cost1] at h1; omega
  have hrhs2 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ +
      (∑ x ∈ Finset.univ \ DA, cost2 (eo (inl x)).1) + (∑ y ∈ Finset.univ \ DY, cost2 (eo (inr y)).1) + B2 := by
    have h1 := hbud2 D2 hD2_sub hD2_card
    have hlt : ∑ v ∈ K \ D2,u v < D * bipEdgesIn H Finset.univ := by rw [← hphi_eq_sdiff]; exact hphiH
    rw [hKcard, hsum_sdiff_eq cost2] at h1; omega
  refine close_case1_pair_wit hghlm htz hHb hdel2 (by omega) (by omega) hdegA hdegB
    env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY
    (fun x => hc1 _ (eo (inl x)).2) (fun y => hc1 _ (eo (inr y)).2) hmono1
    (fun x => hc2 _ (eo (inl x)).2) (fun y => hc2 _ (eo (inr y)).2) hmono2
    (fun x => hw _) (fun y => hw _)
    (by rcases hreq with rfl | ⟨v, hv, hvw⟩
        · exact Or.inl rfl
        · right; cases hz : eo.symm ⟨v, hv⟩ with
          | inl x => left; refine ⟨x, ?_⟩; have h1 : (eo (inl x)).1 = v := by rw [← hz]; exact congrArg Subtype.val (eo.apply_symm_apply ⟨v, hv⟩)
                     rwa [h1]
          | inr y => right; refine ⟨y, ?_⟩; have h1 : (eo (inr y)).1 = v := by rw [← hz]; exact congrArg Subtype.val (eo.apply_symm_apply ⟨v, hv⟩)
                     rwa [h1])
    hstA_prop hstY_prop hoa_prop hoj_prop hstA_len hstY_len hst2c_len hzh_len ?_ ?_ ?_ ?_ DA DY hdrop2 humin_lt hrhs1 hrhs2 t1 sub hchk
  · intro kk x1 x2 hne hk1 hks hpaths
    refine same_trade_of_table hw htrade_same (zh_tbls.getD kk []) (hzh_chk kk hk1 hks)
      (fun h => hne (Sum.inl.inj (eo.injective (Subtype.ext h)))) (hsideA x1 x2)
      (by have := hw (eo (inl x1)).1; have := (hzh_len kk hk1 hks).1; omega) 1 (le_refl 1) (le_refl 1) (le_refl 1) ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths (1 + j) (by omega) (by omega)
    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
  · intro kk y1 y2 hne hk1 hks hpaths
    refine same_trade_of_table hw htrade_same (zh_tbls.getD kk []) (hzh_chk kk hk1 hks)
      (fun h => hne (Sum.inr.inj (eo.injective (Subtype.ext h)))) (hsideY y1 y2)
      (by have := hw (eo (inr y1)).1; have := (hzh_len kk hk1 hks).1; omega) 1 (le_refl 1) (le_refl 1) (le_refl 1) ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths (1 + j) (by omega) (by omega)
    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
  · intro a0 t0 x1 x2 hne hta has ht2 h2t hpaths
    obtain ⟨l0,hl01,hl0hi, hps⟩ := hpaths
    refine same_trade_of_table hw htrade_same (st2cA a0 t0) (hst2c_chk a0 t0 hta has ht2 h2t).1
      (fun h => hne (Sum.inl.inj (eo.injective (Subtype.ext h)))) (hsideA x1 x2)
      (by have := hw (eo (inl x1)).1; have := (hst2c_len a0 t0 hta has ht2 h2t).1; omega) l0 hl01 (by omega) hl01 ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hps j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
  · intro a0 t0 y1 y2 hne hta has ht2 h2t hpaths
    obtain ⟨l0,hl01,hl0hi, hps⟩ := hpaths
    refine same_trade_of_table hw htrade_same (st2cY a0 t0) (hst2c_chk a0 t0 hta has ht2 h2t).2
      (fun h => hne (Sum.inr.inj (eo.injective (Subtype.ext h)))) (hsideY y1 y2)
      (by have := hw (eo (inr y1)).1; have := (hst2c_len a0 t0 hta has ht2 h2t).2; omega) l0 hl01 (by omega) hl01 ?_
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
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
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
    (hs_lt : min (Finset.univ.filter fun x : Fin aR => inl x ∈ K).card (Finset.univ.filter fun y : Fin bR => inr y ∈ K).card < m)
    (stA_fn stY_fn oa_fn oj_raw_fn : ℕ → List ℕ)
    (zh_tbls : List (List ℕ)) (st2cA st2cY : ℕ → ℕ → List ℕ)
    (hzh_len : ∀ kk, 1 ≤ kk → kk < m → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_chk : ∀ kk, 1 ≤ kk → kk < m → checkSameTradeTable m d W0 kk 1 1 (zh_tbls.getD kk []) = true)
    (hst2c_len : ∀ a0 t0,t0 ≤ a0 → a0 < m → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 → W0 < (st2cA a0 t0).length ∧ W0 < (st2cY a0 t0).length)
    (hst2c_chk : ∀ a0 t0,t0 ≤ a0 → a0 < m → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      checkSameTradeTable m d W0 (t0 - 1) 1 (a0 - t0 + 1) (st2cA a0 t0) = true ∧
      checkSameTradeTable m d W0 (t0 - 1) 1 (a0 - t0 + 2) (st2cY a0 t0) = true)
    (hdwd_ok : ∀ s : ℕ, delta ≤ s → s < m →
      W0 < (stA_fn s).length ∧ W0 < (stY_fn s).length ∧ W0 < (oa_fn s).length ∧ W0 < (oj_raw_fn s).length ∧
      checkSameTradeTable m d W0 (delta - 1) 1 (s - (delta - 1)) (stA_fn s) = true ∧
      checkSameTradeTable m d W0 (delta - 1) 1 (s - (delta - 1) + 1) (stY_fn s) = true ∧
      checkOppTradeTable m d W0 (delta - 1) 2 (s - (delta - 1) + 1) false (oa_fn s) = true ∧
      checkOppTradeTable m d W0 (delta - 1) 2 (s - (delta - 1) + 1) true (oj_raw_fn s) = true)
    (hstage_ok : ∀ s big : ℕ, delta ≤ s → s < m → s ≤ big → big ≤ aCap →
      s = min (Finset.univ.filter fun x : Fin aR => inl x ∈ K).card (Finset.univ.filter fun y : Fin bR => inr y ∈ K).card →
      big = max (Finset.univ.filter fun x : Fin aR => inl x ∈ K).card (Finset.univ.filter fun y : Fin bR => inr y ∈ K).card →
      ∃ t1 sub, checkCase1PairWit s big delta W0 D c_num u_min req_max env1 B1 env2 B2
        (stA_fn s) (stY_fn s) (oa_fn s) (listMin (oj_raw_fn s) oj_ov) zh_tbls st2cA st2cY t1 sub = true) : False := by
  obtain ⟨H0,emb0,hadj0,hisL0,hH0b, hKcard0,hE0eq, hdegH0,_, _⟩ := extract_bip_sub R hRb K
  let aK := (Finset.univ.filter fun x : Fin aR => inl x ∈ K).card
  let bK := (Finset.univ.filter fun y : Fin bR => inr y ∈ K).card
  have hKL0 : (K.filter (·.isLeft)).card = aK :=
    card_bij (fun v hv => match v with | inl x => x | inr _ => False.elim (by have := (mem_filter.mp hv).2; cases this))
      (fun v hv => by rw [mem_filter] at hv ⊢; cases v with | inl x => exact ⟨mem_univ _, hv.1⟩ | inr _ => cases hv.2)
      (fun v1 h1 v2 h2 h => by rw [mem_filter] at h1 h2; cases v1 with | inl _ => (cases v2 with | inl _ => exact congrArg inl h | inr _ => cases h2.2) | inr _ => cases h1.2)
      (fun x hx => by rw [mem_filter] at hx; exact ⟨inl x, mem_filter.mpr ⟨hx.2,rfl⟩,rfl⟩)
  have hKR0 : (K.filter (·.isRight)).card = bK :=
    card_bij (fun v hv => match v with | inr y => y | inl _ => False.elim (by have := (mem_filter.mp hv).2; cases this))
      (fun v hv => by rw [mem_filter] at hv ⊢; cases v with | inr y => exact ⟨mem_univ _, hv.1⟩ | inl _ => cases hv.2)
      (fun v1 h1 v2 h2 h => by rw [mem_filter] at h1 h2; cases v1 with | inr _ => (cases v2 with | inr _ => exact congrArg inr h | inl _ => cases h2.2) | inl _ => cases h1.2)
      (fun y hy => by rw [mem_filter] at hy; exact ⟨inr y, mem_filter.mpr ⟨hy.2,rfl⟩,rfl⟩)
  have haK_le : aK ≤ aCap := ((card_le_univ _).trans (by simp)).trans haR
  have hbK_le : bK ≤ aCap := ((card_le_univ _).trans (by simp)).trans hbR
  have haK_pos : 0 < aK := by
    by_contra h0; obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < K.card)
    obtain ⟨q, hq⟩ := card_pos.mp (by have := hKdeg v hv; omega : 0 < (K.filter (R.Adj v)).card)
    rw [mem_filter] at hq
    rcases hRb v q hq.2 with ⟨hl, _⟩ | ⟨_, hl⟩
    · cases v with | inl x => exact absurd (card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hv⟩⟩) (by omega) | inr _ => cases hl
    · cases q with | inl x => exact absurd (card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hq.1⟩⟩) (by omega) | inr _ => cases hl
  have hbK_pos : 0 < bK := by
    obtain ⟨x0,hx0⟩ := card_pos.mp haK_pos
    obtain ⟨q, hq⟩ := card_pos.mp (by have := hKdeg (inl x0) (mem_filter.mp hx0).2; omega : 0 < (K.filter (R.Adj (inl x0))).card)
    rw [mem_filter] at hq
    rcases hRb _ _ hq.2 with ⟨_, hr⟩ | ⟨hr, _⟩
    · cases q with | inl _ => cases hr | inr y => exact card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hq.1⟩⟩
    · cases hr
  have haK_del : delta ≤ aK := by
    obtain ⟨y0,hy0⟩ := card_pos.mp hbK_pos
    have hsub : K.filter (R.Adj (inr y0)) ⊆ K.filter (·.isLeft) := fun z hz => by
      rw [mem_filter] at hz ⊢; refine ⟨hz.1,?_⟩; rcases hRb _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩; cases hl; exact hl
    exact (hKdeg _ (mem_filter.mp hy0).2).trans ((card_le_card hsub).trans_eq hKL0)
  have hbK_del : delta ≤ bK := by
    obtain ⟨x0,hx0⟩ := card_pos.mp haK_pos
    have hsub : K.filter (R.Adj (inl x0)) ⊆ K.filter (·.isRight) := fun z hz => by
      rw [mem_filter] at hz ⊢; refine ⟨hz.1,?_⟩; rcases hRb _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩; exact hr; cases hr
    exact (hKdeg _ (mem_filter.mp hx0).2).trans ((card_le_card hsub).trans_eq hKR0)
  have hH0_2c := two_conn_of_iso emb0 hadj0 hKc hK2c
  have hbud1 := bud_of_pointwise_pen hpw1 hpen1
  have hbud2 := bud_of_pointwise_pen hpw2 hpen2
  have hoj_min : ∀ (s : ℕ) (hs1 : delta ≤ s) (hs2 : s < m) (x y : Fin aR ⊕ Fin bR),x ∈ K → y ∈ K → R.Adj x y →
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
    rw [heq1,heq2,hov1,hov2]
    exact ⟨le_min h1 (hoj_ov_ok x hx y hy hxy),le_min h2 (hoj_ov_ok y hy x hx hxy.symm)⟩
  by_cases hab : aK ≤ bK
  · have haK_lt : aK < m := by omega
    obtain ⟨t1,sub, hchk⟩ := hstage_ok aK bK haK_del haK_lt hab hbK_le (by omega) (by omega)
    have hdwd := hdwd_ok aK haK_del haK_lt
    have hphiH0 : phi2 Finset.univ (fun z => u (emb0 z).1) < D * bipEdgesIn H0 Finset.univ := by
      have heq : phi2 Finset.univ (fun z => u (emb0 z).1) = phi2 K u := by
        unfold phi2
        have hsum : (∑ z, u (emb0 z).1) = ∑ v ∈ K, u v :=
          Finset.sum_bij (fun z _ => (emb0 z).1) (fun z _ => (emb0 z).2) (fun _ _ _ _ h => emb0.injective (Subtype.ext h))
            (fun v hv => ⟨emb0.symm ⟨v, hv⟩,mem_univ _, congrArg Subtype.val (emb0.apply_symm_apply ⟨v, hv⟩)⟩) (fun _ _ => rfl)
        have himg : (Finset.univ.offDiag.image fun p => u (emb0 p.1).1 + u (emb0 p.2).1) = K.offDiag.image (fun p => u p.1 + u p.2) := by
          ext val; simp only [Finset.mem_image, mem_offDiag, mem_univ, true_and]
          constructor
          · rintro ⟨⟨z1,z2⟩,hne, rfl⟩; exact ⟨((emb0 z1).1,(emb0 z2).1),⟨(emb0 z1).2,(emb0 z2).2,fun h => hne (emb0.injective (Subtype.ext h))⟩,rfl⟩
          · rintro ⟨⟨v1,v2⟩,⟨hv1,hv2,hne⟩,rfl⟩; refine ⟨(emb0.symm ⟨v1,hv1⟩,emb0.symm ⟨v2,hv2⟩),fun h => hne (congrArg Subtype.val (emb0.symm.injective h)),?_⟩; simp only [emb0.apply_symm_apply]
        rw [hsum, himg]
      rw [heq, bipEdgesIn_univ_eq, ← hE0eq]; exact hKphi
    have hdegA0 : ∀ x : Fin aK, delta ≤ (Finset.univ.filter fun y : Fin bK => H0.Adj (inl x) (inr y)).card := fun x => by
      have h1 := hKdeg (emb0 (inl x)).1 (emb0 (inl x)).2; rw [← hdegH0 (inl x)] at h1
      have heq : (Finset.univ.filter fun q => H0.Adj (inl x) q).card = (Finset.univ.filter fun y : Fin bK => H0.Adj (inl x) (inr y)).card := by
        refine card_bij (fun q _ => match q with | inr y => y | inl _ => ⟨0,hbK_pos⟩) ?_ ?_ ?_
        · intro q hq; rw [mem_filter] at hq ⊢; cases q with
          | inl _ => exfalso; rcases hH0b _ _ hq.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          | inr y => exact ⟨mem_univ _, hq.2⟩
        · intro q1 h1 q2 h2 h; rw [mem_filter] at h1 h2; cases q1 with
          | inl _ => exfalso; rcases hH0b _ _ h1.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h'
          | inr y1 => cases q2 with | inl _ => exfalso; rcases hH0b _ _ h2.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h' | inr y2 => exact congrArg inr h
        · intro y hy; rw [mem_filter] at hy; exact ⟨inr y, mem_filter.mpr ⟨mem_univ _, hy.2⟩,rfl⟩
      omega
    have hdegB0 : ∀ y : Fin bK, delta ≤ (Finset.univ.filter fun x : Fin aK => H0.Adj (inl x) (inr y)).card := fun y => by
      have h1 := hKdeg (emb0 (inr y)).1 (emb0 (inr y)).2; rw [← hdegH0 (inr y)] at h1
      have heq : (Finset.univ.filter fun q => H0.Adj (inr y) q).card = (Finset.univ.filter fun x : Fin aK => H0.Adj (inl x) (inr y)).card := by
        refine card_bij (fun q _ => match q with | inl x => x | inr _ => ⟨0,haK_pos⟩) ?_ ?_ ?_
        · intro q hq; rw [mem_filter] at hq ⊢; cases q with
          | inr _ => exfalso; rcases hH0b _ _ hq.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
          | inl x => exact ⟨mem_univ _, hq.2.symm⟩
        · intro q1 h1 q2 h2 h; rw [mem_filter] at h1 h2; cases q1 with
          | inr _ => exfalso; rcases hH0b _ _ h1.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h'
          | inl x1 => cases q2 with | inr _ => exfalso; rcases hH0b _ _ h2.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h' | inl x2 => exact congrArg inl h
        · intro x hx; rw [mem_filter] at hx; exact ⟨inl x, mem_filter.mpr ⟨mem_univ _, hx.2.symm⟩,rfl⟩
      omega
    exact close_case1_oriented_m (m := m) (d := d) (delta := delta) (W0 := W0) (D := D) (c_num := c_num) (u_min := u_min) (req_max := req_max)
      hghlm htz hw htrade_same htrade_opp emb0 hadj0 hH0b
      (fun x1 x2 => by rw [(hisL0 (inl x1)).mpr rfl, (hisL0 (inl x2)).mpr rfl])
      (fun y1 y2 => by
        have h1 : (emb0 (inr y1)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL0 (inr y1)).mp h; cases this
        have h2 : (emb0 (inr y2)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL0 (inr y2)).mp h; cases this
        rw [h1,h2])
      (fun x y => Or.inl ⟨(hisL0 (inl x)).mpr rfl, by cases h : (emb0 (inr y)).1; exfalso; have := (hisL0 (inr y)).mp (by rw [h]; rfl); cases this; rfl⟩)
      hdel2 haK_del haK_lt hab hH0_2c hdegA0 hdegB0 hu_min hphiH0
      env1 B1 env2 B2 (fun v _ => le_refl _) (fun v _ => le_refl _)
      (fun i j hij hj => mono_of_checkMonoEnv hmono1 hij hj) (fun i j hij hj => mono_of_checkMonoEnv hmono2 hij hj)
      hbud1 hbud2 hreq (stA_fn aK) (stY_fn aK) (oa_fn aK) (oj_raw_fn aK) (listMin (oj_raw_fn aK) oj_ov) zh_tbls st2cA st2cY
      hdwd.1 hdwd.2.1 hdwd.2.2.1 hdwd.2.2.2.1 hdwd.2.2.2.2.1 hdwd.2.2.2.2.2.1 hdwd.2.2.2.2.2.2.1 hdwd.2.2.2.2.2.2.2
      (fun x y hxy h1 h2 => hoj_min aK haK_del haK_lt _ _ (emb0 (inl x)).2 (emb0 (inr y)).2 ((hadj0 _ _).mp hxy) h1 h2)
      (fun kk hk1 hks => hzh_len kk hk1 (by omega)) (fun kk hk1 hks => hzh_chk kk hk1 (by omega))
      (fun a0 t0 h1 h2 h3 h4 => hst2c_len a0 t0 h1 (by omega) h3 h4) (fun a0 t0 h1 h2 h3 h4 => hst2c_chk a0 t0 h1 (by omega) h3 h4)
      t1 sub hchk
  · have hbK_lt : bK < m := by omega
    obtain ⟨t1,sub, hchk⟩ := hstage_ok bK aK hbK_del hbK_lt (by omega) haK_le (by omega) (by omega)
    have hdwd := hdwd_ok bK hbK_del hbK_lt
    let H1 : SimpleGraph (Fin bK ⊕ Fin aK) := H0.comap Sum.swap
    let eo1 : (Fin bK ⊕ Fin aK) ≃ (K : Set (Fin aR ⊕ Fin bR)) := (Equiv.sumComm (Fin bK) (Fin aK)).trans emb0
    have hadj1 : ∀ u v, H1.Adj u v ↔ R.Adj (eo1 u).1 (eo1 v).1 := fun u v => hadj0 u.swap v.swap
    have hH1b : ∀ u v, H1.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := fun u v h => by
      rcases hH0b _ _ h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> cases u <;> cases v <;> simp at h1 h2 ⊢
    let hsw : H0 ≃g H1 := { toEquiv := Equiv.sumComm _ _, map_rel_iff' := fun {u v} => by show H0.Adj u.swap.swap v.swap.swap ↔ H0.Adj u v; simp }
    have hH1_2c : H1.Connected ∧ ∀ v, (H1.induce {z | z ≠ v}).Connected := by
      haveI : Nonempty (Fin bK ⊕ Fin aK) := ⟨inl ⟨0,by omega⟩⟩
      refine ⟨⟨fun u v => by obtain ⟨P⟩ := hH0_2c.1 u.swap v.swap; exact ⟨(P.map hsw.toHom).copy (by simp [hsw]) (by simp [hsw])⟩⟩,
        fun v => by
          haveI : Nonempty ↑{z : Fin bK ⊕ Fin aK | z ≠ v} := by
            obtain ⟨⟨z, hz⟩⟩ := (hH0_2c.2 v.swap).nonempty
            exact ⟨⟨z.swap, fun h => hz (by rw [← h, Sum.swap_swap])⟩⟩
          exact ⟨fun ⟨u1,hu1⟩ ⟨u2,hu2⟩ => by
            obtain ⟨P⟩ := hH0_2c.2 v.swap ⟨u1.swap, fun h => hu1 ((Equiv.sumComm _ _).injective h)⟩ ⟨u2.swap, fun h => hu2 ((Equiv.sumComm _ _).injective h)⟩
            let hm : (H0.induce {z | z ≠ v.swap}) →g (H1.induce {z | z ≠ v}) :=
              { toFun := fun ⟨z, hz⟩ => ⟨z.swap, fun h => hz (by rw [← h, Sum.swap_swap])⟩,map_rel' := fun h => hsw.map_rel_iff.mpr h }
            exact ⟨(P.map hm).copy (Subtype.ext (Sum.swap_swap u1)) (Subtype.ext (Sum.swap_swap u2))⟩⟩⟩
    have hE1eq : bipEdgesIn H1 Finset.univ = bipEdgesIn R K := by
      rw [bipEdgesIn_univ_eq, hE0eq]
      refine card_bij (fun p _ => (p.2,p.1)) (fun p hp => by rw [mem_filter] at hp ⊢; exact ⟨mem_univ _, hp.2.symm⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => by rw [mem_filter] at hp; exact ⟨(p.2,p.1),mem_filter.mpr ⟨mem_univ _, hp.2.symm⟩,rfl⟩)
    have hphiH1 : phi2 Finset.univ (fun z => u (eo1 z).1) < D * bipEdgesIn H1 Finset.univ := by
      have heq : phi2 Finset.univ (fun z => u (eo1 z).1) = phi2 K u := by
        unfold phi2
        have hsum : (∑ z, u (eo1 z).1) = ∑ v ∈ K, u v :=
          Finset.sum_bij (fun z _ => (eo1 z).1) (fun z _ => (eo1 z).2) (fun _ _ _ _ h => eo1.injective (Subtype.ext h))
            (fun v hv => ⟨eo1.symm ⟨v, hv⟩,mem_univ _, congrArg Subtype.val (eo1.apply_symm_apply ⟨v, hv⟩)⟩) (fun _ _ => rfl)
        have himg : (Finset.univ.offDiag.image fun p => u (eo1 p.1).1 + u (eo1 p.2).1) = K.offDiag.image (fun p => u p.1 + u p.2) := by
          ext val; simp only [Finset.mem_image, mem_offDiag, mem_univ, true_and]
          constructor
          · rintro ⟨⟨z1,z2⟩,hne, rfl⟩; exact ⟨((eo1 z1).1,(eo1 z2).1),⟨(eo1 z1).2,(eo1 z2).2,fun h => hne (eo1.injective (Subtype.ext h))⟩,rfl⟩
          · rintro ⟨⟨v1,v2⟩,⟨hv1,hv2,hne⟩,rfl⟩; refine ⟨(eo1.symm ⟨v1,hv1⟩,eo1.symm ⟨v2,hv2⟩),fun h => hne (congrArg Subtype.val (eo1.symm.injective h)),?_⟩; simp only [eo1.apply_symm_apply]
        rw [hsum, himg]
      rw [heq, hE1eq]; exact hKphi
    have hdegA1 : ∀ x : Fin bK, delta ≤ (Finset.univ.filter fun y : Fin aK => H1.Adj (inl x) (inr y)).card := fun x => by
      have h1 := hKdeg (emb0 (inr x)).1 (emb0 (inr x)).2; rw [← hdegH0 (inr x)] at h1
      have heq : (Finset.univ.filter fun q => H0.Adj (inr x) q).card = (Finset.univ.filter fun y : Fin aK => H1.Adj (inl x) (inr y)).card := by
        refine card_bij (fun q _ => match q with | inl y => y | inr _ => ⟨0,haK_pos⟩) ?_ ?_ ?_
        · intro q hq; rw [mem_filter] at hq ⊢; cases q with
          | inr _ => exfalso; rcases hH0b _ _ hq.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
          | inl y => exact ⟨mem_univ _, hq.2⟩
        · intro q1 h1 q2 h2 h; rw [mem_filter] at h1 h2; cases q1 with
          | inr _ => exfalso; rcases hH0b _ _ h1.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h'
          | inl y1 => cases q2 with | inr _ => exfalso; rcases hH0b _ _ h2.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h' | inl y2 => exact congrArg inl h
        · intro y hy; rw [mem_filter] at hy; exact ⟨inl y, mem_filter.mpr ⟨mem_univ _, hy.2⟩,rfl⟩
      omega
    have hdegB1 : ∀ y : Fin aK, delta ≤ (Finset.univ.filter fun x : Fin bK => H1.Adj (inl x) (inr y)).card := fun y => by
      have h1 := hKdeg (emb0 (inl y)).1 (emb0 (inl y)).2; rw [← hdegH0 (inl y)] at h1
      have heq : (Finset.univ.filter fun q => H0.Adj (inl y) q).card = (Finset.univ.filter fun x : Fin bK => H1.Adj (inl x) (inr y)).card := by
        refine card_bij (fun q _ => match q with | inr x => x | inl _ => ⟨0,hbK_pos⟩) ?_ ?_ ?_
        · intro q hq; rw [mem_filter] at hq ⊢; cases q with
          | inl _ => exfalso; rcases hH0b _ _ hq.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          | inr x => exact ⟨mem_univ _, hq.2.symm⟩
        · intro q1 h1 q2 h2 h; rw [mem_filter] at h1 h2; cases q1 with
          | inl _ => exfalso; rcases hH0b _ _ h1.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h'
          | inr x1 => cases q2 with | inl _ => exfalso; rcases hH0b _ _ h2.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h' | inr x2 => exact congrArg inr h
        · intro x hx; rw [mem_filter] at hx; exact ⟨inr x, mem_filter.mpr ⟨mem_univ _, hx.2.symm⟩,rfl⟩
      omega
    exact close_case1_oriented_m (m := m) (d := d) (delta := delta) (W0 := W0) (D := D) (c_num := c_num) (u_min := u_min) (req_max := req_max)
      hghlm htz hw htrade_same htrade_opp eo1 hadj1 hH1b
      (fun x1 x2 => by
        have h1 : (eo1 (inl x1)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL0 (inr x1)).mp h; cases this
        have h2 : (eo1 (inl x2)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL0 (inr x2)).mp h; cases this
        rw [h1,h2])
      (fun y1 y2 => by simp only [eo1,Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr]; rw [(hisL0 (inl y1)).mpr rfl, (hisL0 (inl y2)).mpr rfl])
      (fun x y => Or.inr ⟨by simp only [eo1,Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl]; cases h : (emb0 (inr x)).1; exfalso; have := (hisL0 (inr x)).mp (by rw [h]; rfl); cases this; rfl, by simp only [eo1,Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr]; exact (hisL0 (inl y)).mpr rfl⟩)
      hdel2 hbK_del hbK_lt (by omega) hH1_2c hdegA1 hdegB1 hu_min hphiH1
      env1 B1 env2 B2 (fun v _ => le_refl _) (fun v _ => le_refl _)
      (fun i j hij hj => mono_of_checkMonoEnv hmono1 hij hj) (fun i j hij hj => mono_of_checkMonoEnv hmono2 hij hj)
      hbud1 hbud2 hreq (stA_fn bK) (stY_fn bK) (oa_fn bK) (oj_raw_fn bK) (listMin (oj_raw_fn bK) oj_ov) zh_tbls st2cA st2cY
      hdwd.1 hdwd.2.1 hdwd.2.2.1 hdwd.2.2.2.1 hdwd.2.2.2.2.1 hdwd.2.2.2.2.2.1 hdwd.2.2.2.2.2.2.1 hdwd.2.2.2.2.2.2.2
      (fun x y hxy h1 h2 => hoj_min bK hbK_del hbK_lt _ _ (eo1 (inl x)).2 (eo1 (inr y)).2 ((hadj1 _ _).mp hxy) h1 h2)
      (fun kk hk1 hks => hzh_len kk hk1 (by omega)) (fun kk hk1 hks => hzh_chk kk hk1 (by omega))
      (fun a0 t0 h1 h2 h3 h4 => hst2c_len a0 t0 h1 (by omega) h3 h4) (fun a0 t0 h1 h2 h3 h4 => hst2c_chk a0 t0 h1 (by omega) h3 h4)
      t1 sub hchk
private abbrev W2 := ℕ × ℕ × List (ℕ × ℕ × ℕ)
private lemma wit_of_list_all {P : W2 → Bool}
    {wits : List W2} (hall : wits.all P = true)
    (lo hi big : ℕ) (hlo : lo ≤ big) (hhi : big ≤ hi)
    (hcov : (List.range (hi + 1 - lo)).all (fun i => wits.any fun w => w.1 == lo + i) = true) :
    ∃ t1 sub, P (big, t1,sub) = true := by
  have h1 := List.all_eq_true.mp hcov (big - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (big - lo) = big by omega, List.any_eq_true] at h1
  obtain ⟨⟨b, t1,sub⟩,hmem, hbeq⟩ := h1; have hbe : b = big := beq_iff_eq.mp hbeq; subst hbe
  exact ⟨t1,sub, List.all_eq_true.mp hall (b, t1,sub) hmem⟩
private def df_7_1 : List (List ℕ) := [[0,1,2,3,4,6,8,9,12,16,17,18,19,24,25,32,33,34,35,36],[38,48,49,50,51,64,66,68,70,72,76,96,98,100,102,128,129,132,136,137],[140,144,145,152,153,192,196,200,204]]
private lemma cov_7_1 : ∀ mk : ℕ, mk < 1 <<< (7 + 1) → isDfreeMask (7 + 1) 1 mk = true → ∃ c ∈ df_7_1,mk ∈ c :=
  dfree_cover_of_tree (7 + 1) 1 df_7_1 (by decide)
private abbrev sTT := checkSameTradeTable
private abbrev oTT := checkOppTradeTable
private abbrev cST := @checkSameTradeTable_of_fast
private abbrev cOT := @checkOppTradeTable_of_fast

lemma s2 : sTT 7 1 3 2 1 4 [3,3,2,1] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s4 : sTT 7 1 4 1 1 1 [4,3,2,1,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s6 : sTT 7 1 4 4 2 2 [4,1,0,0,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s7 : sTT 7 1 4 5 2 2 [4,0,0,0,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s65 : sTT 7 1 4 2 1 1 [4,3,2,1,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s66 : sTT 7 1 4 3 1 1 [4,3,2,1,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s67 : sTT 7 1 4 4 1 1 [4,2,2,0,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s68 : sTT 7 1 4 5 1 1 [4,1,0,0,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s69 : sTT 7 1 4 6 1 1 [4,0,0,0,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s70 : sTT 7 1 4 1 1 2 [4,4,4,4,4] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s71 : sTT 7 1 4 2 1 2 [4,3,2,1,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s72 : sTT 7 1 4 2 1 3 [4,3,2,1,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s73 : sTT 7 1 4 3 1 2 [4,3,2,1,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s74 : sTT 7 1 4 3 1 3 [4,3,2,1,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s75 : sTT 7 1 4 4 1 2 [4,2,2,0,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s76 : sTT 7 1 4 3 1 4 [4,3,2,1,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s77 : sTT 7 1 4 4 1 3 [4,2,2,0,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma s78 : sTT 7 1 4 5 1 2 [4,1,0,0,0] = true := cST _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma o2 : oTT 7 1 4 3 2 4 true [4,2,2,0,0] = true := cOT _ _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma o19 : oTT 7 1 4 4 2 2 false [4,2,1,0,0] = true := cOT _ _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma o20 : oTT 7 1 4 4 2 2 true [4,2,1,0,0] = true := cOT _ _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma o21 : oTT 7 1 4 4 2 3 false [4,2,1,0,0] = true := cOT _ _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
lemma o22 : oTT 7 1 4 4 2 3 true [4,2,1,0,0] = true := cOT _ _ _ _ _ _ _ df_7_1 _ cov_7_1 (by decide)
def zhTbls_7_1_4 : List (List ℕ) := [[4,4,4,4,4],[4,3,2,1,0],[4,3,2,1,0],[4,3,2,1,0],[4,2,2,0,0],[4,1,0,0,0],[4,0,0,0,0]]
def st2cA_7_1_4 (a1 t1 : ℕ) : List ℕ :=
  match a1,t1 with
  | 2,2 => [4,3,2,1,0]
  | 3,3 => [4,3,2,1,0]
  | 4,3 => [4,3,2,1,0]
  | 4,4 => [4,3,2,1,0]
  | 5,4 => [4,3,2,1,0]
  | 5,5 => [4,2,2,0,0]
  | 6,4 => [4,3,2,1,0]
  | 6,5 => [4,2,2,0,0]
  | 6,6 => [4,1,0,0,0]
  | _, _ => [4,4,4,4,4]
def st2cY_7_1_4 (a1 t1 : ℕ) : List ℕ :=
  match a1,t1 with
  | 2,2 => [4,4,4,4,4]
  | 3,3 => [4,3,2,1,0]
  | 4,3 => [4,3,2,1,0]
  | 4,4 => [4,3,2,1,0]
  | 5,4 => [4,3,2,1,0]
  | 5,5 => [4,2,2,0,0]
  | 6,4 => [4,3,2,1,0]
  | 6,5 => [4,2,2,0,0]
  | 6,6 => [4,1,0,0,0]
  | _, _ => [4,4,4,4,4]
lemma ok_zh_len_7_1_4 (kk : ℕ) (hk1 : 1 ≤ kk) (hkm : kk < 7) :
    4 < (zhTbls_7_1_4.getD kk []).length ∧ kk < zhTbls_7_1_4.length := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
lemma ok_zh_chk_7_1_4 (kk : ℕ) (hk1 : 1 ≤ kk) (hkm : kk < 7) : sTT 7 1 4 kk 1 1 (zhTbls_7_1_4.getD kk []) = true := by
  have hk : kk = 1 ∨ kk = 2 ∨ kk = 3 ∨ kk = 4 ∨ kk = 5 ∨ kk = 6 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s4
  · exact s65
  · exact s66
  · exact s67
  · exact s68
  · exact s69
lemma ok_st2c_len_7_1_4 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ham : a0 < 7) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    4 < (st2cA_7_1_4 a0 t0).length ∧ 4 < (st2cY_7_1_4 a0 t0).length := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 ∨ a0 = 6 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 := by omega
    rcases ht with rfl <;> decide
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl <;> decide
  · have ht : t0 = 4 ∨ t0 = 5 := by omega
    rcases ht with rfl | rfl <;> decide
  · have ht : t0 = 4 ∨ t0 = 5 ∨ t0 = 6 := by omega
    rcases ht with rfl | rfl | rfl <;> decide
lemma ok_st2c_chk_7_1_4 (a0 t0 : ℕ) (hta : t0 ≤ a0) (ham : a0 < 7) (ht2 : 2 ≤ t0) (h2t : a0 + 2 ≤ 2 * t0) :
    sTT 7 1 4 (t0 - 1) 1 (a0 - t0 + 1) (st2cA_7_1_4 a0 t0) = true ∧
    sTT 7 1 4 (t0 - 1) 1 (a0 - t0 + 2) (st2cY_7_1_4 a0 t0) = true := by
  have ha : a0 = 2 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 ∨ a0 = 6 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · have ht : t0 = 2 := by omega
    rcases ht with rfl
    · exact ⟨s4,s70⟩
  · have ht : t0 = 3 := by omega
    rcases ht with rfl
    · exact ⟨s65,s71⟩
  · have ht : t0 = 3 ∨ t0 = 4 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s71,s72⟩
    · exact ⟨s66,s73⟩
  · have ht : t0 = 4 ∨ t0 = 5 := by omega
    rcases ht with rfl | rfl
    · exact ⟨s73,s74⟩
    · exact ⟨s67,s75⟩
  · have ht : t0 = 4 ∨ t0 = 5 ∨ t0 = 6 := by omega
    rcases ht with rfl | rfl | rfl
    · exact ⟨s74,s76⟩
    · exact ⟨s75,s77⟩
    · exact ⟨s68,s78⟩
def stA_7_1_4_5 (s : ℕ) : List ℕ := match s with
  | 5 => [4,2,2,0,0]
  | 6 => [4,2,2,0,0]
  | _ => [4,4,4,4,4]
def stY_7_1_4_5 (s : ℕ) : List ℕ := match s with
  | 5 => [4,2,2,0,0]
  | 6 => [4,2,2,0,0]
  | _ => [4,4,4,4,4]
def oa_7_1_4_5 (s : ℕ) : List ℕ := match s with
  | 5 => [4,2,1,0,0]
  | 6 => [4,2,1,0,0]
  | _ => [4,4,4,4,4]
def ojRaw_7_1_4_5 (s : ℕ) : List ℕ := match s with
  | 5 => [4,2,1,0,0]
  | 6 => [4,2,1,0,0]
  | _ => [4,4,4,4,4]
lemma ok_dwd_7_1_4_5 : ∀ s, 5 ≤ s → s < 7 → 4 < (stA_7_1_4_5 s).length ∧ 4 < (stY_7_1_4_5 s).length ∧ 4 < (oa_7_1_4_5 s).length ∧ 4 < (ojRaw_7_1_4_5 s).length ∧ sTT 7 1 4 4 1 (s - 4) (stA_7_1_4_5 s) = true ∧ sTT 7 1 4 4 1 (s - 4 + 1) (stY_7_1_4_5 s) = true ∧ oTT 7 1 4 4 2 (s - 4 + 1) false (oa_7_1_4_5 s) = true ∧ oTT 7 1 4 4 2 (s - 4 + 1) true (ojRaw_7_1_4_5 s) = true := by
  intro s h1 h2; interval_cases s
  · exact ⟨by decide, by decide, by decide, by decide, s67,s75,o19,o20⟩
  · exact ⟨by decide, by decide, by decide, by decide, s75,s77,o21,o22⟩
def ojOv_b714_16 : List ℕ := [4,4,4,4,4]
def chk_b714_16 (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 5 4 10000 60571 40001 0 [20570,20570,20570,20570,20570] 0 [3334,13334,20570,20570,20570] 67474 (stA_7_1_4_5 s) (stY_7_1_4_5 s) (oa_7_1_4_5 s) (listMin (ojRaw_7_1_4_5 s) ojOv_b714_16) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 w.2.1 w.2.2
lemma w5_0_b714_16 : ([(5,0,[]),(6,0,[]),(7,0,[]),(8,0,[]),(9,0,[]),(10,0,[]),(11,0,[]),(12,0,[]),(13,5,[])] : List W2).all (chk_b714_16 5) = true := by decide
lemma w6_0_b714_16 : ([(6,0,[]),(7,0,[]),(8,0,[]),(9,5,[])] : List W2).all (chk_b714_16 6) = true := by decide
lemma w6_1_b714_16 : ([(10,5,[]),(11,5,[]),(12,5,[]),(13,5,[])] : List W2).all (chk_b714_16 6) = true := by decide
lemma w6_2_b714_16 : ([(14,5,[]),(15,5,[]),(16,5,[]),(17,5,[])] : List W2).all (chk_b714_16 6) = true := by decide
lemma w6_3_b714_16_c0 : ((List.range 1).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 6 18 5 4 10000 60571 40001 0 [20570,20570,20570,20570,20570] 0 [3334,13334,20570,20570,20570] 67474 (stA_7_1_4_5 6) (stY_7_1_4_5 6) (oa_7_1_4_5 6) (listMin (ojRaw_7_1_4_5 6) ojOv_b714_16) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 5 [(6,18,6)] (6 + ia) (18 + ib)) = true := by decide
lemma w6_3_b714_16 : ([(18,5,[(6,18,6)])] : List W2).all (chk_b714_16 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b714_16]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w6_3_b714_16_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 18) (List.mem_range.mpr (by omega))
  rw [show 6 + (a1 - 6) = a1 by omega, show 18 + (b1 - 18) = b1 by omega] at h1; exact h1
lemma w6_4_b714_16_c0 : ((List.range 1).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 6 19 5 4 10000 60571 40001 0 [20570,20570,20570,20570,20570] 0 [3334,13334,20570,20570,20570] 67474 (stA_7_1_4_5 6) (stY_7_1_4_5 6) (oa_7_1_4_5 6) (listMin (ojRaw_7_1_4_5 6) ojOv_b714_16) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 5 [(6,19,6)] (6 + ia) (19 + ib)) = true := by decide
lemma w6_4_b714_16 : ([(19,5,[(6,19,6)])] : List W2).all (chk_b714_16 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b714_16]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w6_4_b714_16_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 19) (List.mem_range.mpr (by omega))
  rw [show 6 + (a1 - 6) = a1 by omega, show 19 + (b1 - 19) = b1 by omega] at h1; exact h1
lemma ok_stage_b714_16 (s big : ℕ) (hs1 : 5 ≤ s) (hs2 : s < 7) (hb1 : s ≤ big) (hb2 : big ≤ 19) (hnskip : ¬ (s = 5 ∧ 14 ≤ big)) :
    ∃ t1 sub, checkCase1PairWit s big 5 4 10000 60571 40001 0 [20570,20570,20570,20570,20570] 0 [3334,13334,20570,20570,20570] 67474
      (stA_7_1_4_5 s) (stY_7_1_4_5 s) (oa_7_1_4_5 s) (listMin (ojRaw_7_1_4_5 s) ojOv_b714_16)
      zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 t1 sub = true := by
  have hs : s = 5 ∨ s = 6 := by omega
  rcases hs with rfl | rfl
  · exact wit_of_list_all w5_0_b714_16 5 13 big (by omega) (by omega) (by decide)
  · by_cases hch_0 : big ≤ 9
    · exact wit_of_list_all w6_0_b714_16 6 9 big (by omega) hch_0 (by decide)
    ·
      by_cases hch_1 : big ≤ 13
      · exact wit_of_list_all w6_1_b714_16 10 13 big (by omega) hch_1 (by decide)
      ·
        by_cases hch_2 : big ≤ 17
        · exact wit_of_list_all w6_2_b714_16 14 17 big (by omega) hch_2 (by decide)
        ·
          by_cases hch_3 : big ≤ 18
          · exact wit_of_list_all w6_3_b714_16 18 18 big (by omega) hch_3 (by decide)
          ·
            exact wit_of_list_all w6_4_b714_16 19 19 big (by omega) (by omega) (by decide)
def ojOv_b714_17 : List ℕ := [4,2,1,0,0]
def chk_b714_17 (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 5 4 10000 60271 40001 0 [20270,20270,20270,20270,20270] 0 [3250,13250,20270,20270,20270] 72560 (stA_7_1_4_5 s) (stY_7_1_4_5 s) (oa_7_1_4_5 s) (listMin (ojRaw_7_1_4_5 s) ojOv_b714_17) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 w.2.1 w.2.2
lemma w5_0_b714_17 : ([(5,0,[]),(6,0,[]),(7,0,[]),(8,0,[]),(9,0,[]),(10,0,[]),(11,0,[]),(12,0,[])] : List W2).all (chk_b714_17 5) = true := by decide
lemma w6_0_b714_17 : ([(6,0,[]),(7,0,[]),(8,0,[]),(9,5,[])] : List W2).all (chk_b714_17 6) = true := by decide
lemma w6_1_b714_17 : ([(10,5,[]),(11,5,[]),(12,5,[]),(13,5,[])] : List W2).all (chk_b714_17 6) = true := by decide
lemma w6_2_b714_17 : ([(14,5,[])] : List W2).all (chk_b714_17 6) = true := by decide
lemma w6_3_b714_17_c0 : ((List.range 1).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 6 15 5 4 10000 60271 40001 0 [20270,20270,20270,20270,20270] 0 [3250,13250,20270,20270,20270] 72560 (stA_7_1_4_5 6) (stY_7_1_4_5 6) (oa_7_1_4_5 6) (listMin (ojRaw_7_1_4_5 6) ojOv_b714_17) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 5 [(6,15,6)] (6 + ia) (15 + ib)) = true := by decide
lemma w6_3_b714_17 : ([(15,5,[(6,15,6)])] : List W2).all (chk_b714_17 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b714_17]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w6_3_b714_17_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 15) (List.mem_range.mpr (by omega))
  rw [show 6 + (a1 - 6) = a1 by omega, show 15 + (b1 - 15) = b1 by omega] at h1; exact h1
lemma w6_4_b714_17_c0 : ((List.range 1).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 6 16 5 4 10000 60271 40001 0 [20270,20270,20270,20270,20270] 0 [3250,13250,20270,20270,20270] 72560 (stA_7_1_4_5 6) (stY_7_1_4_5 6) (oa_7_1_4_5 6) (listMin (ojRaw_7_1_4_5 6) ojOv_b714_17) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 5 [(6,16,6)] (6 + ia) (16 + ib)) = true := by decide
lemma w6_4_b714_17 : ([(16,5,[(6,16,6)])] : List W2).all (chk_b714_17 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b714_17]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w6_4_b714_17_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 16) (List.mem_range.mpr (by omega))
  rw [show 6 + (a1 - 6) = a1 by omega, show 16 + (b1 - 16) = b1 by omega] at h1; exact h1
lemma w6_5_b714_17_c0 : ((List.range 1).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 6 17 5 4 10000 60271 40001 0 [20270,20270,20270,20270,20270] 0 [3250,13250,20270,20270,20270] 72560 (stA_7_1_4_5 6) (stY_7_1_4_5 6) (oa_7_1_4_5 6) (listMin (ojRaw_7_1_4_5 6) ojOv_b714_17) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 5 [(6,17,6)] (6 + ia) (17 + ib)) = true := by decide
lemma w6_5_b714_17 : ([(17,5,[(6,17,6)])] : List W2).all (chk_b714_17 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b714_17]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w6_5_b714_17_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 17) (List.mem_range.mpr (by omega))
  rw [show 6 + (a1 - 6) = a1 by omega, show 17 + (b1 - 17) = b1 by omega] at h1; exact h1
lemma w6_6_b714_17_c0 : ((List.range 1).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 6 18 5 4 10000 60271 40001 0 [20270,20270,20270,20270,20270] 0 [3250,13250,20270,20270,20270] 72560 (stA_7_1_4_5 6) (stY_7_1_4_5 6) (oa_7_1_4_5 6) (listMin (ojRaw_7_1_4_5 6) ojOv_b714_17) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 5 [(6,18,6)] (6 + ia) (18 + ib)) = true := by decide
lemma w6_6_b714_17 : ([(18,5,[(6,18,6)])] : List W2).all (chk_b714_17 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b714_17]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w6_6_b714_17_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 18) (List.mem_range.mpr (by omega))
  rw [show 6 + (a1 - 6) = a1 by omega, show 18 + (b1 - 18) = b1 by omega] at h1; exact h1
lemma ok_stage_b714_17 (s big : ℕ) (hs1 : 5 ≤ s) (hs2 : s < 7) (hb1 : s ≤ big) (hb2 : big ≤ 19) (hnskip : ¬ ((s = 5 ∧ 13 ≤ big) ∨ (s = 6 ∧ 19 ≤ big))) :
    ∃ t1 sub, checkCase1PairWit s big 5 4 10000 60271 40001 0 [20270,20270,20270,20270,20270] 0 [3250,13250,20270,20270,20270] 72560
      (stA_7_1_4_5 s) (stY_7_1_4_5 s) (oa_7_1_4_5 s) (listMin (ojRaw_7_1_4_5 s) ojOv_b714_17)
      zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 t1 sub = true := by
  have hs : s = 5 ∨ s = 6 := by omega
  rcases hs with rfl | rfl
  · exact wit_of_list_all w5_0_b714_17 5 12 big (by omega) (by omega) (by decide)
  · by_cases hch_0 : big ≤ 9
    · exact wit_of_list_all w6_0_b714_17 6 9 big (by omega) hch_0 (by decide)
    ·
      by_cases hch_1 : big ≤ 13
      · exact wit_of_list_all w6_1_b714_17 10 13 big (by omega) hch_1 (by decide)
      ·
        by_cases hch_2 : big ≤ 14
        · exact wit_of_list_all w6_2_b714_17 14 14 big (by omega) hch_2 (by decide)
        ·
          by_cases hch_3 : big ≤ 15
          · exact wit_of_list_all w6_3_b714_17 15 15 big (by omega) hch_3 (by decide)
          ·
            by_cases hch_4 : big ≤ 16
            · exact wit_of_list_all w6_4_b714_17 16 16 big (by omega) hch_4 (by decide)
            ·
              by_cases hch_5 : big ≤ 17
              · exact wit_of_list_all w6_5_b714_17 17 17 big (by omega) hch_5 (by decide)
              ·
                exact wit_of_list_all w6_6_b714_17 18 18 big (by omega) (by omega) (by decide)
def ojOv_b714_20 : List ℕ := [4,2,1,0,0]
def chk_b714_20 (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 5 4 10000 59217 40001 0 [19216,19216,19216,19216,19216] 0 [3667,13667,19216,19216,19216] 140928 (stA_7_1_4_5 s) (stY_7_1_4_5 s) (oa_7_1_4_5 s) (listMin (ojRaw_7_1_4_5 s) ojOv_b714_20) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 w.2.1 w.2.2
lemma w5_0_b714_20 : ([(5,0,[]),(6,0,[]),(7,0,[]),(8,0,[]),(9,0,[]),(10,0,[]),(11,0,[]),(12,0,[])] : List W2).all (chk_b714_20 5) = true := by decide
lemma w6_0_b714_20 : ([(6,0,[]),(7,0,[]),(8,0,[])] : List W2).all (chk_b714_20 6) = true := by decide
lemma ok_stage_b714_20 (s big : ℕ) (hs1 : 5 ≤ s) (hs2 : s < 7) (hb1 : s ≤ big) (hb2 : big ≤ 19) (hnskip : ¬ ((s = 5 ∧ 13 ≤ big) ∨ (s = 6 ∧ 9 ≤ big))) :
    ∃ t1 sub, checkCase1PairWit s big 5 4 10000 59217 40001 0 [19216,19216,19216,19216,19216] 0 [3667,13667,19216,19216,19216] 140928
      (stA_7_1_4_5 s) (stY_7_1_4_5 s) (oa_7_1_4_5 s) (listMin (ojRaw_7_1_4_5 s) ojOv_b714_20)
      zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 t1 sub = true := by
  have hs : s = 5 ∨ s = 6 := by omega
  rcases hs with rfl | rfl
  · exact wit_of_list_all w5_0_b714_20 5 12 big (by omega) (by omega) (by decide)
  · exact wit_of_list_all w6_0_b714_20 6 8 big (by omega) (by omega) (by decide)
def ojOv_b714_hi : List ℕ := [4,1,0,0,0]
def chk_b714_hi (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 5 4 10000 58378 40001 0 [18377,18377,18377,18377,18377] 0 [5815,10544,18377,18377,18377] 69951 (stA_7_1_4_5 s) (stY_7_1_4_5 s) (oa_7_1_4_5 s) (listMin (ojRaw_7_1_4_5 s) ojOv_b714_hi) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 w.2.1 w.2.2
lemma w5_0_b714_hi : ([(5,0,[]),(6,0,[]),(7,0,[]),(8,0,[]),(9,0,[]),(10,0,[]),(11,0,[]),(12,0,[]),(13,5,[]),(14,5,[]),(15,5,[]),(16,5,[]),(17,5,[]),(18,5,[]),(19,5,[])] : List W2).all (chk_b714_hi 5) = true := by decide
lemma w6_0_b714_hi : ([(6,0,[]),(7,0,[]),(8,0,[])] : List W2).all (chk_b714_hi 6) = true := by decide
lemma w6_1_b714_hi_c0 : ((List.range 1).all fun ia => (List.range 4).all fun ib => checkCase1PairCell 6 9 5 4 10000 58378 40001 0 [18377,18377,18377,18377,18377] 0 [5815,10544,18377,18377,18377] 69951 (stA_7_1_4_5 6) (stY_7_1_4_5 6) (oa_7_1_4_5 6) (listMin (ojRaw_7_1_4_5 6) ojOv_b714_hi) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 6 [] (6 + ia) (6 + ib)) = true := by decide
lemma w6_1_b714_hi : ([(9,6,[])] : List W2).all (chk_b714_hi 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b714_hi]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w6_1_b714_hi_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 6) (List.mem_range.mpr (by omega))
  rw [show 6 + (a1 - 6) = a1 by omega, show 6 + (b1 - 6) = b1 by omega] at h1; exact h1
lemma w6_2_b714_hi_c0 : ((List.range 1).all fun ia => (List.range 5).all fun ib => checkCase1PairCell 6 10 5 4 10000 58378 40001 0 [18377,18377,18377,18377,18377] 0 [5815,10544,18377,18377,18377] 69951 (stA_7_1_4_5 6) (stY_7_1_4_5 6) (oa_7_1_4_5 6) (listMin (ojRaw_7_1_4_5 6) ojOv_b714_hi) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 6 [] (6 + ia) (6 + ib)) = true := by decide
lemma w6_2_b714_hi : ([(10,6,[])] : List W2).all (chk_b714_hi 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b714_hi]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w6_2_b714_hi_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 6) (List.mem_range.mpr (by omega))
  rw [show 6 + (a1 - 6) = a1 by omega, show 6 + (b1 - 6) = b1 by omega] at h1; exact h1
lemma w6_3_b714_hi_c0 : ((List.range 1).all fun ia => (List.range 6).all fun ib => checkCase1PairCell 6 11 5 4 10000 58378 40001 0 [18377,18377,18377,18377,18377] 0 [5815,10544,18377,18377,18377] 69951 (stA_7_1_4_5 6) (stY_7_1_4_5 6) (oa_7_1_4_5 6) (listMin (ojRaw_7_1_4_5 6) ojOv_b714_hi) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 6 [] (6 + ia) (6 + ib)) = true := by decide
lemma w6_3_b714_hi : ([(11,6,[])] : List W2).all (chk_b714_hi 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b714_hi]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w6_3_b714_hi_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 6) (List.mem_range.mpr (by omega))
  rw [show 6 + (a1 - 6) = a1 by omega, show 6 + (b1 - 6) = b1 by omega] at h1; exact h1
lemma w6_4_b714_hi_c0 : ((List.range 1).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 6 12 5 4 10000 58378 40001 0 [18377,18377,18377,18377,18377] 0 [5815,10544,18377,18377,18377] 69951 (stA_7_1_4_5 6) (stY_7_1_4_5 6) (oa_7_1_4_5 6) (listMin (ojRaw_7_1_4_5 6) ojOv_b714_hi) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 5 [(6,12,6)] (6 + ia) (12 + ib)) = true := by decide
lemma w6_4_b714_hi : ([(12,5,[(6,12,6)])] : List W2).all (chk_b714_hi 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b714_hi]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w6_4_b714_hi_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 12) (List.mem_range.mpr (by omega))
  rw [show 6 + (a1 - 6) = a1 by omega, show 12 + (b1 - 12) = b1 by omega] at h1; exact h1
lemma w6_5_b714_hi_c0 : ((List.range 1).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 6 13 5 4 10000 58378 40001 0 [18377,18377,18377,18377,18377] 0 [5815,10544,18377,18377,18377] 69951 (stA_7_1_4_5 6) (stY_7_1_4_5 6) (oa_7_1_4_5 6) (listMin (ojRaw_7_1_4_5 6) ojOv_b714_hi) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 5 [(6,13,6)] (6 + ia) (13 + ib)) = true := by decide
lemma w6_5_b714_hi : ([(13,5,[(6,13,6)])] : List W2).all (chk_b714_hi 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b714_hi]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w6_5_b714_hi_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 13) (List.mem_range.mpr (by omega))
  rw [show 6 + (a1 - 6) = a1 by omega, show 13 + (b1 - 13) = b1 by omega] at h1; exact h1
lemma w6_6_b714_hi_c0 : ((List.range 1).all fun ia => (List.range 1).all fun ib => checkCase1PairCell 6 14 5 4 10000 58378 40001 0 [18377,18377,18377,18377,18377] 0 [5815,10544,18377,18377,18377] 69951 (stA_7_1_4_5 6) (stY_7_1_4_5 6) (oa_7_1_4_5 6) (listMin (ojRaw_7_1_4_5 6) ojOv_b714_hi) zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 5 [(6,14,6)] (6 + ia) (14 + ib)) = true := by decide
lemma w6_6_b714_hi : ([(14,5,[(6,14,6)])] : List W2).all (chk_b714_hi 6) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, chk_b714_hi]
  refine checkCase1PairWit_of_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) fun a1 b1 ha1 ha2 hb1 hb2 => ?_
  simp at ha1 ha2 hb1 hb2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp w6_6_b714_hi_c0 (a1 - 6) (List.mem_range.mpr (by omega))) (b1 - 14) (List.mem_range.mpr (by omega))
  rw [show 6 + (a1 - 6) = a1 by omega, show 14 + (b1 - 14) = b1 by omega] at h1; exact h1
lemma ok_stage_b714_hi (s big : ℕ) (hs1 : 5 ≤ s) (hs2 : s < 7) (hb1 : s ≤ big) (hb2 : big ≤ 19) (hnskip : ¬ (s = 6 ∧ 15 ≤ big)) :
    ∃ t1 sub, checkCase1PairWit s big 5 4 10000 58378 40001 0 [18377,18377,18377,18377,18377] 0 [5815,10544,18377,18377,18377] 69951
      (stA_7_1_4_5 s) (stY_7_1_4_5 s) (oa_7_1_4_5 s) (listMin (ojRaw_7_1_4_5 s) ojOv_b714_hi)
      zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4 t1 sub = true := by
  have hs : s = 5 ∨ s = 6 := by omega
  rcases hs with rfl | rfl
  · exact wit_of_list_all w5_0_b714_hi 5 19 big (by omega) (by omega) (by decide)
  · by_cases hch_0 : big ≤ 8
    · exact wit_of_list_all w6_0_b714_hi 6 8 big (by omega) hch_0 (by decide)
    ·
      by_cases hch_1 : big ≤ 9
      · exact wit_of_list_all w6_1_b714_hi 9 9 big (by omega) hch_1 (by decide)
      ·
        by_cases hch_2 : big ≤ 10
        · exact wit_of_list_all w6_2_b714_hi 10 10 big (by omega) hch_2 (by decide)
        ·
          by_cases hch_3 : big ≤ 11
          · exact wit_of_list_all w6_3_b714_hi 11 11 big (by omega) hch_3 (by decide)
          ·
            by_cases hch_4 : big ≤ 12
            · exact wit_of_list_all w6_4_b714_hi 12 12 big (by omega) hch_4 (by decide)
            ·
              by_cases hch_5 : big ≤ 13
              · exact wit_of_list_all w6_5_b714_hi 13 13 big (by omega) hch_5 (by decide)
              ·
                exact wit_of_list_all w6_6_b714_hi 14 14 big (by omega) (by omega) (by decide)
lemma close_case2_voss7 {a b : ℕ} (hjvz : JacksonVZ)
    {R : SimpleGraph (Fin a ⊕ Fin b)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    {K : Finset (Fin a ⊕ Fin b)}
    (hKc : (R.induce (K : Set (Fin a ⊕ Fin b))).Connected)
    (hK2c : ∀ x : (K : Set (Fin a ⊕ Fin b)),((R.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected)
    (hdeg5 : ∀ v ∈ K, 5 ≤ (K.filter (R.Adj v)).card)
    (hmin7 : 7 ≤ min (Finset.univ.filter fun x : Fin a => inl x ∈ K).card (Finset.univ.filter fun y : Fin b => inr y ∈ K).card) : False := by
  obtain ⟨H, emb, hadj, _, hHb, _, _, hdegH, _, _⟩ := extract_bip_sub R hRb K
  have hH2c := two_conn_of_iso emb hadj hKc hK2c
  have hdegA : ∀ x, 5 ≤ (Finset.univ.filter fun y => H.Adj (inl x) (inr y)).card := fun x => by
    have h1 := hdeg5 (emb (inl x)).1 (emb (inl x)).2; rw [← hdegH (inl x)] at h1
    have hle : (Finset.univ.filter fun q => H.Adj (inl x) q).card ≤ (Finset.univ.filter fun y => H.Adj (inl x) (inr y)).card :=
      card_le_card_of_injOn (fun q => match q with | inr y => y | inl _ => ⟨0,by omega⟩)
        (fun q hq => by rw [Finset.mem_coe, mem_filter] at hq ⊢; cases q with | inl _ => exfalso; rcases hHb _ _ hq.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h | inr y => exact ⟨mem_univ _, hq.2⟩)
        (fun q1 h1 q2 h2 h => by rw [Finset.mem_coe, mem_filter] at h1 h2; cases q1 with | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h' | inr _ => cases q2 with | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h' | inr _ => exact congrArg inr h)
    omega
  have hdegB : ∀ y, 5 ≤ (Finset.univ.filter fun x => H.Adj (inl x) (inr y)).card := fun y => by
    have h1 := hdeg5 (emb (inr y)).1 (emb (inr y)).2; rw [← hdegH (inr y)] at h1
    have hle : (Finset.univ.filter fun q => H.Adj (inr y) q).card ≤ (Finset.univ.filter fun x => H.Adj (inl x) (inr y)).card :=
      card_le_card_of_injOn (fun q => match q with | inl x => x | inr _ => ⟨0,by omega⟩)
        (fun q hq => by rw [Finset.mem_coe, mem_filter] at hq ⊢; cases q with | inr _ => exfalso; rcases hHb _ _ hq.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h | inl x => exact ⟨mem_univ _, hq.2.symm⟩)
        (fun q1 h1 q2 h2 h => by rw [Finset.mem_coe, mem_filter] at h1 h2; cases q1 with | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h' | inl _ => cases q2 with | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h' | inl _ => exact congrArg inl h)
    omega
  obtain ⟨k, hk7,hcyc⟩ := hjvz.2 7 _ _ (by omega) (by omega) (by omega) H hHb hH2c hdegA hdegB
  have hHR : H ⊑ R := ⟨⟨⟨fun z => (emb z).1,fun h => (hadj _ _).mp h⟩,fun _ _ h => emb.injective (Subtype.ext h)⟩⟩
  exact hRf k hk7 (hcyc.trans hHR)
private lemma card_univ_isLeft (a b : ℕ) : (Finset.univ.filter fun v : Fin a ⊕ Fin b => v.isLeft).card = a := by
  calc (Finset.univ.filter fun v : Fin a ⊕ Fin b => v.isLeft).card
      = (Finset.univ : Finset (Fin a)).card :=
        (card_bij (fun (i : Fin a) _ => (inl i : Fin a ⊕ Fin b))
          (fun _ _ => mem_filter.mpr ⟨mem_univ _, rfl⟩) (fun _ _ _ _ h => Sum.inl.inj h)
          (fun v hv => by cases v with | inl i => exact ⟨i, mem_univ _, rfl⟩ | inr _ => simp at hv)).symm
    _ = a := by simp
private lemma card_univ_isRight (a b : ℕ) : (Finset.univ.filter fun v : Fin a ⊕ Fin b => v.isRight).card = b := by
  calc (Finset.univ.filter fun v : Fin a ⊕ Fin b => v.isRight).card
      = (Finset.univ : Finset (Fin b)).card :=
        (card_bij (fun (j : Fin b) _ => (inr j : Fin a ⊕ Fin b))
          (fun _ _ => mem_filter.mpr ⟨mem_univ _, rfl⟩) (fun _ _ _ _ h => Sum.inr.inj h)
          (fun v hv => by cases v with | inr j => exact ⟨j, mem_univ _, rfl⟩ | inl _ => simp at hv)).symm
    _ = b := by simp

lemma j1_cherry_gen_ext {a b : ℕ} {R : SimpleGraph (Fin a ⊕ Fin b)} {w : Fin a ⊕ Fin b → ℕ}
    (S E : Finset (Fin a ⊕ Fin b)) (hE_sub : E ⊆ S) (D ds k_deg : ℕ)
    (hdeg : ∀ x ∈ E, k_deg ≤ (S.filter (R.Adj x)).card)
    (hno_share : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Disjoint (S.filter (R.Adj x)) (S.filter (R.Adj y)))
    (hk_ds : ∀ x ∈ E, k_deg * ds ≤ D * w x) :
    ∃ (N_all : Finset (Fin a ⊕ Fin b)),
      N_all ⊆ S ∧ N_all.card = E.card * k_deg ∧
      (∀ v ∈ N_all, ∃ x ∈ E, R.Adj x v) ∧
      (∀ (T E' : Finset (Fin a ⊕ Fin b)),T ⊆ N_all → (∀ v ∈ T, ∀ x ∈ E, R.Adj x v → x ∈ E') → T.card ≤ E'.card * k_deg) ∧
      (∀ (we : Fin a ⊕ Fin b → ℕ),
        (∀ v ∈ S, we v = (if v ∈ E then D * w v - k_deg * ds else D * w v) + (if v ∈ N_all then ds else 0)) →
        ∑ v ∈ S, we v = D * ∑ v ∈ S, w v) := by
  let N0 : Fin a ⊕ Fin b → Finset (Fin a ⊕ Fin b) := fun x =>
    if hx : x ∈ E then Classical.choose (Finset.exists_subset_card_eq (hdeg x hx)) else ∅
  have hN0_sub : ∀ x ∈ E, N0 x ⊆ S.filter (R.Adj x) := fun x hx => by
    dsimp only [N0]; rw [dif_pos hx]; exact (Classical.choose_spec (Finset.exists_subset_card_eq (hdeg x hx))).1
  have hN0_card : ∀ x ∈ E, (N0 x).card = k_deg := fun x hx => by
    dsimp only [N0]; rw [dif_pos hx]; exact (Classical.choose_spec (Finset.exists_subset_card_eq (hdeg x hx))).2
  let N_all := E.biUnion N0
  have hNall_sub : N_all ⊆ S := fun v hv => by
    rcases mem_biUnion.mp hv with ⟨x, hx, hxv⟩; exact (mem_filter.mp (hN0_sub x hx hxv)).1
  have hdisj_N0 : (E : Set _).PairwiseDisjoint N0 := fun x hx y hy hne =>
    Disjoint.mono (hN0_sub x hx) (hN0_sub y hy) (hno_share x hx y hy hne)
  have hNall_card : N_all.card = E.card * k_deg := by
    rw [card_biUnion hdisj_N0,sum_congr rfl fun x hx => hN0_card x hx]; simp
  refine ⟨N_all, hNall_sub, hNall_card, ?_, ?_, ?_⟩
  · intro v hv; rcases mem_biUnion.mp hv with ⟨x, hx, hxv⟩; exact ⟨x, hx, (mem_filter.mp (hN0_sub x hx hxv)).2⟩
  · intro T E' hTN hTE'
    have hsub : T ⊆ (E ∩ E').biUnion N0 := fun v hv => by
      rcases mem_biUnion.mp (hTN hv) with ⟨x, hx, hxv⟩
      exact mem_biUnion.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hTE' v hv x hx (mem_filter.mp (hN0_sub x hx hxv)).2⟩,hxv⟩
    calc T.card ≤ ((E ∩ E').biUnion N0).card := card_le_card hsub
      _ = ∑ x ∈ E ∩ E', (N0 x).card := card_biUnion (fun x hx y hy hne => hdisj_N0 (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hne)
      _ = (E ∩ E').card * k_deg := by rw [sum_congr rfl fun x hx => hN0_card x (Finset.mem_inter.mp hx).1]; simp
      _ ≤ E'.card * k_deg := Nat.mul_le_mul_right k_deg (card_le_card Finset.inter_subset_right)
  · intro we hwe; rw [sum_congr rfl hwe, sum_add_distrib]
    have hE_sum : (∑ v ∈ S, if v ∈ E then D * w v - k_deg * ds else D * w v) + E.card * (k_deg * ds) = D * ∑ v ∈ S, w v := by
      have hpart : ∑ v ∈ S, (if v ∈ E then D * w v - k_deg * ds else D * w v) =
          (∑ v ∈ E, (D * w v - k_deg * ds)) + ∑ v ∈ S \ E, D * w v := by
        rw [← Finset.sum_sdiff hE_sub, add_comm]
        congr 1
        · exact sum_congr rfl fun v hv => if_pos hv
        · exact sum_congr rfl fun v hv => if_neg (mem_sdiff.mp hv).2
      have hpart_w : D * ∑ v ∈ S, w v = (∑ v ∈ E, D * w v) + ∑ v ∈ S \ E, D * w v := by
        rw [Finset.mul_sum, ← Finset.sum_sdiff hE_sub, add_comm]
      have hE_add : (∑ v ∈ E, (D * w v - k_deg * ds)) + E.card * (k_deg * ds) = ∑ v ∈ E, D * w v := by
        rw [← sum_congr rfl fun v hv => Nat.sub_add_cancel (hk_ds v hv),sum_add_distrib, Finset.sum_const, smul_eq_mul]
      rw [hpart, hpart_w]; omega
    have hsum2 : ∑ v ∈ S, (if v ∈ N_all then ds else 0) = N_all.card * ds := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hNall_sub, Finset.sum_const, smul_eq_mul]
    rw [hsum2,hNall_card]; have : E.card * k_deg * ds = E.card * (k_deg * ds) := by ring
    omega
lemma same_side_of_common_nbr {a b : ℕ} {R : SimpleGraph (Fin a ⊕ Fin b)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {x y z : Fin a ⊕ Fin b} (hxz : R.Adj x z) (hyz : R.Adj y z) : x.isLeft = y.isLeft := by
  rcases hRb x z hxz with ⟨h1,h1'⟩ | ⟨h1,h1'⟩ <;> rcases hRb y z hyz with ⟨h2,h2'⟩ | ⟨h2,h2'⟩
  · rw [h1,h2]
  · cases z <;> simp at h1' h2'
  · cases z <;> simp at h1' h2'
  · cases x <;> cases y <;> simp at h1 h2 ⊢
private lemma bip_ghlm_opp_paths {aR bR delta : ℕ}
    (hghlm : BipGHLM)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    {K : Finset (Fin aR ⊕ Fin bR)}
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdel3 : 3 ≤ delta)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (hK4 : 4 ≤ K.card)
    (x : Fin aR ⊕ Fin bR) (hx : x ∈ K) (y : Fin aR ⊕ Fin bR) (hy : y ∈ K) (hxy : R.Adj x y) :
    ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + delta - 2 ≤ 6 ∧
      ∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1 := by
  obtain ⟨H, emb, hadj, hisL, hHb, hKcard, _, hdegH, _, _⟩ := extract_bip_sub R hRb K
  have hH2c := two_conn_of_iso emb hadj hKc hK2c
  let ux := emb.symm ⟨x, hx⟩; let uy := emb.symm ⟨y, hy⟩
  have hne : ux ≠ uy := fun h => hxy.ne (congrArg Subtype.val (emb.symm.injective h))
  obtain ⟨ℓ, hℓ2,hpaths⟩ := bipghlm_in_2conn hghlm H hHb hH2c (delta := delta) (by omega)
    (fun v => by rw [hdegH v]; exact hKdeg (emb v).1 (emb v).2) (by omega) ux uy hne
  have hdiff : ux.isLeft ≠ uy.isLeft := by
    have h1 := hisL ux; have h2 := hisL uy; rw [emb.apply_symm_apply] at h1 h2
    rcases hRb x y hxy with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
    · intro h; have hxL : ux.isLeft = true := h1.mp hxl; have hyL : uy.isLeft = true := h ▸ hxL
      have := h2.mpr hyL; cases y <;> simp at this hyr
    · intro h; have hyL : uy.isLeft = true := h2.mp hyl; have hxL : ux.isLeft = true := h.symm ▸ hyL
      have := h1.mpr hxL; cases x <;> simp at this hxr
  obtain ⟨P0,_, hP0l⟩ := hpaths 0 (by omega)
  have hodd : ℓ % 2 = 1 := by
    have hpar := bip_walk_parity hHb P0; rw [hP0l, Nat.add_zero] at hpar
    cases hux : ux.isLeft <;> cases huy : uy.isLeft <;> simp [hux, huy] at hdiff hpar <;> omega
  let l0 := (ℓ + 1) / 2
  have hlift : ∀ j, j < delta - 1 → ∃ Q : R.Walk x y, Q.IsPath ∧ Q.length = 2 * (l0 + j) - 1 := by
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths j hj; obtain ⟨Q0,hQ0p, hQ0l⟩ := lift_walk_emb emb hadj P hPp
    have hx_eq : (emb ux).1 = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)
    have hy_eq : (emb uy).1 = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩)
    let Q := Q0.copy hx_eq hy_eq
    refine ⟨Q, by rw [Walk.isPath_def, Walk.support_copy]; exact hQ0p.support_nodup, ?_⟩
    rw [Walk.length_copy, hQ0l, hPl]; omega
  have hl0_hi : l0 + delta - 2 ≤ 6 := by
    by_contra hgt; push_neg at hgt
    obtain ⟨Q, hQp, hQl⟩ := hlift (delta - 2) (by omega)
    exact hRf (l0 + delta - 2) (by omega) (cycle_of_path_and_adj hxy (l0 + delta - 2) (by omega) Q hQp (by omega))
  exact ⟨l0,by omega, hl0_hi, fun ell h1 h2 => by
    obtain ⟨Q, hQp, hQl⟩ := hlift (ell - l0) (by omega)
    exact ⟨Q, hQp, by omega⟩⟩
private lemma opp_trade_of_table_lr {a b m d W k l0_min l0_max : ℕ}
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
    (tbl : List ℕ) (hchk : checkOppTradeTable m d W k l0_min l0_max true tbl = true)
    {x y : Fin a ⊕ Fin b} (hxl : x.isLeft) (hyr : y.isRight)
    (hWlen : W < tbl.length)
    (l0 : ℕ) (hl1 : l0_min ≤ l0) (hl2 : l0 ≤ l0_max) (hl_pos : 1 ≤ l0)
    (hadj : R.Adj x y)
    (hpaths : ∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + k - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) :
    w y ≤ tbl.getD (w x) W := by
  have h1 := (opp_trade_of_table hw htrade tbl hchk hxl hyr (by have := hw x; omega) (by have := hw y; omega)
    (fun _ => hadj) l0 hl1 hl2 hl_pos (fun j hj => hpaths (l0 + j) (by omega) (by omega))).1
  have hwx : w x < tbl.length := by have := hw x; omega
  rw [List.getD_eq_getElem _ _ hwx] at h1 ⊢; exact h1
private lemma opp_trade_of_table_rl {a b m d W k l0_min l0_max : ℕ}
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
    (tbl : List ℕ) (hchk : checkOppTradeTable m d W k l0_min l0_max true tbl = true)
    {x y : Fin a ⊕ Fin b} (hxl : x.isLeft) (hyr : y.isRight)
    (hWlen : W < tbl.length)
    (l0 : ℕ) (hl1 : l0_min ≤ l0) (hl2 : l0 ≤ l0_max) (hl_pos : 1 ≤ l0)
    (hadj : R.Adj x y)
    (hpaths : ∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + k - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) :
    w x ≤ tbl.getD (w y) W := by
  have h1 := (opp_trade_of_table hw htrade tbl hchk hxl hyr (by have := hw x; omega) (by have := hw y; omega)
    (fun _ => hadj) l0 hl1 hl2 hl_pos (fun j hj => hpaths (l0 + j) (by omega) (by omega))).2
  have hwy : w y < tbl.length := by have := hw y; omega
  rw [List.getD_eq_getElem _ _ hwy] at h1 ⊢; exact h1


lemma one_or_two_sided_N_card {a b : ℕ} {R : SimpleGraph (Fin a ⊕ Fin b)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K1 S_hi N : Finset (Fin a ⊕ Fin b)) (hSsub : S_hi ⊆ K1) (hdisj_SN : Disjoint S_hi N)
    (hdeg4 : ∀ v ∈ K1,4 ≤ (K1.filter (R.Adj v)).card)
    (hSN : ∀ x ∈ S_hi, ∀ y ∈ K1,R.Adj x y → y ∈ N)
    (hSne : S_hi.Nonempty) :
    (4 ≤ N.card ∧ S_hi.card ≤ max a b) ∨ (8 ≤ N.card ∧ S_hi.card ≤ a + b - 8) := by
  by_cases hL : (S_hi.filter fun v => v.isLeft).Nonempty
  · by_cases hR : (S_hi.filter fun v => v.isRight).Nonempty
    · right
      rcases hL with ⟨xL, hxL⟩; rcases hR with ⟨xR, hxR⟩
      have hxL' := mem_filter.mp hxL; have hxR' := mem_filter.mp hxR
      have hNL : K1.filter (R.Adj xL) ⊆ N.filter fun v => v.isRight := fun y hy => by
        rw [mem_filter] at hy ⊢; refine ⟨hSN xL hxL'.1 y hy.1 hy.2,?_⟩
        rcases hRb xL y hy.2 with ⟨_, h⟩ | ⟨h, _⟩; exact h; cases xL <;> simp at hxL' h
      have hNR : K1.filter (R.Adj xR) ⊆ N.filter fun v => v.isLeft := fun y hy => by
        rw [mem_filter] at hy ⊢; refine ⟨hSN xR hxR'.1 y hy.1 hy.2,?_⟩
        rcases hRb xR y hy.2 with ⟨h, _⟩ | ⟨_, h⟩; cases xR <;> simp at hxR' h; exact h
      have hdisj : Disjoint (N.filter fun v => v.isRight) (N.filter fun v => v.isLeft) :=
        Finset.disjoint_left.mpr fun v h1 h2 => by cases v <;> simp at h1 h2
      have hN8 : 8 ≤ N.card := by
        have hsub : (N.filter fun v => v.isRight) ∪ (N.filter fun v => v.isLeft) ⊆ N :=
          union_subset (filter_subset _ _) (filter_subset _ _)
        have h1 := card_le_card hsub; rw [card_union_of_disjoint hdisj] at h1
        have := (hdeg4 xL (hSsub hxL'.1)).trans (card_le_card hNL)
        have := (hdeg4 xR (hSsub hxR'.1)).trans (card_le_card hNR); omega
      have htot : (S_hi ∪ N).card ≤ a + b := (card_le_univ _).trans (by simp [Fintype.card_sum])
      rw [card_union_of_disjoint hdisj_SN] at htot
      exact ⟨hN8,by omega⟩
    · left
      rcases hL with ⟨xL, hxL⟩; have hxL' := mem_filter.mp hxL
      have hN4 : 4 ≤ N.card := (hdeg4 xL (hSsub hxL'.1)).trans (card_le_card fun y hy => by
        rw [mem_filter] at hy; exact hSN xL hxL'.1 y hy.1 hy.2)
      have hSa : S_hi.card ≤ a := by
        have hsub : S_hi ⊆ Finset.univ.filter fun v : Fin a ⊕ Fin b => v.isLeft := fun v hv => by
          rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
          cases v with | inl _ => rfl | inr y => exfalso; exact hR ⟨inr y, mem_filter.mpr ⟨hv, rfl⟩⟩
        have hcard : (Finset.univ.filter fun v : Fin a ⊕ Fin b => v.isLeft).card = a := card_univ_isLeft a b
        exact (card_le_card hsub).trans (by omega)
      exact ⟨hN4,le_trans hSa (le_max_left _ _)⟩
  · left
    rcases hSne with ⟨x0,hx0⟩
    have hN4 : 4 ≤ N.card := (hdeg4 x0 (hSsub hx0)).trans (card_le_card fun y hy => by
      rw [mem_filter] at hy; exact hSN x0 hx0 y hy.1 hy.2)
    have hSb : S_hi.card ≤ b := by
      have hsub : S_hi ⊆ Finset.univ.filter fun v : Fin a ⊕ Fin b => v.isRight := fun v hv => by
        rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
        cases v with | inr _ => rfl | inl x => exfalso; exact hL ⟨inl x, mem_filter.mpr ⟨hv, rfl⟩⟩
      have hcard : (Finset.univ.filter fun v : Fin a ⊕ Fin b => v.isRight).card = b := card_univ_isRight a b
      exact (card_le_card hsub).trans (by omega)
    exact ⟨hN4,le_trans hSb (le_max_right _ _)⟩


lemma exists_u2_weighted_jump_part {a b : ℕ}
    (K S_hi N : Finset (Fin a ⊕ Fin b)) (hSK : S_hi ⊆ K) (hNK : N ⊆ K) (hdisj : Disjoint S_hi N)
    (u : Fin a ⊕ Fin b → ℕ) (u2_min floor_N sur_N : ℕ)
    (huf : u2_min ≤ floor_N)
    (hN_sur : ∀ v ∈ N, floor_N + sur_N ≤ u v)
    (hbud : (∑ v ∈ S_hi, (u2_min - u v)) ≤ (N.card - 2) * sur_N)
    (hK2 : 2 ≤ K.card) :
    ∃ u2 : Fin a ⊕ Fin b → ℕ,
      (∀ v ∈ S_hi, u2_min ≤ u2 v) ∧
      (∀ v ∈ S_hi, u v ≤ u2 v) ∧
      (∀ v ∈ K, u2 v ≤ max u2_min (u v)) ∧
      (∀ v ∈ K, v ∉ S_hi → u2 v ≤ u v) ∧
      (∀ v ∈ K, v ∈ N → u v - sur_N ≤ u2 v ∧ floor_N ≤ u2 v) ∧
      (∀ v ∈ K, v ∉ S_hi → v ∉ N → u2 v = u v) ∧
      (∑ v ∈ K, (u v - u2 v)) ≤ ∑ v ∈ S_hi, (u2_min - u v) ∧
      phi2 K u2 ≤ phi2 K u := by
  have hne : K.offDiag.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < K.card)
    exact ⟨(x, y),mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
  obtain ⟨M1,hM1⟩ := max_of_nonempty (hne.image (fun p => u p.1 + u p.2))
  have hmem1 := mem_of_max hM1
  rw [Finset.mem_image] at hmem1
  obtain ⟨⟨x1,x2⟩,hp, hpeq⟩ := hmem1
  dsimp only at hpeq
  have hp' := mem_offDiag.mp hp
  let Nfree := (N.erase x1).erase x2
  have hNfree_card : N.card - 2 ≤ Nfree.card := by
    have h2 : N.card - 1 ≤ (N.erase x1).card := Finset.pred_card_le_card_erase
    have h3 : (N.erase x1).card - 1 ≤ ((N.erase x1).erase x2).card := Finset.pred_card_le_card_erase
    dsimp only [Nfree]; omega
  let need := ∑ v ∈ S_hi, (u2_min - u v)
  have hneed_le : need ≤ Nfree.card * sur_N := hbud.trans (Nat.mul_le_mul_right sur_N hNfree_card)
  have hex_drop : ∀ (T : Finset (Fin a ⊕ Fin b)) (B : ℕ),B ≤ T.card * sur_N →
      ∃ d : Fin a ⊕ Fin b → ℕ, (∀ v, v ∉ T → d v = 0) ∧ (∀ v ∈ T, d v ≤ sur_N) ∧ (∑ v ∈ T, d v) = B := by
    intro T; induction T using Finset.induction_on with
    | empty => intro B hB; simp at hB; subst hB; exact ⟨fun _ => 0,fun _ _ => rfl, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
    | @insert z s hz ih =>
      intro B hB; rw [card_insert_of_notMem hz] at hB
      let dz := min B sur_N
      have hrem : B - dz ≤ s.card * sur_N := by
        dsimp only [dz]; by_cases h : B ≤ sur_N
        · rw [min_eq_left h]; omega
        · rw [min_eq_right (by omega)]; have h1 : B ≤ s.card * sur_N + sur_N := by linarith
          omega
      obtain ⟨d0,h0out, h0le, h0sum⟩ := ih (B - dz) hrem
      refine ⟨fun v => if v = z then dz else d0 v, ?_, ?_, ?_⟩
      · intro v hv; dsimp only; rw [Finset.mem_insert, not_or] at hv; rw [if_neg hv.1]; exact h0out v hv.2
      · intro v hv; dsimp only; rw [Finset.mem_insert] at hv; rcases hv with rfl | hvs
        · rw [if_pos rfl]; exact min_le_right _ _
        · rw [if_neg (fun (h : v = z) => hz (h ▸ hvs))]; exact h0le v hvs
      · rw [Finset.sum_insert hz]; simp only [↓reduceIte]
        rw [sum_congr rfl fun v hv => if_neg (fun (h : v = z) => hz (h ▸ hv)),h0sum]
        have : dz ≤ B := min_le_left _ _; omega
  obtain ⟨drop, hdrop_out, hdrop_le, hdrop_sum⟩ := hex_drop Nfree need hneed_le
  have hNfree_sub : Nfree ⊆ N := (erase_subset _ _).trans (erase_subset _ _)
  let u2 : Fin a ⊕ Fin b → ℕ := fun v => if v ∈ S_hi then max u2_min (u v) else u v - drop v
  have hx1_ge : u x1 ≤ u2 x1 := by
    dsimp only [u2]; by_cases h : x1 ∈ S_hi; · rw [if_pos h]; exact le_max_right _ _
    · rw [if_neg h, hdrop_out x1 (fun hm => (mem_erase.mp (mem_erase.mp hm).2).1 rfl)]; simp
  have hx2_ge : u x2 ≤ u2 x2 := by
    dsimp only [u2]; by_cases h : x2 ∈ S_hi; · rw [if_pos h]; exact le_max_right _ _
    · rw [if_neg h, hdrop_out x2 (fun hm => (mem_erase.mp hm).1 rfl)]; simp
  have hsum_eq : ∑ v ∈ K, u2 v = ∑ v ∈ K, u v := by
    have hdisj_SNf : Disjoint S_hi Nfree := Disjoint.mono_right hNfree_sub hdisj
    have hSNf_sub : S_hi ∪ Nfree ⊆ K := union_subset hSK (hNfree_sub.trans hNK)
    have hpart2 : ∑ v ∈ K, u2 v = (∑ v ∈ S_hi, u2 v) + (∑ v ∈ Nfree, u2 v) + ∑ v ∈ K \ (S_hi ∪ Nfree),u2 v := by
      rw [← sum_union hdisj_SNf, ← sum_union disjoint_sdiff, Finset.union_sdiff_of_subset hSNf_sub]
    have hpart1 : ∑ v ∈ K, u v = (∑ v ∈ S_hi, u v) + (∑ v ∈ Nfree, u v) + ∑ v ∈ K \ (S_hi ∪ Nfree),u v := by
      rw [← sum_union hdisj_SNf, ← sum_union disjoint_sdiff, Finset.union_sdiff_of_subset hSNf_sub]
    have hS_eq : ∑ v ∈ S_hi, u2 v = (∑ v ∈ S_hi, u v) + need := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v hv => by dsimp only [u2]; rw [if_pos hv]; omega
    have hNf_eq : (∑ v ∈ Nfree, u2 v) + need = ∑ v ∈ Nfree, u v := by
      rw [← hdrop_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      dsimp only [u2]; rw [if_neg (Finset.disjoint_right.mp hdisj_SNf hv)]
      have := hN_sur v (hNfree_sub hv); have := hdrop_le v hv; omega
    have hR_eq : ∑ v ∈ K \ (S_hi ∪ Nfree),u2 v = ∑ v ∈ K \ (S_hi ∪ Nfree),u v := by
      refine sum_congr rfl fun v hv => ?_
      have hv' := mem_sdiff.mp hv
      dsimp only [u2]; rw [if_neg (fun h => hv'.2 (mem_union_left _ h)),hdrop_out v (fun h => hv'.2 (mem_union_right _ h))]; simp
    rw [hpart2,hpart1,hS_eq, hR_eq]; omega
  refine ⟨u2,?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; dsimp only [u2]; rw [if_pos hv]; exact le_max_left _ _
  · intro v hv; dsimp only [u2]; rw [if_pos hv]; exact le_max_right _ _
  · intro v _; dsimp only [u2]; split_ifs
    · exact le_refl _
    · exact (Nat.sub_le _ _).trans (le_max_right _ _)
  · intro v _ hns; dsimp only [u2]; rw [if_neg hns]; omega
  · intro v _ hvN; dsimp only [u2]; rw [if_neg (Finset.disjoint_right.mp hdisj hvN)]
    have := hN_sur v hvN
    by_cases hNf : v ∈ Nfree
    · have := hdrop_le v hNf; omega
    · rw [hdrop_out v hNf]; omega
  · intro v _ hns hnN; dsimp only [u2]; rw [if_neg hns, hdrop_out v (fun h => hnN (hNfree_sub h))]; simp
  · have hle : ∀ v ∈ K, u v - u2 v ≤ drop v := fun v _ => by
      dsimp only [u2]; by_cases h : v ∈ S_hi
      · rw [if_pos h]; omega
      · rw [if_neg h]; omega
    calc ∑ v ∈ K, (u v - u2 v) ≤ ∑ v ∈ K, drop v := sum_le_sum hle
      _ = ∑ v ∈ Nfree, drop v := (Finset.sum_subset (hNfree_sub.trans hNK) fun v _ hv => hdrop_out v hv).symm
      _ = need := hdrop_sum
  · unfold phi2; rw [hsum_eq]
    have hM2_ge : M1 ≤ (K.offDiag.image (fun p => u2 p.1 + u2 p.2)).max.getD 0 := by
      have hmem2 : u2 x1 + u2 x2 ∈ K.offDiag.image (fun p => u2 p.1 + u2 p.2) := Finset.mem_image.mpr ⟨(x1,x2),hp, rfl⟩
      obtain ⟨M2,hM2⟩ := max_of_nonempty ⟨_, hmem2⟩
      rw [hM2]; change M1 ≤ M2
      have hle2 : u2 x1 + u2 x2 ≤ M2 := by have h := Finset.le_max hmem2; rw [hM2] at h; exact WithBot.coe_le_coe.mp h
      omega
    rw [hM1]; change (∑ v ∈ K, u v) - (K.offDiag.image (fun p => u2 p.1 + u2 p.2)).max.getD 0 ≤ (∑ v ∈ K, u v) - M1; omega
lemma exists_u2_weighted_jump {a b : ℕ}
    (K S_hi N : Finset (Fin a ⊕ Fin b)) (hSK : S_hi ⊆ K) (hNK : N ⊆ K) (hdisj : Disjoint S_hi N)
    (u : Fin a ⊕ Fin b → ℕ) (u2_min floor_N sur_N : ℕ)
    (huf : u2_min ≤ floor_N)
    (hN_sur : ∀ v ∈ N, floor_N + sur_N ≤ u v)
    (hO_ge : ∀ v ∈ K, v ∉ S_hi → u2_min ≤ u v)
    (hbud : (∑ v ∈ S_hi, (u2_min - u v)) ≤ (N.card - 2) * sur_N)
    (hK2 : 2 ≤ K.card) :
    ∃ u2 : Fin a ⊕ Fin b → ℕ,
      (∀ v ∈ K, u2_min ≤ u2 v) ∧
      (∀ v ∈ S_hi, u v ≤ u2 v) ∧
      (∀ v ∈ K, u2 v ≤ max u2_min (u v)) ∧
      (∀ v ∈ K, v ∉ S_hi → u2 v ≤ u v) ∧
      (∀ v ∈ K, v ∈ N → u v - sur_N ≤ u2 v ∧ floor_N ≤ u2 v) ∧
      (∀ v ∈ K, v ∉ S_hi → v ∉ N → u2 v = u v) ∧
      (∑ v ∈ K, (u v - u2 v)) ≤ ∑ v ∈ S_hi, (u2_min - u v) ∧
      phi2 K u2 ≤ phi2 K u := by
  obtain ⟨u2,h1,h1u, h1m, h2,h3,h4,h5,h6⟩ := exists_u2_weighted_jump_part K S_hi N hSK hNK hdisj u u2_min floor_N sur_N huf hN_sur hbud hK2
  refine ⟨u2,fun v hv => ?_, h1u, h1m, h2,h3,h4,h5,h6⟩
  by_cases hs : v ∈ S_hi; exact h1 v hs
  by_cases hn : v ∈ N; exact huf.trans (h3 v hv hn).2
  rw [h4 v hv hs hn]; exact hO_ge v hv hs
lemma exists_u2_2tier_jump {a b : ℕ}
    (K S_hi N0 N1 : Finset (Fin a ⊕ Fin b)) (hSK : S_hi ⊆ K) (hN0K : N0 ⊆ K) (hN1K : N1 ⊆ K)
    (hdisj0 : Disjoint S_hi N0) (hdisj1 : Disjoint S_hi N1)
    (u : Fin a ⊕ Fin b → ℕ) (u2_min cap0 cap1 cap_max : ℕ)
    (hc0 : cap0 ≤ cap_max) (hc1 : cap1 ≤ cap_max)
    (hN0_sur : ∀ v ∈ N0,u2_min + cap0 ≤ u v)
    (hN1_sur : ∀ v ∈ N1 \ N0,u2_min + cap1 ≤ u v)
    (hO_ge : ∀ v ∈ K, v ∉ S_hi → u2_min ≤ u v)
    (hbud : (∑ v ∈ S_hi, (u2_min - u v)) + 2 * cap_max ≤ N0.card * cap0 + (N1 \ N0).card * cap1)
    (hK2 : 2 ≤ K.card) :
    ∃ u2 : Fin a ⊕ Fin b → ℕ,
      (∀ v ∈ K, u2_min ≤ u2 v) ∧
      (∀ v ∈ K, u2 v ≤ max u2_min (u v)) ∧
      (∀ v ∈ K, v ∉ S_hi → u2 v ≤ u v) ∧
      (∀ v ∈ K, v ∉ S_hi → v ∉ N0 ∪ N1 → u2 v = u v) ∧
      (∑ v ∈ K, (u v - u2 v)) ≤ ∑ v ∈ S_hi, (u2_min - u v) ∧
      (∑ v ∈ N1 \ N0,(u v - u2 v)) ≤ (∑ v ∈ S_hi, (u2_min - u v)) - min (∑ v ∈ S_hi, (u2_min - u v)) ((N0.card - 2) * cap0) ∧
      phi2 K u2 ≤ phi2 K u := by
  classical
  have hne : K.offDiag.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < K.card)
    exact ⟨(x, y),mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
  obtain ⟨M1,hM1⟩ := max_of_nonempty (hne.image (fun p => u p.1 + u p.2))
  have hmem1 := mem_of_max hM1
  rw [Finset.mem_image] at hmem1
  obtain ⟨⟨x1,x2⟩,hp, hpeq⟩ := hmem1
  dsimp only at hpeq
  have hp' := mem_offDiag.mp hp
  let N0f := (N0.erase x1).erase x2
  let N1f := ((N1 \ N0).erase x1).erase x2
  have hN0f_sub : N0f ⊆ N0 := (erase_subset _ _).trans (erase_subset _ _)
  have hN1f_sub : N1f ⊆ N1 \ N0 := (erase_subset _ _).trans (erase_subset _ _)
  have hdisj_01f : Disjoint N0f N1f := Disjoint.mono hN0f_sub hN1f_sub disjoint_sdiff
  have hN0f_c : N0.card - 2 ≤ N0f.card := by
    have h1 := Finset.pred_card_le_card_erase (s := N0) (a := x1)
    have h2 := Finset.pred_card_le_card_erase (s := N0.erase x1) (a := x2); dsimp only [N0f]; omega
  have hcap_avail : (∑ v ∈ S_hi, (u2_min - u v)) ≤ N0f.card * cap0 + N1f.card * cap1 := by
    have hloss : (N0.card - N0f.card) + ((N1 \ N0).card - N1f.card) ≤ 2 := by
      have hx1 : (N0.card - (N0.erase x1).card) + ((N1 \ N0).card - ((N1 \ N0).erase x1).card) ≤ 1 := by
        by_cases h0 : x1 ∈ N0
        · have h1 : x1 ∉ N1 \ N0 := fun h => (mem_sdiff.mp h).2 h0
          rw [card_erase_of_mem h0,Finset.erase_eq_of_notMem h1]; omega
        · rw [Finset.erase_eq_of_notMem h0]; have := Finset.pred_card_le_card_erase (s := N1 \ N0) (a := x1); omega
      have hx2 : ((N0.erase x1).card - N0f.card) + (((N1 \ N0).erase x1).card - N1f.card) ≤ 1 := by
        dsimp only [N0f, N1f]
        by_cases h0 : x2 ∈ N0.erase x1
        · have h1 : x2 ∉ (N1 \ N0).erase x1 := fun h => (mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 (Finset.mem_of_mem_erase h0)
          rw [card_erase_of_mem h0,Finset.erase_eq_of_notMem h1]; omega
        · rw [Finset.erase_eq_of_notMem h0]; have := Finset.pred_card_le_card_erase (s := (N1 \ N0).erase x1) (a := x2); omega
      have h0le : N0f.card ≤ (N0.erase x1).card := Finset.card_erase_le
      have h0le' : (N0.erase x1).card ≤ N0.card := Finset.card_erase_le
      have h1le : N1f.card ≤ ((N1 \ N0).erase x1).card := Finset.card_erase_le
      have h1le' : ((N1 \ N0).erase x1).card ≤ (N1 \ N0).card := Finset.card_erase_le
      omega
    have h0le : N0f.card ≤ N0.card := card_le_card hN0f_sub
    have h1le : N1f.card ≤ (N1 \ N0).card := card_le_card hN1f_sub
    have hmul0 : (N0.card - N0f.card) * cap0 ≤ (N0.card - N0f.card) * cap_max := Nat.mul_le_mul_left _ hc0
    have hmul1 : ((N1 \ N0).card - N1f.card) * cap1 ≤ ((N1 \ N0).card - N1f.card) * cap_max := Nat.mul_le_mul_left _ hc1
    have hmul2 : ((N0.card - N0f.card) + ((N1 \ N0).card - N1f.card)) * cap_max ≤ 2 * cap_max := Nat.mul_le_mul_right _ hloss
    have hd0 : N0f.card * cap0 + (N0.card - N0f.card) * cap0 = N0.card * cap0 := by rw [← Nat.add_mul, Nat.add_sub_of_le h0le]
    have hd1 : N1f.card * cap1 + ((N1 \ N0).card - N1f.card) * cap1 = (N1 \ N0).card * cap1 := by rw [← Nat.add_mul, Nat.add_sub_of_le h1le]
    nlinarith
  let need := ∑ v ∈ S_hi, (u2_min - u v)
  let need0 := min need (N0f.card * cap0)
  let need1 := need - need0
  have hneed1_le : need1 ≤ N1f.card * cap1 := by omega
  have hex_alloc : ∀ (S : Finset (Fin a ⊕ Fin b)) (c tot : ℕ),tot ≤ S.card * c →
      ∃ d : Fin a ⊕ Fin b → ℕ, (∀ v ∈ S, d v ≤ c) ∧ (∀ v, v ∉ S → d v = 0) ∧ (∑ v ∈ S, d v) = tot := by
    intro S c
    induction S using Finset.induction_on with
    | empty => intro tot htot; simp at htot; exact ⟨fun _ => 0,by simp, by simp, by simp [htot]⟩
    | @insert z T hz ih =>
      intro tot htot; rw [card_insert_of_notMem hz] at htot
      let dz := min tot c
      have hrem : tot - dz ≤ T.card * c := by
        dsimp only [dz]; by_cases h : tot ≤ c
        · rw [min_eq_left h]; omega
        · rw [min_eq_right (by omega)]; have h1 : tot ≤ T.card * c + c := by linarith
          omega
      obtain ⟨dT, hdT_le, hdT_out, hdT_sum⟩ := ih (tot - dz) hrem
      refine ⟨fun v => if v = z then dz else dT v, ?_, ?_, ?_⟩
      · intro v hv; dsimp only; rcases Finset.mem_insert.mp hv with rfl | hvT
        · rw [if_pos rfl]; exact min_le_right _ _
        · rw [if_neg (fun (h : v = z) => hz (h ▸ hvT))]; exact hdT_le v hvT
      · intro v hv; dsimp only; simp only [Finset.mem_insert, not_or] at hv; rw [if_neg hv.1]; exact hdT_out v hv.2
      · rw [Finset.sum_insert hz]; simp only [↓reduceIte]
        have heq : ∑ v ∈ T, (if v = z then dz else dT v) = ∑ v ∈ T, dT v := sum_congr rfl fun v hv => if_neg (fun (h : v = z) => hz (h ▸ hv))
        rw [heq, hdT_sum]; have : dz ≤ tot := min_le_left _ _; omega
  obtain ⟨d0,hd0_le, hd0_out, hd0_sum⟩ := hex_alloc N0f cap0 need0 (min_le_right _ _)
  obtain ⟨d1,hd1_le, hd1_out, hd1_sum⟩ := hex_alloc N1f cap1 need1 hneed1_le
  let drop : Fin a ⊕ Fin b → ℕ := fun v => d0 v + d1 v
  let u2 : Fin a ⊕ Fin b → ℕ := fun v => if v ∈ S_hi then max u2_min (u v) else u v - drop v
  have hdisj_S0f : Disjoint S_hi N0f := disjoint_of_subset_right hN0f_sub hdisj0
  have hdisj_S1f : Disjoint S_hi N1f := disjoint_of_subset_right (hN1f_sub.trans sdiff_subset) hdisj1
  have hdisj_SNf : Disjoint S_hi (N0f ∪ N1f) := Finset.disjoint_union_right.mpr ⟨hdisj_S0f, hdisj_S1f⟩
  have hSNf_sub : S_hi ∪ (N0f ∪ N1f) ⊆ K := union_subset hSK (union_subset (hN0f_sub.trans hN0K) ((hN1f_sub.trans sdiff_subset).trans hN1K))
  have hdrop_out : ∀ v, v ∉ N0f ∪ N1f → drop v = 0 := fun v hv => by
    simp only [Finset.mem_union, not_or] at hv; simp [drop, hd0_out v hv.1,hd1_out v hv.2]
  have hdrop_sum : ∑ v ∈ N0f ∪ N1f, drop v = need := by
    rw [sum_union hdisj_01f]
    have h0 : ∑ v ∈ N0f, drop v = need0 :=
      (sum_congr rfl fun v hv => by simp [drop, hd1_out v (Finset.disjoint_left.mp hdisj_01f hv)]).trans hd0_sum
    have h1 : ∑ v ∈ N1f, drop v = need1 :=
      (sum_congr rfl fun v hv => by simp [drop, hd0_out v (Finset.disjoint_right.mp hdisj_01f hv)]).trans hd1_sum
    omega
  have hdrop_le_u : ∀ v ∈ N0f ∪ N1f, u2_min + drop v ≤ u v := fun v hv => by
    rcases Finset.mem_union.mp hv with h0 | h1
    · have := hN0_sur v (hN0f_sub h0); have := hd0_le v h0; have := hd1_out v (Finset.disjoint_left.mp hdisj_01f h0); dsimp only [drop]; omega
    · have := hN1_sur v (hN1f_sub h1); have := hd1_le v h1; have := hd0_out v (Finset.disjoint_right.mp hdisj_01f h1); dsimp only [drop]; omega
  have hsum_eq : ∑ v ∈ K, u2 v = ∑ v ∈ K, u v := by
    have hpart2 : ∑ v ∈ K, u2 v = (∑ v ∈ S_hi, u2 v) + (∑ v ∈ N0f ∪ N1f, u2 v) + ∑ v ∈ K \ (S_hi ∪ (N0f ∪ N1f)),u2 v := by
      rw [← sum_union hdisj_SNf, ← sum_union disjoint_sdiff, Finset.union_sdiff_of_subset hSNf_sub]
    have hpart1 : ∑ v ∈ K, u v = (∑ v ∈ S_hi, u v) + (∑ v ∈ N0f ∪ N1f, u v) + ∑ v ∈ K \ (S_hi ∪ (N0f ∪ N1f)),u v := by
      rw [← sum_union hdisj_SNf, ← sum_union disjoint_sdiff, Finset.union_sdiff_of_subset hSNf_sub]
    have hS_eq : ∑ v ∈ S_hi, u2 v = (∑ v ∈ S_hi, u v) + need := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun v hv => by dsimp only [u2]; rw [if_pos hv]; omega
    have hNf_eq : (∑ v ∈ N0f ∪ N1f, u2 v) + need = ∑ v ∈ N0f ∪ N1f, u v := by
      rw [← hdrop_sum, ← sum_add_distrib]
      exact sum_congr rfl fun v hv => by dsimp only [u2]; rw [if_neg (Finset.disjoint_right.mp hdisj_SNf hv)]; have := hdrop_le_u v hv; omega
    have hR_eq : ∑ v ∈ K \ (S_hi ∪ (N0f ∪ N1f)),u2 v = ∑ v ∈ K \ (S_hi ∪ (N0f ∪ N1f)),u v := by
      refine sum_congr rfl fun v hv => ?_
      have hv' := mem_sdiff.mp hv
      dsimp only [u2]; rw [if_neg (fun h => hv'.2 (mem_union_left _ h)),hdrop_out v (fun h => hv'.2 (mem_union_right _ h))]; simp
    rw [hpart2,hpart1,hS_eq, hR_eq]; omega
  have hu2_x1 : u x1 ≤ u2 x1 := by
    dsimp only [u2]; by_cases h : x1 ∈ S_hi; · rw [if_pos h]; exact le_max_right _ _
    · rw [if_neg h, hdrop_out x1 (by simp [N0f, N1f])]; simp
  have hu2_x2 : u x2 ≤ u2 x2 := by
    dsimp only [u2]; by_cases h : x2 ∈ S_hi; · rw [if_pos h]; exact le_max_right _ _
    · rw [if_neg h, hdrop_out x2 (by simp [N0f, N1f])]; simp
  refine ⟨u2,?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; dsimp only [u2]; by_cases h : v ∈ S_hi; · rw [if_pos h]; exact le_max_left _ _
    · rw [if_neg h]; by_cases hNf : v ∈ N0f ∪ N1f; · have := hdrop_le_u v hNf; omega
      · rw [hdrop_out v hNf]; have := hO_ge v hv h; omega
  · intro v _; dsimp only [u2]; split_ifs
    · exact le_refl _
    · exact (Nat.sub_le _ _).trans (le_max_right _ _)
  · intro v _ hns; dsimp only [u2]; rw [if_neg hns]; omega
  · intro v _ hns hn01; dsimp only [u2]; rw [if_neg hns, hdrop_out v (fun h => by
      rcases Finset.mem_union.mp h with h0 | h1
      · exact hn01 (mem_union_left _ (hN0f_sub h0))
      · exact hn01 (mem_union_right _ (sdiff_subset (hN1f_sub h1))))]; simp
  · have hle : ∀ v ∈ K, u v - u2 v ≤ drop v := fun v _ => by
      dsimp only [u2]; by_cases h : v ∈ S_hi
      · rw [if_pos h]; omega
      · rw [if_neg h]; omega
    calc ∑ v ∈ K, (u v - u2 v) ≤ ∑ v ∈ K, drop v := sum_le_sum hle
      _ = ∑ v ∈ N0f ∪ N1f, drop v := (Finset.sum_subset (union_subset (hN0f_sub.trans hN0K) ((hN1f_sub.trans sdiff_subset).trans hN1K)) fun v _ hv => hdrop_out v hv).symm
      _ = need := hdrop_sum
  · have hle1 : ∑ v ∈ N1 \ N0,(u v - u2 v) ≤ need1 := by
      have h1 : ∀ v ∈ N1 \ N0,u v - u2 v ≤ d1 v := fun v hv => by
        dsimp only [u2]; rw [if_neg (Finset.disjoint_right.mp hdisj1 (sdiff_subset hv))]
        have h0 : d0 v = 0 := hd0_out v (fun h => (mem_sdiff.mp hv).2 (hN0f_sub h))
        dsimp only [drop]; omega
      calc ∑ v ∈ N1 \ N0,(u v - u2 v) ≤ ∑ v ∈ N1 \ N0,d1 v := sum_le_sum h1
        _ = ∑ v ∈ N1f, d1 v := (Finset.sum_subset hN1f_sub fun v _ hv => hd1_out v hv).symm
        _ = need1 := hd1_sum
    have hmin_le : min need ((N0.card - 2) * cap0) ≤ need0 := min_le_min_left need (Nat.mul_le_mul_right cap0 hN0f_c)
    omega
  · unfold phi2; rw [hsum_eq]
    have hM2_ge : M1 ≤ (K.offDiag.image (fun p => u2 p.1 + u2 p.2)).max.getD 0 := by
      have hmem2 : u2 x1 + u2 x2 ∈ K.offDiag.image (fun p => u2 p.1 + u2 p.2) := Finset.mem_image.mpr ⟨(x1,x2),hp, rfl⟩
      obtain ⟨M2,hM2⟩ := max_of_nonempty ⟨_, hmem2⟩
      rw [hM2]; change M1 ≤ M2
      have hle2 : u2 x1 + u2 x2 ≤ M2 := by have h := Finset.le_max hmem2; rw [hM2] at h; exact WithBot.coe_le_coe.mp h
      omega
    rw [hM1]; change (∑ v ∈ K, u v) - (K.offDiag.image (fun p => u2 p.1 + u2 p.2)).max.getD 0 ≤ (∑ v ∈ K, u v) - M1; omega
private lemma hpw2_713 {a b c d e wv : ℕ} (h1 : 12001 ≤ d) (h2 : min (a - 12001) e ≤ b)
    (h3 : wv ≤ e) (h4 : c = a - wv) : a ≤ d + b + (c - d) := by omega
private lemma hpw2_713_0 {a b c e wv : ℕ} (h1 : 12001 ≤ c) (h2 : min (a - 12001) e ≤ b)
    (h3 : wv ≤ e) (h4 : c = a - wv) : a ≤ c + b + 0 := by omega


lemma peel_p6_714 {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w : Fin 19 ⊕ Fin 18 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hw : ∀ v, w v ≤ 4) (T0 : ℕ) (hT0 : T0 ≤ bipEdgesIn R Finset.univ + ∑ v, w v) (h217 : 217 ≤ T0)
    (hedge4 : ∀ x y, R.Adj x y → w x + w y ≤ 6)
    (h2p4 : ∀ x y z, R.Adj x y → R.Adj y z → x ≠ z → w x + w z ≤ 4) :
    ∃ S : Finset (Fin 19 ⊕ Fin 18),4 ≤ S.card ∧
      T0 ≤ bipEdgesIn R S + (∑ v ∈ S, w v) + 6 * (37 - S.card) ∧
      ∀ v ∈ S, 7 ≤ (S.filter (R.Adj v)).card + w v := by
  have hS_ne_3 : ∀ S : Finset (Fin 19 ⊕ Fin 18),S.card = 3 →
      T0 ≤ bipEdgesIn R S + (∑ v ∈ S, w v) + 6 * (37 - S.card) → False := by
    intro S hSc htot
    have he_sw : bipEdgesIn R S + ∑ v ∈ S, w v ≤ 12 := by
      by_cases h0 : bipEdgesIn R S = 0
      · rw [h0,zero_add]; calc ∑ v ∈ S, w v ≤ S.card * 4 := (sum_le_sum fun v _ => hw v).trans (by simp)
          _ ≤ 12 := by omega
      · have hpos : 0 < bipEdgesIn R S := by omega
        obtain ⟨⟨a, b⟩,hab⟩ := card_pos.mp hpos
        have hab' := mem_filter.mp hab
        have haS : inl a ∈ S := hab'.2.1; have hbS : inr b ∈ S := hab'.2.2.1; have hadj := hab'.2.2.2
        have hne_ab : (inl a : Fin 19 ⊕ Fin 18) ≠ inr b := by simp
        have hpair_sub : ({inl a, inr b} : Finset _) ⊆ S := by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
        have hsw_ab : w (inl a) + w (inr b) ≤ 6 := hedge4 _ _ hadj
        have hrest_card : (S \ {inl a, inr b}).card ≤ 1 := by
          have := card_sdiff_add_card_eq_card hpair_sub
          rw [card_pair hne_ab] at this; omega
        have hsw_tot : ∑ v ∈ S, w v ≤ 10 := by
          rw [← Finset.union_sdiff_of_subset hpair_sub, sum_union disjoint_sdiff, sum_pair hne_ab]
          have hr : ∑ v ∈ S \ {inl a, inr b}, w v ≤ (S \ {inl a, inr b}).card * 4 :=
            (sum_le_sum fun v _ => hw v).trans (by simp)
          omega
        have he_le2 : bipEdgesIn R S ≤ 2 := by
          have hsum_lr : (S.filter fun v => v.isLeft).card + (S.filter fun v => v.isRight).card = S.card := by
            rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 => by cases v <;> simp at h1 h2)]
            congr 1; ext v; cases v <;> simp
          have he_prod : bipEdgesIn R S ≤ (S.filter fun v => v.isLeft).card * (S.filter fun v => v.isRight).card := by
            unfold bipEdgesIn
            have hsub : (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S ∧ inr p.2 ∈ S ∧ R.Adj (inl p.1) (inr p.2)) ⊆
                (Finset.univ.filter fun x : Fin 19 => inl x ∈ S) ×ˢ (Finset.univ.filter fun y : Fin 18 => inr y ∈ S) := by
              intro p hp; rw [mem_filter] at hp; rw [mem_product, mem_filter, mem_filter]; exact ⟨⟨mem_univ _, hp.2.1⟩,⟨mem_univ _, hp.2.2.1⟩⟩
            have hc := card_le_card hsub; rw [card_product] at hc
            have h1 : (Finset.univ.filter fun x : Fin 19 => inl x ∈ S).card = (S.filter fun v => v.isLeft).card := by
              refine card_bij (fun x _ => inl x) (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩) (fun _ _ _ _ h => Sum.inl.inj h) (fun v hv => by cases v with | inl x => exact ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).1⟩,rfl⟩ | inr _ => simp at hv)
            have h2 : (Finset.univ.filter fun y : Fin 18 => inr y ∈ S).card = (S.filter fun v => v.isRight).card := by
              refine card_bij (fun y _ => inr y) (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).2,rfl⟩) (fun _ _ _ _ h => Sum.inr.inj h) (fun v hv => by cases v with | inr y => exact ⟨y, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).1⟩,rfl⟩ | inl _ => simp at hv)
            rw [h1,h2] at hc; exact hc
          set kL := (S.filter fun v => v.isLeft).card
          have hkL : kL ≤ 3 := by omega
          interval_cases kL <;> omega
        omega
    rw [hSc] at htot; omega
  have hstep : ∀ (n : ℕ) (S : Finset (Fin 19 ⊕ Fin 18)),S.card = n → 3 ≤ n →
      T0 ≤ bipEdgesIn R S + (∑ v ∈ S, w v) + 6 * (37 - S.card) →
      ∃ S' : Finset (Fin 19 ⊕ Fin 18),4 ≤ S'.card ∧
        T0 ≤ bipEdgesIn R S' + (∑ v ∈ S', w v) + 6 * (37 - S'.card) ∧
        ∀ v ∈ S', 7 ≤ (S'.filter (R.Adj v)).card + w v := by
    intro n; induction n with
    | zero => intro _ _ h3 _; omega
    | succ n ih =>
      intro S hSc h3 htot
      by_cases hn3 : n < 3
      · exact (hS_ne_3 S (by omega) htot).elim
      have hS37 : S.card ≤ 37 := (card_le_univ _).trans (by simp)
      by_cases hall : ∀ v ∈ S, 7 ≤ (S.filter (R.Adj v)).card + w v
      · exact ⟨S, by omega, htot, hall⟩
      · push_neg at hall; rcases hall with ⟨v0,hv0,hv0_lt⟩
        have hdrop : bipEdgesIn R S = bipEdgesIn R (S.erase v0) + (S.filter (R.Adj v0)).card := by
          cases v0 with
          | inl x0 =>
            have hpart : (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S ∧ inr p.2 ∈ S ∧ R.Adj (inl p.1) (inr p.2)) =
                (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S.erase (inl x0) ∧ inr p.2 ∈ S.erase (inl x0) ∧ R.Adj (inl p.1) (inr p.2)) ∪
                (Finset.univ.filter fun p : Fin 19 × Fin 18 => p.1 = x0 ∧ inr p.2 ∈ S ∧ R.Adj (inl x0) (inr p.2)) := by
              ext ⟨x, y⟩; simp only [Finset.mem_union, mem_filter, mem_univ, true_and, mem_erase, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true]
              by_cases hx : x = x0
              · subst hx; simp [hv0]
              · simp [hx]
            have hdisj : Disjoint (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S.erase (inl x0) ∧ inr p.2 ∈ S.erase (inl x0) ∧ R.Adj (inl p.1) (inr p.2))
                (Finset.univ.filter fun p : Fin 19 × Fin 18 => p.1 = x0 ∧ inr p.2 ∈ S ∧ R.Adj (inl x0) (inr p.2)) :=
              Finset.disjoint_left.mpr fun p h1 h2 => by rw [mem_filter] at h1 h2; rw [h2.2.1] at h1; exact (mem_erase.mp h1.2.1).1 rfl
            unfold bipEdgesIn; rw [hpart, card_union_of_disjoint hdisj]; congr 1
            refine card_bij (fun p _ => inr p.2) ?_ ?_ ?_
            · intro p hp; rw [mem_filter] at hp ⊢; exact ⟨hp.2.2.1,hp.2.2.2⟩
            · intro p1 hp1 p2 hp2 heq; rw [mem_filter] at hp1 hp2; exact Prod.ext (hp1.2.1.trans hp2.2.1.symm) (Sum.inr.inj heq)
            · intro v hv; rw [mem_filter] at hv; cases v with
              | inl x => exfalso; rcases hRb _ _ hv.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
              | inr y => exact ⟨(x0,y),mem_filter.mpr ⟨mem_univ _, rfl, hv.1,hv.2⟩,rfl⟩
          | inr y0 =>
            have hpart : (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S ∧ inr p.2 ∈ S ∧ R.Adj (inl p.1) (inr p.2)) =
                (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S.erase (inr y0) ∧ inr p.2 ∈ S.erase (inr y0) ∧ R.Adj (inl p.1) (inr p.2)) ∪
                (Finset.univ.filter fun p : Fin 19 × Fin 18 => p.2 = y0 ∧ inl p.1 ∈ S ∧ R.Adj (inl p.1) (inr y0)) := by
              ext ⟨x, y⟩; simp only [Finset.mem_union, mem_filter, mem_univ, true_and, mem_erase, ne_eq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true]
              by_cases hy : y = y0
              · subst hy; simp [hv0]
              · simp [hy]
            have hdisj : Disjoint (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S.erase (inr y0) ∧ inr p.2 ∈ S.erase (inr y0) ∧ R.Adj (inl p.1) (inr p.2))
                (Finset.univ.filter fun p : Fin 19 × Fin 18 => p.2 = y0 ∧ inl p.1 ∈ S ∧ R.Adj (inl p.1) (inr y0)) :=
              Finset.disjoint_left.mpr fun p h1 h2 => by rw [mem_filter] at h1 h2; rw [h2.2.1] at h1; exact (mem_erase.mp h1.2.2.1).1 rfl
            unfold bipEdgesIn; rw [hpart, card_union_of_disjoint hdisj]; congr 1
            refine card_bij (fun p _ => inl p.1) ?_ ?_ ?_
            · intro p hp; rw [mem_filter] at hp ⊢; exact ⟨hp.2.2.1,hp.2.2.2.symm⟩
            · intro p1 hp1 p2 hp2 heq; rw [mem_filter] at hp1 hp2; exact Prod.ext (Sum.inl.inj heq) (hp1.2.1.trans hp2.2.1.symm)
            · intro v hv; rw [mem_filter] at hv; cases v with
              | inr y => exfalso; rcases hRb _ _ hv.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
              | inl x => exact ⟨(x, y0),mem_filter.mpr ⟨mem_univ _, rfl, hv.1,hv.2.symm⟩,rfl⟩
        have hsw_drop : ∑ v ∈ S, w v = w v0 + ∑ v ∈ S.erase v0,w v := (Finset.add_sum_erase S w hv0).symm
        have hc_drop : (S.erase v0).card = n := by rw [card_erase_of_mem hv0,hSc]; omega
        exact ih (S.erase v0) hc_drop (by omega) (by omega)
  exact hstep 37 Finset.univ (by rw [card_univ, Fintype.card_sum]; simp) (by omega) (by rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
lemma peel_w4d2_714 {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w : Fin 19 ⊕ Fin 18 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hw : ∀ v, w v ≤ 4) (T0 : ℕ) (hT0 : T0 ≤ bipEdgesIn R Finset.univ + ∑ v, w v) (h214 : 214 ≤ T0)
    (hedge4 : ∀ x y, R.Adj x y → w x + w y ≤ 6)
    (h2p4 : ∀ x y z, R.Adj x y → R.Adj y z → x ≠ z → w x + w z ≤ 4) :
    ∃ S P4 : Finset (Fin 19 ⊕ Fin 18),4 ≤ S.card ∧ P4.card ≤ 12 ∧ Disjoint S P4 ∧
      T0 ≤ bipEdgesIn R S + (∑ v ∈ S, w v) + 5 * (37 - S.card) + P4.card ∧
      ∀ v ∈ S, 6 ≤ (S.filter (R.Adj v)).card + w v ∧ ¬(w v = 4 ∧ (S.filter (R.Adj v)).card = 2) := by
  have hP4_bound : ∀ P4 : Finset (Fin 19 ⊕ Fin 18),
      (∀ v ∈ P4,w v = 4 ∧ 2 ≤ (Finset.univ.filter (R.Adj v)).card) → P4.card ≤ 12 := by
    intro P4 hP4
    let f : Fin 19 ⊕ Fin 18 → Finset (Fin 19 ⊕ Fin 18) := fun v => insert v (Finset.univ.filter (R.Adj v))
    have hdisj : (P4 : Set (Fin 19 ⊕ Fin 18)).PairwiseDisjoint f := by
      intro u hu v hv hne
      rw [Function.onFun, Finset.disjoint_left]; intro z hzu hzv
      simp only [f, Finset.mem_insert, mem_filter, mem_univ, true_and] at hzu hzv
      have hwu := (hP4 u hu).1; have hwv := (hP4 v hv).1
      rcases hzu with hzu_eq | hzu <;> rcases hzv with hzv_eq | hzv
      · exact hne (hzu_eq.symm.trans hzv_eq)
      · rw [hzu_eq] at hzv; have := hedge4 v u hzv; omega
      · rw [hzv_eq] at hzu; have := hedge4 u v hzu; omega
      · have := h2p4 u z v hzu hzv.symm hne; omega
    have hcard_u : (P4.biUnion f).card = ∑ v ∈ P4,(f v).card := card_biUnion hdisj
    have h3 : 3 * P4.card ≤ ∑ v ∈ P4,(f v).card := by
      calc 3 * P4.card = ∑ _v ∈ P4,3 := by simp [mul_comm]
        _ ≤ ∑ v ∈ P4,(f v).card := sum_le_sum fun v hv => by
            have hnotin : v ∉ Finset.univ.filter (R.Adj v) := by simp [R.loopless]
            rw [card_insert_of_notMem hnotin]; have := (hP4 v hv).2; omega
    have h37 : (P4.biUnion f).card ≤ 37 := (card_le_univ _).trans (by simp)
    omega
  have hstep : ∀ (n : ℕ) (S P4 : Finset (Fin 19 ⊕ Fin 18)),S.card = n → Disjoint S P4 →
      (∀ v ∈ P4,w v = 4 ∧ 2 ≤ (Finset.univ.filter (R.Adj v)).card) →
      T0 ≤ bipEdgesIn R S + (∑ v ∈ S, w v) + 5 * (37 - S.card) + P4.card →
      ∃ S' P4' : Finset (Fin 19 ⊕ Fin 18),4 ≤ S'.card ∧ P4'.card ≤ 12 ∧ Disjoint S' P4' ∧
        T0 ≤ bipEdgesIn R S' + (∑ v ∈ S', w v) + 5 * (37 - S'.card) + P4'.card ∧
        ∀ v ∈ S', 6 ≤ (S'.filter (R.Adj v)).card + w v ∧ ¬(w v = 4 ∧ (S'.filter (R.Adj v)).card = 2) := by
    intro n; induction n with
    | zero =>
      intro S P4 hSc _ hP4 htot
      have h12 := hP4_bound P4 hP4
      rw [card_eq_zero.mp hSc] at htot; simp [bipEdgesIn] at htot; omega
    | succ n ih =>
      intro S P4 hSc hdisj hP4 htot
      have hS37 : S.card ≤ 37 := (card_le_univ _).trans (by simp)
      have h12 := hP4_bound P4 hP4
      by_cases hall : ∀ v ∈ S, 6 ≤ (S.filter (R.Adj v)).card + w v ∧ ¬(w v = 4 ∧ (S.filter (R.Adj v)).card = 2)
      · have hS4 : 4 ≤ S.card := by
          by_contra hlt
          obtain ⟨v0,hv0⟩ := card_pos.mp (by omega : 0 < S.card)
          have hdeg_le : (S.filter (R.Adj v0)).card ≤ S.card - 1 := by
            have hsub : S.filter (R.Adj v0) ⊆ S.erase v0 := fun u hu =>
              mem_erase.mpr ⟨(R.ne_of_adj (mem_filter.mp hu).2).symm, (mem_filter.mp hu).1⟩
            have := card_le_card hsub; rw [card_erase_of_mem hv0] at this; exact this
          have hv0_ok := hall v0 hv0; have hwv0 := hw v0; omega
        exact ⟨S, P4,hS4,h12,hdisj, htot, hall⟩
      · push_neg at hall; rcases hall with ⟨v0,hv0,hv0_bad⟩
        have hdrop : bipEdgesIn R S = bipEdgesIn R (S.erase v0) + (S.filter (R.Adj v0)).card := by
          cases v0 with
          | inl x0 =>
            have hpart : (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S ∧ inr p.2 ∈ S ∧ R.Adj (inl p.1) (inr p.2)) =
                (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S.erase (inl x0) ∧ inr p.2 ∈ S.erase (inl x0) ∧ R.Adj (inl p.1) (inr p.2)) ∪
                (Finset.univ.filter fun p : Fin 19 × Fin 18 => p.1 = x0 ∧ inr p.2 ∈ S ∧ R.Adj (inl x0) (inr p.2)) := by
              ext ⟨x, y⟩; simp only [Finset.mem_union, mem_filter, mem_univ, true_and, mem_erase, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true]
              by_cases hx : x = x0
              · subst hx; simp [hv0]
              · simp [hx]
            have hdisj' : Disjoint (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S.erase (inl x0) ∧ inr p.2 ∈ S.erase (inl x0) ∧ R.Adj (inl p.1) (inr p.2))
                (Finset.univ.filter fun p : Fin 19 × Fin 18 => p.1 = x0 ∧ inr p.2 ∈ S ∧ R.Adj (inl x0) (inr p.2)) :=
              Finset.disjoint_left.mpr fun p h1 h2 => by rw [mem_filter] at h1 h2; rw [h2.2.1] at h1; exact (mem_erase.mp h1.2.1).1 rfl
            unfold bipEdgesIn; rw [hpart, card_union_of_disjoint hdisj']; congr 1
            refine card_bij (fun p _ => inr p.2) ?_ ?_ ?_
            · intro p hp; rw [mem_filter] at hp ⊢; exact ⟨hp.2.2.1,hp.2.2.2⟩
            · intro p1 hp1 p2 hp2 heq; rw [mem_filter] at hp1 hp2; exact Prod.ext (hp1.2.1.trans hp2.2.1.symm) (Sum.inr.inj heq)
            · intro v hv; rw [mem_filter] at hv; cases v with
              | inl x => exfalso; rcases hRb _ _ hv.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
              | inr y => exact ⟨(x0,y),mem_filter.mpr ⟨mem_univ _, rfl, hv.1,hv.2⟩,rfl⟩
          | inr y0 =>
            have hpart : (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S ∧ inr p.2 ∈ S ∧ R.Adj (inl p.1) (inr p.2)) =
                (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S.erase (inr y0) ∧ inr p.2 ∈ S.erase (inr y0) ∧ R.Adj (inl p.1) (inr p.2)) ∪
                (Finset.univ.filter fun p : Fin 19 × Fin 18 => p.2 = y0 ∧ inl p.1 ∈ S ∧ R.Adj (inl p.1) (inr y0)) := by
              ext ⟨x, y⟩; simp only [Finset.mem_union, mem_filter, mem_univ, true_and, mem_erase, ne_eq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true]
              by_cases hy : y = y0
              · subst hy; simp [hv0]
              · simp [hy]
            have hdisj' : Disjoint (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S.erase (inr y0) ∧ inr p.2 ∈ S.erase (inr y0) ∧ R.Adj (inl p.1) (inr p.2))
                (Finset.univ.filter fun p : Fin 19 × Fin 18 => p.2 = y0 ∧ inl p.1 ∈ S ∧ R.Adj (inl p.1) (inr y0)) :=
              Finset.disjoint_left.mpr fun p h1 h2 => by rw [mem_filter] at h1 h2; rw [h2.2.1] at h1; exact (mem_erase.mp h1.2.2.1).1 rfl
            unfold bipEdgesIn; rw [hpart, card_union_of_disjoint hdisj']; congr 1
            refine card_bij (fun p _ => inl p.1) ?_ ?_ ?_
            · intro p hp; rw [mem_filter] at hp ⊢; exact ⟨hp.2.2.1,hp.2.2.2.symm⟩
            · intro p1 hp1 p2 hp2 heq; rw [mem_filter] at hp1 hp2; exact Prod.ext (Sum.inl.inj heq) (hp1.2.1.trans hp2.2.1.symm)
            · intro v hv; rw [mem_filter] at hv; cases v with
              | inr y => exfalso; rcases hRb _ _ hv.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
              | inl x => exact ⟨(x, y0),mem_filter.mpr ⟨mem_univ _, rfl, hv.1,hv.2.symm⟩,rfl⟩
        have hsw_drop : ∑ v ∈ S, w v = w v0 + ∑ v ∈ S.erase v0,w v := (Finset.add_sum_erase S w hv0).symm
        have hc_drop : (S.erase v0).card = n := by rw [card_erase_of_mem hv0,hSc]; omega
        by_cases hle5 : (S.filter (R.Adj v0)).card + w v0 ≤ 5
        · exact ih (S.erase v0) P4 hc_drop (disjoint_of_subset_left (erase_subset _ _) hdisj) hP4 (by omega)
        · have h42 : w v0 = 4 ∧ (S.filter (R.Adj v0)).card = 2 := hv0_bad (by omega)
          have hv0_not_P4 : v0 ∉ P4 := Finset.disjoint_left.mp hdisj hv0
          have hdisj_new : Disjoint (S.erase v0) (insert v0 P4) := by
            rw [Finset.disjoint_insert_right]; exact ⟨Finset.notMem_erase v0 S, disjoint_of_subset_left (erase_subset _ _) hdisj⟩
          have hP4_new : ∀ v ∈ insert v0 P4,w v = 4 ∧ 2 ≤ (Finset.univ.filter (R.Adj v)).card := by
            intro v hv; rcases Finset.mem_insert.mp hv with rfl | hvP
            · refine ⟨h42.1,?_⟩
              have hsub : S.filter (R.Adj v) ⊆ Finset.univ.filter (R.Adj v) := fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
              have := card_le_card hsub; omega
            · exact hP4 v hvP
          have hcard_ins : (insert v0 P4).card = P4.card + 1 := card_insert_of_notMem hv0_not_P4
          exact ih (S.erase v0) (insert v0 P4) hc_drop hdisj_new hP4_new (by omega)
  exact hstep 37 Finset.univ ∅ (by rw [card_univ, Fintype.card_sum]; simp) (by simp) (by simp) (by rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)


private lemma min_max_same_714 {k m a b : ℕ} (hmin : min a b = k) (hmax : m ≤ max a b) (heq : a = k) : m ≤ b := by omega
private lemma min_max_other_714 {k m a b : ℕ} (hmin : min a b = k) (hmax : m ≤ max a b) (hne : a ≠ k) : b = k ∧ m ≤ a := by omega
private lemma mul5_le37_714 {n m : ℕ} (h : 5 * n + 3 * m ≤ 37) : n ≤ 7 := by omega
private lemma close_714_K2 (hH2 : Close714Helpers) (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w : Fin 19 ⊕ Fin 18 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 4)
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 8 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 8 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (8 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
      w y ≤ exactMaxT 8 1 forb (w x))
    (hopp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 8 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 8 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (8 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 8 1 forb (w x) ∧ w x ≤ exactMaxT 8 1 (fun r => forb ((8 - r) % 8)) (w y))
    (h2p4 : ∀ x y z, R.Adj x y → R.Adj y z → x ≠ z → w x + w z ≤ 4)
    (hzh5 : ∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4,1,0,0,0].getD (w x) 0)
    (hzh6 : ∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4,0,0,0,0].getD (w x) 0)
    (cn ds4 ds3 Wmax B0 B1 : ℕ) (no22 : Bool) (ojOv : List ℕ)
    (hreg : (cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ Wmax = 30000 ∧ B0 = 67474 ∧ B1 = 0 ∧ no22 = false ∧ ojOv = [4,2,2,0,0]) ∨
            (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ Wmax = 30250 ∧ B0 = 72560 ∧ B1 = 0 ∧ no22 = true ∧ ojOv = [4,2,1,0,0]) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ Wmax = 29216 ∧ B0 = 106824 ∧ B1 = 34104 ∧ no22 = true ∧ ojOv = [4,2,1,0,0]) ∨
            (cn = 58378 ∧ ds4 = 5815 ∧ ds3 = 544 ∧ Wmax = 28370 ∧ B0 = 69951 ∧ B1 = 0 ∧ no22 = true ∧ ojOv = [4,1,0,0,0]))
    (K1 N4 E4 S34 S24 S2r N0_34 : Finset (Fin 19 ⊕ Fin 18)) (u1 u2 : Fin 19 ⊕ Fin 18 → ℕ)
    (hK1_4 : 4 ≤ K1.card) (hK1_phi : phi2 K1 u1 < 10000 * bipEdgesIn R K1)
    (hu1_lb : ∀ v ∈ K1,(w v = 0 → (if v ∈ N4 then cn - ds4 else cn - ds3) ≤ u1 v) ∧
                        (w v = 1 → (if cn = 58378 then cn - 10000 - ds3 else if v ∈ N4 then cn - 10000 - ds4 else cn - 10000 - ds3) ≤ u1 v) ∧
                        (w v = 2 → (if cn = 58378 then cn - 20000 else if v ∈ N4 then cn - 20000 - ds4 else cn - 20000 - ds3) ≤ u1 v))
    (hN4_adj : ∀ y ∈ N4,∃ x ∈ E4,R.Adj x y) (hE4_w4 : ∀ x ∈ E4,w x = 4)
    (hN4_ext : ∀ (T E' : Finset (Fin 19 ⊕ Fin 18)),T ⊆ N4 → (∀ v ∈ T, ∀ x ∈ E4,R.Adj x v → x ∈ E') → T.card ≤ E'.card * (if cn = 58378 then 2 else 3))
    (hoj_K1 : ∀ u ∈ K1,∀ v ∈ K1,R.Adj u v → w v ≤ ojOv.getD (w u) 0)
    (hS34_eq : S34 = K1.filter fun v => 3 ≤ w v)
    (hS2r_eq : S2r = if cn = 59217 then K1.filter (fun v => w v = 2 ∧ v ∉ N4) else ∅)
    (hS34_sub : S34 ⊆ K1) (hS24_sub : S24 ⊆ K1) (hS2r_sub : S2r ⊆ K1) (hN0_34_sub : N0_34 ⊆ K1)
    (hN0_34_w0 : ∀ y ∈ N0_34,w y = 0) (hShi_w2 : ∀ v ∈ (S34 ∪ S24) ∪ S2r, 2 ≤ w v)
    (hdisj_34_24 : Disjoint S34 S24) (hdisj_Shi0_2r : Disjoint (S34 ∪ S24) S2r)
    (hdisj_N34_Shi : Disjoint N0_34 ((S34 ∪ S24) ∪ S2r))
    (h4S34_le_N34 : 4 * S34.card ≤ N0_34.card)
    (hS24_3E4o : cn ≠ 58378 → S24.card ≤ 3 * (E4 \ K1).card)
    (h53_disj : 5 * S34.card + 3 * (E4 \ K1).card ≤ 37)
    (hu2_ge : ∀ v ∈ K1,40001 ≤ u2 v) (hu2_le : ∀ v ∈ K1,v ∉ (S34 ∪ S24) ∪ S2r → u2 v ≤ u1 v) (hu2_cn : ∀ v ∈ K1,u2 v ≤ cn)
    (hd01_B : (∑ v ∈ K1.filter (fun v => w v = 0),(u1 v - u2 v)) + (∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u2 v)) ≤ B0 + B1)
    (hd1_B1 : (∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u2 v)) ≤ B1)
    (hd01_loc : (∑ v ∈ K1.filter (fun v => w v = 0),(u1 v - u2 v)) + (∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u2 v)) ≤
      (40001 - (cn - Wmax)) * S34.card + (40001 - (cn - 20000 - (if cn = 58378 then 0 else ds4))) * S24.card + 1176 * S2r.card)
    (hd1_loc : (∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u2 v)) ≤ 1176 * S2r.card)
    (hphi_u2 : phi2 K1 u2 ≤ phi2 K1 u1) : False := by
  classical
  let Shi := (S34 ∪ S24) ∪ S2r
  let E4_out := E4 \ K1
  have hShi_sub : Shi ⊆ K1 := union_subset (union_subset hS34_sub hS24_sub) hS2r_sub
  have hE4o_disj_K1 : Disjoint E4_out K1 := sdiff_disjoint
  have hK1_phi2 : phi2 K1 u2 < 10000 * bipEdgesIn R K1 := lt_of_le_of_lt hphi_u2 hK1_phi
  obtain ⟨K2,hK2_sub, hK2_4,hK2c, hK2_2c, _, hK2_phi, hK2_deg'⟩ :=
    top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 40001) (by omega) (by omega) K1 (by omega) u2 hu2_ge hK1_phi2
  have hK2_deg : ∀ v ∈ K2,5 ≤ (K2.filter (R.Adj v)).card := fun v hv => by have := hK2_deg' v hv; omega
  let KL := K2.filter fun v => v.isLeft
  let KR := K2.filter fun v => v.isRight
  have hK2_eq : K2 = KL ∪ KR := by ext v; cases v <;> simp [KL, KR]
  have hLR_disj : Disjoint KL KR := Finset.disjoint_left.mpr fun v h1 h2 => by cases v <;> simp [KL, KR] at h1 h2
  have hKA_eq : (Finset.univ.filter fun x : Fin 19 => inl x ∈ K2).card = KL.card :=
    card_bij (fun x _ => inl x) (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩) (fun _ _ _ _ h => Sum.inl.inj h) (fun v hv => by cases v with | inl x => exact ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).1⟩,rfl⟩ | inr _ => simp [KL] at hv)
  have hKY_eq : (Finset.univ.filter fun y : Fin 18 => inr y ∈ K2).card = KR.card :=
    card_bij (fun y _ => inr y) (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).2,rfl⟩) (fun _ _ _ _ h => Sum.inr.inj h) (fun v hv => by cases v with | inr y => exact ⟨y, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).1⟩,rfl⟩ | inl _ => simp [KR] at hv)
  have hKL19 : KL.card ≤ 19 := by rw [← hKA_eq]; exact (card_le_univ _).trans (by simp)
  have hKR18 : KR.card ≤ 18 := by rw [← hKY_eq]; exact (card_le_univ _).trans (by simp)
  have hKL5 : 5 ≤ KL.card := by
    obtain ⟨v0,hv0⟩ := card_pos.mp (by omega : 0 < K2.card)
    cases v0 with
    | inr y =>
      have hsub : K2.filter (R.Adj (inr y)) ⊆ KL := fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,by rcases hRb _ _ (mem_filter.mp hu).2 with ⟨h, _⟩ | ⟨_, h⟩; simp at h; exact h⟩
      exact (hK2_deg (inr y) hv0).trans (card_le_card hsub)
    | inl x =>
      obtain ⟨y, hy⟩ := card_pos.mp (by have := hK2_deg (inl x) hv0; omega : 0 < (K2.filter (R.Adj (inl x))).card)
      have hsub : K2.filter (R.Adj y) ⊆ KL := fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,by
        have hyR : y.isRight = true := by rcases hRb _ _ (mem_filter.mp hy).2 with ⟨_, h⟩ | ⟨h, _⟩; exact h; simp at h
        rcases hRb _ _ (mem_filter.mp hu).2 with ⟨h, _⟩ | ⟨_, h⟩; cases y <;> simp at hyR h; exact h⟩
      exact (hK2_deg y (mem_filter.mp hy).1).trans (card_le_card hsub)
  have hKR5 : 5 ≤ KR.card := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < KL.card)
    have hsub : K2.filter (R.Adj x) ⊆ KR := fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,by
      have hxL : x.isLeft = true := (mem_filter.mp hx).2
      rcases hRb _ _ (mem_filter.mp hu).2 with ⟨_, h⟩ | ⟨h, _⟩; exact h; cases x <;> simp at hxL h⟩
    exact (hK2_deg x (mem_filter.mp hx).1).trans (card_le_card hsub)
  by_cases hmin7 : 7 ≤ min KL.card KR.card
  · exact close_case2_voss7 hjvz hRb hRf hK2c hK2_2c hK2_deg (by omega)
  have hmin6 : min KL.card KR.card ≤ 6 := by omega
  have hd0_K2 : ∑ v ∈ K2.filter (fun v => w v = 0),(u1 v - u2 v) ≤ ∑ v ∈ K1.filter (fun v => w v = 0),(u1 v - u2 v) :=
    sum_le_sum_of_subset (filter_subset_filter _ hK2_sub)
  have hd1_K2 : ∑ v ∈ K2.filter (fun v => w v = 1),(u1 v - u2 v) ≤ ∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u2 v) :=
    sum_le_sum_of_subset (filter_subset_filter _ hK2_sub)
  have hu2_le_K2 : ∀ v ∈ K2,w v ≤ 1 → u2 v ≤ u1 v := fun v hv hw1 =>
    hu2_le v (hK2_sub hv) (fun h => by have := hShi_w2 v h; omega)
  have hK01_disj : (K2.filter fun v => w v ≤ 1).card + S34.card + S24.card + S2r.card + E4_out.card ≤ 37 := by
    have h1 : Disjoint (K2.filter fun v => w v ≤ 1) Shi := Finset.disjoint_left.mpr fun v hv1 hv2 => by
      have hw1 := (mem_filter.mp hv1).2; have hw2 := hShi_w2 v hv2; omega
    have h2 : Disjoint ((K2.filter fun v => w v ≤ 1) ∪ Shi) E4_out :=
      disjoint_of_subset_left (union_subset ((filter_subset _ _).trans hK2_sub) hShi_sub) hE4o_disj_K1.symm
    have hc := (card_le_univ (((K2.filter fun v => w v ≤ 1) ∪ Shi) ∪ E4_out)).trans (by simp : (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).card ≤ 37)
    rw [card_union_of_disjoint h2,card_union_of_disjoint h1,card_union_of_disjoint hdisj_Shi0_2r, card_union_of_disjoint hdisj_34_24] at hc; omega
  have h4S34_disj : 4 * S34.card + S34.card + S24.card + S2r.card + E4_out.card + (K2.filter fun v => w v = 1).card ≤ 37 := by
    have hd2 : Disjoint (N0_34 ∪ Shi) (K2.filter fun v => w v = 1) := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun v h1 h2 => by have := hN0_34_w0 v h1; have := (mem_filter.mp h2).2; omega,
      Finset.disjoint_left.mpr fun v h1 h2 => by have hw1 := (mem_filter.mp h2).2; have hw2 := hShi_w2 v h1; omega⟩
    have hd3 : Disjoint ((N0_34 ∪ Shi) ∪ (K2.filter fun v => w v = 1)) E4_out :=
      disjoint_of_subset_left (union_subset (union_subset hN0_34_sub hShi_sub) ((filter_subset _ _).trans hK2_sub)) hE4o_disj_K1.symm
    have hc := (card_le_univ (((N0_34 ∪ Shi) ∪ (K2.filter fun v => w v = 1)) ∪ E4_out)).trans (by simp : (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).card ≤ 37)
    rw [card_union_of_disjoint hd3,card_union_of_disjoint hd2,card_union_of_disjoint hdisj_N34_Shi, card_union_of_disjoint hdisj_Shi0_2r, card_union_of_disjoint hdisj_34_24] at hc; omega
  have hhi_disj : cn = 58378 → ((K2.filter fun v => w v = 0) ∩ N4).card ≤ 2 * (E4_out.card + S34.card) ∧ 5 * S34.card + 3 * E4_out.card ≤ 37 ∧ (K2.filter fun v => w v = 0).card + E4_out.card + S34.card + S24.card ≤ 37 := by
    intro hhi; refine ⟨?_, h53_disj, ?_⟩
    · have hsub : (K2.filter fun v => w v = 0) ∩ N4 ⊆ N4 := Finset.inter_subset_right
      have hEsub : E4 ⊆ E4_out ∪ S34 := fun x hx => by
        by_cases hK : x ∈ K1; exact mem_union_right _ (by rw [hS34_eq]; exact mem_filter.mpr ⟨hK, by have := hE4_w4 x hx; omega⟩); exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hK⟩)
      have h := hN4_ext ((K2.filter fun v => w v = 0) ∩ N4) (E4_out ∪ S34) hsub (fun _ _ x hx _ => hEsub hx)
      simp [hhi] at h; have := card_union_le E4_out S34; omega
    · have hle : (K2.filter fun v => w v = 0).card ≤ (K2.filter fun v => w v ≤ 1).card :=
        card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,by have := (mem_filter.mp hv).2; omega⟩
      omega
  have hoj4_K2 : ∀ u ∈ K2,∀ v ∈ K2,R.Adj u v → w u = 4 → w v = 0 := fun u hu v hv hadj hw4 => by
    have h1 := hoj_K1 u (hK2_sub hu) v (hK2_sub hv) hadj; rw [hw4] at h1
    rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> simp at h1 <;> omega
  have hdeg_LR : (∀ y ∈ KR, 5 ≤ (KL.filter (R.Adj y)).card) ∧ (∀ x ∈ KL, 5 ≤ (KR.filter (R.Adj x)).card) := by
    refine ⟨fun y hy => (hK2_deg y (mem_filter.mp hy).1).trans (card_le_card fun u hu => mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hu).1,by
        have hyR := (mem_filter.mp hy).2; rcases hRb _ _ (mem_filter.mp hu).2 with ⟨h, _⟩ | ⟨_, h⟩; cases y <;> simp at hyR h; exact h⟩,(mem_filter.mp hu).2⟩),
      fun x hx => (hK2_deg x (mem_filter.mp hx).1).trans (card_le_card fun u hu => mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hu).1,by
        have hxL := (mem_filter.mp hx).2; rcases hRb _ _ (mem_filter.mp hu).2 with ⟨_, h⟩ | ⟨h, _⟩; exact h; cases x <;> simp at hxL h⟩,(mem_filter.mp hu).2⟩)⟩
  have hN4_w4 : ∀ y ∈ N4,∃ x, R.Adj x y ∧ w x = 4 := fun y hy => by obtain ⟨x, hx, hxy⟩ := hN4_adj y hy; exact ⟨x, hxy, hE4_w4 x hx⟩
  let u1' : Fin 19 ⊕ Fin 18 → ℕ := fun v => if w v ≤ 1 then u1 v else u2 v
  have hs0' : ∑ v ∈ K2.filter (fun v => w v = 0),(u1' v - u2 v) = ∑ v ∈ K2.filter (fun v => w v = 0),(u1 v - u2 v) :=
    sum_congr rfl fun v hv => by simp [u1', (mem_filter.mp hv).2]
  have hs1' : ∑ v ∈ K2.filter (fun v => w v = 1),(u1' v - u2 v) = ∑ v ∈ K2.filter (fun v => w v = 1),(u1 v - u2 v) :=
    sum_congr rfl fun v hv => by simp [u1', (mem_filter.mp hv).2]
  have hu2_le_u1' : ∀ v ∈ K2,u2 v ≤ u1' v := fun v hv => by dsimp only [u1']; split_ifs with h1; exact hu2_le_K2 v hv h1; exact le_refl _
  have hd01_20' : cn = 59217 → (∑ v ∈ K2.filter (fun v => w v = 0),(u1' v - u2 v)) + (∑ v ∈ K2.filter (fun v => w v = 1),(u1' v - u2 v)) ≤ 10000 * S34.card + 4451 * S24.card + 1176 * S2r.card := fun h20 => by
    rw [hs0', hs1']
    rcases hreg with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨h, _⟩
    · exact absurd (h20.symm.trans h) (by decide)
    · exact absurd (h20.symm.trans h) (by decide)
    · simp only [show (59217 : ℕ) ≠ 58378 by decide, ↓reduceIte] at hd01_loc; omega
    · exact absurd (h20.symm.trans h) (by decide)
  have hd0_hi' : cn = 58378 → ∑ v ∈ K2.filter (fun v => w v = 0),(u1' v - u2 v) ≤ 9993 * S34.card + 1623 * S24.card := fun hhi => by
    rw [hs0']
    rcases hreg with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact absurd (hhi.symm.trans h) (by decide)
    · exact absurd (hhi.symm.trans h) (by decide)
    · exact absurd (hhi.symm.trans h) (by decide)
    · simp [hS2r_eq] at hd01_loc; omega
  have hno22_hi' : cn = 58378 → ∀ u ∈ K2,∀ v ∈ K2,R.Adj u v → 2 ≤ w u → 2 ≤ w v → False := fun hhi u hu v hv hadj hwu hwv => by
    have h1 := hoj_K1 u (hK2_sub hu) v (hK2_sub hv) hadj; have := hw u
    rcases hreg with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact absurd (hhi.symm.trans h) (by decide)
    · exact absurd (hhi.symm.trans h) (by decide)
    · exact absurd (hhi.symm.trans h) (by decide)
    · interval_cases h2 : w u <;> simp [h2] at h1 <;> omega
  have hclose5 : cn ≠ 58378 → min KL.card KR.card = 5 → 13 ≤ max KL.card KR.card → False := fun hne hmin5 hmax13 => by
    have hreg5 : (cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ B0 = 67474 ∧ B1 = 0) ∨
                 (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ B0 = 72560 ∧ B1 = 0) ∨
                 (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ B0 = 106824 ∧ B1 = 34104) := by
      rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨h, _⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)
      · exact (hne h).elim
    have hu1_5 : ∀ v ∈ K2,(w v = 0 → (if v ∈ N4 then cn - ds4 else cn - ds3) ≤ u1' v) ∧
                           (w v = 1 → (if v ∈ N4 then cn - 10000 - ds4 else cn - 10000 - ds3) ≤ u1' v) := fun v hv => by
      have := hu1_lb v (hK2_sub hv)
      exact ⟨fun h0 => by simp [u1', h0]; exact this.1 h0,fun h1 => by simp [u1', h1]; have h := this.2.1 h1; simp [hne] at h; exact h⟩
    by_cases hL5 : KL.card = 5
    · exact hH2.2.1 (u1 := u1') (S5 := KL) (B := KR) (N4 := N4) (E4 := E4_out) (S34 := S34) (S24 := S24) (S2r := S2r) hRb h2p4 hzh5 cn ds4 ds3 B0 B1 hreg5 hK2_eq hLR_disj hL5 (min_max_same_714 hmin5 hmax13 hL5) (Nat.le_trans hKR18 (by decide))
        (Or.inl ⟨fun a ha => (mem_filter.mp ha).2,fun y hy => (mem_filter.mp hy).2⟩) hdeg_LR.1 hoj4_K2 hN4_w4
        hu1_5 (fun v hv => hu2_ge v (hK2_sub hv)) hu2_le_u1' (fun v hv => hu2_cn v (hK2_sub hv))
        (by rw [hs0', hs1']; exact (Nat.add_le_add hd0_K2 hd1_K2).trans hd01_B) (by rw [hs1']; exact hd1_K2.trans hd1_B1) hd01_20' (fun _ => by rw [hs1']; exact hd1_K2.trans hd1_loc)
        (fun _ => hS24_3E4o hne) (fun _ => hK01_disj) (fun _ => h4S34_disj) hK2_phi
    · exact hH2.2.1 (u1 := u1') (S5 := KR) (B := KL) (N4 := N4) (E4 := E4_out) (S34 := S34) (S24 := S24) (S2r := S2r) hRb h2p4 hzh5 cn ds4 ds3 B0 B1 hreg5 (by rw [hK2_eq, Finset.union_comm]) hLR_disj.symm (min_max_other_714 hmin5 hmax13 hL5).1 (min_max_other_714 hmin5 hmax13 hL5).2 hKL19
        (Or.inr ⟨fun a ha => (mem_filter.mp ha).2,fun y hy => (mem_filter.mp hy).2⟩) hdeg_LR.2 hoj4_K2 hN4_w4
        hu1_5 (fun v hv => hu2_ge v (hK2_sub hv)) hu2_le_u1' (fun v hv => hu2_cn v (hK2_sub hv))
        (by rw [hs0', hs1']; exact (Nat.add_le_add hd0_K2 hd1_K2).trans hd01_B) (by rw [hs1']; exact hd1_K2.trans hd1_B1) hd01_20' (fun _ => by rw [hs1']; exact hd1_K2.trans hd1_loc)
        (fun _ => hS24_3E4o hne) (fun _ => hK01_disj) (fun _ => h4S34_disj) hK2_phi
  have hclose6 : cn ≠ 60571 → min KL.card KR.card = 6 → 9 ≤ max KL.card KR.card → False := fun hne hmin6' hmax9 => by
    have hreg6 : (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ B0 = 72560 ∧ B1 = 0) ∨
                 (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ B0 = 106824 ∧ B1 = 34104) ∨
                 (cn = 58378 ∧ ds4 = 5815 ∧ ds3 = 544 ∧ B0 = 69951 ∧ B1 = 0) := by
      rcases hreg with ⟨h, _⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact (hne h).elim
      · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)
    have hu1_6 : ∀ v ∈ K2,(w v = 0 → (if v ∈ N4 then cn - ds4 else cn - ds3) ≤ u1' v) ∧
                           (w v = 1 → (if cn = 58378 then cn - 10000 - ds3 else if v ∈ N4 then cn - 10000 - ds4 else cn - 10000 - ds3) ≤ u1' v) := fun v hv =>
      ⟨fun h0 => by simp [u1', h0]; exact (hu1_lb v (hK2_sub hv)).1 h0,fun h1 => by simp [u1', h1]; exact (hu1_lb v (hK2_sub hv)).2.1 h1⟩
    by_cases hL6 : KL.card = 6
    · exact hH2.2.2 (u1 := u1') (S6 := KL) (B := KR) (N4 := N4) (E4 := E4_out) (S34 := S34) (S24 := S24) (S2r := S2r) hRb h2p4 hzh5 hzh6 cn ds4 ds3 B0 B1 hreg6 hK2_eq hLR_disj hL6 (min_max_same_714 hmin6' hmax9 hL6) (Nat.le_trans hKR18 (by decide))
        (Or.inl ⟨fun a ha => (mem_filter.mp ha).2,fun y hy => (mem_filter.mp hy).2⟩) hdeg_LR.1 hdeg_LR.2 hN4_w4
        hu1_6 (fun v hv => hu2_ge v (hK2_sub hv)) hu2_le_u1' (fun v hv => hu2_cn v (hK2_sub hv))
        (by rw [hs0', hs1']; exact (Nat.add_le_add hd0_K2 hd1_K2).trans hd01_B) (by rw [hs1']; exact hd1_K2.trans hd1_B1) hd01_20' (fun _ => by rw [hs1']; exact hd1_K2.trans hd1_loc)
        (fun h20 => ⟨hK01_disj, hS24_3E4o (fun h => absurd (h20.symm.trans h) (by decide)),mul5_le37_714 h53_disj⟩) hd0_hi' hhi_disj hno22_hi' hK2_phi
    · exact hH2.2.2 (u1 := u1') (S6 := KR) (B := KL) (N4 := N4) (E4 := E4_out) (S34 := S34) (S24 := S24) (S2r := S2r) hRb h2p4 hzh5 hzh6 cn ds4 ds3 B0 B1 hreg6 (by rw [hK2_eq, Finset.union_comm]) hLR_disj.symm (min_max_other_714 hmin6' hmax9 hL6).1 (min_max_other_714 hmin6' hmax9 hL6).2 hKL19
        (Or.inr ⟨fun a ha => (mem_filter.mp ha).2,fun y hy => (mem_filter.mp hy).2⟩) hdeg_LR.2 hdeg_LR.1 hN4_w4
        hu1_6 (fun v hv => hu2_ge v (hK2_sub hv)) hu2_le_u1' (fun v hv => hu2_cn v (hK2_sub hv))
        (by rw [hs0', hs1']; exact (Nat.add_le_add hd0_K2 hd1_K2).trans hd01_B) (by rw [hs1']; exact hd1_K2.trans hd1_B1) hd01_20' (fun _ => by rw [hs1']; exact hd1_K2.trans hd1_loc)
        (fun h20 => ⟨hK01_disj, hS24_3E4o (fun h => absurd (h20.symm.trans h) (by decide)),mul5_le37_714 h53_disj⟩) hd0_hi' hhi_disj hno22_hi' hK2_phi
  rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · by_cases hsk : min KL.card KR.card = 5 ∧ 14 ≤ max KL.card KR.card
    · exact hclose5 (by omega) hsk.1 (by omega)
    · exact close_case1_top2_box_m (m := 7) (aCap := 19) (d := 1) (delta := 5) (W0 := 4) (D := 10000) (c_num := 60571) (u_min := 40001) (req_max := 0)
        hghlm htz hRb hw hsame hopp hK2_4 hK2c hK2_2c (by omega) (by omega) (by omega) hK2_deg (fun v hv => hu2_ge v (hK2_sub hv)) hK2_phi
        [20570,20570,20570,20570,20570] 0 [3334,13334,20570,20570,20570] 67474
        (fun _ => 0) (fun v => if w v = 0 then u1 v - u2 v else 0) (by decide) (by decide)
        (fun v hv => by have h2 := hu2_ge v (hK2_sub hv); have hwv := hw v; interval_cases w v <;> simp <;> omega)
        (by simp)
        (fun v hv => by
          have h1 := hu1_lb v (hK2_sub hv); have h2 := hu2_ge v (hK2_sub hv); have hwv := hw v
          interval_cases h : w v <;> simp [h] at h1 ⊢
          · split_ifs at h1 <;> omega
          · have := hu2_le_K2 v hv (by omega); have hd := single_le_sum (s := K1.filter (fun z => w z = 1)) (f := fun z => u1 z - u2 z) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hK2_sub hv, h⟩)
            have := hd1_B1; split_ifs at h1 <;> omega
          · omega
          · omega
          · omega)
        (by rw [← sum_filter]; omega)
        (Or.inl rfl) ojOv_b714_16 (by decide) (fun x _ y _ _ => by have := hw x; dsimp only [ojOv_b714_16]; interval_cases w x <;> exact hw y)
        (by rw [hKA_eq, hKY_eq]; omega) stA_7_1_4_5 stY_7_1_4_5 oa_7_1_4_5 ojRaw_7_1_4_5 zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4
        ok_zh_len_7_1_4 ok_zh_chk_7_1_4 ok_st2c_len_7_1_4 ok_st2c_chk_7_1_4 ok_dwd_7_1_4_5
        (fun s big hs_lo hs_hi hbig_lo hbig_hi hs_eq hbig_eq => by rw [hKA_eq, hKY_eq] at hs_eq hbig_eq; exact ok_stage_b714_16 s big hs_lo hs_hi hbig_lo hbig_hi (fun h => hsk ⟨by omega, by omega⟩))
  · by_cases hsk5 : min KL.card KR.card = 5 ∧ 13 ≤ max KL.card KR.card
    · exact hclose5 (by omega) hsk5.1 hsk5.2
    by_cases hsk6 : min KL.card KR.card = 6 ∧ max KL.card KR.card = 19
    · exact hclose6 (by omega) hsk6.1 (by omega)
    exact close_case1_top2_box_m (m := 7) (aCap := 19) (d := 1) (delta := 5) (W0 := 4) (D := 10000) (c_num := 60271) (u_min := 40001) (req_max := 0)
      hghlm htz hRb hw hsame hopp hK2_4 hK2c hK2_2c (by omega) (by omega) (by omega) hK2_deg (fun v hv => hu2_ge v (hK2_sub hv)) hK2_phi
      [20270,20270,20270,20270,20270] 0 [3250,13250,20270,20270,20270] 72560
      (fun _ => 0) (fun v => if w v = 0 then u1 v - u2 v else 0) (by decide) (by decide)
      (fun v hv => by have h2 := hu2_ge v (hK2_sub hv); have hwv := hw v; interval_cases w v <;> simp <;> omega)
      (by simp)
      (fun v hv => by
        have h1 := hu1_lb v (hK2_sub hv); have h2 := hu2_ge v (hK2_sub hv); have hwv := hw v
        interval_cases h : w v <;> simp [h] at h1 ⊢
        · split_ifs at h1 <;> omega
        · have := hu2_le_K2 v hv (by omega); have hd := single_le_sum (s := K1.filter (fun z => w z = 1)) (f := fun z => u1 z - u2 z) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hK2_sub hv, h⟩)
          have := hd1_B1; split_ifs at h1 <;> omega
        · omega
        · omega
        · omega)
      (by rw [← sum_filter]; omega)
      (Or.inl rfl) ojOv_b714_17 (by decide) (fun x hx y hy hadj => by have h1 := hoj_K1 x (hK2_sub hx) y (hK2_sub hy) hadj; have := hw x; dsimp only [ojOv_b714_17]; interval_cases w x <;> exact h1)
      (by rw [hKA_eq, hKY_eq]; omega) stA_7_1_4_5 stY_7_1_4_5 oa_7_1_4_5 ojRaw_7_1_4_5 zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4
      ok_zh_len_7_1_4 ok_zh_chk_7_1_4 ok_st2c_len_7_1_4 ok_st2c_chk_7_1_4 ok_dwd_7_1_4_5
      (fun s big hs_lo hs_hi hbig_lo hbig_hi hs_eq hbig_eq => by rw [hKA_eq, hKY_eq] at hs_eq hbig_eq; exact ok_stage_b714_17 s big hs_lo hs_hi hbig_lo hbig_hi (fun h => by rcases h with h5 | h6; exact hsk5 ⟨by omega, by omega⟩; exact hsk6 ⟨by omega, by omega⟩))
  · by_cases hsk5 : min KL.card KR.card = 5 ∧ 13 ≤ max KL.card KR.card
    · exact hclose5 (by omega) hsk5.1 hsk5.2
    by_cases hsk6 : min KL.card KR.card = 6 ∧ 9 ≤ max KL.card KR.card
    · exact hclose6 (by omega) hsk6.1 hsk6.2
    exact close_case1_top2_box_m (m := 7) (aCap := 19) (d := 1) (delta := 5) (W0 := 4) (D := 10000) (c_num := 59217) (u_min := 40001) (req_max := 0)
      hghlm htz hRb hw hsame hopp hK2_4 hK2c hK2_2c (by omega) (by omega) (by omega) hK2_deg (fun v hv => hu2_ge v (hK2_sub hv)) hK2_phi
      [19216,19216,19216,19216,19216] 0 [3667,13667,19216,19216,19216] 140928
      (fun _ => 0) (fun v => if w v ≤ 1 then u1 v - u2 v else 0) (by decide) (by decide)
      (fun v hv => by have h2 := hu2_ge v (hK2_sub hv); have hwv := hw v; interval_cases w v <;> simp <;> omega)
      (by simp)
      (fun v hv => by
        have h1 := hu1_lb v (hK2_sub hv); have h2 := hu2_ge v (hK2_sub hv); have hwv := hw v
        interval_cases h : w v <;> simp [h] at h1 ⊢
        · split_ifs at h1 <;> omega
        · split_ifs at h1 <;> omega
        · omega
        · omega
        · omega)
      (by
        rw [← sum_filter]
        have h01 : K2.filter (fun v => w v ≤ 1) = (K2.filter fun v => w v = 0) ∪ (K2.filter fun v => w v = 1) := by ext v; by_cases hv : v ∈ K2 <;> simp [hv]; constructor <;> omega
        have hd : Disjoint (K2.filter fun v => w v = 0) (K2.filter fun v => w v = 1) := Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
        rw [h01,sum_union hd]; omega)
      (Or.inl rfl) ojOv_b714_20 (by decide) (fun x hx y hy hadj => by have h1 := hoj_K1 x (hK2_sub hx) y (hK2_sub hy) hadj; have := hw x; dsimp only [ojOv_b714_20]; interval_cases w x <;> exact h1)
      (by rw [hKA_eq, hKY_eq]; omega) stA_7_1_4_5 stY_7_1_4_5 oa_7_1_4_5 ojRaw_7_1_4_5 zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4
      ok_zh_len_7_1_4 ok_zh_chk_7_1_4 ok_st2c_len_7_1_4 ok_st2c_chk_7_1_4 ok_dwd_7_1_4_5
      (fun s big hs_lo hs_hi hbig_lo hbig_hi hs_eq hbig_eq => by rw [hKA_eq, hKY_eq] at hs_eq hbig_eq; exact ok_stage_b714_20 s big hs_lo hs_hi hbig_lo hbig_hi (fun h => by rcases h with h5 | h6; exact hsk5 ⟨by omega, by omega⟩; exact hsk6 ⟨by omega, by omega⟩))
  · by_cases hsk6 : min KL.card KR.card = 6 ∧ 15 ≤ max KL.card KR.card
    · exact hclose6 (by omega) hsk6.1 (by omega)
    exact close_case1_top2_box_m (m := 7) (aCap := 19) (d := 1) (delta := 5) (W0 := 4) (D := 10000) (c_num := 58378) (u_min := 40001) (req_max := 0)
      hghlm htz hRb hw hsame hopp hK2_4 hK2c hK2_2c (by omega) (by omega) (by omega) hK2_deg (fun v hv => hu2_ge v (hK2_sub hv)) hK2_phi
      [18377,18377,18377,18377,18377] 0 [5815,10544,18377,18377,18377] 69951
      (fun _ => 0) (fun v => if w v = 0 then u1 v - u2 v else 0) (by decide) (by decide)
      (fun v hv => by have h2 := hu2_ge v (hK2_sub hv); have hwv := hw v; interval_cases w v <;> simp <;> omega)
      (by simp)
      (fun v hv => by
        have h1 := hu1_lb v (hK2_sub hv); have h2 := hu2_ge v (hK2_sub hv); have hwv := hw v
        interval_cases h : w v <;> simp [h] at h1 ⊢
        · split_ifs at h1 <;> omega
        · have := hu2_le_K2 v hv (by omega); have hd := single_le_sum (s := K1.filter (fun z => w z = 1)) (f := fun z => u1 z - u2 z) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hK2_sub hv, h⟩)
          have := hd1_B1; omega
        · omega
        · omega
        · omega)
      (by rw [← sum_filter]; omega)
      (Or.inl rfl) ojOv_b714_hi (by decide) (fun x hx y hy hadj => by have h1 := hoj_K1 x (hK2_sub hx) y (hK2_sub hy) hadj; have := hw x; dsimp only [ojOv_b714_hi]; interval_cases w x <;> exact h1)
      (by rw [hKA_eq, hKY_eq]; omega) stA_7_1_4_5 stY_7_1_4_5 oa_7_1_4_5 ojRaw_7_1_4_5 zhTbls_7_1_4 st2cA_7_1_4 st2cY_7_1_4
      ok_zh_len_7_1_4 ok_zh_chk_7_1_4 ok_st2c_len_7_1_4 ok_st2c_chk_7_1_4 ok_dwd_7_1_4_5
      (fun s big hs_lo hs_hi hbig_lo hbig_hi hs_eq hbig_eq => by rw [hKA_eq, hKY_eq] at hs_eq hbig_eq; exact ok_stage_b714_hi s big hs_lo hs_hi hbig_lo hbig_hi (fun h => hsk6 ⟨by omega, by omega⟩))
private lemma arith_tri_59217 (n0 s2 s24 s2r d24 d2r : ℕ)
    (h4 : 4 ≤ n0) (hs2 : s2 = s24 + s2r) (h19 : s2 ≤ 19) (hpos : 1 ≤ s24)
    (hd24 : d24 ≤ 4451 * s24) (hd2r : d2r ≤ 1176 * s2r)
    (h24_ok : ¬((n0 - 2) * (59217 - 40001) < s24 * (40001 - (59217 - 20000 - 3667))))
    (hj_fail : ¬(d24 + d2r + 2 * (59217 - 40001) ≤ n0 * (59217 - 40001))) :
    (n0 = 4 ∧ 11 ≤ s2 ∧ 5 ≤ s24 ∧ s24 ≤ 8) ∨
    (n0 = 5 ∧ 16 ≤ s2 ∧ 11 ≤ s24 ∧ s24 ≤ 12) ∨
    (n0 = 6 ∧ s2 = 19 ∧ s24 = 17) := by
  rcases (by omega : n0 = 4 ∨ n0 = 5 ∨ n0 = 6) with rfl | rfl | rfl
  · have h8 : s24 ≤ 8 := by omega
    left; exact ⟨rfl, by omega, by omega, h8⟩
  · have h12 : s24 ≤ 12 := by omega
    right; left; exact ⟨rfl, by omega, by omega, h12⟩
  · have h17 : s24 ≤ 17 := by omega
    right; right; exact ⟨rfl, by omega, by omega⟩
private lemma arith_exact_59217 (n0 n1d s2 s24 s2r e4o d24 d2r : ℕ)
    (h4 : 4 ≤ n0) (h1 : 1 ≤ n1d) (hs2 : s2 = s24 + s2r) (hpos : 1 ≤ s24)
    (h37 : s24 + s2r + (n0 + n1d) + e4o ≤ 37) (h3e : s24 ≤ 3 * e4o)
    (h1s : s2 ≤ 19 ∨ 8 ≤ n0 + n1d)
    (hd24 : d24 ≤ 4451 * s24) (hd2r : d2r ≤ 1176 * s2r)
    (h24_ok : ¬((n0 - 2) * (59217 - 40001) < s24 * (40001 - (59217 - 20000 - 3667))))
    (hj_fail : ¬(d24 + d2r + 2 * (59217 - 40001) ≤ n0 * (59217 - 40001) + n1d * 9216)) :
    n0 = 4 ∧ n1d = 1 ∧ s24 = 8 ∧ s2r = 11 := by
  rcases h1s with h19 | h8
  · rcases (by omega : n0 = 4 ∨ n0 = 5) with rfl | rfl
    · have : s24 ≤ 8 := by omega
      omega
    · have : s24 ≤ 12 := by omega
      omega
  · omega
private lemma arith_shi_bud (cn ds4 s34 n34 n24 s24 s2r e4o dshi : ℕ)
    (hreg : (cn = 60571 ∧ ds4 = 3334 ∧ s2r = 0 ∧ dshi ≤ 9430 * s34 + 2764 * s24 + 1176 * s2r) ∨
            (cn = 60271 ∧ ds4 = 3250 ∧ s2r = 0 ∧ dshi ≤ 9980 * s34 + 2980 * s24 + 1176 * s2r) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ dshi ≤ 10000 * s34 + 4451 * s24 + 1176 * s2r))
    (hs34 : 1 ≤ s34) (h4s : 4 * s34 ≤ n34) (hn24 : 4 ≤ n24) (h3e : s24 ≤ 3 * e4o)
    (hc37 : 5 * s34 + n24 + s24 + s2r + e4o ≤ 37) (h19 : s24 ≤ 19 ∨ 8 ≤ n24) :
    dshi + 2 * (cn - 40001) ≤ n24 * (cn - 40001) + n34 * (cn - ds4 - 40001) := by
  rcases hreg with ⟨rfl, rfl, rfl, hd⟩ | ⟨rfl, rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ <;> rcases h19 with h | h <;> omega
private lemma close_714_K1_s24e {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {u1 : Fin 19 ⊕ Fin 18 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K1 S2r N1 : Finset (Fin 19 ⊕ Fin 18))
    (hS2r_sub : S2r ⊆ K1) (hN1_sub : N1 ⊆ K1) (hdisj_SN : Disjoint S2r N1)
    (hK1_deg : ∀ v ∈ K1,4 ≤ (K1.filter (R.Adj v)).card)
    (hK1_phi : phi2 K1 u1 < 10000 * bipEdgesIn R K1)
    (hu1_le : ∀ v ∈ K1,u1 v ≤ 59217) (hu1_min : ∀ v ∈ K1,30001 ≤ u1 v)
    (hS2r_u1 : ∀ v ∈ S2r, 38825 ≤ u1 v) (hN1_u1 : ∀ y ∈ N1,49217 ≤ u1 y)
    (hN1_nbrs : ∀ a ∈ S2r, ∀ y ∈ K1,R.Adj a y → y ∈ N1)
    (hN1_ex : ∀ y ∈ N1,∃ a ∈ S2r, R.Adj a y)
    (hS2r_gt : (N1.card - 2) * 9216 < 1176 * S2r.card) : False := by
  classical
  have hS2r_ne : S2r.Nonempty := card_pos.mp (by omega)
  have hS2r_1side : (∀ v ∈ S2r, v.isLeft) ∨ (∀ v ∈ S2r, v.isRight) := by
    by_contra h2; push_neg at h2; rcases h2 with ⟨⟨a1,ha1,ha1n⟩,⟨a2,ha2,ha2n⟩⟩
    have hN8 : 8 ≤ N1.card := by
      have hsubL : K1.filter (R.Adj a1) ⊆ N1.filter fun y => y.isLeft := fun y hy => mem_filter.mpr ⟨hN1_nbrs a1 ha1 y (mem_filter.mp hy).1 (mem_filter.mp hy).2,by rcases hRb _ _ (mem_filter.mp hy).2 with ⟨h, _⟩ | ⟨_, h⟩; cases a1 <;> simp at ha1n h; exact h⟩
      have hsubR : K1.filter (R.Adj a2) ⊆ N1.filter fun y => y.isRight := fun y hy => mem_filter.mpr ⟨hN1_nbrs a2 ha2 y (mem_filter.mp hy).1 (mem_filter.mp hy).2,by rcases hRb _ _ (mem_filter.mp hy).2 with ⟨_, h⟩ | ⟨h, _⟩; exact h; cases a2 <;> simp at ha2n h⟩
      have hd : Disjoint (N1.filter fun y => y.isLeft) (N1.filter fun y => y.isRight) := Finset.disjoint_left.mpr fun v h1 h2 => by cases v <;> simp at h1 h2
      have hc := card_le_card (union_subset (filter_subset (fun y => y.isLeft) N1) (filter_subset (fun y => y.isRight) N1))
      rw [card_union_of_disjoint hd] at hc
      have := (hK1_deg a1 (hS2r_sub ha1)).trans (card_le_card hsubL)
      have := (hK1_deg a2 (hS2r_sub ha2)).trans (card_le_card hsubR); omega
    have hc := (card_le_univ (S2r ∪ N1)).trans (by simp : (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).card ≤ 37)
    rw [card_union_of_disjoint hdisj_SN] at hc; omega
  have hN1_4 : N1.card = 4 := by
    have h4 : 4 ≤ N1.card := by obtain ⟨v0,hv0⟩ := hS2r_ne; exact (hK1_deg v0 (hS2r_sub hv0)).trans (card_le_card fun y hy => hN1_nbrs v0 hv0 y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
    have h19 : S2r.card ≤ 19 := by
      rcases hS2r_1side with hL | hR
      · exact (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, hL v hv⟩).trans (by rw [card_univ_isLeft])
      · exact (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, hR v hv⟩).trans (by rw [card_univ_isRight]; omega)
    omega
  let isA : Fin 19 ⊕ Fin 18 → Bool := fun v => if (∀ a ∈ S2r, a.isLeft) then v.isLeft else v.isRight
  have hisA_L : (∀ a ∈ S2r, a.isLeft) → ∀ v, isA v = v.isLeft := fun hL v => by dsimp only [isA]; rw [if_pos hL]
  have hisA_R : (∀ a ∈ S2r, a.isRight) → ∀ v, isA v = v.isRight := fun hR v => by
    have hnotL : ¬ (∀ a ∈ S2r, a.isLeft) := fun hL => by
      obtain ⟨a0,ha0⟩ := hS2r_ne; have h1 := hL a0 ha0; have h2 := hR a0 ha0; cases a0 <;> simp at h1 h2
    dsimp only [isA]; rw [if_neg hnotL]
  let Arest := (K1 \ S2r).filter fun v => isA v
  let Brest := (K1 \ N1).filter fun v => !isA v
  have hS2r_A : ∀ v ∈ S2r, isA v = true := fun v hv => by
    rcases hS2r_1side with hL | hR
    · rw [hisA_L hL]; exact hL v hv
    · rw [hisA_R hR]; exact hR v hv
  have hN1_B : ∀ y ∈ N1,!isA y = true := fun y hy => by
    obtain ⟨v, hv, hvy⟩ := hN1_ex y hy
    rcases hS2r_1side with hL | hR
    · rw [hisA_L hL]; have := hL v hv; rcases hRb v y hvy with ⟨_, h⟩ | ⟨h, _⟩ <;> cases v <;> cases y <;> simp at this h ⊢
    · rw [hisA_R hR]; have := hR v hv; rcases hRb v y hvy with ⟨h, _⟩ | ⟨_, h⟩ <;> cases v <;> cases y <;> simp at this h ⊢
  have hS2r_Arest_19 : S2r.card + Arest.card ≤ 19 := by
    have hd : Disjoint S2r Arest := Finset.disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 h1
    rw [← card_union_of_disjoint hd]
    rcases hS2r_1side with hL | hR
    · exact (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, by rcases Finset.mem_union.mp hv with h | h; exact hL v h; have := (mem_filter.mp h).2; rwa [hisA_L hL] at this⟩).trans (by rw [card_univ_isLeft])
    · exact (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, by rcases Finset.mem_union.mp hv with h | h; exact hR v h; have := (mem_filter.mp h).2; rwa [hisA_R hR] at this⟩).trans (by rw [card_univ_isRight]; omega)
  have hArest_le3 : Arest.card ≤ 3 := by omega
  have he_le : bipEdgesIn R K1 ≤ 4 * S2r.card + Arest.card * (4 + Brest.card) := by
    unfold bipEdgesIn
    have hpart : (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ K1 ∧ inr p.2 ∈ K1 ∧ R.Adj (inl p.1) (inr p.2)) ⊆
        (Finset.univ.filter fun p : Fin 19 × Fin 18 => (inl p.1 ∈ S2r ∧ inr p.2 ∈ N1) ∨ (inr p.2 ∈ S2r ∧ inl p.1 ∈ N1)) ∪
        (Finset.univ.filter fun p : Fin 19 × Fin 18 => (inl p.1 ∈ Arest ∧ inr p.2 ∈ N1 ∪ Brest) ∨ (inr p.2 ∈ Arest ∧ inl p.1 ∈ N1 ∪ Brest)) := by
      intro ⟨x, y⟩ hp; rw [mem_filter] at hp
      rcases hS2r_1side with hL | hR
      · by_cases hx : inl x ∈ S2r
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hx, hN1_nbrs _ hx _ hp.2.2.1 hp.2.2.2⟩⟩)
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp.2.1,hx⟩,by rw [hisA_L hL]; rfl⟩,?_⟩⟩)
          by_cases hy : inr y ∈ N1; exact mem_union_left _ hy
          exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp.2.2.1,hy⟩,by rw [hisA_L hL]; rfl⟩)
      · by_cases hy : inr y ∈ S2r
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hy, hN1_nbrs _ hy _ hp.2.1 hp.2.2.2.symm⟩⟩)
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp.2.2.1,hy⟩,by rw [hisA_R hR]; rfl⟩,?_⟩⟩)
          by_cases hx : inl x ∈ N1; exact mem_union_left _ hx
          exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp.2.1,hx⟩,by rw [hisA_R hR]; rfl⟩)
    have h1 : (Finset.univ.filter fun p : Fin 19 × Fin 18 => (inl p.1 ∈ S2r ∧ inr p.2 ∈ N1) ∨ (inr p.2 ∈ S2r ∧ inl p.1 ∈ N1)).card ≤ S2r.card * N1.card := by
      rw [← card_product]
      rcases hS2r_1side with hL | hR
      · refine card_le_card_of_injOn (fun p => (inl p.1,inr p.2)) ?_ ?_
        · intro p hp; rw [Finset.mem_coe, mem_filter] at hp; rw [Finset.mem_coe]; rcases hp.2 with ⟨h1,h2⟩ | ⟨h1,_⟩; exact mem_product.mpr ⟨h1,h2⟩; exfalso; have := hL _ h1; simp at this
        · intro p1 _ p2 _ heq; exact Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inr.inj (Prod.mk.inj heq).2)
      · refine card_le_card_of_injOn (fun p => (inr p.2,inl p.1)) ?_ ?_
        · intro p hp; rw [Finset.mem_coe, mem_filter] at hp; rw [Finset.mem_coe]; rcases hp.2 with ⟨h1,_⟩ | ⟨h1,h2⟩; exfalso; have := hR _ h1; simp at this; exact mem_product.mpr ⟨h1,h2⟩
        · intro p1 _ p2 _ heq; exact Prod.ext (Sum.inl.inj (Prod.mk.inj heq).2) (Sum.inr.inj (Prod.mk.inj heq).1)
    have h2 : (Finset.univ.filter fun p : Fin 19 × Fin 18 => (inl p.1 ∈ Arest ∧ inr p.2 ∈ N1 ∪ Brest) ∨ (inr p.2 ∈ Arest ∧ inl p.1 ∈ N1 ∪ Brest)).card ≤ Arest.card * (N1 ∪ Brest).card := by
      rw [← card_product]
      rcases hS2r_1side with hL | hR
      · refine card_le_card_of_injOn (fun p => (inl p.1,inr p.2)) ?_ ?_
        · intro p hp; rw [Finset.mem_coe, mem_filter] at hp; rw [Finset.mem_coe]; rcases hp.2 with ⟨h1,h2⟩ | ⟨h1,_⟩; exact mem_product.mpr ⟨h1,h2⟩; exfalso; have := (mem_filter.mp h1).2; rw [hisA_L hL] at this; simp at this
        · intro p1 _ p2 _ heq; exact Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inr.inj (Prod.mk.inj heq).2)
      · refine card_le_card_of_injOn (fun p => (inr p.2,inl p.1)) ?_ ?_
        · intro p hp; rw [Finset.mem_coe, mem_filter] at hp; rw [Finset.mem_coe]; rcases hp.2 with ⟨h1,_⟩ | ⟨h1,h2⟩; exfalso; have := (mem_filter.mp h1).2; rw [hisA_R hR] at this; simp at this; exact mem_product.mpr ⟨h1,h2⟩
        · intro p1 _ p2 _ heq; exact Prod.ext (Sum.inl.inj (Prod.mk.inj heq).2) (Sum.inr.inj (Prod.mk.inj heq).1)
    have hN1B : (N1 ∪ Brest).card ≤ 4 + Brest.card := (card_union_le N1 Brest).trans (by omega)
    have htot := (card_le_card hpart).trans (card_union_le _ _)
    have := Nat.mul_le_mul_left Arest.card hN1B; rw [hN1_4] at h1; omega
  have hmax2 : (K1.offDiag.image (fun p => u1 p.1 + u1 p.2)).max.getD 0 ≤ 2 * 59217 := by
    cases hm : (K1.offDiag.image (fun p => u1 p.1 + u1 p.2)).max with
    | bot => change 0 ≤ 2 * 59217; omega
    | coe m => change m ≤ 2 * 59217; obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (mem_of_max hm); rw [mem_offDiag] at hp; have := hu1_le p.1 hp.1; have := hu1_le p.2 hp.2.1; omega
  have hsum_lb : S2r.card * 38825 + 4 * 49217 + (Arest.card + Brest.card) * 30001 ≤ ∑ v ∈ K1,u1 v := by
    have hd2 : Disjoint Arest Brest := Finset.disjoint_left.mpr fun v h1 h2 => by have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2; simp [h1'] at h2'
    have hd3 : Disjoint (S2r ∪ N1) (Arest ∪ Brest) := Finset.disjoint_left.mpr fun v h1 h2 => by
      rcases Finset.mem_union.mp h1 with hS | hN <;> rcases Finset.mem_union.mp h2 with hA | hB
      · exact (mem_sdiff.mp (mem_filter.mp hA).1).2 hS
      · have h1' := hS2r_A v hS; have h2' := (mem_filter.mp hB).2; simp [h1'] at h2'
      · have h1' := hN1_B v hN; have h2' := (mem_filter.mp hA).2; simp [h2'] at h1'
      · exact (mem_sdiff.mp (mem_filter.mp hB).1).2 hN
    have hsub : (S2r ∪ N1) ∪ (Arest ∪ Brest) ⊆ K1 := union_subset (union_subset hS2r_sub hN1_sub) (union_subset ((filter_subset _ _).trans sdiff_subset) ((filter_subset _ _).trans sdiff_subset))
    have hle := sum_le_sum_of_subset hsub (f := u1)
    rw [sum_union hd3,sum_union hdisj_SN, sum_union hd2] at hle
    have h1' : S2r.card * 38825 ≤ ∑ v ∈ S2r, u1 v := (by simp : S2r.card * 38825 = ∑ _v ∈ S2r, 38825).trans_le (sum_le_sum fun v hv => hS2r_u1 v hv)
    have h2' : 4 * 49217 ≤ ∑ v ∈ N1,u1 v := by rw [← hN1_4]; exact (by simp : N1.card * 49217 = ∑ _v ∈ N1,49217).trans_le (sum_le_sum fun y hy => hN1_u1 y hy)
    have h3' : Arest.card * 30001 ≤ ∑ v ∈ Arest, u1 v := (by simp : Arest.card * 30001 = ∑ _v ∈ Arest, 30001).trans_le (sum_le_sum fun v hv => hu1_min v (mem_sdiff.mp (mem_filter.mp hv).1).1)
    have h4' : Brest.card * 30001 ≤ ∑ v ∈ Brest, u1 v := (by simp : Brest.card * 30001 = ∑ _v ∈ Brest, 30001).trans_le (sum_le_sum fun v hv => hu1_min v (mem_sdiff.mp (mem_filter.mp hv).1).1)
    linarith [hle, h1', h2', h3', h4']
  have hAB : Arest.card * (4 + Brest.card) ≤ 4 * Arest.card + 3 * Brest.card := by
    rcases (by omega : Arest.card = 0 ∨ Arest.card = 1 ∨ Arest.card = 2 ∨ Arest.card = 3) with h | h | h | h <;> (rw [h]; omega)
  unfold phi2 at hK1_phi; omega
private lemma close_714_K1_20_sdiff {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {u1 : Fin 19 ⊕ Fin 18 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K1 S24 S2r N0_24 N1 : Finset (Fin 19 ⊕ Fin 18))
    (hS24_sub : S24 ⊆ K1) (hS2r_sub : S2r ⊆ K1) (hN0_24_sub : N0_24 ⊆ K1) (hN1_sub : N1 ⊆ K1)
    (hdisj_24_2r : Disjoint S24 S2r) (hdisj_S2_N24 : Disjoint (S24 ∪ S2r) N0_24) (hdisj_S2_N1 : Disjoint (S24 ∪ S2r) N1)
    (hK1_deg : ∀ v ∈ K1,4 ≤ (K1.filter (R.Adj v)).card)
    (hK1_phi : phi2 K1 u1 < 10000 * bipEdgesIn R K1)
    (hu1_le : ∀ v ∈ K1,u1 v ≤ 59217)
    (hS24_u1 : ∀ v ∈ S24,35550 ≤ u1 v) (hS2r_u1 : ∀ v ∈ S2r, 38825 ≤ u1 v)
    (hN0_24_u1 : ∀ y ∈ N0_24,59217 ≤ u1 y) (hN1_u1 : ∀ y ∈ N1,49217 ≤ u1 y)
    (hN24_nbrs : ∀ a ∈ S24,∀ y ∈ K1,R.Adj a y → y ∈ N0_24)
    (hN1_nbrs : ∀ a ∈ S2r, ∀ y ∈ K1,R.Adj a y → y ∈ N1)
    (hexact : N0_24.card = 4 ∧ (N1 \ N0_24).card = 1 ∧ S24.card = 8 ∧ S2r.card = 11) : False := by
  classical
  let S2 := S24 ∪ S2r
  have hS2_sub : S2 ⊆ K1 := union_subset hS24_sub hS2r_sub
  have hS2_c : S2.card = 19 := by rw [card_union_of_disjoint hdisj_24_2r]; omega
  have hN01_c : (N0_24 ∪ N1).card = 5 := by rw [← Finset.union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]; omega
  have hS2_allL : ∀ x : Fin 19,inl x ∈ S2 := by
    have hS2_L : ∀ a ∈ S2,a.isLeft := by
      by_contra hnot; push_neg at hnot; rcases hnot with ⟨a0,ha0,ha0n⟩
      have ha0R : a0.isRight := by cases a0 <;> simp at ha0n ⊢
      by_cases hallR : ∀ a ∈ S2,a.isRight
      · have := (card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, hallR a ha⟩).trans (by rw [card_univ_isRight]); omega
      · push_neg at hallR; rcases hallR with ⟨a1,ha1,ha1n⟩
        have ha1L : a1.isLeft := by cases a1 <;> simp at ha1n ⊢
        have hsubL : K1.filter (R.Adj a0) ⊆ (N0_24 ∪ N1).filter fun y => y.isLeft := fun y hy => mem_filter.mpr ⟨by rcases Finset.mem_union.mp ha0 with h24 | h2r; exact mem_union_left _ (hN24_nbrs a0 h24 y (mem_filter.mp hy).1 (mem_filter.mp hy).2); exact mem_union_right _ (hN1_nbrs a0 h2r y (mem_filter.mp hy).1 (mem_filter.mp hy).2),by rcases hRb _ _ (mem_filter.mp hy).2 with ⟨h,_⟩ | ⟨_,h⟩; cases a0 <;> simp at ha0R h; exact h⟩
        have hsubR : K1.filter (R.Adj a1) ⊆ (N0_24 ∪ N1).filter fun y => y.isRight := fun y hy => mem_filter.mpr ⟨by rcases Finset.mem_union.mp ha1 with h24 | h2r; exact mem_union_left _ (hN24_nbrs a1 h24 y (mem_filter.mp hy).1 (mem_filter.mp hy).2); exact mem_union_right _ (hN1_nbrs a1 h2r y (mem_filter.mp hy).1 (mem_filter.mp hy).2),by rcases hRb _ _ (mem_filter.mp hy).2 with ⟨_,h⟩ | ⟨h,_⟩; exact h; cases a1 <;> simp at ha1L h⟩
        have hd : Disjoint ((N0_24 ∪ N1).filter fun y => y.isLeft) ((N0_24 ∪ N1).filter fun y => y.isRight) := Finset.disjoint_left.mpr fun v h1 h2 => by cases v <;> simp at h1 h2
        have hle := card_le_card (union_subset (filter_subset (fun y => y.isLeft) (N0_24 ∪ N1)) (filter_subset (fun y => y.isRight) (N0_24 ∪ N1)))
        rw [card_union_of_disjoint hd] at hle
        have := (hK1_deg a0 (hS2_sub ha0)).trans (card_le_card hsubL)
        have := (hK1_deg a1 (hS2_sub ha1)).trans (card_le_card hsubR); omega
    have heq : S2 = Finset.univ.filter fun v : Fin 19 ⊕ Fin 18 => v.isLeft :=
      Finset.eq_of_subset_of_card_le (fun a ha => mem_filter.mpr ⟨mem_univ _, hS2_L a ha⟩) (by rw [card_univ_isLeft]; omega)
    intro x; rw [heq]; exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  have heK1 : bipEdgesIn R K1 ≤ 87 := by
    unfold bipEdgesIn
    have hpart : (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ K1 ∧ inr p.2 ∈ K1 ∧ R.Adj (inl p.1) (inr p.2)) ⊆
        (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S24 ∧ inr p.2 ∈ N0_24) ∪
        (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S2r ∧ inr p.2 ∈ N0_24 ∪ N1) := by
      intro ⟨x, y⟩ hp; rw [mem_filter] at hp
      rcases Finset.mem_union.mp (hS2_allL x) with h24 | h2r
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h24,hN24_nbrs _ h24 _ hp.2.2.1 hp.2.2.2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2r, mem_union_right _ (hN1_nbrs _ h2r _ hp.2.2.1 hp.2.2.2)⟩)
    have h1 : (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S24 ∧ inr p.2 ∈ N0_24).card ≤ S24.card * N0_24.card := by
      rw [← card_product]
      exact card_le_card_of_injOn (fun p => (inl p.1,inr p.2))
        (fun p hp => by rw [Finset.mem_coe, mem_filter] at hp; rw [Finset.mem_coe, mem_product]; exact hp.2)
        (fun p1 _ p2 _ heq => Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inr.inj (Prod.mk.inj heq).2))
    have h2 : (Finset.univ.filter fun p : Fin 19 × Fin 18 => inl p.1 ∈ S2r ∧ inr p.2 ∈ N0_24 ∪ N1).card ≤ S2r.card * (N0_24 ∪ N1).card := by
      rw [← card_product]
      exact card_le_card_of_injOn (fun p => (inl p.1,inr p.2))
        (fun p hp => by rw [Finset.mem_coe, mem_filter] at hp; rw [Finset.mem_coe, mem_product]; exact hp.2)
        (fun p1 _ p2 _ heq => Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inr.inj (Prod.mk.inj heq).2))
    have htot := (card_le_card hpart).trans (card_union_le _ _)
    rw [hexact.1,hexact.2.2.1] at h1; rw [hN01_c, hexact.2.2.2] at h2; omega
  have hsum_lb : 8 * 35550 + 11 * 38825 + 4 * 59217 + 1 * 49217 ≤ ∑ v ∈ K1,u1 v := by
    have hsub : (S24 ∪ S2r) ∪ (N0_24 ∪ (N1 \ N0_24)) ⊆ K1 := union_subset hS2_sub (union_subset hN0_24_sub (sdiff_subset.trans hN1_sub))
    have hd_SN : Disjoint (S24 ∪ S2r) (N0_24 ∪ (N1 \ N0_24)) := Finset.disjoint_union_right.mpr ⟨hdisj_S2_N24,disjoint_of_subset_right sdiff_subset hdisj_S2_N1⟩
    have hle := sum_le_sum_of_subset hsub (f := u1)
    rw [sum_union hd_SN, sum_union hdisj_24_2r, sum_union disjoint_sdiff] at hle
    have h1 : 8 * 35550 ≤ ∑ v ∈ S24,u1 v := by rw [← hexact.2.2.1]; exact (by simp : S24.card * 35550 = ∑ _v ∈ S24,35550).trans_le (sum_le_sum hS24_u1)
    have h2 : 11 * 38825 ≤ ∑ v ∈ S2r, u1 v := by rw [← hexact.2.2.2]; exact (by simp : S2r.card * 38825 = ∑ _v ∈ S2r, 38825).trans_le (sum_le_sum hS2r_u1)
    have h3 : 4 * 59217 ≤ ∑ y ∈ N0_24,u1 y := by rw [← hexact.1]; exact (by simp : N0_24.card * 59217 = ∑ _y ∈ N0_24,59217).trans_le (sum_le_sum hN0_24_u1)
    have h4 : 1 * 49217 ≤ ∑ y ∈ N1 \ N0_24,u1 y := by rw [← hexact.2.1]; exact (by simp : (N1 \ N0_24).card * 49217 = ∑ _y ∈ N1 \ N0_24,49217).trans_le (sum_le_sum fun y hy => hN1_u1 y (sdiff_subset hy))
    linarith [hle, h1,h2,h3,h4]
  have hmax2 : (K1.offDiag.image (fun p => u1 p.1 + u1 p.2)).max.getD 0 ≤ 2 * 59217 := by
    cases hm : (K1.offDiag.image (fun p => u1 p.1 + u1 p.2)).max with
    | bot => change 0 ≤ 2 * 59217; omega
    | coe m => change m ≤ 2 * 59217; obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (mem_of_max hm); rw [mem_offDiag] at hp; have := hu1_le p.1 hp.1; have := hu1_le p.2 hp.2.1; omega
  unfold phi2 at hK1_phi; omega
set_option maxHeartbeats 800000 in
private lemma close_714_K1 (hH2 : Close714Helpers) (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w : Fin 19 ⊕ Fin 18 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 4)
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 8 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 8 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (8 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
      w y ≤ exactMaxT 8 1 forb (w x))
    (hopp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 8 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 8 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (8 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 8 1 forb (w x) ∧ w x ≤ exactMaxT 8 1 (fun r => forb ((8 - r) % 8)) (w y))
    (hedge4 : ∀ x y, R.Adj x y → w x + w y ≤ 6)
    (h2p4 : ∀ x y z, R.Adj x y → R.Adj y z → x ≠ z → w x + w z ≤ 4)
    (hzh5 : ∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4,1,0,0,0].getD (w x) 0)
    (hzh6 : ∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4,0,0,0,0].getD (w x) 0)
    (cn ds4 ds3 Wmax B0 B1 : ℕ) (no22 : Bool) (ojOv : List ℕ)
    (hreg : (cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ Wmax = 30000 ∧ B0 = 67474 ∧ B1 = 0 ∧ no22 = false ∧ ojOv = [4,2,2,0,0]) ∨
            (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ Wmax = 30250 ∧ B0 = 72560 ∧ B1 = 0 ∧ no22 = true ∧ ojOv = [4,2,1,0,0]) ∨
            (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ Wmax = 29216 ∧ B0 = 106824 ∧ B1 = 34104 ∧ no22 = true ∧ ojOv = [4,2,1,0,0]) ∨
            (cn = 58378 ∧ ds4 = 5815 ∧ ds3 = 544 ∧ Wmax = 28370 ∧ B0 = 69951 ∧ B1 = 0 ∧ no22 = true ∧ ojOv = [4,1,0,0,0]))
    (K1 N4 E4 : Finset (Fin 19 ⊕ Fin 18)) (u1 : Fin 19 ⊕ Fin 18 → ℕ)
    (hK1_4 : 4 ≤ K1.card) (hK1_deg : ∀ v ∈ K1,4 ≤ (K1.filter (R.Adj v)).card)
    (hK1_phi : phi2 K1 u1 < 10000 * bipEdgesIn R K1)
    (hu1_le : ∀ v ∈ K1,u1 v ≤ cn) (hu1_min : ∀ v ∈ K1,cn - Wmax ≤ u1 v)
    (hu1_lb : ∀ v ∈ K1,(w v = 0 → (if v ∈ N4 then cn - ds4 else cn - ds3) ≤ u1 v) ∧
                        (w v = 1 → (if cn = 58378 then cn - 10000 - ds3 else if v ∈ N4 then cn - 10000 - ds4 else cn - 10000 - ds3) ≤ u1 v) ∧
                        (w v = 2 → (if cn = 58378 then cn - 20000 else if v ∈ N4 then cn - 20000 - ds4 else cn - 20000 - ds3) ≤ u1 v))
    (hu1_no4 : ∀ v ∈ K1,(∃ z ∈ K1,R.Adj v z ∧ w z = 2) → (w v = 0 → cn ≤ u1 v) ∧ (w v = 1 → cn - 10000 ≤ u1 v))
    (hN4_adj : ∀ y ∈ N4,∃ x ∈ E4,R.Adj x y) (hE4_w4 : ∀ x ∈ E4,w x = 4)
    (hE4_deg : ∀ x ∈ E4,(if cn = 58378 then 2 else 3) ≤ (Finset.univ.filter (R.Adj x)).card)
    (hN4_ext : ∀ (T E' : Finset (Fin 19 ⊕ Fin 18)),T ⊆ N4 → (∀ v ∈ T, ∀ x ∈ E4,R.Adj x v → x ∈ E') → T.card ≤ E'.card * (if cn = 58378 then 2 else 3))
    (hoj_K1 : ∀ u ∈ K1,∀ v ∈ K1,R.Adj u v → w v ≤ ojOv.getD (w u) 0) : False := by
  classical
  let S34 := K1.filter fun v => 3 ≤ w v
  let S24 := K1.filter fun v => w v = 2 ∧ (if cn = 58378 then True else v ∈ N4)
  let S2r := if cn = 59217 then K1.filter (fun v => w v = 2 ∧ v ∉ N4) else ∅
  let N0_34 := K1.filter fun y => ∃ v ∈ S34,R.Adj v y
  let N0_24 := K1.filter fun y => ∃ v ∈ S24,R.Adj v y
  let N1 := K1.filter fun y => ∃ v ∈ S2r, R.Adj v y
  let N0 := N0_34 ∪ N0_24
  let Shi0 := S34 ∪ S24
  let Shi := Shi0 ∪ S2r
  let E4_out := E4 \ K1
  have hS34_sub : S34 ⊆ K1 := filter_subset _ _
  have hS24_sub : S24 ⊆ K1 := filter_subset _ _
  have hS2r_sub : S2r ⊆ K1 := by dsimp only [S2r]; split_ifs; exact filter_subset _ _; exact Finset.empty_subset _
  have hShi0_sub : Shi0 ⊆ K1 := union_subset hS34_sub hS24_sub
  have hShi_sub : Shi ⊆ K1 := union_subset hShi0_sub hS2r_sub
  have hN0_34_sub : N0_34 ⊆ K1 := filter_subset _ _
  have hN0_24_sub : N0_24 ⊆ K1 := filter_subset _ _
  have hN0_sub : N0 ⊆ K1 := union_subset hN0_34_sub hN0_24_sub
  have hN1_sub : N1 ⊆ K1 := filter_subset _ _
  have hE4o_disj_K1 : Disjoint E4_out K1 := sdiff_disjoint
  have hE4o_w4 : ∀ x ∈ E4_out, w x = 4 := fun x hx => hE4_w4 x (sdiff_subset hx)
  have hN0_34_w0 : ∀ y ∈ N0_34,w y = 0 := fun y hy => by
    obtain ⟨v, hv, hvy⟩ := (mem_filter.mp hy).2
    have hwv := (mem_filter.mp hv).2; have hwv4 := hw v
    have h1 := hoj_K1 v (hS34_sub hv) y (hN0_34_sub hy) hvy
    rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
      (interval_cases h : w v <;> simp [h] at h1 <;> omega)
  have hN0_24_w0 : ∀ y ∈ N0_24,w y = 0 := fun y hy => by
    obtain ⟨v, hv, hvy⟩ := (mem_filter.mp hy).2
    have ⟨hwv, hcond⟩ := (mem_filter.mp hv).2
    by_cases hhi : cn = 58378
    · have h1 := hoj_K1 v (hS24_sub hv) y (hN0_24_sub hy) hvy
      rcases hreg with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> try omega
      rw [hwv] at h1; simp at h1; omega
    · simp only [hhi, ↓reduceIte] at hcond
      obtain ⟨x0,hx0E, hx0v⟩ := hN4_adj v hcond
      have hne : x0 ≠ y := by
        intro heq; subst heq; have h1 := hoj_K1 x0 (hN0_24_sub hy) v (hS24_sub hv) hx0v; have hwx := hE4_w4 x0 hx0E
        rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
          (rw [hwx] at h1; simp at h1; omega)
      have := h2p4 x0 v y hx0v hvy hne; have := hE4_w4 x0 hx0E; omega
  have hN0_w0 : ∀ y ∈ N0,w y = 0 := fun y hy => by rcases Finset.mem_union.mp hy with h | h; exact hN0_34_w0 y h; exact hN0_24_w0 y h
  have hN0_24_u1 : ∀ y ∈ N0_24,cn ≤ u1 y := fun y hy => by
    obtain ⟨v, hv, hvy⟩ := (mem_filter.mp hy).2
    exact (hu1_no4 y (hN0_24_sub hy) ⟨v, hS24_sub hv, hvy.symm, (mem_filter.mp hv).2.1⟩).1 (hN0_24_w0 y hy)
  have hN0_34_u1 : ∀ y ∈ N0_34,cn - ds4 ≤ u1 y := fun y hy => by
    have := (hu1_lb y (hN0_34_sub hy)).1 (hN0_34_w0 y hy)
    rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> split_ifs at this <;> omega
  have hN1_w1 : ∀ y ∈ N1,w y ≤ 1 := fun y hy => by
    obtain ⟨v, hv, hvy⟩ := (mem_filter.mp hy).2; dsimp only [S2r] at hv; split_ifs at hv with h20
    · have hwv := (mem_filter.mp hv).2.1; have h1 := hoj_K1 v (mem_filter.mp hv).1 y (hN1_sub hy) hvy
      rcases hreg with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨h, _⟩ <;> try omega
      rw [hwv] at h1; simp at h1; omega
    · simp at hv
  have hN1_u1 : ∀ y ∈ N1,49217 ≤ u1 y := fun y hy => by
    obtain ⟨v, hv, hvy⟩ := (mem_filter.mp hy).2; dsimp only [S2r] at hv; split_ifs at hv with h20
    · have hno4 := hu1_no4 y (hN1_sub hy) ⟨v, (mem_filter.mp hv).1,hvy.symm, (mem_filter.mp hv).2.1⟩
      have hwy := hN1_w1 y hy
      rcases (by omega : w y = 0 ∨ w y = 1) with h0 | h1
      · have := hno4.1 h0; omega
      · have := hno4.2 h1; omega
    · simp at hv
  have hShi_w2 : ∀ v ∈ Shi, 2 ≤ w v := fun v hv => by
    rcases Finset.mem_union.mp hv with h0 | h2r
    · rcases Finset.mem_union.mp h0 with h34 | h24
      · have := (mem_filter.mp h34).2; omega
      · have := (mem_filter.mp h24).2.1; omega
    · dsimp only [S2r] at h2r; split_ifs at h2r
      · have := (mem_filter.mp h2r).2.1; omega
      · simp at h2r
  have hdisj_34_24 : Disjoint S34 S24 := Finset.disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
  have hdisj_Shi0_2r : Disjoint Shi0 S2r := Finset.disjoint_left.mpr fun v h1 h2 => by
    dsimp only [S2r] at h2; split_ifs at h2 with h20
    · have ⟨hw2,hn4⟩ := (mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h34 | h24; · have := (mem_filter.mp h34).2; omega
      · have := (mem_filter.mp h24).2.2; simp [h20] at this; exact hn4 this
    · simp at h2
  have hdisj_N34_N24 : Disjoint N0_34 N0_24 := Finset.disjoint_left.mpr fun y h1 h2 => by
    obtain ⟨u, hu, huy⟩ := (mem_filter.mp h1).2; obtain ⟨v, hv, hvy⟩ := (mem_filter.mp h2).2
    have hwu := (mem_filter.mp hu).2; have hwv := (mem_filter.mp hv).2.1
    have := h2p4 u y v huy hvy.symm (fun h => by rw [h, hwv] at hwu; omega); omega
  have hdisj_N34_N1 : Disjoint N0_34 N1 := Finset.disjoint_left.mpr fun y h1 h2 => by
    obtain ⟨u, hu, huy⟩ := (mem_filter.mp h1).2; obtain ⟨v, hv, hvy⟩ := (mem_filter.mp h2).2
    dsimp only [S2r] at hv; split_ifs at hv with h20
    · have hwu := (mem_filter.mp hu).2; have hwv := (mem_filter.mp hv).2.1
      have := h2p4 u y v huy hvy.symm (fun h => by rw [h, hwv] at hwu; omega); omega
    · simp at hv
  have hdisj_SN0 : Disjoint Shi0 N0 := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    have hw0 := hN0_w0 v hv2; have hw2 := hShi_w2 v (mem_union_left _ hv1); omega
  have hdisj_Shi_N0 : Disjoint Shi N0 := Finset.disjoint_left.mpr fun v h1 h2 => by
    have hw0 := hN0_w0 v h2; have hw2 := hShi_w2 v h1; omega
  have hdisj_Shi_N1 : Disjoint Shi N1 := Finset.disjoint_left.mpr fun v h1 h2 => by
    have hw1 := hN1_w1 v h2; have hw2 := hShi_w2 v h1; omega
  have h4S34_le_N34 : 4 * S34.card ≤ N0_34.card := by
    let f : Fin 19 ⊕ Fin 18 → Finset (Fin 19 ⊕ Fin 18) := fun v => K1.filter (R.Adj v)
    have hdisj_f : (S34 : Set _).PairwiseDisjoint f := fun u hu v hv hne => Finset.disjoint_left.mpr fun y hy1 hy2 => by
      have := h2p4 u y v (mem_filter.mp hy1).2 (mem_filter.mp hy2).2.symm hne
      have := (mem_filter.mp hu).2; have := (mem_filter.mp hv).2; omega
    have hsub : S34.biUnion f ⊆ N0_34 := fun y hy => by
      obtain ⟨v, hv, hyf⟩ := mem_biUnion.mp hy
      exact mem_filter.mpr ⟨(mem_filter.mp hyf).1,v, hv, (mem_filter.mp hyf).2⟩
    calc 4 * S34.card = ∑ _v ∈ S34,4 := by simp [mul_comm]
      _ ≤ ∑ v ∈ S34,(f v).card := sum_le_sum fun v hv => hK1_deg v (hS34_sub hv)
      _ = (S34.biUnion f).card := (card_biUnion hdisj_f).symm
      _ ≤ N0_34.card := card_le_card hsub
  have hN0_card : N0.card = N0_34.card + N0_24.card := card_union_of_disjoint hdisj_N34_N24
  have h4S24_le : S24.Nonempty → 4 ≤ N0_24.card := fun ⟨v0,hv0⟩ =>
    (hK1_deg v0 (hS24_sub hv0)).trans (card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,v0,hv0,(mem_filter.mp hy).2⟩)
  have hdef_S34 : ∑ v ∈ S34,(40001 - u1 v) ≤ (40001 - (cn - Wmax)) * S34.card := by
    calc ∑ v ∈ S34,(40001 - u1 v) ≤ ∑ _v ∈ S34,(40001 - (cn - Wmax)) :=
          sum_le_sum fun v hv => by have := hu1_min v (hS34_sub hv); omega
      _ = (40001 - (cn - Wmax)) * S34.card := by simp [mul_comm]
  have hdef_S24 : ∑ v ∈ S24,(40001 - u1 v) ≤ (40001 - (cn - 20000 - (if cn = 58378 then 0 else ds4))) * S24.card := by
    calc ∑ v ∈ S24,(40001 - u1 v) ≤ ∑ _v ∈ S24,(40001 - (cn - 20000 - (if cn = 58378 then 0 else ds4))) :=
          sum_le_sum fun v hv => by
            have hvK := hS24_sub hv; have ⟨hwv, hcond⟩ := (mem_filter.mp hv).2; have := (hu1_lb v hvK).2.2 hwv
            split_ifs at hcond this ⊢ <;> omega
      _ = (40001 - (cn - 20000 - (if cn = 58378 then 0 else ds4))) * S24.card := by simp [mul_comm]
  have hdef_S2r : ∑ v ∈ S2r, (40001 - u1 v) ≤ 1176 * S2r.card := by
    dsimp only [S2r]; split_ifs with h20
    · calc ∑ v ∈ K1.filter (fun v => w v = 2 ∧ v ∉ N4),(40001 - u1 v)
          ≤ ∑ _v ∈ K1.filter (fun v => w v = 2 ∧ v ∉ N4),1176 := sum_le_sum fun v hv => by
            have h1 := (hu1_lb v (mem_filter.mp hv).1).2.2 (mem_filter.mp hv).2.1
            have hn4 := (mem_filter.mp hv).2.2
            rcases hreg with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨h, _⟩ <;> try omega
            simp only [show (59217 : ℕ) ≠ 58378 by decide, hn4,↓reduceIte] at h1; omega
        _ = 1176 * (K1.filter (fun v => w v = 2 ∧ v ∉ N4)).card := by simp [mul_comm]
    · simp
  have hS24_3E4o : cn ≠ 58378 → S24.card ≤ 3 * E4_out.card := fun hne => by
    have hsub : S24 ⊆ N4 := fun v hv => by have := (mem_filter.mp hv).2.2; simp [hne] at this; exact this
    have h := hN4_ext S24 E4_out hsub (fun v hv x hxE hxv => mem_sdiff.mpr ⟨hxE, fun hxK => by
      have h1 := hoj_K1 x hxK v (hS24_sub hv) hxv; have hwx := hE4_w4 x hxE; have hwv := (mem_filter.mp hv).2.1
      rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
        (rw [hwx] at h1; simp at h1; omega)⟩)
    simp [hne] at h; omega
  have h53_disj : 5 * S34.card + 3 * E4_out.card ≤ 37 := by
    let f : Fin 19 ⊕ Fin 18 → Finset (Fin 19 ⊕ Fin 18) := fun v => insert v (Finset.univ.filter (R.Adj v))
    have hdisj_f : ((S34 ∪ E4_out : Finset _) : Set _).PairwiseDisjoint f := fun u hu v hv hne => Finset.disjoint_left.mpr fun z hzu hzv => by
      have hu' := Finset.mem_coe.mp hu; have hv' := Finset.mem_coe.mp hv
      simp only [f, Finset.mem_insert, mem_filter, mem_univ, true_and] at hzu hzv
      have hwu : 3 ≤ w u := by rcases Finset.mem_union.mp hu' with h | h; exact (mem_filter.mp h).2; have := hE4o_w4 u h; omega
      have hwv : 3 ≤ w v := by rcases Finset.mem_union.mp hv' with h | h; exact (mem_filter.mp h).2; have := hE4o_w4 v h; omega
      rcases hzu with hzu_eq | hzu <;> rcases hzv with hzv_eq | hzv
      · exact hne (hzu_eq.symm.trans hzv_eq)
      · rw [hzu_eq] at hzv
        rcases Finset.mem_union.mp hu' with hu34 | huE <;> rcases Finset.mem_union.mp hv' with hv34 | hvE
        · have h1 := hoj_K1 u (hS34_sub hu34) v (hS34_sub hv34) hzv.symm; have hw4 := hw u
          rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
            (interval_cases h : w u <;> simp [h] at h1 <;> omega)
        · have := hedge4 v u hzv; have := hE4o_w4 v hvE; omega
        · have := hedge4 u v hzv.symm; have := hE4o_w4 u huE; omega
        · have := hedge4 v u hzv; have := hE4o_w4 u huE; have := hE4o_w4 v hvE; omega
      · rw [hzv_eq] at hzu
        rcases Finset.mem_union.mp hu' with hu34 | huE <;> rcases Finset.mem_union.mp hv' with hv34 | hvE
        · have h1 := hoj_K1 u (hS34_sub hu34) v (hS34_sub hv34) hzu; have hw4 := hw u
          rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
            (interval_cases h : w u <;> simp [h] at h1 <;> omega)
        · have := hedge4 u v hzu; have := hE4o_w4 v hvE; omega
        · have := hedge4 u v hzu; have := hE4o_w4 u huE; omega
        · have := hedge4 u v hzu; have := hE4o_w4 u huE; have := hE4o_w4 v hvE; omega
      · have := h2p4 u z v hzu hzv.symm hne; omega
    have hd_SE : Disjoint S34 E4_out := disjoint_of_subset_left hS34_sub hE4o_disj_K1.symm
    have h37 : ((S34 ∪ E4_out).biUnion f).card ≤ 37 := (card_le_univ _).trans (by simp)
    rw [card_biUnion hdisj_f, sum_union hd_SE] at h37
    have h1 : 5 * S34.card ≤ ∑ v ∈ S34,(f v).card := by
      calc 5 * S34.card = ∑ _v ∈ S34,5 := by simp [mul_comm]
        _ ≤ ∑ v ∈ S34,(f v).card := sum_le_sum fun v hv => by
            have hnotin : v ∉ Finset.univ.filter (R.Adj v) := by simp [R.loopless]
            rw [card_insert_of_notMem hnotin]
            have := (hK1_deg v (hS34_sub hv)).trans (card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩); omega
    have h2 : 3 * E4_out.card ≤ ∑ v ∈ E4_out, (f v).card := by
      calc 3 * E4_out.card = ∑ _v ∈ E4_out, 3 := by simp [mul_comm]
        _ ≤ ∑ v ∈ E4_out, (f v).card := sum_le_sum fun v hv => by
            have hnotin : v ∉ Finset.univ.filter (R.Adj v) := by simp [R.loopless]
            rw [card_insert_of_notMem hnotin]
            have := hE4_deg v (sdiff_subset hv); split_ifs at this <;> omega
    omega
  have hO_ge : ∀ v ∈ K1,v ∉ Shi → 40001 ≤ u1 v := fun v hv hvnot => by
    have hwv4 := hw v
    have hlt3 : w v ≤ 2 := by by_contra h; exact hvnot (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv, by omega⟩)))
    rcases (by omega : w v = 0 ∨ w v = 1 ∨ w v = 2) with h0 | h1 | h2
    · have := (hu1_lb v hv).1 h0; rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> split_ifs at this <;> omega
    · have := (hu1_lb v hv).2.1 h1; rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> split_ifs at this <;> omega
    · have := (hu1_lb v hv).2.2 h2
      rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · by_cases hn : v ∈ N4; · exfalso; exact hvnot (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv, h2,by simp [hn]⟩)))
        · simp [hn] at this; omega
      · by_cases hn : v ∈ N4; · exfalso; exact hvnot (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv, h2,by simp [hn]⟩)))
        · simp [hn] at this; omega
      · by_cases hn : v ∈ N4; · exfalso; exact hvnot (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv, h2,by simp [hn]⟩)))
        · exfalso; exact hvnot (mem_union_right _ (by simp [S2r, hv, h2,hn]))
      · exfalso; exact hvnot (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv, h2,by simp⟩)))
  have hdef_Shi0_le_B0 : ∑ v ∈ Shi0,(40001 - u1 v) ≤ B0 := by
    have htot37 : N0.card + S34.card + S24.card + E4_out.card ≤ 37 := by
      have hd2 : Disjoint (N0 ∪ Shi0) E4_out := disjoint_of_subset_left (union_subset hN0_sub hShi0_sub) hE4o_disj_K1.symm
      have hc := (card_le_univ ((N0 ∪ Shi0) ∪ E4_out)).trans (by simp : (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).card ≤ 37)
      rw [card_union_of_disjoint hd2,card_union_of_disjoint hdisj_SN0.symm, card_union_of_disjoint hdisj_34_24] at hc; omega
    rw [sum_union hdisj_34_24]
    by_cases h24ne : S24.Nonempty
    · have h24_4 := h4S24_le h24ne
      have hS34_7 : S34.card ≤ 7 := by omega
      have hB0_arith : ∀ (h i o p q c34 c24 B0 : ℕ),
          ((c34 = 9430 ∧ c24 = 2764 ∧ B0 = 67474) ∨ (c34 = 9980 ∧ c24 = 2980 ∧ B0 = 72560) ∨ (c34 = 10000 ∧ c24 = 4451 ∧ B0 = 106824)) →
          h ≤ 7 → 5 * h + 3 * i ≤ 37 → o ≤ 3 * i → 5 * h + i + 4 + o ≤ 37 → p ≤ c34 * h → q ≤ c24 * o → p + q ≤ B0 := by
        intro h i o p q c34 c24 B0 hc hh h53 ho3 htot hp hq
        rcases (by omega : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
      rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have ho3 := hS24_3E4o (by omega); simp only [show (60571 : ℕ) ≠ 58378 by decide, ↓reduceIte] at hdef_S24
        exact hB0_arith S34.card E4_out.card S24.card _ _ 9430 2764 67474 (Or.inl ⟨rfl, rfl, rfl⟩) hS34_7 h53_disj ho3 (by omega) hdef_S34 hdef_S24
      · have ho3 := hS24_3E4o (by omega); simp only [show (60271 : ℕ) ≠ 58378 by decide, ↓reduceIte] at hdef_S24
        exact hB0_arith S34.card E4_out.card S24.card _ _ 9980 2980 72560 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hS34_7 h53_disj ho3 (by omega) hdef_S34 hdef_S24
      · have ho3 := hS24_3E4o (by omega); simp only [show (59217 : ℕ) ≠ 58378 by decide, ↓reduceIte] at hdef_S24
        exact hB0_arith S34.card E4_out.card S24.card _ _ 10000 4451 106824 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hS34_7 h53_disj ho3 (by omega) hdef_S34 hdef_S24
      · simp only [↓reduceIte] at hdef_S24; omega
    · have hS24_sum0 : ∑ v ∈ S24,(40001 - u1 v) = 0 := by rw [Finset.not_nonempty_iff_eq_empty.mp h24ne]; simp
      rw [hS24_sum0,add_zero]
      rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> omega
  have hdef_S2r_le_B1 : 1176 * S2r.card ≤ B1 := by
    rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp [S2r]
    · simp [S2r]
    · by_cases hne : S2r.Nonempty
      · have hc := (card_le_univ (S2r ∪ N1)).trans (by simp : (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).card ≤ 37)
        rw [card_union_of_disjoint (disjoint_of_subset_left subset_union_right hdisj_Shi_N1)] at hc
        obtain ⟨h1,h2⟩ | h2 := one_or_two_sided_N_card hRb K1 S2r N1 hS2r_sub (disjoint_of_subset_left subset_union_right hdisj_Shi_N1) hK1_deg (fun a ha y hy hadj => mem_filter.mpr ⟨hy, a, ha, hadj⟩) hne
        · omega
        · omega
      · have : S2r.card = 0 := card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne); omega
    · simp [S2r]
  have hfinish_u2 := fun u2 => close_714_K2 hH2 ht2 hghlm hjvz htz hRb hRf hw hsame hopp h2p4 hzh5 hzh6
    cn ds4 ds3 Wmax B0 B1 no22 ojOv hreg K1 N4 E4 S34 S24 S2r N0_34 u1 u2
    hK1_4 hK1_phi hu1_lb hN4_adj hE4_w4 hN4_ext hoj_K1 rfl rfl
    hS34_sub hS24_sub hS2r_sub hN0_34_sub hN0_34_w0 hShi_w2 hdisj_34_24 hdisj_Shi0_2r
    (disjoint_of_subset_left subset_union_left hdisj_Shi_N0.symm)
    h4S34_le_N34 hS24_3E4o h53_disj
  have hShi0_sum : ∑ v ∈ Shi0,(40001 - u1 v) = (∑ v ∈ S34,(40001 - u1 v)) + (∑ v ∈ S24,(40001 - u1 v)) := sum_union hdisj_34_24
  have hS34_bud : (∑ v ∈ S34,(40001 - u1 v)) ≤ (N0_34.card - 2) * (cn - ds4 - 40001) := by
    by_cases h0 : S34.card = 0
    · rw [card_eq_zero.mp h0]; simp
    · rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> omega
  obtain ⟨u1a, hu1a_S34,_, hu1a_max, hu1a_le, hu1a_N34,hu1a_eq, hu1a_dr, hu1a_phi⟩ :=
    exists_u2_weighted_jump_part K1 S34 N0_34 hS34_sub hN0_34_sub
      (Disjoint.mono subset_union_left subset_union_left hdisj_SN0)
      u1 40001 40001 (cn - ds4 - 40001) (le_refl _)
      (fun y hy => by have := hN0_34_u1 y hy; rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> omega)
      hS34_bud (by omega)
  have hu1a_S24 : ∀ v ∈ S24,u1a v = u1 v := fun v hv => hu1a_eq v (hS24_sub hv) (Finset.disjoint_right.mp hdisj_34_24 hv) (fun h => by have := hN0_34_w0 v h; have := (mem_filter.mp hv).2.1; omega)
  have hu1a_S2r : ∀ v ∈ S2r, u1a v = u1 v := fun v hv => hu1a_eq v (hS2r_sub hv) (Finset.disjoint_right.mp hdisj_Shi0_2r hv |> fun h => fun h34 => h (mem_union_left _ h34)) (fun h => by have := hN0_34_w0 v h; have := hShi_w2 v (mem_union_right _ hv); omega)
  have hu1a_N24 : ∀ y ∈ N0_24,u1a y = u1 y := fun y hy => hu1a_eq y (hN0_24_sub hy) (fun h34 => by have := hN0_24_w0 y hy; have := (mem_filter.mp h34).2; omega) (Finset.disjoint_right.mp hdisj_N34_N24 hy)
  have hu1a_N1 : ∀ y ∈ N1,u1a y = u1 y := fun y hy => hu1a_eq y (hN1_sub hy) (fun h34 => by have := hN1_w1 y hy; have := (mem_filter.mp h34).2; omega) (Finset.disjoint_right.mp hdisj_N34_N1 hy)
  have hu1a_O : ∀ v ∈ K1,v ∉ S24 ∪ S2r → 40001 ≤ u1a v := fun v hv hvnot => by
    by_cases h34 : v ∈ S34; exact hu1a_S34 v h34
    by_cases hN : v ∈ N0_34; exact (hu1a_N34 v hv hN).2
    rw [hu1a_eq v hv h34 hN]; exact hO_ge v hv (fun h => by rcases Finset.mem_union.mp h with h0 | h2r; rcases Finset.mem_union.mp h0 with h3 | h24; exact h34 h3; exact hvnot (mem_union_left _ h24); exact hvnot (mem_union_right _ h2r))
  let S2 := S24 ∪ S2r
  have hdisj_24_2r : Disjoint S24 S2r := disjoint_of_subset_left subset_union_right hdisj_Shi0_2r
  have hS2_sub : S2 ⊆ K1 := union_subset hS24_sub hS2r_sub
  have hdisj_S2_N24 : Disjoint S2 N0_24 := Disjoint.mono (union_subset (subset_union_right.trans subset_union_left) subset_union_right) subset_union_right hdisj_Shi_N0
  have hdisj_S2_N1 : Disjoint S2 N1 := Disjoint.mono (union_subset (subset_union_right.trans subset_union_left) subset_union_right) (Finset.Subset.refl _) hdisj_Shi_N1
  have hdef_S2r_eq : ∑ v ∈ S2r, (40001 - u1a v) = ∑ v ∈ S2r, (40001 - u1 v) :=
    sum_congr rfl fun v hv => by rw [hu1a_S2r v hv]
  have hdef_S2 : ∑ v ∈ S2,(40001 - u1a v) = (∑ v ∈ S24,(40001 - u1 v)) + (∑ v ∈ S2r, (40001 - u1 v)) := by
    rw [sum_union hdisj_24_2r]
    exact congrArg₂ (· + ·) (sum_congr rfl fun v hv => by rw [hu1a_S24 v hv]) hdef_S2r_eq
  by_cases hS2_empty : S2 = ∅
  · have hd1_zero : ∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u1a v) = 0 :=
      sum_eq_zero fun v hv => by
        rw [hu1a_eq v (mem_filter.mp hv).1 (fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hv).2; omega) (fun h => by have := hN0_34_w0 v h; have := (mem_filter.mp hv).2; omega)]; simp
    have hd0_le : ∑ v ∈ K1.filter (fun v => w v = 0),(u1 v - u1a v) ≤ ∑ v ∈ S34,(40001 - u1 v) :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans hu1a_dr
    exact hfinish_u2 u1a (fun v hv => hu1a_O v hv (by change v ∉ S2; rw [hS2_empty]; simp))
      (fun v hv hvnot => hu1a_le v hv (fun h => hvnot (mem_union_left _ (mem_union_left _ h))))
      (fun v hv => by have h1 := hu1a_max v hv; have h2 := hu1_le v hv; rcases hreg with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> omega)
      (by rw [hd1_zero, add_zero]; omega) (by rw [hd1_zero]; omega)
      (by rw [hd1_zero, add_zero]; omega) (by rw [hd1_zero]; omega) hu1a_phi
  let cap0 := cn - 40001
  let cap1 := if cn = 59217 then 9216 else 0
  by_cases hS2_jump : (∑ v ∈ S2,(40001 - u1a v)) + 2 * cap0 ≤ N0_24.card * cap0 + (N1 \ N0_24).card * cap1 ∧
                      (∑ v ∈ S24,(40001 - u1 v)) ≤ (N0_24.card - 2) * cap0
  · obtain ⟨u2,hu2_ge, hu2_max, hu2_le_1a, hu2_eq_1a, hu2_dr, hu2_dr1,hu2_phi⟩ :=
      exists_u2_2tier_jump K1 S2 N0_24 N1 hS2_sub hN0_24_sub hN1_sub hdisj_S2_N24 hdisj_S2_N1
        u1a 40001 cap0 cap1 cap0 (le_refl _) (by dsimp only [cap0,cap1]; rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> decide)
        (fun y hy => by rw [hu1a_N24 y hy]; have := hN0_24_u1 y hy; omega)
        (fun y hy => by
          have hy1 := sdiff_subset hy; rw [hu1a_N1 y hy1]
          by_cases h20 : cn = 59217; · simp [cap1,h20]; have := hN1_u1 y hy1; omega
          · simp [cap1,h20]; exact hO_ge y (hN1_sub hy1) (Finset.disjoint_right.mp hdisj_Shi_N1 hy1))
        hu1a_O hS2_jump.1 (by omega)
    have hu2_le_u1 : ∀ v ∈ K1,v ∉ Shi → u2 v ≤ u1 v := fun v hv hvnot =>
      (hu2_le_1a v hv (fun h => hvnot (by rcases Finset.mem_union.mp h with h24 | h2r; exact mem_union_left _ (mem_union_right _ h24); exact mem_union_right _ h2r))).trans
        (hu1a_le v hv (fun h34 => hvnot (mem_union_left _ (mem_union_left _ h34))))
    have hu2_cn : ∀ v ∈ K1,u2 v ≤ cn := fun v hv => by
      have h1 := hu2_max v hv; have h2 := hu1a_max v hv; have h3 := hu1_le v hv
      rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> omega
    have hd1_exact : ∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u2 v) ≤ 1176 * S2r.card := by
      have hle_sum : ∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u2 v) ≤ ∑ v ∈ N1 \ N0_24,(u1a v - u2 v) := by
        have h1 : ∀ v ∈ K1.filter (fun v => w v = 1),u1 v - u2 v = if v ∈ N1 \ N0_24 then u1a v - u2 v else 0 := fun v hv => by
          have hvK := (mem_filter.mp hv).1; have hw1 := (mem_filter.mp hv).2
          have hu1a_eq_v : u1a v = u1 v := hu1a_eq v hvK (fun h34 => by have := (mem_filter.mp h34).2; omega) (fun hN => by have := hN0_34_w0 v hN; omega)
          by_cases hN : v ∈ N1 \ N0_24
          · simp [hN, hu1a_eq_v]
          · simp only [hN, ↓reduceIte]
            have hnotN01 : v ∉ N0_24 ∪ N1 := fun h => by
              rcases Finset.mem_union.mp h with h0 | h1
              · have := hN0_24_w0 v h0; omega
              · exact hN (mem_sdiff.mpr ⟨h1,fun h0 => by have := hN0_24_w0 v h0; omega⟩)
            have hnotS2 : v ∉ S2 := fun h => by
              have := hShi_w2 v (by rcases Finset.mem_union.mp h with h24 | h2r; exact mem_union_left _ (mem_union_right _ h24); exact mem_union_right _ h2r); omega
            rw [hu2_eq_1a v hvK hnotS2 hnotN01,hu1a_eq_v]; simp
        rw [sum_congr rfl h1,← sum_filter]
        exact sum_le_sum_of_subset (fun v hv => (mem_filter.mp hv).2)
      have hmin_ge : ∑ v ∈ S24,(40001 - u1 v) ≤ min (∑ v ∈ S2,(40001 - u1a v)) ((N0_24.card - 2) * cap0) :=
        le_min (by rw [hdef_S2]; omega) hS2_jump.2
      omega
    have hdisj01 : Disjoint (K1.filter fun v => w v = 0) (K1.filter fun v => w v = 1) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
    have htri : (∑ v ∈ K1.filter (fun v => w v = 0),(u1 v - u2 v)) + (∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u2 v)) ≤ (∑ v ∈ K1,(u1 v - u1a v)) + (∑ v ∈ K1,(u1a v - u2 v)) := by
      rw [← sum_union hdisj01]
      calc ∑ v ∈ (K1.filter fun v => w v = 0) ∪ (K1.filter fun v => w v = 1),(u1 v - u2 v)
          ≤ ∑ v ∈ K1,(u1 v - u2 v) := sum_le_sum_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))
        _ ≤ ∑ v ∈ K1,((u1 v - u1a v) + (u1a v - u2 v)) := sum_le_sum fun v _ => by omega
        _ = (∑ v ∈ K1,(u1 v - u1a v)) + (∑ v ∈ K1,(u1a v - u2 v)) := sum_add_distrib
    have hd01_exact : (∑ v ∈ K1.filter (fun v => w v = 0),(u1 v - u2 v)) + (∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u2 v)) ≤
        (40001 - (cn - Wmax)) * S34.card + (40001 - (cn - 20000 - (if cn = 58378 then 0 else ds4))) * S24.card + 1176 * S2r.card := by omega
    exact hfinish_u2 u2 hu2_ge hu2_le_u1 hu2_cn
      (by omega) (hd1_exact.trans hdef_S2r_le_B1) hd01_exact hd1_exact (hu2_phi.trans hu1a_phi)
  · push_neg at hS2_jump
    by_cases hS24_e : S24 = ∅
    · have h20 : cn = 59217 := by
        by_contra hne; exact hS2_empty (by simp [S2,hS24_e, S2r, hne])
      by_cases hS2r_jump : (∑ v ∈ S2r, (40001 - u1a v)) ≤ (N1.card - 2) * 9216
      · obtain ⟨u2,hu2_ge, _, hu2_max, hu2_le_1a, _, hu2_eq_1a, hu2_dr, hu2_phi⟩ :=
          exists_u2_weighted_jump K1 S2r N1 hS2r_sub hN1_sub
            (disjoint_of_subset_left subset_union_right hdisj_Shi_N1)
            u1a 40001 40001 9216 (le_refl _) (fun y hy => by rw [hu1a_N1 y hy]; have := hN1_u1 y hy; omega)
            (fun v hv hvnot => hu1a_O v hv (by simp [hS24_e, hvnot])) hS2r_jump (by omega)
        have hd1_le' : ∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u2 v) ≤ 1176 * S2r.card := by
          have h1 : ∀ v ∈ K1.filter (fun v => w v = 1),u1 v - u2 v = u1a v - u2 v := fun v hv => by
            have hvK := (mem_filter.mp hv).1; have hw1 := (mem_filter.mp hv).2
            rw [hu1a_eq v hvK (fun h => by have := (mem_filter.mp h).2; omega) (fun h => by have := hN0_34_w0 v h; omega)]
          rw [sum_congr rfl h1]
          have hsub := sum_le_sum_of_subset (filter_subset (fun v => w v = 1) K1) (f := fun v => u1a v - u2 v)
          omega
        have hdisj01 : Disjoint (K1.filter fun v => w v = 0) (K1.filter fun v => w v = 1) :=
          Finset.disjoint_left.mpr fun v h1 h2 => by simp at h1 h2; omega
        have htri : (∑ v ∈ K1.filter (fun v => w v = 0),(u1 v - u2 v)) + (∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u2 v)) ≤ (∑ v ∈ K1,(u1 v - u1a v)) + (∑ v ∈ K1,(u1a v - u2 v)) := by
          rw [← sum_union hdisj01]
          calc ∑ v ∈ (K1.filter fun v => w v = 0) ∪ (K1.filter fun v => w v = 1),(u1 v - u2 v)
              ≤ ∑ v ∈ K1,(u1 v - u2 v) := sum_le_sum_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))
            _ ≤ ∑ v ∈ K1,((u1 v - u1a v) + (u1a v - u2 v)) := sum_le_sum fun v _ => by omega
            _ = (∑ v ∈ K1,(u1 v - u1a v)) + (∑ v ∈ K1,(u1a v - u2 v)) := sum_add_distrib
        have hd01_le' : (∑ v ∈ K1.filter (fun v => w v = 0),(u1 v - u2 v)) + (∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u2 v)) ≤
            (40001 - (cn - Wmax)) * S34.card + (40001 - (cn - 20000 - (if cn = 58378 then 0 else ds4))) * S24.card + 1176 * S2r.card := by omega
        exact hfinish_u2 u2 hu2_ge (fun v hv hvnot => (hu2_le_1a v hv (fun h => hvnot (mem_union_right _ h))).trans (hu1a_le v hv (fun h => hvnot (mem_union_left _ (mem_union_left _ h)))))
          (fun v hv => by have h1 := hu2_max v hv; have h2 := hu1a_max v hv; have h3 := hu1_le v hv; rcases hreg with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> omega)
          (by omega) (hd1_le'.trans hdef_S2r_le_B1) hd01_le' hd1_le' (hu2_phi.trans hu1a_phi)
      · push_neg at hS2r_jump
        rcases hreg with ⟨h,_⟩ | ⟨h,_⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨h,_⟩
        · omega
        · omega
        · exact close_714_K1_s24e hRb K1 S2r N1 hS2r_sub hN1_sub
            (disjoint_of_subset_left subset_union_right hdisj_Shi_N1) hK1_deg hK1_phi hu1_le
            (fun v hv => by have := hu1_min v hv; omega)
            (fun v hv => by dsimp only [S2r] at hv; simp at hv; have := (hu1_lb v hv.1).2.2 hv.2.1; simp [hv.2.2] at this; omega)
            hN1_u1 (fun a ha y hy hadj => mem_filter.mpr ⟨hy, a, ha, hadj⟩) (fun y hy => (mem_filter.mp hy).2) (by omega)
        · omega
    · have hS24_ne : S24.Nonempty := nonempty_iff_ne_empty.mpr hS24_e
      have hN24_4 : 4 ≤ N0_24.card := h4S24_le hS24_ne
      have hne_hi : cn ≠ 58378 := by
        intro hhi
        have hS2r0 : S2r = ∅ := by simp [S2r, hhi]
        have hS2_eq : S2 = S24 := by simp [S2,hS2r0]
        obtain ⟨h1,h2⟩ | ⟨h2,_⟩ := one_or_two_sided_N_card hRb K1 S24 N0_24 hS24_sub (disjoint_of_subset_left subset_union_left hdisj_S2_N24) hK1_deg (fun a ha y hy hadj => mem_filter.mpr ⟨hy, a, ha, hadj⟩) hS24_ne
        · have h1' : ∑ v ∈ S2,(40001 - u1a v) = ∑ v ∈ S24,(40001 - u1 v) := by rw [hS2_eq]; exact sum_congr rfl fun v hv => by rw [hu1a_S24 v hv]
          rcases hreg with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
          · omega
          · omega
          · omega
          · simp only [↓reduceIte] at hdef_S24
            have := hS2_jump (by dsimp only [cap0,cap1]; rw [h1']; simp; omega); dsimp only [cap0] at this; omega
        · have hc := (card_le_univ (S24 ∪ N0_24)).trans (by simp : (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).card ≤ 37)
          rw [card_union_of_disjoint (Disjoint.mono (subset_union_right.trans subset_union_left) subset_union_right hdisj_Shi_N0)] at hc
          have h1' : ∑ v ∈ S2,(40001 - u1a v) = ∑ v ∈ S24,(40001 - u1 v) := by rw [hS2_eq]; exact sum_congr rfl fun v hv => by rw [hu1a_S24 v hv]
          rcases hreg with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
          · omega
          · omega
          · omega
          · simp only [↓reduceIte] at hdef_S24
            have := hS2_jump (by dsimp only [cap0,cap1]; rw [h1']; simp; omega); dsimp only [cap0] at this; omega
      have hreg3 : (cn = 60571 ∧ ds4 = 3334 ∧ ds3 = 0 ∧ no22 = false) ∨
                   (cn = 60271 ∧ ds4 = 3250 ∧ ds3 = 0 ∧ no22 = true) ∨
                   (cn = 59217 ∧ ds4 = 3667 ∧ ds3 = 392 ∧ no22 = true) := by
        rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨h, _⟩
        · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
        · exact (hne_hi h).elim
      have hno22_K1 : no22 = true → ∀ u v, R.Adj u v → u ∈ K1 → v ∈ K1 → w u = 2 → w v = 2 → False := fun hno u v hadj hu hv hwu hwv => by
        have h1 := hoj_K1 u hu v hv hadj; rw [hwu] at h1
        rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> simp at hno h1 <;> omega
      by_cases hS34_e : S34 = ∅
      · have hK1_w2 : ∀ v ∈ K1,w v ≤ 2 := fun v hv => by
          by_contra h; have : v ∈ S34 := mem_filter.mpr ⟨hv, by omega⟩; rw [hS34_e] at this; simp at this
        have hE4_disj : Disjoint E4 K1 := Finset.disjoint_left.mpr fun x hxE hxK => by
          have := hE4_w4 x hxE; have := hK1_w2 x hxK; omega
        have hS24_1side : (∀ a ∈ S24,a.isLeft) ∨ (∀ a ∈ S24,a.isRight) := by
          by_contra h2; push_neg at h2; rcases h2 with ⟨⟨a1,ha1,ha1n⟩,⟨a2,ha2,ha2n⟩⟩
          have hN8 : 8 ≤ N0_24.card := by
            have hsubL : K1.filter (R.Adj a1) ⊆ N0_24.filter fun y => y.isLeft := fun y hy => mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hy).1,a1,ha1,(mem_filter.mp hy).2⟩,by rcases hRb _ _ (mem_filter.mp hy).2 with ⟨h, _⟩ | ⟨_, h⟩; cases a1 <;> simp at ha1n h; exact h⟩
            have hsubR : K1.filter (R.Adj a2) ⊆ N0_24.filter fun y => y.isRight := fun y hy => mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hy).1,a2,ha2,(mem_filter.mp hy).2⟩,by rcases hRb _ _ (mem_filter.mp hy).2 with ⟨_, h⟩ | ⟨h, _⟩; exact h; cases a2 <;> simp at ha2n h⟩
            have hd : Disjoint (N0_24.filter fun y => y.isLeft) (N0_24.filter fun y => y.isRight) := Finset.disjoint_left.mpr fun v h1 h2 => by cases v <;> simp at h1 h2
            have hc := (card_le_card (union_subset (filter_subset (fun y => y.isLeft) N0_24) (filter_subset (fun y => y.isRight) N0_24)))
            rw [card_union_of_disjoint hd] at hc
            have := (hK1_deg a1 (hS24_sub ha1)).trans (card_le_card hsubL)
            have := (hK1_deg a2 (hS24_sub ha2)).trans (card_le_card hsubR); omega
          have hc := (card_le_univ ((S2 ∪ N0_24) ∪ E4_out)).trans (by simp : (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).card ≤ 37)
          rw [card_union_of_disjoint (disjoint_of_subset_left (union_subset hS2_sub hN0_24_sub) hE4o_disj_K1.symm),
              card_union_of_disjoint hdisj_S2_N24,card_union_of_disjoint hdisj_24_2r] at hc
          have h3E := hS24_3E4o hne_hi
          rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨h, _⟩
          · have hS2r0 : S2r.card = 0 := by simp [S2r]
            have hdef_S24' : ∑ v ∈ S24,(40001 - u1 v) ≤ 2764 * S24.card := hdef_S24.trans (Nat.mul_le_mul_right _ (by decide))
            have := hS2_jump (by dsimp only [cap0,cap1]; rw [hdef_S2,if_neg (by decide)]; omega); dsimp only [cap0] at this; omega
          · have hS2r0 : S2r.card = 0 := by simp [S2r]
            have hdef_S24' : ∑ v ∈ S24,(40001 - u1 v) ≤ 2980 * S24.card := hdef_S24.trans (Nat.mul_le_mul_right _ (by decide))
            have := hS2_jump (by dsimp only [cap0,cap1]; rw [hdef_S2,if_neg (by decide)]; omega); dsimp only [cap0] at this; omega
          · have hdef_S24' : ∑ v ∈ S24,(40001 - u1 v) ≤ 4451 * S24.card := hdef_S24.trans (Nat.mul_le_mul_right _ (by decide))
            have := hS2_jump (by dsimp only [cap0,cap1]; rw [hdef_S2,if_pos rfl]; omega); dsimp only [cap0] at this; omega
          · exact (hne_hi h).elim
        have hS24_H2_u1 : ∀ v ∈ K1 \ S24,(w v = 0 → cn - ds4 ≤ u1 v) ∧ (w v = 1 → cn - 10000 - ds4 ≤ u1 v) ∧ (w v = 2 → cn - 20000 - ds3 ≤ u1 v) := fun v hv => by
          have hvK := (mem_sdiff.mp hv).1; have hvnot := (mem_sdiff.mp hv).2; have h := hu1_lb v hvK
          refine ⟨fun h0 => by have := h.1 h0; split_ifs at this <;> rcases hreg3 with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> omega,
                  fun h1 => by have := h.2.1 h1; simp [hne_hi] at this; split_ifs at this <;> rcases hreg3 with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> omega,
                  fun h2 => by have := h.2.2 h2; simp [hne_hi] at this; have hn4 : v ∉ N4 := fun hn => hvnot (mem_filter.mpr ⟨hvK, h2,by simp [hne_hi, hn]⟩); simp [hn4] at this; omega⟩
        by_cases h24_fail : (N0_24.card - 2) * (cn - 40001) < S24.card * (40001 - (cn - 20000 - ds4))
        · have hS24_sum_lb : S24.card * (cn - 20000 - ds4) + 0 ≤ ∑ v ∈ S24,u1 v :=
            (by simp : S24.card * (cn - 20000 - ds4) + 0 = ∑ _v ∈ S24,(cn - 20000 - ds4)).trans_le (sum_le_sum fun v hv => by
              have := (hu1_lb v (hS24_sub hv)).2.2 (mem_filter.mp hv).2.1; have hc := (mem_filter.mp hv).2.2; simp [hne_hi] at hc this; simp [hc] at this; omega)
          rcases hS24_1side with hL | hR
          · let E4R := E4.filter fun x => x.isRight
            exact hH2.1 ht2 hjvz hRb hRf hzh5 hzh6 cn ds4 ds3 0 no22 hreg3 hno22_K1 hS24_sub hN0_24_sub
              (disjoint_of_subset_left subset_union_left hdisj_S2_N24) (disjoint_of_subset_left (filter_subset _ _) hE4_disj)
              (Or.inl ⟨by have h := hN4_ext S24 E4R (fun v hv => by have := (mem_filter.mp hv).2.2; simp [hne_hi] at this; exact this)
                            (fun v hv x hxE hxv => mem_filter.mpr ⟨hxE, by rcases hRb x v hxv with ⟨_, h⟩ | ⟨h, _⟩; have := hL v hv; cases v <;> simp at h this; exact h⟩)
                          rw [if_neg hne_hi, mul_comm] at h; exact h, rfl⟩)
              (Or.inl ⟨hL, fun y hy => by obtain ⟨v, hv, hvy⟩ := (mem_filter.mp hy).2; rcases hRb v y hvy with ⟨_, h⟩ | ⟨h, _⟩; exact h; have := hL v hv; cases v <;> simp at h this, fun x hx => (mem_filter.mp hx).2⟩)
              (fun a ha y hy hadj => mem_filter.mpr ⟨hy, a, ha, hadj⟩) hK1_deg hK1_w2
              (fun v hv => (mem_filter.mp hv).2.1) hN0_24_w0 hN0_24_u1 hS24_sum_lb hS24_H2_u1
              (fun v hv hex => hu1_no4 v (mem_sdiff.mp hv).1 hex) hu1_le hK1_phi h24_fail
          · let E4L := E4.filter fun x => x.isLeft
            exact hH2.1 ht2 hjvz hRb hRf hzh5 hzh6 cn ds4 ds3 0 no22 hreg3 hno22_K1 hS24_sub hN0_24_sub
              (disjoint_of_subset_left subset_union_left hdisj_S2_N24) (disjoint_of_subset_left (filter_subset _ _) hE4_disj)
              (Or.inl ⟨by have h := hN4_ext S24 E4L (fun v hv => by have := (mem_filter.mp hv).2.2; simp [hne_hi] at this; exact this)
                            (fun v hv x hxE hxv => mem_filter.mpr ⟨hxE, by rcases hRb x v hxv with ⟨h, _⟩ | ⟨_, h⟩; exact h; have := hR v hv; cases v <;> simp at h this⟩)
                          rw [if_neg hne_hi, mul_comm] at h; exact h, rfl⟩)
              (Or.inr ⟨hR, fun y hy => by obtain ⟨v, hv, hvy⟩ := (mem_filter.mp hy).2; rcases hRb v y hvy with ⟨h, _⟩ | ⟨_, h⟩; have := hR v hv; cases v <;> simp at h this; exact h, fun x hx => (mem_filter.mp hx).2⟩)
              (fun a ha y hy hadj => mem_filter.mpr ⟨hy, a, ha, hadj⟩) hK1_deg hK1_w2
              (fun v hv => (mem_filter.mp hv).2.1) hN0_24_w0 hN0_24_u1 hS24_sum_lb hS24_H2_u1
              (fun v hv hex => hu1_no4 v (mem_sdiff.mp hv).1 hex) hu1_le hK1_phi h24_fail
        · have h20 : cn = 59217 := by
            rcases hreg with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨h,_⟩
            · have hS2r0 : S2r.card = 0 := by simp [S2r]
              have hdef_S24' : ∑ v ∈ S24,(40001 - u1 v) ≤ 2764 * S24.card := hdef_S24.trans (Nat.mul_le_mul_right _ (by decide))
              have := hS2_jump (by dsimp only [cap0,cap1]; rw [hdef_S2,if_neg (by decide)]; omega); dsimp only [cap0] at this; omega
            · have hS2r0 : S2r.card = 0 := by simp [S2r]
              have hdef_S24' : ∑ v ∈ S24,(40001 - u1 v) ≤ 2980 * S24.card := hdef_S24.trans (Nat.mul_le_mul_right _ (by decide))
              have := hS2_jump (by dsimp only [cap0,cap1]; rw [hdef_S2,if_neg (by decide)]; omega); dsimp only [cap0] at this; omega
            · rfl
            · exact (hne_hi h).elim
          have hS2_c : S2.card = S24.card + S2r.card := card_union_of_disjoint hdisj_24_2r
          by_cases hN1_sub_N24 : N1 ⊆ N0_24
          · have hS2_nbrs : ∀ a ∈ S2,∀ y ∈ K1,R.Adj a y → y ∈ N0_24 := fun a ha y hy hadj => by
              rcases Finset.mem_union.mp ha with h24 | h2r
              · exact mem_filter.mpr ⟨hy, a, h24,hadj⟩
              · exact hN1_sub_N24 (mem_filter.mpr ⟨hy, a, h2r, hadj⟩)
            have hS2_19 : S2.card ≤ 19 := by
              rcases hS24_1side with hL | hR
              · have hN24_R : ∀ y ∈ N0_24,y.isRight := fun y hy => by obtain ⟨v, hv, hvy⟩ := (mem_filter.mp hy).2; rcases hRb v y hvy with ⟨_, h⟩ | ⟨h, _⟩; exact h; have := hL v hv; cases v <;> simp at h this
                have hS2_L : ∀ a ∈ S2,a.isLeft := fun a ha => by
                  obtain ⟨y, hy⟩ := card_pos.mp (by have := hK1_deg a (hS2_sub ha); omega : 0 < (K1.filter (R.Adj a)).card)
                  have hyR := hN24_R y (hS2_nbrs a ha y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
                  rcases hRb a y (mem_filter.mp hy).2 with ⟨h, _⟩ | ⟨_, h⟩; exact h; cases y <;> simp at hyR h
                exact (card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, hS2_L a ha⟩).trans (by rw [card_univ_isLeft])
              · have hN24_L : ∀ y ∈ N0_24,y.isLeft := fun y hy => by obtain ⟨v, hv, hvy⟩ := (mem_filter.mp hy).2; rcases hRb v y hvy with ⟨h, _⟩ | ⟨_, h⟩; have := hR v hv; cases v <;> simp at h this; exact h
                have hS2_R : ∀ a ∈ S2,a.isRight := fun a ha => by
                  obtain ⟨y, hy⟩ := card_pos.mp (by have := hK1_deg a (hS2_sub ha); omega : 0 < (K1.filter (R.Adj a)).card)
                  have hyL := hN24_L y (hS2_nbrs a ha y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
                  rcases hRb a y (mem_filter.mp hy).2 with ⟨_, h⟩ | ⟨h, _⟩; cases y <;> simp at hyL h; exact h
                exact (card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, hS2_R a ha⟩).trans (by rw [card_univ_isRight]; omega)
            have hsd : (N1 \ N0_24).card = 0 := card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr hN1_sub_N24)
            have htri_case : (N0_24.card = 4 ∧ 11 ≤ S2.card ∧ 5 ≤ S24.card ∧ S24.card ≤ 8) ∨
                             (N0_24.card = 5 ∧ 16 ≤ S2.card ∧ 11 ≤ S24.card ∧ S24.card ≤ 12) ∨
                             (N0_24.card = 6 ∧ S2.card = 19 ∧ S24.card = 17) := by
              rcases hreg with ⟨h,_⟩ | ⟨h,_⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨h,_⟩
              · omega
              · omega
              · have hdef_S24' : ∑ v ∈ S24,(40001 - u1 v) ≤ 4451 * S24.card := hdef_S24.trans (Nat.mul_le_mul_right _ (by decide))
                have hjump_ne : ¬((∑ v ∈ S24,(40001 - u1 v)) + (∑ v ∈ S2r, (40001 - u1 v)) + 2 * (59217 - 40001) ≤ N0_24.card * (59217 - 40001)) := fun hP => by
                  have h1 : (∑ v ∈ S2,(40001 - u1a v)) + 2 * cap0 ≤ N0_24.card * cap0 + (N1 \ N0_24).card * cap1 := by
                    dsimp only [cap0]; rw [hdef_S2,hsd, zero_mul, add_zero]; exact hP
                  have := hS2_jump h1; dsimp only [cap0] at this; omega
                exact arith_tri_59217 N0_24.card S2.card S24.card S2r.card _ _ hN24_4 hS2_c hS2_19 (card_pos.mpr hS24_ne) hdef_S24' hdef_S2r h24_fail hjump_ne
              · omega
            let bon := if N0_24.card = 4 then (S2.card - 8) * 3275 else if N0_24.card = 5 then (S2.card - 12) * 3275 else 6550
            have hS2_sum : S2.card * (cn - 20000 - ds4) + bon ≤ ∑ v ∈ S2,u1 v := by
              rw [sum_union hdisj_24_2r]
              have h1 : S24.card * (cn - 20000 - ds4) ≤ ∑ v ∈ S24,u1 v :=
                (by simp : S24.card * (cn - 20000 - ds4) = ∑ _v ∈ S24,(cn - 20000 - ds4)).trans_le (sum_le_sum fun v hv => by
                  have := (hu1_lb v (hS24_sub hv)).2.2 (mem_filter.mp hv).2.1; have hc := (mem_filter.mp hv).2.2; simp [hne_hi] at hc this; simp [hc] at this; omega)
              have h2 : S2r.card * (cn - 20000 - ds3) ≤ ∑ v ∈ S2r, u1 v :=
                (by simp : S2r.card * (cn - 20000 - ds3) = ∑ _v ∈ S2r, (cn - 20000 - ds3)).trans_le (sum_le_sum fun v hv => by
                  dsimp only [S2r] at hv; simp [h20] at hv; have := (hu1_lb v hv.1).2.2 hv.2.1; simp [h20,hv.2.2] at this; omega)
              dsimp only [bon]
              rcases hreg3 with ⟨h,_⟩ | ⟨h,_⟩ | ⟨rfl,rfl,rfl,rfl⟩
              · omega
              · omega
              · rcases htri_case with ⟨h4,h11,h5,h8⟩ | ⟨h5,h16,h11,h12⟩ | ⟨h6,h19,h17⟩
                · simp only [h4,↓reduceIte]
                  have hsub : S2.card - 8 + 8 = S2.card := Nat.sub_add_cancel (by linarith only [h11])
                  linarith only [h1,h2,hS2_c, h8,hsub]
                · simp only [h5,show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]
                  have hsub : S2.card - 12 + 12 = S2.card := Nat.sub_add_cancel (by linarith only [h16])
                  linarith only [h1,h2,hS2_c, h12,hsub]
                · simp only [h6,show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide, ↓reduceIte]
                  linarith only [h1,h2,hS2_c, h19,h17]
            have hS2_w2 : ∀ v ∈ S2,w v = 2 := fun v hv => by
              rcases Finset.mem_union.mp hv with h24 | h2r
              · exact (mem_filter.mp h24).2.1
              · dsimp only [S2r] at h2r; simp [h20] at h2r; exact h2r.2.1
            have hS2_fail : (N0_24.card - 2) * (cn - 40001) < S2.card * (40001 - (cn - 20000 - ds4)) := by
              rcases hreg3 with ⟨h,_⟩ | ⟨h,_⟩ | ⟨rfl,rfl,rfl,rfl⟩
              · omega
              · omega
              · rcases htri_case with ⟨h4,_, _, _⟩ | ⟨h5,_, _, _⟩ | ⟨h6,_, _⟩ <;> omega
            have hS2_H2_u1 : ∀ v ∈ K1 \ S2,(w v = 0 → cn - ds4 ≤ u1 v) ∧ (w v = 1 → cn - 10000 - ds4 ≤ u1 v) ∧ (w v = 2 → cn - 20000 - ds3 ≤ u1 v) :=
              fun v hv => hS24_H2_u1 v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,fun h => (mem_sdiff.mp hv).2 (mem_union_left _ h)⟩)
            rcases hS24_1side with hL | hR
            · have hN24_R : ∀ y ∈ N0_24,y.isRight := fun y hy => by obtain ⟨v, hv, hvy⟩ := (mem_filter.mp hy).2; rcases hRb v y hvy with ⟨_, h⟩ | ⟨h, _⟩; exact h; have := hL v hv; cases v <;> simp at h this
              have hS2_L : ∀ a ∈ S2,a.isLeft := fun a ha => by
                obtain ⟨y, hy⟩ := card_pos.mp (by have := hK1_deg a (hS2_sub ha); omega : 0 < (K1.filter (R.Adj a)).card)
                have hyR := hN24_R y (hS2_nbrs a ha y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
                rcases hRb a y (mem_filter.mp hy).2 with ⟨h, _⟩ | ⟨_, h⟩; exact h; cases y <;> simp at hyR h
              let E4R := E4.filter fun x => x.isRight
              have h3E4R : S24.card ≤ 3 * E4R.card := by
                have h := hN4_ext S24 E4R (fun v hv => by have := (mem_filter.mp hv).2.2; simp [hne_hi] at this; exact this)
                  (fun v hv x hxE hxv => mem_filter.mpr ⟨hxE, by rcases hRb x v hxv with ⟨_, h⟩ | ⟨h, _⟩; have := hL v hv; cases v <;> simp at h this; exact h⟩)
                rw [if_neg hne_hi, mul_comm] at h; exact h
              have hbon_ok : (S2.card ≤ 3 * E4R.card ∧ bon = 0) ∨
                  (cn = 59217 ∧ ((N0_24.card = 4 ∧ 11 ≤ S2.card ∧ 2 ≤ E4R.card ∧ bon = (S2.card - 8) * 3275) ∨
                                 (N0_24.card = 5 ∧ 16 ≤ S2.card ∧ 4 ≤ E4R.card ∧ bon = (S2.card - 12) * 3275) ∨
                                 (N0_24.card = 6 ∧ S2.card = 19 ∧ 6 ≤ E4R.card ∧ bon = 6550))) := by
                right; refine ⟨h20,?_⟩
                rcases htri_case with ⟨h4,h11,h5,_⟩ | ⟨h5,h16,h11,_⟩ | ⟨h6,h19,h17⟩
                · left; exact ⟨h4,h11,by omega, by simp [bon, h4]⟩
                · right; left; exact ⟨h5,h16,by omega, by simp [bon, h5]⟩
                · right; right; exact ⟨h6,h19,by omega, by simp [bon, h6]⟩
              exact hH2.1 ht2 hjvz hRb hRf hzh5 hzh6 cn ds4 ds3 bon no22 hreg3 hno22_K1 hS2_sub hN0_24_sub
                hdisj_S2_N24 (disjoint_of_subset_left (filter_subset _ _) hE4_disj)
                hbon_ok (Or.inl ⟨hS2_L, hN24_R, fun x hx => (mem_filter.mp hx).2⟩)
                hS2_nbrs hK1_deg hK1_w2 hS2_w2 hN0_24_w0 hN0_24_u1 hS2_sum hS2_H2_u1
                (fun v hv hex => hu1_no4 v (mem_sdiff.mp hv).1 hex) hu1_le hK1_phi hS2_fail
            · have hN24_L : ∀ y ∈ N0_24,y.isLeft := fun y hy => by obtain ⟨v, hv, hvy⟩ := (mem_filter.mp hy).2; rcases hRb v y hvy with ⟨h, _⟩ | ⟨_, h⟩; have := hR v hv; cases v <;> simp at h this; exact h
              have hS2_R : ∀ a ∈ S2,a.isRight := fun a ha => by
                obtain ⟨y, hy⟩ := card_pos.mp (by have := hK1_deg a (hS2_sub ha); omega : 0 < (K1.filter (R.Adj a)).card)
                have hyL := hN24_L y (hS2_nbrs a ha y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
                rcases hRb a y (mem_filter.mp hy).2 with ⟨_, h⟩ | ⟨h, _⟩; cases y <;> simp at hyL h; exact h
              let E4L := E4.filter fun x => x.isLeft
              have h3E4L : S24.card ≤ 3 * E4L.card := by
                have h := hN4_ext S24 E4L (fun v hv => by have := (mem_filter.mp hv).2.2; simp [hne_hi] at this; exact this)
                  (fun v hv x hxE hxv => mem_filter.mpr ⟨hxE, by rcases hRb x v hxv with ⟨h, _⟩ | ⟨_, h⟩; exact h; have := hR v hv; cases v <;> simp at h this⟩)
                rw [if_neg hne_hi, mul_comm] at h; exact h
              have hbon_ok : (S2.card ≤ 3 * E4L.card ∧ bon = 0) ∨
                  (cn = 59217 ∧ ((N0_24.card = 4 ∧ 11 ≤ S2.card ∧ 2 ≤ E4L.card ∧ bon = (S2.card - 8) * 3275) ∨
                                 (N0_24.card = 5 ∧ 16 ≤ S2.card ∧ 4 ≤ E4L.card ∧ bon = (S2.card - 12) * 3275) ∨
                                 (N0_24.card = 6 ∧ S2.card = 19 ∧ 6 ≤ E4L.card ∧ bon = 6550))) := by
                right; refine ⟨h20,?_⟩
                rcases htri_case with ⟨h4,h11,h5,_⟩ | ⟨h5,h16,h11,_⟩ | ⟨h6,h19,h17⟩
                · left; exact ⟨h4,h11,by omega, by simp [bon, h4]⟩
                · right; left; exact ⟨h5,h16,by omega, by simp [bon, h5]⟩
                · right; right; exact ⟨h6,h19,by omega, by simp [bon, h6]⟩
              exact hH2.1 ht2 hjvz hRb hRf hzh5 hzh6 cn ds4 ds3 bon no22 hreg3 hno22_K1 hS2_sub hN0_24_sub
                hdisj_S2_N24 (disjoint_of_subset_left (filter_subset _ _) hE4_disj)
                hbon_ok (Or.inr ⟨hS2_R, hN24_L, fun x hx => (mem_filter.mp hx).2⟩)
                hS2_nbrs hK1_deg hK1_w2 hS2_w2 hN0_24_w0 hN0_24_u1 hS2_sum hS2_H2_u1
                (fun v hv hex => hu1_no4 v (mem_sdiff.mp hv).1 hex) hu1_le hK1_phi hS2_fail
          · -- ¬(N1 ⊆ N0_24): forces N0_24.card = 4,(N1 \ N0_24).card = 1,S24.card = 8,S2r.card = 11 (S2 = all 19 of Fin 19) -> direct crush!
            have hpos : 1 ≤ (N1 \ N0_24).card := card_pos.mpr (Finset.sdiff_nonempty.mpr hN1_sub_N24)
            have hS2_1side : S2.card ≤ 19 ∨ 8 ≤ (N0_24 ∪ N1).card := by
              obtain ⟨_, h1⟩ | ⟨h2,_⟩ := one_or_two_sided_N_card hRb K1 S2 (N0_24 ∪ N1) hS2_sub (Finset.disjoint_union_right.mpr ⟨hdisj_S2_N24,hdisj_S2_N1⟩) hK1_deg (fun a ha y hy hadj => by rcases Finset.mem_union.mp ha with h24 | h2r; exact mem_union_left _ (mem_filter.mpr ⟨hy, a, h24,hadj⟩); exact mem_union_right _ (mem_filter.mpr ⟨hy, a, h2r, hadj⟩)) (hS24_ne.mono subset_union_left)
              · exact Or.inl (by omega)
              · exact Or.inr h2
            have hN01_c : (N0_24 ∪ N1).card = N0_24.card + (N1 \ N0_24).card := by rw [← Finset.union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
            have hc := (card_le_univ ((S2 ∪ (N0_24 ∪ N1)) ∪ E4_out)).trans (by simp : (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).card ≤ 37)
            rw [card_union_of_disjoint (disjoint_of_subset_left (union_subset hS2_sub (union_subset hN0_24_sub hN1_sub)) hE4o_disj_K1.symm),
                card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_S2_N24,hdisj_S2_N1⟩),card_union_of_disjoint hdisj_24_2r] at hc
            have h3E := hS24_3E4o hne_hi
            have hexact : N0_24.card = 4 ∧ (N1 \ N0_24).card = 1 ∧ S24.card = 8 ∧ S2r.card = 11 := by
              rcases hreg with ⟨h,_⟩ | ⟨h,_⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨h,_⟩
              · omega
              · omega
              · have hdef_S24' : ∑ v ∈ S24,(40001 - u1 v) ≤ 4451 * S24.card := hdef_S24.trans (Nat.mul_le_mul_right _ (by decide))
                have hjump_ne : ¬((∑ v ∈ S24,(40001 - u1 v)) + (∑ v ∈ S2r, (40001 - u1 v)) + 2 * (59217 - 40001) ≤ N0_24.card * (59217 - 40001) + (N1 \ N0_24).card * 9216) := fun hP => by
                  have h1 : (∑ v ∈ S2,(40001 - u1a v)) + 2 * cap0 ≤ N0_24.card * cap0 + (N1 \ N0_24).card * cap1 := by
                    dsimp only [cap0,cap1]; rw [if_pos rfl, hdef_S2]; exact hP
                  have := hS2_jump h1; dsimp only [cap0] at this; omega
                exact arith_exact_59217 N0_24.card (N1 \ N0_24).card S2.card S24.card S2r.card E4_out.card _ _ hN24_4 hpos hS2_c (card_pos.mpr hS24_ne) (by linarith only [hc, hN01_c]) h3E (by rcases hS2_1side with h | h; exact Or.inl h; exact Or.inr (by linarith only [h, hN01_c])) hdef_S24' hdef_S2r h24_fail hjump_ne
              · omega
            rcases hreg with ⟨h,_⟩ | ⟨h,_⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨h,_⟩
            · omega
            · omega
            · exact close_714_K1_20_sdiff hRb K1 S24 S2r N0_24 N1 hS24_sub hS2r_sub hN0_24_sub hN1_sub
                hdisj_24_2r hdisj_S2_N24 hdisj_S2_N1 hK1_deg hK1_phi hu1_le
                (fun v hv => by have := (hu1_lb v (hS24_sub hv)).2.2 (mem_filter.mp hv).2.1; have hc := (mem_filter.mp hv).2.2; simp at hc this; simp [hc] at this; omega)
                (fun v hv => by dsimp only [S2r] at hv; simp at hv; have := (hu1_lb v hv.1).2.2 hv.2.1; simp [hv.2.2] at this; omega)
                hN0_24_u1 hN1_u1
                (fun a ha y hy hadj => mem_filter.mpr ⟨hy, a, ha, hadj⟩)
                (fun a ha y hy hadj => mem_filter.mpr ⟨hy, a, ha, hadj⟩) hexact
            · omega
      · have hS34_pos : 1 ≤ S34.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hS34_e)
        have hN34_sdiff : N0_34 \ N0_24 = N0_34 := sdiff_eq_self_of_disjoint hdisj_N34_N24
        have hShi_def : ∑ v ∈ Shi, (40001 - u1 v) ≤ (40001 - (cn - Wmax)) * S34.card + (40001 - (cn - 20000 - (if cn = 58378 then 0 else ds4))) * S24.card + 1176 * S2r.card := by
          rw [sum_union hdisj_Shi0_2r, sum_union hdisj_34_24]; omega
        have hS24_19_or_N8 : S24.card ≤ 19 ∨ 8 ≤ N0_24.card := by
          obtain ⟨_, h1⟩ | ⟨h2,_⟩ := one_or_two_sided_N_card hRb K1 S24 N0_24 hS24_sub (disjoint_of_subset_left subset_union_left hdisj_S2_N24) hK1_deg (fun a ha y hy hadj => mem_filter.mpr ⟨hy, a, ha, hadj⟩) hS24_ne; exact Or.inl (by omega); exact Or.inr h2
        have hcard37 : 5 * S34.card + N0_24.card + S24.card + S2r.card + E4_out.card ≤ 37 := by
          have hd1 : Disjoint Shi N0 := hdisj_Shi_N0
          have hd2 : Disjoint (Shi ∪ N0) E4_out := disjoint_of_subset_left (union_subset hShi_sub (union_subset hN0_34_sub hN0_24_sub)) hE4o_disj_K1.symm
          have hc := (card_le_univ ((Shi ∪ N0) ∪ E4_out)).trans (by simp : (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).card ≤ 37)
          rw [card_union_of_disjoint hd2,card_union_of_disjoint hd1,card_union_of_disjoint hdisj_Shi0_2r, card_union_of_disjoint hdisj_34_24,hN0_card] at hc
          omega
        have h3E := hS24_3E4o hne_hi
        have hbud_all : (∑ v ∈ Shi, (40001 - u1 v)) + 2 * (cn - 40001) ≤ N0_24.card * (cn - 40001) + (N0_34 \ N0_24).card * (cn - ds4 - 40001) := by
          rw [hN34_sdiff]
          refine arith_shi_bud cn ds4 S34.card N0_34.card N0_24.card S24.card S2r.card E4_out.card _ ?_ hS34_pos h4S34_le_N34 hN24_4 h3E hcard37 hS24_19_or_N8
          rcases hreg with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨h, _⟩
          · exact Or.inl ⟨rfl, rfl, by simp [S2r],hShi_def.trans (by have := Nat.mul_le_mul_right S24.card (by decide : 40001 - (60571 - 20000 - (if (60571 : ℕ) = 58378 then 0 else 3334)) ≤ 2764); linarith only [this])⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl, by simp [S2r],hShi_def.trans (by have := Nat.mul_le_mul_right S24.card (by decide : 40001 - (60271 - 20000 - (if (60271 : ℕ) = 58378 then 0 else 3250)) ≤ 2980); linarith only [this])⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl, hShi_def.trans (by have := Nat.mul_le_mul_right S24.card (by decide : 40001 - (59217 - 20000 - (if (59217 : ℕ) = 58378 then 0 else 3667)) ≤ 4451); linarith only [this])⟩)
          · exact (hne_hi h).elim
        obtain ⟨u2,hu2_ge, hu2_max, hu2_le, hu2_eq, hu2_dr, _, hu2_phi⟩ :=
          exists_u2_2tier_jump K1 Shi N0_24 N0_34 hShi_sub hN0_24_sub hN0_34_sub
            (disjoint_of_subset_right subset_union_right hdisj_Shi_N0)
            (disjoint_of_subset_right subset_union_left hdisj_Shi_N0)
            u1 40001 (cn - 40001) (cn - ds4 - 40001) (cn - 40001) (le_refl _) (by omega)
            (fun y hy => by have := hN0_24_u1 y hy; omega)
            (fun y hy => by rw [hN34_sdiff] at hy; have := hN0_34_u1 y hy; rcases hreg3 with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> omega)
            hO_ge hbud_all (by omega)
        have hd1_zero : ∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u2 v) = 0 :=
          sum_eq_zero fun v hv => by
            have hvK := (mem_filter.mp hv).1; have hw1 := (mem_filter.mp hv).2
            have hnotS : v ∉ Shi := fun h => by have := hShi_w2 v h; omega
            have hnotN : v ∉ N0_24 ∪ N0_34 := fun h => by
              rcases Finset.mem_union.mp h with h24 | h34
              · have := hN0_24_w0 v h24; omega
              · have := hN0_34_w0 v h34; omega
            rw [hu2_eq v hvK hnotS hnotN]; simp
        have hd01_le' : (∑ v ∈ K1.filter (fun v => w v = 0),(u1 v - u2 v)) + (∑ v ∈ K1.filter (fun v => w v = 1),(u1 v - u2 v)) ≤
            (40001 - (cn - Wmax)) * S34.card + (40001 - (cn - 20000 - (if cn = 58378 then 0 else ds4))) * S24.card + 1176 * S2r.card := by
          rw [hd1_zero, add_zero]
          exact ((sum_le_sum_of_subset (filter_subset _ _)).trans hu2_dr).trans hShi_def
        exact hfinish_u2 u2 hu2_ge hu2_le
          (fun v hv => by have h1 := hu2_max v hv; have h2 := hu1_le v hv; rcases hreg3 with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> omega)
          (by rw [hd1_zero, add_zero]; have hle := (sum_le_sum_of_subset (filter_subset (fun v => w v = 0) K1)).trans hu2_dr; rw [sum_union hdisj_Shi0_2r] at hle; omega)
          (by rw [hd1_zero]; omega) hd01_le' (by rw [hd1_zero]; omega) hu2_phi
lemma close_box_7_1_4 (hH2 : Close714Helpers) (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ) (htz : TradeoffAndZipperEngines) (htp : Top1PeelAndKonig)
    {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w : Fin 19 ⊕ Fin 18 → ℕ} {eC : ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 7 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 4) (heC : eC ≤ 24) (hsum : 702 ≤ 3 * (eC + bipEdgesIn R Finset.univ + ∑ v, w v))
    (hedgeCK : ∀ x y, R.Adj x y → (edgeCKVal 7 (w x) (w y) = 0 → False) ∧ eC ≤ edgeCKVal 7 (w x) (w y))
    (hcrossCK : ∀ delta : ℕ, 3 ≤ delta → delta ≤ 4 → ∀ x y, R.Adj x y → ∀ l0 : ℕ, 2 ≤ l0 → l0 + delta - 2 ≤ 6 →
      (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * ell - 1) →
      eC ≤ crossGhlmCKVal 7 delta (w x) (w y))
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 8 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 8 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (8 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
      w y ≤ exactMaxT 8 1 forb (w x))
    (hopp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 8 → forb r = true → ∃ h : ℕ, 7 ≤ h ∧ h < 8 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (8 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 8 1 forb (w x) ∧ w x ≤ exactMaxT 8 1 (fun r => forb ((8 - r) % 8)) (w y)) : False := by
  classical
  have hT_tot : 234 ≤ eC + bipEdgesIn R Finset.univ + ∑ v, w v := by omega
  have hedge4 : ∀ x y, R.Adj x y → w x + w y ≤ 6 := fun x y hadj => by
    have hck := (hedgeCK x y hadj).1; have hwx := hw x; have hwy := hw y
    by_contra hgt; push_neg at hgt
    have : (w x = 3 ∧ w y = 4) ∨ (w x = 4 ∧ w y = 3) ∨ (w x = 4 ∧ w y = 4) := by omega
    rcases this with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> (rw [h1,h2] at hck; exact hck (by decide))
  have h2p4 : ∀ x y z, R.Adj x y → R.Adj y z → x ≠ z → w x + w z ≤ 4 := fun x y z hxy hyz hne => by
    have hsame_side : x.isLeft = z.isLeft := by
      rcases hRb x y hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases hRb y z hyz with ⟨hy', hz⟩ | ⟨hy', hz⟩ <;>
        cases x <;> cases y <;> cases z <;> simp at hx hy hy' hz ⊢
    have htr := same_trade_of_table hw hsame [4,3,2,1,0] s4 hne hsame_side (by have := hw x; simp; omega) 1 (le_refl _) (le_refl _) (le_refl _)
      (fun j hj => by have hj0 : j = 0 := (by omega); subst hj0; exact ⟨Walk.cons hxy (Walk.cons hyz Walk.nil),by rw [Walk.isPath_def]; simp [hne, R.ne_of_adj hxy, R.ne_of_adj hyz],rfl⟩)
    have hwx := hw x; interval_cases hx : w x <;> simp [hx] at htr <;> omega
  have hzh5 : ∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4,1,0,0,0].getD (w x) 0 := fun x y hne hP => by
    have hsame_side : x.isLeft = y.isLeft := by
      obtain ⟨P, _, hPl⟩ := hP 2 (by omega) (by omega)
      exact (bip_walk_parity hRb P).mpr (by omega)
    exact same_trade_of_table hw hsame [4,1,0,0,0] s6 hne hsame_side (by have := hw x; simp; omega) 2 (le_refl _) (le_refl _) (by omega)
      (fun j hj => hP (2 + j) (by omega) (by omega))
  have hzh6 : ∀ x y, x ≠ y → (∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ [4,0,0,0,0].getD (w x) 0 := fun x y hne hP => by
    have hsame_side : x.isLeft = y.isLeft := by
      obtain ⟨P, _, hPl⟩ := hP 2 (by omega) (by omega)
      exact (bip_walk_parity hRb P).mpr (by omega)
    exact same_trade_of_table hw hsame [4,0,0,0,0] s7 hne hsame_side (by have := hw x; simp; omega) 2 (le_refl _) (le_refl _) (by omega)
      (fun j hj => hP (2 + j) (by omega) (by omega))
  have hclose_K1 := close_714_K1 hH2 ht2 hghlm hjvz htz hRb hRf hw hsame hopp hedge4 h2p4 hzh5 hzh6
  have hmax_bounds_of_min : ∀ (S : Finset (Fin 19 ⊕ Fin 18)) (u1 : Fin 19 ⊕ Fin 18 → ℕ) (umin : ℕ),
      3 ≤ S.card → 1 ≤ umin → (∀ v ∈ S, umin ≤ u1 v) →
      2 * umin ≤ (S.offDiag.image (fun p => u1 p.1 + u1 p.2)).max.getD 0 ∧
      (S.offDiag.image (fun p => u1 p.1 + u1 p.2)).max.getD 0 < ∑ v ∈ S, u1 v := by
    intro S u1 umin hS3 humin hge
    obtain ⟨x1,hx1,x2,hx2,h12⟩ := one_lt_card.mp (by omega : 1 < S.card)
    have hmem : u1 x1 + u1 x2 ∈ S.offDiag.image (fun p => u1 p.1 + u1 p.2) :=
      Finset.mem_image.mpr ⟨(x1,x2),mem_offDiag.mpr ⟨hx1,hx2,h12⟩,rfl⟩
    cases hm : (S.offDiag.image (fun p => u1 p.1 + u1 p.2)).max with
    | bot => exfalso; exact absurd (hm ▸ Finset.le_max hmem) (by simp)
    | coe m =>
      change 2 * umin ≤ m ∧ m < ∑ v ∈ S, u1 v
      have hm' : u1 x1 + u1 x2 ≤ m := WithBot.coe_le_coe.mp (hm ▸ Finset.le_max hmem)
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (mem_of_max hm)
      rw [mem_offDiag] at hp
      have hpair : ({p.1,p.2} : Finset _) ⊆ S := by
        intro v hv; simp at hv; rcases hv with rfl | rfl; exact hp.1; exact hp.2.1
      obtain ⟨z, hz⟩ := card_pos.mp (by
        have := card_sdiff_add_card_eq_card hpair; rw [card_pair hp.2.2] at this; omega : 0 < (S \ {p.1,p.2}).card)
      have hsum_eq : ∑ v ∈ S, u1 v = (u1 p.1 + u1 p.2) + ∑ v ∈ S \ {p.1,p.2}, u1 v := by
        conv_lhs => rw [← Finset.union_sdiff_of_subset hpair]
        rw [sum_union disjoint_sdiff, sum_pair hp.2.2]
      have hz_le : u1 z ≤ ∑ v ∈ S \ {p.1,p.2}, u1 v := single_le_sum (fun _ _ => Nat.zero_le _) hz
      have := hge x1 hx1; have := hge x2 hx2; have := hge z (sdiff_subset hz); omega
  by_cases h16 : eC ≤ 16
  · -- Regime 1: eC <= 16 (T0 = 218,peel_p6_714,cn = 60571,ds4 = 3334,ds3 = 0,Wmax = 30000,B0 = 67474,B1 = 0)
    obtain ⟨S, hS4,hStot, hSdeg⟩ := peel_p6_714 hRb hw 218 (by omega) (by omega) hedge4 h2p4
    let E4 := S.filter fun v => w v = 4
    have hE4_sub : E4 ⊆ S := filter_subset _ _
    have hE4_deg3 : ∀ x ∈ E4,3 ≤ (S.filter (R.Adj x)).card := fun x hx => by have := hSdeg x (hE4_sub hx); have := (mem_filter.mp hx).2; omega
    have hE4_noshare : ∀ x ∈ E4,∀ y ∈ E4,x ≠ y → Disjoint (S.filter (R.Adj x)) (S.filter (R.Adj y)) := fun x hx y hy hne =>
      Finset.disjoint_left.mpr fun z h1 h2 => by have := h2p4 x z y (mem_filter.mp h1).2 (mem_filter.mp h2).2.symm hne; have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega
    obtain ⟨N4,hN4_sub, hN4_card, hN4_adj, hN4_ext, hN4_sum⟩ := j1_cherry_gen_ext (w := w) S E4 hE4_sub 10000 3334 3 hE4_deg3 hE4_noshare (fun x hx => by have := (mem_filter.mp hx).2; omega)
    let we : Fin 19 ⊕ Fin 18 → ℕ := fun v => (if v ∈ E4 then 10000 * w v - 3 * 3334 else 10000 * w v) + (if v ∈ N4 then 3334 else 0)
    have hwe_sum : ∑ v ∈ S, we v = 10000 * ∑ v ∈ S, w v := hN4_sum we (fun _ _ => rfl)
    have hwe_le : ∀ v ∈ S, we v ≤ 30000 := fun v hv => by
      dsimp only [we]; have hwv := hw v
      by_cases hE : v ∈ E4
      · have hnotN : v ∉ N4 := fun hN => by obtain ⟨x, hxE, hxv⟩ := hN4_adj v hN; have := hedge4 x v hxv; have := (mem_filter.mp hxE).2; have := (mem_filter.mp hE).2; omega
        simp [hE, hnotN, (mem_filter.mp hE).2]
      · have hw3 : w v ≤ 3 := by by_contra h; exact hE (mem_filter.mpr ⟨hv, by omega⟩)
        by_cases hN : v ∈ N4
        · obtain ⟨x, hxE, hxv⟩ := hN4_adj v hN; have := hedge4 x v hxv; have := (mem_filter.mp hxE).2; simp [hE, hN]; omega
        · simp [hE, hN]; omega
    let u1 : Fin 19 ⊕ Fin 18 → ℕ := fun v => 60571 - we v
    have hS37 : S.card ≤ 37 := (card_le_univ _).trans (by simp)
    have hphiS : phi2 S u1 < 10000 * bipEdgesIn R S := by
      have hsum_u1 : (∑ v ∈ S, u1 v) + 10000 * ∑ v ∈ S, w v = 60571 * S.card := by
        rw [← hwe_sum, ← sum_add_distrib]
        calc ∑ v ∈ S, (u1 v + we v) = ∑ _v ∈ S, 60571 := sum_congr rfl fun v hv => by dsimp only [u1]; have := hwe_le v hv; omega
          _ = 60571 * S.card := by simp [mul_comm]
      have hmax_bounds := hmax_bounds_of_min S u1 30571 (by omega) (by omega) (fun v hv => by dsimp only [u1]; have := hwe_le v hv; omega)
      unfold phi2; omega
    obtain ⟨K1,hK1_sub, hK1_4,hK1c, hK1_2c, _, hK1_phi, hK1_deg'⟩ :=
      top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 30571) (by omega) (by omega) S (by omega) u1 (fun v hv => by dsimp only [u1]; have := hwe_le v hv; omega) hphiS
    have hK1_deg : ∀ v ∈ K1,4 ≤ (K1.filter (R.Adj v)).card := fun v hv => by have := hK1_deg' v hv; omega
    have hoj_K1 : ∀ u ∈ K1,∀ v ∈ K1,R.Adj u v → w v ≤ [4,2,2,0,0].getD (w u) 0 := fun u hu v hv hadj => by
      obtain ⟨l0,hl0,hl0_hi, hpaths⟩ := bip_ghlm_opp_paths hghlm hRb hRf hK1c hK1_2c (by omega) hK1_deg hK1_4 u hu v hv hadj
      have h1 : w v ≤ [4,2,2,0,0].getD (w u) 4 := by
        rcases hRb u v hadj with ⟨hul, hvr⟩ | ⟨hur, hvl⟩
        · exact opp_trade_of_table_lr hw hopp [4,2,2,0,0] o2 hul hvr (by dsimp only [List.length]; have := hw u; omega) l0 hl0 (by omega) (by omega) hadj hpaths
        · exact opp_trade_of_table_rl hw hopp [4,2,2,0,0] o2 hvl hur (by dsimp only [List.length]; have := hw u; omega) l0 hl0 (by omega) (by omega) hadj.symm (fun ell h1 h2 => by obtain ⟨P, hPp, hPl⟩ := hpaths ell h1 h2; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩)
      have hwu := hw u; interval_cases h : w u <;> simp [h] at h1 ⊢ <;> omega
    exact hclose_K1 60571 3334 0 30000 67474 0 false [4,2,2,0,0] (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      K1 N4 E4 u1 hK1_4 hK1_deg hK1_phi (fun v _ => by dsimp only [u1]; omega) (fun v hv => by dsimp only [u1]; have := hwe_le v (hK1_sub hv); omega)
      (fun v hv => by
        refine ⟨fun h0 => by dsimp only [u1,we]; have hE : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE, h0]; split_ifs <;> omega,
                fun h1 => by dsimp only [u1,we]; have hE : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE, h1]; split_ifs <;> omega,
                fun h2 => by dsimp only [u1,we]; have hE : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE, h2]; split_ifs <;> omega⟩)
      (fun v hv ⟨z, hzK, hvz, hwz⟩ => by
        have hvnotN : v ∉ N4 := fun hN => by obtain ⟨x, hxE, hxv⟩ := hN4_adj v hN; have hwx := (mem_filter.mp hxE).2; have hne : x ≠ z := (fun h => by rw [h, hwz] at hwx; omega); have := h2p4 x v z hxv hvz hne; omega
        refine ⟨fun h0 => by dsimp only [u1,we]; have hE : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE, hvnotN, h0],
                fun h1 => by dsimp only [u1,we]; have hE : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE, hvnotN, h1]⟩)
      hN4_adj (fun x hx => (mem_filter.mp hx).2)
      (fun x hx => by simp; exact (hE4_deg3 x hx).trans (card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩))
      (fun T E' hT hTE => by simp; exact hN4_ext T E' hT hTE) hoj_K1
  · by_cases h17 : eC = 17
    · -- Regime 2: eC = 17 (T0 = 217,peel_p6_714,cn = 60271,ds4 = 3250,ds3 = 0,Wmax = 30250,B0 = 72560,B1 = 0)
      obtain ⟨S, hS4,hStot, hSdeg⟩ := peel_p6_714 hRb hw 217 (by omega) (by omega) hedge4 h2p4
      let E4 := S.filter fun v => w v = 4
      have hE4_sub : E4 ⊆ S := filter_subset _ _
      have hE4_deg3 : ∀ x ∈ E4,3 ≤ (S.filter (R.Adj x)).card := fun x hx => by have := hSdeg x (hE4_sub hx); have := (mem_filter.mp hx).2; omega
      have hE4_noshare : ∀ x ∈ E4,∀ y ∈ E4,x ≠ y → Disjoint (S.filter (R.Adj x)) (S.filter (R.Adj y)) := fun x hx y hy hne =>
        Finset.disjoint_left.mpr fun z h1 h2 => by have := h2p4 x z y (mem_filter.mp h1).2 (mem_filter.mp h2).2.symm hne; have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega
      obtain ⟨N4,hN4_sub, hN4_card, hN4_adj, hN4_ext, hN4_sum⟩ := j1_cherry_gen_ext (w := w) S E4 hE4_sub 10000 3250 3 hE4_deg3 hE4_noshare (fun x hx => by have := (mem_filter.mp hx).2; omega)
      let we : Fin 19 ⊕ Fin 18 → ℕ := fun v => (if v ∈ E4 then 10000 * w v - 3 * 3250 else 10000 * w v) + (if v ∈ N4 then 3250 else 0)
      have hwe_sum : ∑ v ∈ S, we v = 10000 * ∑ v ∈ S, w v := hN4_sum we (fun _ _ => rfl)
      have hwe_le : ∀ v ∈ S, we v ≤ 30250 := fun v hv => by
        dsimp only [we]; have hwv := hw v
        by_cases hE : v ∈ E4
        · have hnotN : v ∉ N4 := fun hN => by obtain ⟨x, hxE, hxv⟩ := hN4_adj v hN; have := hedge4 x v hxv; have := (mem_filter.mp hxE).2; have := (mem_filter.mp hE).2; omega
          simp [hE, hnotN, (mem_filter.mp hE).2]
        · have hw3 : w v ≤ 3 := by by_contra h; exact hE (mem_filter.mpr ⟨hv, by omega⟩)
          by_cases hN : v ∈ N4
          · obtain ⟨x, hxE, hxv⟩ := hN4_adj v hN; have := hedge4 x v hxv; have := (mem_filter.mp hxE).2; simp [hE, hN]; omega
          · simp [hE, hN]; omega
      let u1 : Fin 19 ⊕ Fin 18 → ℕ := fun v => 60271 - we v
      have hS37 : S.card ≤ 37 := (card_le_univ _).trans (by simp)
      have hphiS : phi2 S u1 < 10000 * bipEdgesIn R S := by
        have hsum_u1 : (∑ v ∈ S, u1 v) + 10000 * ∑ v ∈ S, w v = 60271 * S.card := by
          rw [← hwe_sum, ← sum_add_distrib]
          calc ∑ v ∈ S, (u1 v + we v) = ∑ _v ∈ S, 60271 := sum_congr rfl fun v hv => by dsimp only [u1]; have := hwe_le v hv; omega
            _ = 60271 * S.card := by simp [mul_comm]
        have hmax_bounds := hmax_bounds_of_min S u1 30021 (by omega) (by omega) (fun v hv => by dsimp only [u1]; have := hwe_le v hv; omega)
        unfold phi2; omega
      obtain ⟨K1,hK1_sub, hK1_4,hK1c, hK1_2c, _, hK1_phi, hK1_deg'⟩ :=
        top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 30021) (by omega) (by omega) S (by omega) u1 (fun v hv => by dsimp only [u1]; have := hwe_le v hv; omega) hphiS
      have hK1_deg : ∀ v ∈ K1,4 ≤ (K1.filter (R.Adj v)).card := fun v hv => by have := hK1_deg' v hv; omega
      have hoj_K1 : ∀ u ∈ K1,∀ v ∈ K1,R.Adj u v → w v ≤ [4,2,1,0,0].getD (w u) 0 := fun u hu v hv hadj => by
        obtain ⟨l0,hl0,hl0_hi, hpaths⟩ := bip_ghlm_opp_paths hghlm hRb hRf hK1c hK1_2c (by omega) hK1_deg hK1_4 u hu v hv hadj
        have h1 : w v ≤ [4,2,2,0,0].getD (w u) 4 := by
          rcases hRb u v hadj with ⟨hul, hvr⟩ | ⟨hur, hvl⟩
          · exact opp_trade_of_table_lr hw hopp [4,2,2,0,0] o2 hul hvr (by dsimp only [List.length]; have := hw u; omega) l0 hl0 (by omega) (by omega) hadj hpaths
          · exact opp_trade_of_table_rl hw hopp [4,2,2,0,0] o2 hvl hur (by dsimp only [List.length]; have := hw u; omega) l0 hl0 (by omega) (by omega) hadj.symm (fun ell h1 h2 => by obtain ⟨P, hPp, hPl⟩ := hpaths ell h1 h2; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩)
        have hck := hcrossCK 4 (by omega) (by omega) u v hadj l0 hl0 (by omega) hpaths
        have hwu := hw u; interval_cases h : w u <;> simp [h] at h1 ⊢
        · exact h1
        · exact h1
        · by_contra hgt; have hwv2 : w v = 2 := by omega
          rw [hwv2] at hck; simp [crossGhlmCKVal] at hck; omega
        · exact h1
        · exact h1
      exact hclose_K1 60271 3250 0 30250 72560 0 true [4,2,1,0,0] (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
        K1 N4 E4 u1 hK1_4 hK1_deg hK1_phi (fun v _ => by dsimp only [u1]; omega) (fun v hv => by dsimp only [u1]; have := hwe_le v (hK1_sub hv); omega)
        (fun v hv => by
          refine ⟨fun h0 => by dsimp only [u1,we]; have hE : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE, h0]; split_ifs <;> omega,
                  fun h1 => by dsimp only [u1,we]; have hE : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE, h1]; split_ifs <;> omega,
                  fun h2 => by dsimp only [u1,we]; have hE : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE, h2]; split_ifs <;> omega⟩)
        (fun v hv ⟨z, _, hvz, hwz⟩ => by
          have hvnotN : v ∉ N4 := fun hN => by obtain ⟨x, hxE, hxv⟩ := hN4_adj v hN; have hwx := (mem_filter.mp hxE).2; have := h2p4 x v z hxv hvz (fun h => by rw [h, hwz] at hwx; omega); omega
          refine ⟨fun h0 => by dsimp only [u1,we]; have hE : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE, hvnotN, h0],
                  fun h1 => by dsimp only [u1,we]; have hE : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE, hvnotN, h1]⟩)
        hN4_adj (fun x hx => (mem_filter.mp hx).2)
        (fun x hx => by simp; exact (hE4_deg3 x hx).trans (card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩))
        (fun T E' hT hTE => by simp; exact hN4_ext T E' hT hTE) hoj_K1
    · by_cases h20 : eC ≤ 20
      · -- Regime 3: 18 <= eC <= 20 (peel_w4d2_714,cn = 59217,ds4 = 3667,ds3 = 392,Wmax = 29216,B0 = 106824,B1 = 34104)
        let T0_r3 := if eC = 20 then 214 else 215
        obtain ⟨S, P4,hS4,hP4_12,hdisj_SP4,hStot, hSdeg⟩ := peel_w4d2_714 hRb hw T0_r3 (by dsimp only [T0_r3]; split_ifs <;> omega) (by dsimp only [T0_r3]; split_ifs <;> omega) hedge4 h2p4
        let E4 := S.filter fun v => w v = 4
        let E3 := S.filter fun v => w v = 3
        have hE4_sub : E4 ⊆ S := filter_subset _ _
        have hE3_sub : E3 ⊆ S := filter_subset _ _
        have hE4_deg3 : ∀ x ∈ E4,3 ≤ (S.filter (R.Adj x)).card := fun x hx => by have := hSdeg x (hE4_sub hx); have := (mem_filter.mp hx).2; omega
        have hE3_deg3 : ∀ x ∈ E3,3 ≤ (S.filter (R.Adj x)).card := fun x hx => by have := hSdeg x (hE3_sub hx); have := (mem_filter.mp hx).2; omega
        have hE4_noshare : ∀ x ∈ E4,∀ y ∈ E4,x ≠ y → Disjoint (S.filter (R.Adj x)) (S.filter (R.Adj y)) := fun x hx y hy hne =>
          Finset.disjoint_left.mpr fun z h1 h2 => by have := h2p4 x z y (mem_filter.mp h1).2 (mem_filter.mp h2).2.symm hne; have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega
        have hE3_noshare : ∀ x ∈ E3,∀ y ∈ E3,x ≠ y → Disjoint (S.filter (R.Adj x)) (S.filter (R.Adj y)) := fun x hx y hy hne =>
          Finset.disjoint_left.mpr fun z h1 h2 => by have := h2p4 x z y (mem_filter.mp h1).2 (mem_filter.mp h2).2.symm hne; have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega
        obtain ⟨N4,hN4_sub, hN4_card, hN4_adj, hN4_ext, hN4_sum⟩ := j1_cherry_gen_ext (w := w) S E4 hE4_sub 10000 3667 3 hE4_deg3 hE4_noshare (fun x hx => by have := (mem_filter.mp hx).2; omega)
        obtain ⟨N3,hN3_sub, hN3_card, hN3_adj, _, hN3_sum⟩ := j1_cherry_gen_ext (w := w) S E3 hE3_sub 10000 392 3 hE3_deg3 hE3_noshare (fun x hx => by have := (mem_filter.mp hx).2; omega)
        have hdisj_N4_N3 : Disjoint N4 N3 := Finset.disjoint_left.mpr fun v h4 h3 => by
          obtain ⟨x4,hx4,h4v⟩ := hN4_adj v h4; obtain ⟨x3,hx3,h3v⟩ := hN3_adj v h3
          have hw4 := (mem_filter.mp hx4).2; have hw3 := (mem_filter.mp hx3).2
          have := h2p4 x4 v x3 h4v h3v.symm (fun h => by rw [h, hw3] at hw4; omega); omega
        let we : Fin 19 ⊕ Fin 18 → ℕ := fun v =>
          (if v ∈ E4 then 10000 * w v - 3 * 3667 else if v ∈ E3 then 10000 * w v - 3 * 392 else 10000 * w v) +
          (if v ∈ N4 then 3667 else if v ∈ N3 then 392 else 0)
        have hwe_sum : ∑ v ∈ S, we v = 10000 * ∑ v ∈ S, w v := by
          let we4 : Fin 19 ⊕ Fin 18 → ℕ := fun v => (if v ∈ E4 then 10000 * w v - 3 * 3667 else 10000 * w v) + (if v ∈ N4 then 3667 else 0)
          let we3 : Fin 19 ⊕ Fin 18 → ℕ := fun v => (if v ∈ E3 then 10000 * w v - 3 * 392 else 10000 * w v) + (if v ∈ N3 then 392 else 0)
          have h4 := hN4_sum we4 (fun _ _ => rfl); have h3 := hN3_sum we3 (fun _ _ => rfl)
          have hpt : ∀ v ∈ S, we v + 10000 * w v = we4 v + we3 v := fun v hv => by
            dsimp only [we, we4,we3]
            by_cases hE4 : v ∈ E4
            · have hE3 : v ∉ E3 := fun h => by have := (mem_filter.mp hE4).2; have := (mem_filter.mp h).2; omega
              by_cases hN4 : v ∈ N4
              · have hN3 : v ∉ N3 := Finset.disjoint_left.mp hdisj_N4_N3 hN4
                simp [hE4,hE3,hN4,hN3]; try omega
              · simp [hE4,hE3,hN4]; split_ifs <;> omega
            · by_cases hE3 : v ∈ E3
              · by_cases hN4 : v ∈ N4
                · have hN3 : v ∉ N3 := Finset.disjoint_left.mp hdisj_N4_N3 hN4
                  simp [hE4,hE3,hN4,hN3]; try omega
                · simp [hE4,hE3,hN4]; split_ifs <;> omega
              · by_cases hN4 : v ∈ N4
                · have hN3 : v ∉ N3 := Finset.disjoint_left.mp hdisj_N4_N3 hN4
                  simp [hE4,hE3,hN4,hN3]; try omega
                · simp [hE4,hE3,hN4]; split_ifs <;> omega
          have htot : (∑ v ∈ S, we v) + 10000 * ∑ v ∈ S, w v = (∑ v ∈ S, we4 v) + ∑ v ∈ S, we3 v := by
            rw [Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
            exact sum_congr rfl hpt
          rw [h4,h3] at htot; omega
        have hwe_le : ∀ v ∈ S, we v ≤ (if eC = 20 then 28999 else 29216) := fun v hv => by
          dsimp only [we]; have hwv := hw v
          by_cases hE4 : v ∈ E4
          · have hnotN4 : v ∉ N4 := fun hN => by obtain ⟨x, hxE, hxv⟩ := hN4_adj v hN; have := hedge4 x v hxv; have := (mem_filter.mp hxE).2; have := (mem_filter.mp hE4).2; omega
            have hnotN3 : v ∉ N3 := fun hN => by obtain ⟨x, hxE, hxv⟩ := hN3_adj v hN; have := hedge4 x v hxv; have := (mem_filter.mp hxE).2; have := (mem_filter.mp hE4).2; omega
            simp [hE4,hnotN4,hnotN3,(mem_filter.mp hE4).2]; split_ifs <;> omega
          · by_cases hE3 : v ∈ E3
            · have hnotN4 : v ∉ N4 := fun hN => by obtain ⟨x, hxE, hxv⟩ := hN4_adj v hN; have := hedge4 x v hxv; have := (mem_filter.mp hxE).2; have := (mem_filter.mp hE3).2; omega
              have hw3 := (mem_filter.mp hE3).2
              by_cases h20eq : eC = 20
              · have hnotN3 : v ∉ N3 := fun hN => by
                  obtain ⟨x, hxE, hxv⟩ := hN3_adj v hN; have hwx := (mem_filter.mp hxE).2
                  have hck := (hedgeCK x v hxv).2; rw [hwx, hw3] at hck; simp [edgeCKVal] at hck; omega
                simp [hE4,hE3,hnotN4,hnotN3,hw3,h20eq]
              · simp [hE4,hE3,hnotN4,hw3,h20eq]; split_ifs <;> omega
            · have hw2 : w v ≤ 2 := by by_contra h; by_cases h3 : w v = 3; exact hE3 (mem_filter.mpr ⟨hv, h3⟩); exact hE4 (mem_filter.mpr ⟨hv, by omega⟩)
              simp [hE4,hE3]; split_ifs <;> omega
        let u1 : Fin 19 ⊕ Fin 18 → ℕ := fun v => 59217 - we v
        have hS37 : S.card + P4.card ≤ 37 := by
          have hc := (card_le_univ (S ∪ P4)).trans (by simp : (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).card ≤ 37)
          rwa [card_union_of_disjoint hdisj_SP4] at hc
        have hphiS : phi2 S u1 < 10000 * bipEdgesIn R S := by
          have hsum_u1 : (∑ v ∈ S, u1 v) + 10000 * ∑ v ∈ S, w v = 59217 * S.card := by
            rw [← hwe_sum, ← sum_add_distrib]
            calc ∑ v ∈ S, (u1 v + we v) = ∑ _v ∈ S, 59217 := sum_congr rfl fun v hv => by dsimp only [u1]; have := hwe_le v hv; split_ifs at this <;> omega
              _ = 59217 * S.card := by simp [mul_comm]
          have hmax_bounds := hmax_bounds_of_min S u1 (59217 - (if eC = 20 then 28999 else 29216)) (by omega) (by split_ifs <;> omega) (fun v hv => by dsimp only [u1]; have := hwe_le v hv; split_ifs at this ⊢ <;> omega)
          unfold phi2; dsimp only [T0_r3] at hStot; split_ifs at hStot hmax_bounds <;> omega
        obtain ⟨K1,hK1_sub, hK1_4,hK1c, hK1_2c, _, hK1_phi, hK1_deg'⟩ :=
          top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 30001) (by omega) (by omega) S (by omega) u1 (fun v hv => by dsimp only [u1]; have := hwe_le v hv; split_ifs at this <;> omega) hphiS
        have hK1_deg : ∀ v ∈ K1,4 ≤ (K1.filter (R.Adj v)).card := fun v hv => by have := hK1_deg' v hv; omega
        have hoj_K1 : ∀ u ∈ K1,∀ v ∈ K1,R.Adj u v → w v ≤ [4,2,1,0,0].getD (w u) 0 := fun u hu v hv hadj => by
          obtain ⟨l0,hl0,hl0_hi, hpaths⟩ := bip_ghlm_opp_paths hghlm hRb hRf hK1c hK1_2c (by omega) hK1_deg hK1_4 u hu v hv hadj
          have h1 : w v ≤ [4,2,2,0,0].getD (w u) 4 := by
            rcases hRb u v hadj with ⟨hul, hvr⟩ | ⟨hur, hvl⟩
            · exact opp_trade_of_table_lr hw hopp [4,2,2,0,0] o2 hul hvr (by dsimp only [List.length]; have := hw u; omega) l0 hl0 (by omega) (by omega) hadj hpaths
            · exact opp_trade_of_table_rl hw hopp [4,2,2,0,0] o2 hvl hur (by dsimp only [List.length]; have := hw u; omega) l0 hl0 (by omega) (by omega) hadj.symm (fun ell h1 h2 => by obtain ⟨P, hPp, hPl⟩ := hpaths ell h1 h2; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩)
          have hck := hcrossCK 4 (by omega) (by omega) u v hadj l0 hl0 (by omega) hpaths
          have hwu := hw u; interval_cases h : w u <;> simp [h] at h1 ⊢
          · exact h1
          · exact h1
          · by_contra hgt; have hwv2 : w v = 2 := by omega
            rw [hwv2] at hck; simp [crossGhlmCKVal] at hck; omega
          · exact h1
          · exact h1
        exact hclose_K1 59217 3667 392 29216 106824 34104 true [4,2,1,0,0] (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
          K1 N4 E4 u1 hK1_4 hK1_deg hK1_phi (fun v _ => by dsimp only [u1]; omega) (fun v hv => by dsimp only [u1]; have := hwe_le v (hK1_sub hv); split_ifs at this <;> omega)
          (fun v hv => by
            refine ⟨fun h0 => by dsimp only [u1,we]; have hE4 : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); have hE3 : v ∉ E3 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE4,hE3,h0]; split_ifs <;> omega,
                    fun h1 => by dsimp only [u1,we]; have hE4 : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); have hE3 : v ∉ E3 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE4,hE3,h1]; split_ifs <;> omega,
                    fun h2 => by dsimp only [u1,we]; have hE4 : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); have hE3 : v ∉ E3 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE4,hE3,h2]; split_ifs <;> omega⟩)
          (fun v hv ⟨z, _, hvz, hwz⟩ => by
            have hvnotN4 : v ∉ N4 := fun hN => by obtain ⟨x, hxE, hxv⟩ := hN4_adj v hN; have hwx := (mem_filter.mp hxE).2; have := h2p4 x v z hxv hvz (fun h => by rw [h, hwz] at hwx; omega); omega
            have hvnotN3 : v ∉ N3 := fun hN => by obtain ⟨x, hxE, hxv⟩ := hN3_adj v hN; have hwx := (mem_filter.mp hxE).2; have := h2p4 x v z hxv hvz (fun h => by rw [h, hwz] at hwx; omega); omega
            refine ⟨fun h0 => by dsimp only [u1,we]; have hE4 : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); have hE3 : v ∉ E3 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE4,hE3,hvnotN4,hvnotN3,h0],
                    fun h1 => by dsimp only [u1,we]; have hE4 : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); have hE3 : v ∉ E3 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE4,hE3,hvnotN4,hvnotN3,h1]⟩)
          hN4_adj (fun x hx => (mem_filter.mp hx).2)
          (fun x hx => by simp; exact (hE4_deg3 x hx).trans (card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩))
          (fun T E' hT hTE => by simp; exact hN4_ext T E' hT hTE) hoj_K1
      · -- Regime 4: 21 <= eC (T0 = 210,F14 p=5,cn = 58378,ds4 = 5815,ds3 = 544,Wmax = 28370,B0 = 69951,B1 = 0)
        obtain ⟨S, hS2,hStot, hSdeg⟩ := htp.2.1 19 18 4 5 210 (by omega) R hRb w hw (by omega) (by omega)
        have hS4 : 3 ≤ S.card := by
          by_contra hlt; have hS2' : S.card = 2 := by omega
          have heS : bipEdgesIn R S ≤ S.card * S.card := by
            unfold bipEdgesIn; rw [← card_product]
            exact card_le_card_of_injOn (fun p => (inl p.1,inr p.2))
              (fun p hp => by rw [Finset.mem_coe, mem_filter] at hp; rw [Finset.mem_coe, mem_product]; exact ⟨hp.2.1,hp.2.2.1⟩)
              (fun p1 _ p2 _ h => Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h)))
          have hsw : ∑ v ∈ S, w v ≤ 4 * S.card := (sum_le_sum fun v _ => hw v).trans (by simp [mul_comm])
          rw [hS2'] at heS hsw hStot; omega
        let E4 := S.filter fun v => w v = 4
        let E3 := S.filter fun v => w v = 3
        have hE4_sub : E4 ⊆ S := filter_subset _ _
        have hE3_sub : E3 ⊆ S := filter_subset _ _
        have hE4_deg2 : ∀ x ∈ E4,2 ≤ (S.filter (R.Adj x)).card := fun x hx => by have := hSdeg x (hE4_sub hx); have := (mem_filter.mp hx).2; omega
        have hE3_deg3 : ∀ x ∈ E3,3 ≤ (S.filter (R.Adj x)).card := fun x hx => by have := hSdeg x (hE3_sub hx); have := (mem_filter.mp hx).2; omega
        have hE4_noshare : ∀ x ∈ E4,∀ y ∈ E4,x ≠ y → Disjoint (S.filter (R.Adj x)) (S.filter (R.Adj y)) := fun x hx y hy hne =>
          Finset.disjoint_left.mpr fun z h1 h2 => by have := h2p4 x z y (mem_filter.mp h1).2 (mem_filter.mp h2).2.symm hne; have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega
        have hE3_noshare : ∀ x ∈ E3,∀ y ∈ E3,x ≠ y → Disjoint (S.filter (R.Adj x)) (S.filter (R.Adj y)) := fun x hx y hy hne =>
          Finset.disjoint_left.mpr fun z h1 h2 => by have := h2p4 x z y (mem_filter.mp h1).2 (mem_filter.mp h2).2.symm hne; have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega
        obtain ⟨N4,hN4_sub, hN4_card, hN4_adj, hN4_ext, hN4_sum⟩ := j1_cherry_gen_ext (w := w) S E4 hE4_sub 10000 5815 2 hE4_deg2 hE4_noshare (fun x hx => by have := (mem_filter.mp hx).2; omega)
        obtain ⟨N3,hN3_sub, hN3_card, hN3_adj, _, hN3_sum⟩ := j1_cherry_gen_ext (w := w) S E3 hE3_sub 10000 544 3 hE3_deg3 hE3_noshare (fun x hx => by have := (mem_filter.mp hx).2; omega)
        have hdisj_N4_N3 : Disjoint N4 N3 := Finset.disjoint_left.mpr fun v h4 h3 => by
          obtain ⟨x4,hx4,h4v⟩ := hN4_adj v h4; obtain ⟨x3,hx3,h3v⟩ := hN3_adj v h3
          have hw4 := (mem_filter.mp hx4).2; have hw3 := (mem_filter.mp hx3).2
          have := h2p4 x4 v x3 h4v h3v.symm (fun h => by rw [h, hw3] at hw4; omega); omega
        have hN4_w0 : ∀ y ∈ N4,w y = 0 := fun y hy => by
          obtain ⟨x, hxE, hxy⟩ := hN4_adj y hy; have hwx := (mem_filter.mp hxE).2
          have hck := (hedgeCK x y hxy).2; have hwy := hw y
          interval_cases w y <;> first | omega | (rw [hwx] at hck; simp [edgeCKVal] at hck; omega)
        have hN3_w1 : ∀ y ∈ N3,w y ≤ 1 := fun y hy => by
          obtain ⟨x, hxE, hxy⟩ := hN3_adj y hy; have hwx := (mem_filter.mp hxE).2
          have hck := (hedgeCK x y hxy).2; have hwy := hw y
          interval_cases w y <;> first | omega | (rw [hwx] at hck; simp [edgeCKVal] at hck; omega)
        let we : Fin 19 ⊕ Fin 18 → ℕ := fun v =>
          (if v ∈ E4 then 10000 * w v - 2 * 5815 else if v ∈ E3 then 10000 * w v - 3 * 544 else 10000 * w v) +
          (if v ∈ N4 then 5815 else if v ∈ N3 then 544 else 0)
        have hwe_sum : ∑ v ∈ S, we v = 10000 * ∑ v ∈ S, w v := by
          let we4 : Fin 19 ⊕ Fin 18 → ℕ := fun v => (if v ∈ E4 then 10000 * w v - 2 * 5815 else 10000 * w v) + (if v ∈ N4 then 5815 else 0)
          let we3 : Fin 19 ⊕ Fin 18 → ℕ := fun v => (if v ∈ E3 then 10000 * w v - 3 * 544 else 10000 * w v) + (if v ∈ N3 then 544 else 0)
          have h4 := hN4_sum we4 (fun _ _ => rfl); have h3 := hN3_sum we3 (fun _ _ => rfl)
          have hpt : ∀ v ∈ S, we v + 10000 * w v = we4 v + we3 v := fun v hv => by
            dsimp only [we, we4,we3]
            by_cases hE4 : v ∈ E4
            · have hE3 : v ∉ E3 := fun h => by have := (mem_filter.mp hE4).2; have := (mem_filter.mp h).2; omega
              by_cases hN4 : v ∈ N4
              · have hN3 : v ∉ N3 := Finset.disjoint_left.mp hdisj_N4_N3 hN4; simp [hE4,hE3,hN4,hN3]; try omega
              · simp [hE4,hE3,hN4]; split_ifs <;> omega
            · by_cases hE3 : v ∈ E3
              · by_cases hN4 : v ∈ N4
                · have hN3 : v ∉ N3 := Finset.disjoint_left.mp hdisj_N4_N3 hN4; simp [hE4,hE3,hN4,hN3]; try omega
                · simp [hE4,hE3,hN4]; split_ifs <;> omega
              · by_cases hN4 : v ∈ N4
                · have hN3 : v ∉ N3 := Finset.disjoint_left.mp hdisj_N4_N3 hN4; simp [hE4,hE3,hN4,hN3]; try omega
                · simp [hE4,hE3,hN4]; split_ifs <;> omega
          have htot : (∑ v ∈ S, we v) + 10000 * ∑ v ∈ S, w v = (∑ v ∈ S, we4 v) + ∑ v ∈ S, we3 v := by
            rw [Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
            exact sum_congr rfl hpt
          rw [h4,h3] at htot; omega
        have hwe_le : ∀ v ∈ S, we v ≤ 28370 := fun v hv => by
          dsimp only [we]; have hwv := hw v
          by_cases hE4 : v ∈ E4
          · have hnotN4 : v ∉ N4 := fun hN => by have := hN4_w0 v hN; have := (mem_filter.mp hE4).2; omega
            have hnotN3 : v ∉ N3 := fun hN => by have := hN3_w1 v hN; have := (mem_filter.mp hE4).2; omega
            simp [hE4,hnotN4,hnotN3,(mem_filter.mp hE4).2]
          · by_cases hE3 : v ∈ E3
            · have hnotN4 : v ∉ N4 := fun hN => by have := hN4_w0 v hN; have := (mem_filter.mp hE3).2; omega
              have hnotN3 : v ∉ N3 := fun hN => by have := hN3_w1 v hN; have := (mem_filter.mp hE3).2; omega
              simp [hE4,hE3,hnotN4,hnotN3,(mem_filter.mp hE3).2]
            · have hw2 : w v ≤ 2 := by by_contra h; by_cases h3 : w v = 3; exact hE3 (mem_filter.mpr ⟨hv, h3⟩); exact hE4 (mem_filter.mpr ⟨hv, by omega⟩)
              by_cases hN4 : v ∈ N4
              · have := hN4_w0 v hN4; simp [hE4,hE3,hN4,this]
              · by_cases hN3 : v ∈ N3
                · have := hN3_w1 v hN3; simp [hE4,hE3,hN4,hN3]; omega
                · simp [hE4,hE3,hN4,hN3]; omega
        let u1 : Fin 19 ⊕ Fin 18 → ℕ := fun v => 58378 - we v
        have hS37 : S.card ≤ 37 := (card_le_univ _).trans (by simp)
        have hphiS : phi2 S u1 < 10000 * bipEdgesIn R S := by
          have hsum_u1 : (∑ v ∈ S, u1 v) + 10000 * ∑ v ∈ S, w v = 58378 * S.card := by
            rw [← hwe_sum, ← sum_add_distrib]
            calc ∑ v ∈ S, (u1 v + we v) = ∑ _v ∈ S, 58378 := sum_congr rfl fun v hv => by dsimp only [u1]; have := hwe_le v hv; omega
              _ = 58378 * S.card := by simp [mul_comm]
          have hmax_bounds := hmax_bounds_of_min S u1 30008 (by omega) (by omega) (fun v hv => by dsimp only [u1]; have := hwe_le v hv; omega)
          unfold phi2; omega
        obtain ⟨K1,hK1_sub, hK1_4,hK1c, hK1_2c, _, hK1_phi, hK1_deg'⟩ :=
          top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 30008) (by omega) (by omega) S (by omega) u1 (fun v hv => by dsimp only [u1]; have := hwe_le v hv; omega) hphiS
        have hK1_deg : ∀ v ∈ K1,4 ≤ (K1.filter (R.Adj v)).card := fun v hv => by have := hK1_deg' v hv; omega
        have hoj_K1 : ∀ u ∈ K1,∀ v ∈ K1,R.Adj u v → w v ≤ [4,1,0,0,0].getD (w u) 0 := fun u hu v hv hadj => by
          obtain ⟨l0,hl0,hl0_hi, hpaths⟩ := bip_ghlm_opp_paths hghlm hRb hRf hK1c hK1_2c (by omega) hK1_deg hK1_4 u hu v hv hadj
          have h1 : w v ≤ [4,2,2,0,0].getD (w u) 4 := by
            rcases hRb u v hadj with ⟨hul, hvr⟩ | ⟨hur, hvl⟩
            · exact opp_trade_of_table_lr hw hopp [4,2,2,0,0] o2 hul hvr (by dsimp only [List.length]; have := hw u; omega) l0 hl0 (by omega) (by omega) hadj hpaths
            · exact opp_trade_of_table_rl hw hopp [4,2,2,0,0] o2 hvl hur (by dsimp only [List.length]; have := hw u; omega) l0 hl0 (by omega) (by omega) hadj.symm (fun ell h1 h2 => by obtain ⟨P, hPp, hPl⟩ := hpaths ell h1 h2; exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩)
          have hck := hcrossCK 4 (by omega) (by omega) u v hadj l0 hl0 (by omega) hpaths
          have hwu := hw u; interval_cases h : w u <;> simp [h] at h1 ⊢
          · exact h1
          · by_contra hgt; have hwv2 : w v = 2 := by omega
            rw [hwv2] at hck; simp [crossGhlmCKVal] at hck; omega
          · by_contra hgt
            rcases (by omega : w v = 1 ∨ w v = 2) with hwv | hwv <;> (rw [hwv] at hck; simp [crossGhlmCKVal] at hck; omega)
          · exact h1
          · exact h1
        exact hclose_K1 58378 5815 544 28370 69951 0 true [4,1,0,0,0] (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
          K1 N4 E4 u1 hK1_4 hK1_deg hK1_phi (fun v _ => by dsimp only [u1]; omega) (fun v hv => by dsimp only [u1]; have := hwe_le v (hK1_sub hv); omega)
          (fun v hv => by
            refine ⟨fun h0 => by dsimp only [u1,we]; have hE4 : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); have hE3 : v ∉ E3 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE4,hE3,h0]; split_ifs <;> omega,
                    fun h1 => by dsimp only [u1,we]; have hE4 : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); have hE3 : v ∉ E3 := (fun h => by have := (mem_filter.mp h).2; omega); have hN4 : v ∉ N4 := (fun h => by have := hN4_w0 v h; omega); simp [hE4,hE3,hN4,h1]; split_ifs <;> omega,
                    fun h2 => by dsimp only [u1,we]; have hE4 : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); have hE3 : v ∉ E3 := (fun h => by have := (mem_filter.mp h).2; omega); have hN4 : v ∉ N4 := (fun h => by have := hN4_w0 v h; omega); have hN3 : v ∉ N3 := (fun h => by have := hN3_w1 v h; omega); simp [hE4,hE3,hN4,hN3,h2]⟩)
          (fun v hv ⟨z, _, hvz, hwz⟩ => by
            have hvnotN4 : v ∉ N4 := fun hN => by obtain ⟨x, hxE, hxv⟩ := hN4_adj v hN; have hwx := (mem_filter.mp hxE).2; have := h2p4 x v z hxv hvz (fun h => by rw [h, hwz] at hwx; omega); omega
            have hvnotN3 : v ∉ N3 := fun hN => by obtain ⟨x, hxE, hxv⟩ := hN3_adj v hN; have hwx := (mem_filter.mp hxE).2; have := h2p4 x v z hxv hvz (fun h => by rw [h, hwz] at hwx; omega); omega
            refine ⟨fun h0 => by dsimp only [u1,we]; have hE4 : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); have hE3 : v ∉ E3 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE4,hE3,hvnotN4,hvnotN3,h0],
                    fun h1 => by dsimp only [u1,we]; have hE4 : v ∉ E4 := (fun h => by have := (mem_filter.mp h).2; omega); have hE3 : v ∉ E3 := (fun h => by have := (mem_filter.mp h).2; omega); simp [hE4,hE3,hvnotN4,hvnotN3,h1]⟩)
          hN4_adj (fun x hx => (mem_filter.mp hx).2)
          (fun x hx => by simp; exact (hE4_deg2 x hx).trans (card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩))
          (fun T E' hT hTE => by simp; exact hN4_ext T E' hT hTE) hoj_K1


end Erdos556EvenH4R1H3R1H4Split

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 :=
  Erdos556EvenH4R1H3R1H4Split.close_box_7_1_4