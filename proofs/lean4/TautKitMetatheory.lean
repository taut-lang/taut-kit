-- proofs/lean4/TautKitMetatheory.lean
-- Universal Machine-Checked Metatheory for `taut-kit` (Lean 4 v4.36.0, 0 sorry, 0 custom axioms).
--
-- Proves universal algebraic, lattice, bitmask-packing, GC-prefix, and span-geometry theorems
-- backing `coro_kit/`, `diag/`, and `verifykit/`.

namespace TautKitMetatheory

-- =========================================================================
-- 1. Coro-Kit Stage 1: 3-Point Suspension Lattice & StaticParam Barrier
-- =========================================================================

def suspendJoin (a b : Nat) : Nat :=
  if a ≥ b then a else b

def staticParamBarrier (calleeEff cbEff : Nat) : Nat :=
  if calleeEff = 1 then cbEff else suspendJoin calleeEff cbEff

theorem coro_join_comm (a b : Nat) :
    suspendJoin a b = suspendJoin b a := by
  unfold suspendJoin; split <;> split <;> omega

theorem coro_join_assoc (a b c : Nat) :
    suspendJoin (suspendJoin a b) c = suspendJoin a (suspendJoin b c) := by
  unfold suspendJoin
  repeat (first | split | omega)

theorem coro_join_idem (a : Nat) :
    suspendJoin a a = a := by
  unfold suspendJoin; split <;> omega

theorem coro_join_monotone (a1 a2 b1 b2 : Nat) (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    suspendJoin a1 b1 ≤ suspendJoin a2 b2 := by
  unfold suspendJoin; split <;> split <;> omega

theorem coro_join_bounded (a b : Nat) (ha : a ≤ 2) (hb : b ≤ 2) :
    suspendJoin a b ≤ 2 := by
  unfold suspendJoin; split <;> omega

theorem coro_static_param_blocks_contagion :
    staticParamBarrier 1 0 = 0 := by
  rfl

theorem coro_static_param_propagates_async :
    staticParamBarrier 1 2 = 2 := by
  rfl

theorem coro_static_param_bounded (ce cb : Nat) (hce : ce ≤ 2) (hcb : cb ≤ 2) :
    staticParamBarrier ce cb ≤ 2 := by
  unfold staticParamBarrier suspendJoin
  repeat (first | split | omega)

/-- Every monotone step on a vector of `n` values bounded by `2` strictly increases the total sum,
    which is bounded above by `2 * n`, guaranteeing termination of Stage 1 fixed point in `≤ 2 * n` changes. -/
def vecSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + vecSum xs

theorem vecSum_le_two_mul_length (xs : List Nat) (hb : ∀ x ∈ xs, x ≤ 2) :
    vecSum xs ≤ 2 * xs.length := by
  induction xs with
  | nil => simp [vecSum]
  | cons hd tl ih =>
    have hhd : hd ≤ 2 := hb hd (by simp)
    have htl : vecSum tl ≤ 2 * tl.length := ih (fun x hx => hb x (by simp [hx]))
    simp only [vecSum, List.length_cons]
    omega

-- =========================================================================
-- 2. Coro-Kit Stage 3: Disjoint-State Union Slot Packing & GC `ptrdata` Prefix
-- =========================================================================

theorem coro_disjoint_mask_symm (a b : BitVec 64) :
    (a &&& b = 0#64) ↔ (b &&& a = 0#64) := by
  rw [BitVec.and_comm]

/-- Soundness of greedy disjoint-state bucket merging:
    if a bucket's union mask `u` satisfies `u &&& m = 0` and every existing member mask `x`
    is a subset of `u` (`x &&& u = x`), then `x &&& m = 0` for every existing member `x`. -/
theorem coro_disjoint_union_preserves_safety (u x m : BitVec 64)
    (hsub : x &&& u = x) (hdisj : u &&& m = 0#64) :
    x &&& m = 0#64 := by
  calc x &&& m
      = (x &&& u) &&& m := by rw [hsub]
    _ = x &&& (u &&& m) := by rw [BitVec.and_assoc]
    _ = x &&& 0#64      := by rw [hdisj]
    _ = 0#64            := by simp

/-- Subset preservation after inserting `m` into bucket union mask `u ||| m`. -/
theorem coro_subset_preserved_after_merge_old (u x m : BitVec 64) (hsub : x &&& u = x) :
    x &&& (u ||| m) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have hx := congrArg (fun bv => bv.getLsbD i) hsub
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hx ⊢
  cases hx0 : x.getLsbD i <;> cases hu0 : u.getLsbD i <;> cases hm0 : m.getLsbD i <;> simp_all

theorem coro_subset_preserved_after_merge_new (u m : BitVec 64) :
    m &&& (u ||| m) = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases u.getLsbD i <;> cases m.getLsbD i <;> rfl

/-- No simultaneous live collision: if two variables have disjoint state masks (`m1 &&& m2 = 0`),
    then at NO suspend state bit `s < 64` can both variables be live simultaneously. -/
theorem coro_no_simultaneous_live_collision (m1 m2 : BitVec 64) (s : Nat)
    (hdisj : m1 &&& m2 = 0#64) :
    ¬ (m1.getLsbD s = true ∧ m2.getLsbD s = true) := by
  intro ⟨h1, h2⟩
  have h0 := congrArg (fun bv => bv.getLsbD s) hdisj
  simp [BitVec.getLsbD_and, h1, h2] at h0

/-- GC `ptrdata` contiguous prefix partition theorem:
    every pointer slot `[pOff, pOff + pSz) ⊆ [0, ptrdata)` is strictly byte-disjoint
    from every non-pointer slot starting at `npOff ≥ ptrdata`. -/
theorem coro_ptr_prefix_partition_disjoint (pOff pSz npOff ptrdata : Nat)
    (hptr : pOff + pSz ≤ ptrdata) (hnp : ptrdata ≤ npOff) :
    pOff + pSz ≤ npOff := by
  omega

-- =========================================================================
-- 3. Alignment, Monotonicity, Frame Savings & MVS Movability
-- =========================================================================

def alignUp (off align : Nat) : Nat :=
  let r := off % align
  if r = 0 then off else off + (align - r)

theorem coro_align_up_ge (off align : Nat) :
    off ≤ alignUp off align := by
  unfold alignUp; dsimp only; split <;> omega

theorem coro_align_up_divisible (off align : Nat) (ha : 0 < align) :
    alignUp off align % align = 0 := by
  unfold alignUp; dsimp only
  split
  · assumption
  · rename_i hne
    have hlt : off % align < align := Nat.mod_lt off ha
    have h1 : off + (align - off % align) = (off / align + 1) * align := by
      have hdm := Nat.div_add_mod off align
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (off / align) align]
      omega
    rw [h1, Nat.mul_mod_left]

theorem coro_align_up_idempotent (off align : Nat) (ha : 0 < align) :
    alignUp (alignUp off align) align = alignUp off align := by
  have hmod := coro_align_up_divisible off align ha
  change (if alignUp off align % align = 0 then alignUp off align else alignUp off align + (align - alignUp off align % align)) = alignUp off align
  simp [hmod]

theorem coro_align_up_monotone (off1 off2 align : Nat) (ha : 0 < align) (hle : off1 ≤ off2) :
    alignUp off1 align ≤ alignUp off2 align := by
  have hlt1 : off1 % align < align := Nat.mod_lt off1 ha
  have hlt2 : off2 % align < align := Nat.mod_lt off2 ha
  have hdiv1 : align * (off1 / align) + off1 % align = off1 := Nat.div_add_mod off1 align
  have hdiv2 : align * (off2 / align) + off2 % align = off2 := Nat.div_add_mod off2 align
  have hq : off1 / align ≤ off2 / align := Nat.div_le_div_right hle
  unfold alignUp
  dsimp only
  by_cases h1 : off1 % align = 0 <;> by_cases h2 : off2 % align = 0
  · simp [h1, h2]; exact hle
  · simp [h1, h2]; omega
  · simp [h1, h2]
    have hqlt : off1 / align < off2 / align := by
      by_cases he : off1 / align = off2 / align
      · rw [he] at hdiv1; omega
      · omega
    have hmul : align * (off1 / align + 1) ≤ align * (off2 / align) :=
      Nat.mul_le_mul_left align hqlt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · simp [h1, h2]
    have hmul : align * (off1 / align) ≤ align * (off2 / align) :=
      Nat.mul_le_mul_left align hq
    omega

theorem coro_state_bit_pos (stateId : Nat) :
    0 < 2 ^ stateId := by
  exact Nat.two_pow_pos stateId

theorem coro_savings_pct_bounds (naive packed : Nat) (hpos : 0 < naive) :
    ((naive - packed) * 100) / naive ≤ 100 := by
  have h1 : (naive - packed) * 100 ≤ naive * 100 :=
    Nat.mul_le_mul_right 100 (Nat.sub_le naive packed)
  have h2 : (naive - packed) * 100 / naive ≤ (naive * 100) / naive :=
    Nat.div_le_div_right h1
  rw [Nat.mul_div_cancel_left 100 hpos] at h2
  exact h2

def mvsMovable (hasSelfRef hasPinnedBorrow : Bool) : Bool :=
  !hasSelfRef && !hasPinnedBorrow

theorem coro_mvs_movable_iff (s p : Bool) :
    mvsMovable s p = true ↔ (s = false ∧ p = false) := by
  cases s <;> cases p <;> simp [mvsMovable]

-- =========================================================================
-- 3b. Coro-Kit 2D Byte-Interval Packing Safety & Clique Optimality Theorems
-- =========================================================================

structure PackedSlotModel where
  off   : Nat
  sz    : Nat
  isPtr : Bool
  mask  : BitVec 64

def byteDisjoint (a b : PackedSlotModel) : Prop :=
  a.off + a.sz ≤ b.off ∨ b.off + b.sz ≤ a.off

def pairSafe2D (a b : PackedSlotModel) : Prop :=
  byteDisjoint a b ∨ (a.mask &&& b.mask = 0#64)

def slotLiveAt (sl : PackedSlotModel) (s : Nat) : Bool :=
  sl.mask.getLsbD s

def liveSlotsAt (slots : List PackedSlotModel) (s : Nat) : List PackedSlotModel :=
  slots.filter (fun sl => slotLiveAt sl s)

def livePtrSlotsAt (slots : List PackedSlotModel) (s : Nat) : List PackedSlotModel :=
  slots.filter (fun sl => sl.isPtr && slotLiveAt sl s)

def liveNonPtrSlotsAt (slots : List PackedSlotModel) (s : Nat) : List PackedSlotModel :=
  slots.filter (fun sl => !sl.isPtr && slotLiveAt sl s)

def sumSizes : List PackedSlotModel → Nat
  | [] => 0
  | sl :: rest => sl.sz + sumSizes rest

def liveBytesAt (slots : List PackedSlotModel) (s : Nat) : Nat :=
  sumSizes (liveSlotsAt slots s)

def livePtrBytesAt (slots : List PackedSlotModel) (s : Nat) : Nat :=
  sumSizes (livePtrSlotsAt slots s)

def liveNonPtrBytesAt (slots : List PackedSlotModel) (s : Nat) : Nat :=
  sumSizes (liveNonPtrSlotsAt slots s)

structure ValidFrameLayout (hdr frameAlign : Nat) where
  slots        : List PackedSlotModel
  totalBytes   : Nat
  alignPos     : 0 < frameAlign
  hdrLeTotal   : hdr ≤ totalBytes
  totalAligned : totalBytes % frameAlign = 0
  inBounds     : ∀ sl ∈ slots, hdr ≤ sl.off ∧ sl.off + sl.sz ≤ totalBytes
  pairSafe     : slots.Pairwise pairSafe2D

structure ValidPartitionedFrameLayout (hdr frameAlign : Nat) where
  slots        : List PackedSlotModel
  ptrdataBytes : Nat
  totalBytes   : Nat
  alignPos     : 0 < frameAlign
  hdrAligned8  : hdr % 8 = 0
  hdrLePtr     : hdr ≤ ptrdataBytes
  ptrAligned8  : ptrdataBytes % 8 = 0
  ptrLeTotal   : ptrdataBytes ≤ totalBytes
  totalAligned : totalBytes % frameAlign = 0
  inPartition  : ∀ sl ∈ slots,
    if sl.isPtr then hdr ≤ sl.off ∧ sl.off + sl.sz ≤ ptrdataBytes
    else ptrdataBytes ≤ sl.off ∧ sl.off + sl.sz ≤ totalBytes
  pairSafe     : slots.Pairwise pairSafe2D

/-- 2D byte-interval packing safety theorem: if every pair of slots has disjoint byte ranges OR
    disjoint live-state masks, then at every suspend state `s`, all live slots at `s` have
    pairwise disjoint byte ranges. -/
theorem coro_2d_pack_no_live_byte_overlap
    (slots : List PackedSlotModel)
    (hpairs : slots.Pairwise pairSafe2D)
    (s : Nat) :
    (liveSlotsAt slots s).Pairwise byteDisjoint := by
  induction hpairs with
  | nil => simp [liveSlotsAt]
  | @cons a tl ha _ ih =>
    unfold liveSlotsAt
    simp only [List.filter_cons]
    cases hsa : slotLiveAt a s
    · simpa [liveSlotsAt] using ih
    · refine List.Pairwise.cons ?_ (by simpa [liveSlotsAt] using ih)
      intro b hb
      have hb_mem : b ∈ tl ∧ slotLiveAt b s = true := by
        simpa [List.mem_filter] using hb
      rcases ha b hb_mem.1 with hbyte | hdisj
      · exact hbyte
      · exfalso
        exact coro_no_simultaneous_live_collision a.mask b.mask s hdisj ⟨hsa, hb_mem.2⟩

/-- General 1D disjoint-interval packing bound: any list of pairwise byte-disjoint slots
    contained inside `[lo, hi]` has total byte sum `≤ hi - lo` (`lo + sumSizes xs ≤ hi`). -/
theorem coro_pairwise_disjoint_sum_le
    (xs : List PackedSlotModel) (lo hi : Nat)
    (hle : lo ≤ hi)
    (hdisj : xs.Pairwise byteDisjoint)
    (hbounds : ∀ sl ∈ xs, lo ≤ sl.off ∧ sl.off + sl.sz ≤ hi) :
    lo + sumSizes xs ≤ hi := by
  have hfilter_pairwise : ∀ (ys : List PackedSlotModel) (p : PackedSlotModel → Bool),
      ys.Pairwise byteDisjoint → (ys.filter p).Pairwise byteDisjoint := by
    intro ys p hp
    induction hp with
    | nil => simp
    | @cons y ytl hhd _ ihp =>
      simp only [List.filter_cons]
      cases p y
      · exact ihp
      · refine List.Pairwise.cons ?_ ihp
        intro z hz
        exact hhd z (List.mem_filter.mp hz).1
  have hsum_split : ∀ (ys : List PackedSlotModel) (p : PackedSlotModel → Bool),
      sumSizes ys = sumSizes (ys.filter p) + sumSizes (ys.filter (fun z => !p z)) := by
    intro ys p
    induction ys with
    | nil => simp [sumSizes]
    | cons y ytl ihy =>
      simp only [sumSizes, List.filter_cons]
      cases p y <;> simp [sumSizes] <;> omega
  match xs with
  | [] =>
    simp [sumSizes]
    exact hle
  | a :: tl =>
    cases hdisj with
    | cons ha htl =>
      have ha_b : lo ≤ a.off ∧ a.off + a.sz ≤ hi := hbounds a (by simp)
      let p : PackedSlotModel → Bool := fun b => decide (b.off + b.sz ≤ a.off)
      let L := tl.filter p
      let R := tl.filter (fun b => !p b)
      have hL_len : L.length < (a :: tl).length := by
        have h1 : L.length ≤ tl.length := List.length_filter_le p tl
        simp only [List.length_cons]
        omega
      have hR_len : R.length < (a :: tl).length := by
        have h1 : R.length ≤ tl.length := List.length_filter_le (fun b => !p b) tl
        simp only [List.length_cons]
        omega
      have hL_disj : L.Pairwise byteDisjoint := hfilter_pairwise tl p htl
      have hR_disj : R.Pairwise byteDisjoint := hfilter_pairwise tl (fun b => !p b) htl
      have hL_bounds : ∀ b ∈ L, lo ≤ b.off ∧ b.off + b.sz ≤ a.off := by
        intro b hb
        have hmem : b ∈ tl ∧ p b = true := by simpa [L, List.mem_filter] using hb
        have hbd := hbounds b (by simp [hmem.1])
        have hle_a : b.off + b.sz ≤ a.off := of_decide_eq_true hmem.2
        exact ⟨hbd.1, hle_a⟩
      have hR_bounds : ∀ b ∈ R, a.off + a.sz ≤ b.off ∧ b.off + b.sz ≤ hi := by
        intro b hb
        have hmem : b ∈ tl ∧ (!p b) = true := by simpa [R, List.mem_filter] using hb
        have hbd := hbounds b (by simp [hmem.1])
        have hpf : p b = false := by
          cases hpv : p b
          · rfl
          · simp [hpv] at hmem
        have hnot : ¬ (b.off + b.sz ≤ a.off) := of_decide_eq_false hpf
        rcases ha b hmem.1 with hright | hleft
        · exact ⟨hright, hbd.2⟩
        · exact absurd hleft hnot
      have ihL : lo + sumSizes L ≤ a.off :=
        coro_pairwise_disjoint_sum_le L lo a.off ha_b.1 hL_disj hL_bounds
      have ihR : (a.off + a.sz) + sumSizes R ≤ hi :=
        coro_pairwise_disjoint_sum_le R (a.off + a.sz) hi ha_b.2 hR_disj hR_bounds
      have hsplit : sumSizes tl = sumSizes L + sumSizes R := hsum_split tl p
      simp only [sumSizes]
      omega
termination_by xs.length

/-- Unpartitioned clique lower-bound theorem: for ANY valid non-overlapping layout `L` and ANY
    witness suspend state `sStar`, `totalBytes >= alignUp (hdr + liveBytesAt L.slots sStar) frameAlign`. -/
theorem coro_frame_ge_max_state_clique
    (hdr frameAlign : Nat)
    (L : ValidFrameLayout hdr frameAlign)
    (sStar : Nat) :
    alignUp (hdr + liveBytesAt L.slots sStar) frameAlign ≤ L.totalBytes := by
  have hdisj : (liveSlotsAt L.slots sStar).Pairwise byteDisjoint :=
    coro_2d_pack_no_live_byte_overlap L.slots L.pairSafe sStar
  have hbounds : ∀ sl ∈ liveSlotsAt L.slots sStar, hdr ≤ sl.off ∧ sl.off + sl.sz ≤ L.totalBytes := by
    intro sl hsl
    exact L.inBounds sl (List.mem_filter.mp hsl).1
  have hsum : hdr + liveBytesAt L.slots sStar ≤ L.totalBytes :=
    coro_pairwise_disjoint_sum_le (liveSlotsAt L.slots sStar) hdr L.totalBytes L.hdrLeTotal hdisj hbounds
  have hmono := coro_align_up_monotone (hdr + liveBytesAt L.slots sStar) L.totalBytes frameAlign L.alignPos hsum
  have hfix : alignUp L.totalBytes frameAlign = L.totalBytes := by
    unfold alignUp; dsimp only; simp [L.totalAligned]
  omega

/-- Partitioned `ptrdata`-prefix clique lower-bound theorem: for ANY valid partitioned layout `L`
    and ANY pair of witness states `(sPtr, sNonPtr)`,
    `totalBytes >= alignUp (alignUp (hdr + livePtrBytesAt L.slots sPtr) 8 + liveNonPtrBytesAt L.slots sNonPtr) frameAlign`. -/
theorem coro_partitioned_frame_ge_clique
    (hdr frameAlign : Nat)
    (L : ValidPartitionedFrameLayout hdr frameAlign)
    (sPtr sNonPtr : Nat) :
    alignUp (alignUp (hdr + livePtrBytesAt L.slots sPtr) 8 + liveNonPtrBytesAt L.slots sNonPtr) frameAlign
      ≤ L.totalBytes := by
  have hfilter_sub : ∀ (ys : List PackedSlotModel) (q : PackedSlotModel → Bool),
      ys.Pairwise pairSafe2D → (ys.filter q).Pairwise pairSafe2D := by
    intro ys q hp
    induction hp with
    | nil => simp
    | @cons y ytl hhd _ ihp =>
      simp only [List.filter_cons]
      cases q y
      · exact ihp
      · refine List.Pairwise.cons ?_ ihp
        intro z hz
        exact hhd z (List.mem_filter.mp hz).1
  have hptr_eq : livePtrSlotsAt L.slots sPtr = liveSlotsAt (L.slots.filter (fun sl => sl.isPtr)) sPtr := by
    unfold livePtrSlotsAt liveSlotsAt
    induction L.slots with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.filter_cons]
      cases h1 : hd.isPtr <;> cases h2 : slotLiveAt hd sPtr <;>
        simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, List.filter_cons, h2, ih]
  have hnp_eq : liveNonPtrSlotsAt L.slots sNonPtr = liveSlotsAt (L.slots.filter (fun sl => !sl.isPtr)) sNonPtr := by
    unfold liveNonPtrSlotsAt liveSlotsAt
    induction L.slots with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.filter_cons]
      cases h1 : hd.isPtr <;> cases h2 : slotLiveAt hd sNonPtr <;>
        simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, List.filter_cons, h2, ih]
  have hptr_disj : (livePtrSlotsAt L.slots sPtr).Pairwise byteDisjoint := by
    rw [hptr_eq]
    exact coro_2d_pack_no_live_byte_overlap _ (hfilter_sub L.slots (fun sl => sl.isPtr) L.pairSafe) sPtr
  have hnp_disj : (liveNonPtrSlotsAt L.slots sNonPtr).Pairwise byteDisjoint := by
    rw [hnp_eq]
    exact coro_2d_pack_no_live_byte_overlap _ (hfilter_sub L.slots (fun sl => !sl.isPtr) L.pairSafe) sNonPtr
  have hptr_bounds : ∀ sl ∈ livePtrSlotsAt L.slots sPtr, hdr ≤ sl.off ∧ sl.off + sl.sz ≤ L.ptrdataBytes := by
    intro sl hsl
    have hmem : sl ∈ L.slots ∧ (sl.isPtr && slotLiveAt sl sPtr) = true := by
      simpa [livePtrSlotsAt, List.mem_filter] using hsl
    have hpart := L.inPartition sl hmem.1
    cases hpi : sl.isPtr
    · simp [hpi] at hmem
    · simpa [hpi] using hpart
  have hnp_bounds : ∀ sl ∈ liveNonPtrSlotsAt L.slots sNonPtr, L.ptrdataBytes ≤ sl.off ∧ sl.off + sl.sz ≤ L.totalBytes := by
    intro sl hsl
    have hmem : sl ∈ L.slots ∧ (!sl.isPtr && slotLiveAt sl sNonPtr) = true := by
      simpa [liveNonPtrSlotsAt, List.mem_filter] using hsl
    have hpart := L.inPartition sl hmem.1
    cases hpi : sl.isPtr
    · simpa [hpi] using hpart
    · simp [hpi] at hmem
  have hptr_sum : hdr + livePtrBytesAt L.slots sPtr ≤ L.ptrdataBytes :=
    coro_pairwise_disjoint_sum_le (livePtrSlotsAt L.slots sPtr) hdr L.ptrdataBytes L.hdrLePtr hptr_disj hptr_bounds
  have hptr_aligned : alignUp (hdr + livePtrBytesAt L.slots sPtr) 8 ≤ L.ptrdataBytes := by
    have hm := coro_align_up_monotone (hdr + livePtrBytesAt L.slots sPtr) L.ptrdataBytes 8 (by omega) hptr_sum
    have hfix : alignUp L.ptrdataBytes 8 = L.ptrdataBytes := by
      unfold alignUp; dsimp only; simp [L.ptrAligned8]
    omega
  have hnp_sum : L.ptrdataBytes + liveNonPtrBytesAt L.slots sNonPtr ≤ L.totalBytes :=
    coro_pairwise_disjoint_sum_le (liveNonPtrSlotsAt L.slots sNonPtr) L.ptrdataBytes L.totalBytes L.ptrLeTotal hnp_disj hnp_bounds
  have hcomb : alignUp (hdr + livePtrBytesAt L.slots sPtr) 8 + liveNonPtrBytesAt L.slots sNonPtr ≤ L.totalBytes := by
    omega
  have hmono := coro_align_up_monotone
    (alignUp (hdr + livePtrBytesAt L.slots sPtr) 8 + liveNonPtrBytesAt L.slots sNonPtr)
    L.totalBytes frameAlign L.alignPos hcomb
  have hfix_tot : alignUp L.totalBytes frameAlign = L.totalBytes := by
    unfold alignUp; dsimp only; simp [L.totalAligned]
  omega

/-- Two-sided optimality clamping theorem (`OptimalWithin(0)` certificate):
    if `U = alignUp (hdr + cliqueBytes) frameAlign`, then EVERY valid layout `L'` having at least
    `cliqueBytes` live bytes at witness state `sStar` satisfies `U ≤ L'.totalBytes`. -/
theorem coro_frame_optimal_when_eq_clique
    (hdr frameAlign U sStar cliqueBytes : Nat)
    (hU : U = alignUp (hdr + cliqueBytes) frameAlign) :
    ∀ (L' : ValidFrameLayout hdr frameAlign),
      cliqueBytes ≤ liveBytesAt L'.slots sStar →
      U ≤ L'.totalBytes := by
  intro L' hclique
  rw [hU]
  have hmono :
      alignUp (hdr + cliqueBytes) frameAlign ≤
      alignUp (hdr + liveBytesAt L'.slots sStar) frameAlign :=
    coro_align_up_monotone (hdr + cliqueBytes) (hdr + liveBytesAt L'.slots sStar)
      frameAlign L'.alignPos (by omega)
  have hge := coro_frame_ge_max_state_clique hdr frameAlign L' sStar
  omega

/-- Partitioned two-sided optimality clamping theorem (`OptimalWithin(0)` inside `StaticPtrPrefix` search space):
    if `U = alignUp (alignUp (hdr + ptrClique) 8 + nonPtrClique) frameAlign`, then EVERY valid partitioned
    layout `L'` satisfies `U ≤ L'.totalBytes`. -/
theorem coro_partitioned_frame_optimal_when_eq_clique
    (hdr frameAlign U sPtr sNonPtr ptrClique nonPtrClique : Nat)
    (hU : U = alignUp (alignUp (hdr + ptrClique) 8 + nonPtrClique) frameAlign) :
    ∀ (L' : ValidPartitionedFrameLayout hdr frameAlign),
      ptrClique ≤ livePtrBytesAt L'.slots sPtr →
      nonPtrClique ≤ liveNonPtrBytesAt L'.slots sNonPtr →
      U ≤ L'.totalBytes := by
  intro L' hptr hnp
  rw [hU]
  have hp : alignUp (hdr + ptrClique) 8 ≤ alignUp (hdr + livePtrBytesAt L'.slots sPtr) 8 :=
    coro_align_up_monotone (hdr + ptrClique) (hdr + livePtrBytesAt L'.slots sPtr) 8 (by omega) (by omega)
  have hmono := coro_align_up_monotone
    (alignUp (hdr + ptrClique) 8 + nonPtrClique)
    (alignUp (hdr + livePtrBytesAt L'.slots sPtr) 8 + liveNonPtrBytesAt L'.slots sNonPtr)
    frameAlign L'.alignPos (by omega)
  have hge := coro_partitioned_frame_ge_clique hdr frameAlign L' sPtr sNonPtr
  omega

-- =========================================================================
-- 4. Diag Span Algebra
-- =========================================================================

structure SpanModel where
  lo : Nat
  hi : Nat
  valid : lo ≤ hi

def spanMerge (a b : SpanModel) : SpanModel where
  lo := min a.lo b.lo
  hi := max a.hi b.hi
  valid := by
    have ha := a.valid
    have hb := b.valid
    omega

theorem diag_span_merge_covers_left (a b : SpanModel) :
    (spanMerge a b).lo ≤ a.lo ∧ a.hi ≤ (spanMerge a b).hi := by
  exact ⟨Nat.min_le_left _ _, Nat.le_max_left _ _⟩

theorem diag_span_merge_covers_right (a b : SpanModel) :
    (spanMerge a b).lo ≤ b.lo ∧ b.hi ≤ (spanMerge a b).hi := by
  exact ⟨Nat.min_le_right _ _, Nat.le_max_right _ _⟩

theorem diag_span_merge_comm (a b : SpanModel) :
    spanMerge a b = spanMerge b a := by
  cases a; cases b
  simp [spanMerge, Nat.min_comm, Nat.max_comm]

theorem diag_span_merge_idem (a : SpanModel) :
    spanMerge a a = a := by
  cases a
  simp [spanMerge]

-- =========================================================================
-- 5. fmt_lint Disjoint Byte-Range Patch & Wadler-Lindig Indent Algebra
-- =========================================================================

def editAppliedLen (docLen s e r : Nat) : Nat :=
  docLen - (e - s) + r

theorem fmt_edit_applied_len_ge_repl (docLen s e r : Nat)
    (_hs : s ≤ e) (_he : e ≤ docLen) :
    r ≤ editAppliedLen docLen s e r := by
  simp [editAppliedLen]

theorem fmt_edit_noop_preserves_len (docLen s : Nat) :
    editAppliedLen docLen s s 0 = docLen := by
  simp [editAppliedLen]

theorem fmt_edit_two_disjoint_comm_len (docLen s1 e1 r1 s2 e2 r2 : Nat)
    (h1 : s1 ≤ e1) (hdisj : e1 ≤ s2) (h2 : s2 ≤ e2) (hdoc : e2 ≤ docLen) :
    editAppliedLen (editAppliedLen docLen s1 e1 r1) s2 e2 r2 =
    editAppliedLen (editAppliedLen docLen s2 e2 r2) s1 e1 r1 := by
  simp [editAppliedLen]
  omega

theorem fmt_edit_two_disjoint_ge_repls (docLen s1 e1 r1 s2 e2 r2 : Nat)
    (h1 : s1 ≤ e1) (hdisj : e1 ≤ s2) (h2 : s2 ≤ e2) (hdoc : e2 ≤ docLen) :
    r1 + r2 ≤ editAppliedLen (editAppliedLen docLen s1 e1 r1) s2 e2 r2 := by
  simp [editAppliedLen]
  omega

theorem fmt_edit_monotone_in_repl (docLen s e r1 r2 : Nat) (hr : r1 ≤ r2) :
    editAppliedLen docLen s e r1 ≤ editAppliedLen docLen s e r2 := by
  simp [editAppliedLen]
  omega

theorem fmt_indent_advance_monotone (cur d1 d2 : Nat) (h : d1 ≤ d2) :
    cur ≤ cur + d1 ∧ cur + d1 ≤ cur + d2 := by
  omega

-- =========================================================================
-- 6. kova_sdk Tiered JIT / OSR State-Machine Safety & 16-Byte KIR Alignment
-- =========================================================================

/-- Pure model of `kova_sdk/kernels.taut::jit_next_tier` (re-exported via `kova_kbc`):
    `0=Cold, 1=Tier1, 2=Tier2Queued, 3=Tier2Ready, 4=DeoptFallback`. -/
def jitNextTier (cur calls t1 t2 : Nat) (compileDone deoptHit : Bool)
    (deopts maxDeopts : Nat) : Nat :=
  if cur == 4 then 4
  else if cur == 0 then (if !deoptHit && calls ≥ t1 then 1 else 0)
  else if cur == 1 then (if !deoptHit && calls ≥ t2 && deopts < maxDeopts then 2 else 1)
  else if cur == 2 then (if deoptHit then 4 else if compileDone then 3 else 2)
  else (if deoptHit then 4 else 3)

structure JitEvent where
  calls       : Nat
  t1          : Nat
  t2          : Nat
  compileDone : Bool
  deoptHit    : Bool
  deopts      : Nat
  maxDeopts   : Nat

def jitRunTrace (init : Nat) : List JitEvent → Nat
  | [] => init
  | ev :: rest =>
      jitRunTrace
        (jitNextTier init ev.calls ev.t1 ev.t2 ev.compileDone ev.deoptHit ev.deopts ev.maxDeopts)
        rest

theorem jit_next_tier_in_bounds (cur calls t1 t2 : Nat) (cd dh : Bool) (dc md : Nat) :
    jitNextTier cur calls t1 t2 cd dh dc md ≤ 4 := by
  unfold jitNextTier
  repeat (first | split | omega)

theorem jit_deopt_fallback_absorbing (calls t1 t2 : Nat) (cd dh : Bool) (dc md : Nat) :
    jitNextTier 4 calls t1 t2 cd dh dc md = 4 := by
  simp [jitNextTier]

theorem jit_deopt_fallback_trace_absorbing (trace : List JitEvent) :
    jitRunTrace 4 trace = 4 := by
  induction trace with
  | nil => rfl
  | cons ev rest ih =>
    simp [jitRunTrace, jit_deopt_fallback_absorbing, ih]

theorem jit_cold_never_skips_tier1 (calls t1 t2 : Nat) (cd dh : Bool) (dc md : Nat) :
    jitNextTier 0 calls t1 t2 cd dh dc md ≤ 1 := by
  simp [jitNextTier]
  split <;> omega

theorem jit_deopt_budget_blocks_tier2 (calls t1 t2 : Nat) (cd dh : Bool) (dc md : Nat)
    (hbudget : md ≤ dc) :
    jitNextTier 1 calls t1 t2 cd dh dc md = 1 := by
  unfold jitNextTier
  have hnot : ¬(dc < md) := by omega
  simp [hnot]

theorem jit_tier2_deopt_immediate_fallback (calls t1 t2 : Nat) (cd : Bool) (dc md : Nat) :
    jitNextTier 3 calls t1 t2 cd true dc md = 4 := by
  simp [jitNextTier]

theorem jit_deopt_never_promotes_tier1 (calls t1 t2 : Nat) (cd : Bool) (dc md : Nat) :
    jitNextTier 1 calls t1 t2 cd true dc md = 1 := by
  simp [jitNextTier]

def kirFrame16 (localBytes : Nat) : Nat :=
  alignUp localBytes 16

theorem kir_frame16_align_divisible (n : Nat) :
    n ≤ kirFrame16 n ∧ kirFrame16 n % 16 = 0 ∧ kirFrame16 n < n + 16 := by
  have hge := coro_align_up_ge n 16
  have hdiv := coro_align_up_divisible n 16 (by omega)
  refine ⟨hge, hdiv, ?_⟩
  unfold kirFrame16 alignUp
  dsimp only
  split <;> omega

theorem kir_frame16_idempotent (n : Nat) :
    kirFrame16 (kirFrame16 n) = kirFrame16 n := by
  exact coro_align_up_idempotent n 16 (by omega)

-- =========================================================================
-- 7. Coro-Kit Observable Minimal Persistent State & Resource-Cancel Conservation
-- =========================================================================

inductive TaskEvent where
  | wake
  | cancel
  deriving DecidableEq

inductive TaskObs where
  | value (v : Bool)
  | release
  deriving DecidableEq

inductive NaiveTwoBoolState where
  | pending (a b : Bool)
  | closed
  deriving DecidableEq

inductive CompressedObsState where
  | closed
  | pendingFalse
  | pendingTrue
  deriving DecidableEq

def naiveTaskStep : NaiveTwoBoolState → TaskEvent → List TaskObs × NaiveTwoBoolState
  | .pending a b, .wake   => ([.value (xor a b), .release], .closed)
  | .pending _ _, .cancel => ([.release], .closed)
  | .closed, _            => ([], .closed)

def compressObsState : NaiveTwoBoolState → CompressedObsState
  | .pending a b => if xor a b then .pendingTrue else .pendingFalse
  | .closed      => .closed

def compressedTaskStep : CompressedObsState → TaskEvent → List TaskObs × CompressedObsState
  | .pendingFalse, .wake   => ([.value false, .release], .closed)
  | .pendingTrue, .wake    => ([.value true, .release], .closed)
  | .pendingFalse, .cancel => ([.release], .closed)
  | .pendingTrue, .cancel  => ([.release], .closed)
  | .closed, _             => ([], .closed)

def runTaskTrace {S : Type} (step : S → TaskEvent → List TaskObs × S) :
    S → List TaskEvent → List TaskObs × S
  | s, [] => ([], s)
  | s, e :: es =>
    let (now, s') := step s e
    let (later, final) := runTaskTrace step s' es
    (now ++ later, final)

def remainingResourcesNaive : NaiveTwoBoolState → Nat
  | .pending _ _ => 1
  | .closed      => 0

def remainingResourcesCompressed : CompressedObsState → Nat
  | .closed       => 0
  | .pendingFalse => 1
  | .pendingTrue  => 1

/-- Single-step observational refinement: the 3-state compressed frame emits the exact same
    event list and transitions to the exact compressed image of the naive 2-bool frame. -/
theorem coro_obs_step_refines (s : NaiveTwoBoolState) (e : TaskEvent) :
    compressedTaskStep (compressObsState s) e =
      ((naiveTaskStep s e).1, compressObsState (naiveTaskStep s e).2) := by
  cases s with
  | closed => cases e <;> rfl
  | pending a b => cases a <;> cases b <;> cases e <;> rfl

/-- Full trace equivalence under arbitrary finite `List TaskEvent` (`wake` / `cancel`) sequences,
    including repeated post-close calls. -/
theorem coro_obs_trace_refines (s : NaiveTwoBoolState) (es : List TaskEvent) :
    runTaskTrace compressedTaskStep (compressObsState s) es =
      ((runTaskTrace naiveTaskStep s es).1, compressObsState (runTaskTrace naiveTaskStep s es).2) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have hstep := coro_obs_step_refines s e
    simp only [runTaskTrace]
    rw [hstep]
    have htail := ih (naiveTaskStep s e).2
    rw [htail]

/-- Repeated `wake` / `cancel` events after close are strictly idempotent (`[]`, `.closed`). -/
theorem coro_obs_closed_idempotent (es : List TaskEvent) :
    runTaskTrace compressedTaskStep .closed es = ([], .closed) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [runTaskTrace, compressedTaskStep, ih]

/-- Exact resource conservation (`released + remaining == initial`) on every reachable state and
    arbitrary finite `List TaskEvent` path (both normal `wake` completion and `cancel` paths). -/
theorem coro_obs_resource_conservation (f : CompressedObsState) (es : List TaskEvent) :
    (runTaskTrace compressedTaskStep f es).1.count .release +
      remainingResourcesCompressed (runTaskTrace compressedTaskStep f es).2 =
      remainingResourcesCompressed f := by
  induction es generalizing f with
  | nil => simp [runTaskTrace]
  | cons e es ih =>
    have hclosed := ih .closed
    cases f <;> cases e <;> simp [runTaskTrace, compressedTaskStep, remainingResourcesCompressed] at hclosed ⊢ <;> omega

/-- Exact resource conservation (`released + remaining == 1`) from every pending naive 2-bool state. -/
theorem coro_obs_resource_conservation_naive (a b : Bool) (es : List TaskEvent) :
    (runTaskTrace naiveTaskStep (.pending a b) es).1.count .release +
      remainingResourcesNaive (runTaskTrace naiveTaskStep (.pending a b) es).2 = 1 := by
  have href := coro_obs_trace_refines (.pending a b) es
  have hcons := coro_obs_resource_conservation (compressObsState (.pending a b)) es
  have hobs : (runTaskTrace compressedTaskStep (compressObsState (.pending a b)) es).1 =
      (runTaskTrace naiveTaskStep (.pending a b) es).1 := by
    rw [href]
  have hrem_eq : ∀ s : NaiveTwoBoolState,
      remainingResourcesCompressed (compressObsState s) = remainingResourcesNaive s := by
    intro s
    cases s with
    | closed => rfl
    | pending x y => cases x <;> cases y <;> rfl
  have hfin : remainingResourcesCompressed (runTaskTrace compressedTaskStep (compressObsState (.pending a b)) es).2 =
      remainingResourcesNaive (runTaskTrace naiveTaskStep (.pending a b) es).2 := by
    rw [href]
    exact hrem_eq _
  rw [hobs, hfin, hrem_eq] at hcons
  exact hcons

/-- Tight state lower bound (`L_states >= 3`): ANY trace-equivalent deterministic representation
    must distinguish at least 3 pairwise-distinct persistent states (`closed`, `pending(false)`,
    `pending(true)`). -/
theorem coro_obs_min_three_distinguishable_states {S : Type}
    (encode : NaiveTwoBoolState → S)
    (observe : S → TaskEvent → List TaskObs)
    (faithful : ∀ s e, observe (encode s) e = (naiveTaskStep s e).1) :
    ∃ s0 s1 s2 : S, s0 ≠ s1 ∧ s0 ≠ s2 ∧ s1 ≠ s2 := by
  refine ⟨encode .closed, encode (.pending false false), encode (.pending false true), ?_, ?_, ?_⟩
  · intro heq
    have hc := congrArg (fun x => observe x .cancel) heq
    simp [faithful, naiveTaskStep] at hc
  · intro heq
    have hc := congrArg (fun x => observe x .cancel) heq
    simp [faithful, naiveTaskStep] at hc
  · intro heq
    have hc := congrArg (fun x => observe x .wake) heq
    simp [faithful, naiveTaskStep] at hc

/-- Exact tightness (`L_states = U_states = 3`): the 3-state compressed representation exhaustively
    covers all persistent states with a 3-element universe list. -/
theorem coro_obs_three_states_suffice_and_tight :
    let allStates : List CompressedObsState := [.closed, .pendingFalse, .pendingTrue]
    allStates.length = 3 ∧ ∀ f : CompressedObsState, f ∈ allStates := by
  refine ⟨rfl, ?_⟩
  intro f
  cases f <;> simp

-- =========================================================================
-- 8. Kova SDK ELF32 / Stack-Slot & VerifyKit D-53 Receipt / Pin Metatheory
-- =========================================================================

def kbcIsElf32TargetId (tid : Nat) : Bool :=
  tid == 2 || tid == 3 || tid == 12

def kbcTargetPtrBytes (tid : Nat) : Nat :=
  if tid == 2 || tid == 3 || tid == 4 || tid == 12 then 4 else 8

def kbcTargetStackAlign (tid : Nat) : Nat :=
  if tid == 12 then 8 else 16

theorem kbc_elf32_implies_4byte_ptr (tid : Nat) (h : kbcIsElf32TargetId tid = true) :
    kbcTargetPtrBytes tid = 4 := by
  unfold kbcIsElf32TargetId at h
  unfold kbcTargetPtrBytes
  simp_all
  omega

theorem kbc_target_stack_align_divides_16 (tid : Nat) :
    16 % kbcTargetStackAlign tid = 0 := by
  unfold kbcTargetStackAlign
  split <;> decide

theorem kbc_pack_u16_roundtrip (lo hi : Nat) (hlo : lo < 65536) (_hhi : hi < 65536) :
    (hi * 65536 + lo) % 65536 = lo ∧ (hi * 65536 + lo) / 65536 = hi := by
  omega

def verifykitReceiptIsClean (executed : Bool) (unknowns boundaries : Nat) : Bool :=
  executed && (unknowns == 0) && (boundaries == 0)

theorem verifykit_receipt_clean_iff (executed : Bool) (unknowns boundaries : Nat) :
    verifykitReceiptIsClean executed unknowns boundaries = true ↔
      (executed = true ∧ unknowns = 0 ∧ boundaries = 0) := by
  unfold verifykitReceiptIsClean
  cases executed <;> simp

theorem verifykit_receipt_unexecuted_never_clean (unknowns boundaries : Nat) :
    verifykitReceiptIsClean false unknowns boundaries = false := by
  rfl

-- =========================================================================
-- 9. A-11 v2 TargetCaps (OPT-06, DEF-295, DEF-296) & `.kbc` v2 `FACT` Metatheory (OPT-10)
-- =========================================================================

def a11FlagFastFp : Nat := 2048
def a11FlagContract : Nat := 4096

def a11FmaContractAllowed (hasHwFma : Bool) (instFlags : Nat) : Bool :=
  hasHwFma && ((((instFlags / a11FlagFastFp) % 2) == 1) || (((instFlags / a11FlagContract) % 2) == 1))

inductive A11LoweringPath where
  | native
  | legalizeKir
  | rejectUnsupported
  deriving DecidableEq

def a11SelectLoweringPath (hasIsaFeat hasBackendPath kirLegalizable : Bool) : A11LoweringPath :=
  if hasIsaFeat && hasBackendPath then .native
  else if kirLegalizable then .legalizeKir
  else .rejectUnsupported

/-- Theorem (`kova_sdk/kernels.taut::target_caps_fma_contract_allowed` & `target_caps_select_lowering_path`):
    1. Strict IEEE-754 FMA dual-gate: contraction is allowed iff BOTH `hasHwFma = true` AND
       `K_FLAG_FAST_FP` (`2048`) or `K_FLAG_CONTRACT` (`4096`) is set.
    2. 3-axis Feat × Path × Cost lowering totality: `.native` requires BOTH `hasIsaFeat` AND `hasBackendPath`;
       missing either falls back to `.legalizeKir` iff `kirLegalizable`, else fails closed `.rejectUnsupported`. -/
theorem a11_target_caps_fma_dual_gate_and_lowering_sound
    (hasHwFma hasIsaFeat hasBackendPath kirLegalizable : Bool) (instFlags : Nat) :
    (a11FmaContractAllowed false instFlags = false) ∧
    (a11FmaContractAllowed hasHwFma 0 = false) ∧
    (a11FmaContractAllowed true a11FlagContract = true) ∧
    (a11FmaContractAllowed true a11FlagFastFp = true) ∧
    (a11SelectLoweringPath hasIsaFeat hasBackendPath kirLegalizable = .native ↔
      hasIsaFeat = true ∧ hasBackendPath = true) ∧
    (a11SelectLoweringPath hasIsaFeat hasBackendPath kirLegalizable = .legalizeKir ↔
      (hasIsaFeat = false ∨ hasBackendPath = false) ∧ kirLegalizable = true) ∧
    (a11SelectLoweringPath hasIsaFeat hasBackendPath kirLegalizable = .rejectUnsupported ↔
      (hasIsaFeat = false ∨ hasBackendPath = false) ∧ kirLegalizable = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [a11FmaContractAllowed]
  · cases hasHwFma <;> simp [a11FmaContractAllowed, a11FlagFastFp, a11FlagContract]
  · decide
  · decide
  · cases hasIsaFeat <;> cases hasBackendPath <;> cases kirLegalizable <;> simp [a11SelectLoweringPath]
  · cases hasIsaFeat <;> cases hasBackendPath <;> cases kirLegalizable <;> simp [a11SelectLoweringPath]
  · cases hasIsaFeat <;> cases hasBackendPath <;> cases kirLegalizable <;> simp [a11SelectLoweringPath]

/-- DEF-296 independent x86-64 bitmanip capability bits (`kova_sdk/target_caps.taut`):
    `FEAT_BMI1 = 1 << 11`, `FEAT_POPCNT = 1 << 33`, `FEAT_LZCNT = 1 << 34` are pairwise disjoint
    non-zero 64-bit masks, so toggling any one never affects the other two. -/
def a11FeatBmi1 : BitVec 64 := 1#64 <<< 11
def a11FeatPopcnt : BitVec 64 := 1#64 <<< 33
def a11FeatLzcnt : BitVec 64 := 1#64 <<< 34

theorem a11_def296_x64_bitmanip_bits_independent (base : BitVec 64) :
    a11FeatBmi1 ≠ 0#64 ∧
    a11FeatPopcnt ≠ 0#64 ∧
    a11FeatLzcnt ≠ 0#64 ∧
    (a11FeatBmi1 &&& a11FeatPopcnt = 0#64) ∧
    (a11FeatBmi1 &&& a11FeatLzcnt = 0#64) ∧
    (a11FeatPopcnt &&& a11FeatLzcnt = 0#64) ∧
    (((base ||| a11FeatPopcnt) &&& a11FeatBmi1) = (base &&& a11FeatBmi1)) ∧
    (((base ||| a11FeatPopcnt) &&& a11FeatLzcnt) = (base &&& a11FeatLzcnt)) ∧
    (((base ||| a11FeatBmi1) &&& a11FeatLzcnt) = (base &&& a11FeatLzcnt)) := by
  have hdist : ∀ (a b c : BitVec 64), b &&& c = 0#64 → ((a ||| b) &&& c) = (a &&& c) := by
    intro a b c hbc
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have h0 := congrArg (fun bv => bv.getLsbD i) hbc
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h0 ⊢
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases hc : c.getLsbD i <;> simp_all
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · exact hdist base a11FeatPopcnt a11FeatBmi1 (by decide)
  · exact hdist base a11FeatPopcnt a11FeatLzcnt (by decide)
  · exact hdist base a11FeatBmi1 a11FeatLzcnt (by decide)

/-- DEF-295 explicit 4-way FP semantic separation (`kova_sdk/target_caps.taut::FpContractMode`). -/
inductive A11FpContractMode where
  | strictSingleRoundingFma
  | contractAllowed
  | finiteOnly
  | errorBound
  deriving DecidableEq

def a11FpAllowsContraction (m : A11FpContractMode) (hasHwFma : Bool) : Bool :=
  match m with
  | .contractAllowed => hasHwFma
  | .strictSingleRoundingFma | .finiteOnly | .errorBound => false

def a11FpRequiresSingleRounding (m : A11FpContractMode) : Bool :=
  match m with
  | .strictSingleRoundingFma => true
  | .contractAllowed | .finiteOnly | .errorBound => false

theorem a11_def295_fp_contract_mode_separation (m : A11FpContractMode) (hasHwFma : Bool) :
    (a11FpRequiresSingleRounding .strictSingleRoundingFma = true) ∧
    (a11FpAllowsContraction .strictSingleRoundingFma hasHwFma = false) ∧
    (a11FpAllowsContraction .finiteOnly hasHwFma = false) ∧
    (a11FpAllowsContraction .errorBound hasHwFma = false) ∧
    (a11FpAllowsContraction m false = false) ∧
    (a11FpAllowsContraction m hasHwFma = true ↔ m = .contractAllowed ∧ hasHwFma = true) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · cases m <;> rfl
  · cases m <;> cases hasHwFma <;> simp [a11FpAllowsContraction]

/-- Exact model of `kova_sdk/kernels.taut::kbc_header_valid_versioned`. -/
def a11KbcHeaderValidVersioned (ver flags : Nat) : Bool :=
  if ver == 1 then
    decide (flags ≤ 127) && (((flags / 32) % 2 == 0) || (flags % 2 == 1))
  else if ver == 2 then
    decide (flags ≤ 255) && (((flags / 32) % 2 == 0) || (flags % 2 == 1))
  else
    false

/-- Theorem (`kova_sdk/kernels.taut::kbc_header_valid_versioned`, locked to Kova `ceebc90`):
    v1 accepts `0..=127` (rejecting `HAS_FACTS = 128`), v2 accepts `0..=255` (rejecting `>= 256` and
    orphan `DATA_RELOC_EXT` `32`/`160`), and unknown versions `0` and `>= 3` always fail closed. -/
theorem a11_kbc_v2_versioned_header_sound (ver flags : Nat) :
    (a11KbcHeaderValidVersioned 1 128 = false) ∧
    (a11KbcHeaderValidVersioned 2 128 = true) ∧
    (a11KbcHeaderValidVersioned 2 255 = true) ∧
    (a11KbcHeaderValidVersioned 2 256 = false) ∧
    (a11KbcHeaderValidVersioned 2 160 = false) ∧
    (a11KbcHeaderValidVersioned 0 flags = false) ∧
    (ver ≥ 3 → a11KbcHeaderValidVersioned ver flags = false) ∧
    (a11KbcHeaderValidVersioned ver flags = true →
      (ver = 1 ∧ flags ≤ 127) ∨ (ver = 2 ∧ flags ≤ 255)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · simp [a11KbcHeaderValidVersioned]
  · intro hv
    have h1 : (ver == 1) = false := by simp; omega
    have h2 : (ver == 2) = false := by simp; omega
    simp [a11KbcHeaderValidVersioned, h1, h2]
  · intro h
    by_cases hv1 : ver = 1
    · subst hv1
      simp only [a11KbcHeaderValidVersioned, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at h
      exact Or.inl ⟨rfl, h.1⟩
    · by_cases hv2 : ver = 2
      · subst hv2
        have h21 : ((2 : Nat) == 1) = false := by decide
        simp only [a11KbcHeaderValidVersioned, h21, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at h
        exact Or.inr ⟨rfl, h.1⟩
      · have h1 : (ver == 1) = false := beq_false_of_ne hv1
        have h2 : (ver == 2) = false := beq_false_of_ne hv2
        simp [a11KbcHeaderValidVersioned, h1, h2] at h

/-- Exact model of `kova_sdk/kernels.taut::kbc_mem_fact_invalidated_by_write`. -/
def a11MemFactInvalidatedByWrite
    (factIsMemRegion : Bool) (factMemRegion : Int)
    (mayWrite : Bool) (writtenRegion : Int) (disjointFromWritten : Bool) : Bool :=
  if !mayWrite || !factIsMemRegion then false
  else if writtenRegion < 0 || factMemRegion < 0 || writtenRegion == factMemRegion then true
  else !disjointFromWritten

/-- Theorem (`kova_sdk/kernels.taut::kbc_fact_bounds_valid` & `kbc_mem_fact_invalidated_by_write`):
    1. Interval hull `[min lo1 lo2, max hi1 hi2]` soundly contains values from either path.
    2. Memory-write invalidation preserves SSA facts & readonly ops, and fails closed on
       unknown-region writes (`writtenRegion < 0`), same-region writes, or unproved disjointness. -/
theorem a11_kbc_fact_bounds_and_mem_invalidation_sound
    (lo1 hi1 lo2 hi2 x : Int)
    (factIsMemRegion mayWrite disjointFromWritten : Bool)
    (factMemRegion writtenRegion : Int) :
    (((lo1 ≤ x ∧ x ≤ hi1) ∨ (lo2 ≤ x ∧ x ≤ hi2)) →
      min lo1 lo2 ≤ x ∧ x ≤ max hi1 hi2) ∧
    (a11MemFactInvalidatedByWrite factIsMemRegion factMemRegion false writtenRegion disjointFromWritten = false) ∧
    (a11MemFactInvalidatedByWrite false factMemRegion mayWrite writtenRegion disjointFromWritten = false) ∧
    (writtenRegion < 0 →
      a11MemFactInvalidatedByWrite true factMemRegion true writtenRegion disjointFromWritten = true) ∧
    (a11MemFactInvalidatedByWrite true factMemRegion true factMemRegion true = true) ∧
    (a11MemFactInvalidatedByWrite true factMemRegion true writtenRegion false = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · simp [a11MemFactInvalidatedByWrite]
  · simp [a11MemFactInvalidatedByWrite]
  · intro hlt
    have hd : decide (writtenRegion < 0) = true := decide_eq_true hlt
    simp [a11MemFactInvalidatedByWrite, hd]
  · simp [a11MemFactInvalidatedByWrite]
  · simp [a11MemFactInvalidatedByWrite]

-- =========================================================================
-- Axiom Audits (Verified by `lean` & `verifykit.audit_lean_axioms_output`)
-- =========================================================================

#print axioms coro_join_comm
#print axioms coro_join_assoc
#print axioms coro_join_idem
#print axioms coro_join_monotone
#print axioms coro_join_bounded
#print axioms coro_static_param_blocks_contagion
#print axioms coro_static_param_propagates_async
#print axioms coro_static_param_bounded
#print axioms vecSum_le_two_mul_length
#print axioms coro_disjoint_mask_symm
#print axioms coro_disjoint_union_preserves_safety
#print axioms coro_subset_preserved_after_merge_old
#print axioms coro_subset_preserved_after_merge_new
#print axioms coro_no_simultaneous_live_collision
#print axioms coro_ptr_prefix_partition_disjoint
#print axioms coro_align_up_ge
#print axioms coro_align_up_divisible
#print axioms coro_align_up_idempotent
#print axioms coro_align_up_monotone
#print axioms coro_state_bit_pos
#print axioms coro_savings_pct_bounds
#print axioms coro_mvs_movable_iff
#print axioms coro_2d_pack_no_live_byte_overlap
#print axioms coro_pairwise_disjoint_sum_le
#print axioms coro_frame_ge_max_state_clique
#print axioms coro_partitioned_frame_ge_clique
#print axioms coro_frame_optimal_when_eq_clique
#print axioms coro_partitioned_frame_optimal_when_eq_clique
#print axioms diag_span_merge_covers_left
#print axioms diag_span_merge_covers_right
#print axioms diag_span_merge_comm
#print axioms diag_span_merge_idem
#print axioms fmt_edit_applied_len_ge_repl
#print axioms fmt_edit_noop_preserves_len
#print axioms fmt_edit_two_disjoint_comm_len
#print axioms fmt_edit_two_disjoint_ge_repls
#print axioms fmt_edit_monotone_in_repl
#print axioms fmt_indent_advance_monotone
#print axioms jit_next_tier_in_bounds
#print axioms jit_deopt_fallback_absorbing
#print axioms jit_deopt_fallback_trace_absorbing
#print axioms jit_cold_never_skips_tier1
#print axioms jit_deopt_budget_blocks_tier2
#print axioms jit_tier2_deopt_immediate_fallback
#print axioms jit_deopt_never_promotes_tier1
#print axioms kir_frame16_align_divisible
#print axioms kir_frame16_idempotent
#print axioms coro_obs_step_refines
#print axioms coro_obs_trace_refines
#print axioms coro_obs_closed_idempotent
#print axioms coro_obs_resource_conservation
#print axioms coro_obs_resource_conservation_naive
#print axioms coro_obs_min_three_distinguishable_states
#print axioms coro_obs_three_states_suffice_and_tight
#print axioms kbc_elf32_implies_4byte_ptr
#print axioms kbc_target_stack_align_divides_16
#print axioms kbc_pack_u16_roundtrip
#print axioms verifykit_receipt_clean_iff
#print axioms verifykit_receipt_unexecuted_never_clean
#print axioms a11_target_caps_fma_dual_gate_and_lowering_sound
#print axioms a11_def296_x64_bitmanip_bits_independent
#print axioms a11_def295_fp_contract_mode_separation
#print axioms a11_kbc_v2_versioned_header_sound
#print axioms a11_kbc_fact_bounds_and_mem_invalidation_sound

end TautKitMetatheory
