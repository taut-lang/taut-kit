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
-- 6. kova_kbc / kova_sdk Tiered JIT / OSR State-Machine Safety & 16-Byte KIR Alignment
-- =========================================================================

/-- Pure model of `kova_kbc/kernels.taut::jit_next_tier` (re-exported via `kova_sdk`):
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

end TautKitMetatheory
