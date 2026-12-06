import Proofs.SHA512Block.RISCV64SeedWrapper

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Reference.SHA512Block (initial)

theorem enter_keeps (s : CPU) (locals : Nat) (r : Reg) (other : r ≠ 2#5) :
    (execute (callerEnter locals) s).reg r = s.reg r := by
  have result := (caller_enter_execution s locals).1
  have same : (execute (callerEnter locals) s).reg r = (s.put 2#5 (reservedStack s locals)).reg r := by
    unfold CPU.reg
    rw [result]
  rw [same, Crypto.RISCV64.reg_put, if_neg other]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

theorem enter_stack (s : CPU) (locals : Nat) :
    (execute (callerEnter locals) s).reg 2#5 = reservedStack s locals := by
  unfold CPU.reg
  rw [(caller_enter_execution s locals).1]
  change (s.put 2#5 (reservedStack s locals)).reg 2#5 = _
  simp

private theorem enter_outside (s : CPU) (locals : Nat) (p : Addr) (apart : 104 ≤ (p - savedBase s).toNat) :
    (execute (callerEnter locals) s).mem.cells p = s.mem.cells p := by
  rw [(caller_enter_execution s locals).2.2]
  exact writeWords_outside _ _ _ 13 p apart

private theorem eqAddressOffset (base a b c : Addr) : base + a + b - (base + c) = a + b - c := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    base + a + b = (a + b) + base := by ac_rfl
    _ = ((a + b - c) + c) + base := by rw [BitVec.sub_add_cancel]
    _ = (a + b - c) + (base + c) := by ac_rfl

private theorem belowFrame (ctx : Addr) (off limit : Nat) (h : off < 200) (write : limit ≤ 104) :
    limit ≤ (ctx + BitVec.ofNat 64 off - (ctx - 112#64)).toNat := by
  have offset : ctx + BitVec.ofNat 64 off - (ctx - 112#64) = BitVec.ofNat 64 off + 112#64 := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      ctx + BitVec.ofNat 64 off = BitVec.ofNat 64 off + ctx := BitVec.add_comm _ _
      _ = BitVec.ofNat 64 off + (112#64 + (ctx - 112#64)) := by
        rw [BitVec.add_comm 112#64, BitVec.sub_add_cancel]
      _ = (BitVec.ofNat 64 off + 112#64) + (ctx - 112#64) := (BitVec.add_assoc _ _ _).symm
  rw [offset, ← show BitVec.ofNat 64 112 = 112#64 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

def seedWrapperContext (s : CPU) := reservedStack s 208
def seedWrapperDescriptor (s : CPU) := s.reg 10#5
def seedWrapperSource (s : CPU) := s.reg 10#5 + s.mem.read64 (s.reg 10#5 + 8#64)

structure WrapperSeedGeometry (s : CPU) (seed : Vector UInt8 32) : Prop where
  length : s.mem.read64 (seedWrapperDescriptor s + 16#64) = 32#64
  seedBytes : ∀ i : Fin 32, s.mem.read8 (seedWrapperSource s + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec
  descriptorAway : ∀ i < 16,
    let p := seedWrapperDescriptor s + 8#64 + BitVec.ofNat 64 i
    104 ≤ (p - savedBase s).toNat ∧ 72 ≤ (p - seedWrapperContext s).toNat ∧
      104 ≤ (p - (seedWrapperContext s - 112#64)).toNat
  sourceAway : ∀ i < 32,
    let p := seedWrapperSource s + BitVec.ofNat 64 i
    104 ≤ (p - savedBase s).toNat ∧ 72 ≤ (p - seedWrapperContext s).toNat ∧
      104 ≤ (p - (seedWrapperContext s - 112#64)).toNat ∧
      8 ≤ (p - (seedWrapperContext s + 64#64)).toNat ∧
      32 ≤ (p - (seedWrapperContext s + 72#64)).toNat

structure WrapperUpdateEntryView (s out : CPU) : Prop where
  ctx : out.reg 10#5 = seedWrapperContext s
  sp : out.reg 2#5 = seedWrapperContext s - 112#64
  src : out.reg 11#5 = seedWrapperDescriptor s
  savedDst : out.reg 9#5 = s.reg 11#5

theorem wrapperUpdateEntry_view (s : CPU) (inv : SeedInitInput (seedWrapperInitEntry s)) :
    WrapperUpdateEntryView s (seedUpdateEntered (seedWrapperUpdateEntry s)) := by
  have init := seedInitCall_result (seedWrapperInitEntry s) inv
  have passed := seedWrapperInit_effect (seedWrapperEntered s)
  have args := seedWrapperUpdate_effect (seedWrapperInitReturn s)
  have keep8 : (seedWrapperInitReturn s).reg 8#5 = (seedWrapperInitEntry s).reg 8#5 :=
    init.kept 8#5 (by decide) (by decide)
  have keep9 : (seedWrapperInitReturn s).reg 9#5 = (seedWrapperInitEntry s).reg 9#5 :=
    init.kept 9#5 (by decide) (by decide)
  have keepSP : (seedWrapperInitReturn s).reg 2#5 = (seedWrapperInitEntry s).reg 2#5 :=
    init.kept 2#5 (by decide) (by decide)
  have stack : (seedWrapperInitReturn s).reg 2#5 = seedWrapperContext s :=
    keepSP.trans (passed.1.sp.trans (enter_stack s 208))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (enter_keeps _ 0 10#5 (by decide)).trans (args.1.ctx.trans stack)
  · exact (enter_stack _ 0).trans (by unfold reservedStack; rw [show (seedWrapperUpdateEntry s).reg 2#5 = _ from args.1.sp, stack])
  · exact (enter_keeps _ 0 11#5 (by decide)).trans (args.2.1.trans (keep8.trans
      (passed.2.1.trans (enter_keeps s 208 10#5 (by decide)))))
  · exact (enter_keeps _ 0 9#5 (by decide)).trans (args.2.2.trans (keep9.trans
      (passed.2.2.trans (enter_keeps s 208 11#5 (by decide)))))

private theorem updateEntry_outside (s : CPU) (inv : SeedInitInput (seedWrapperInitEntry s))
    (p : Addr) (caller : 104 ≤ (p - savedBase s).toNat)
    (initWrites : 72 ≤ (p - seedWrapperContext s).toNat)
    (updateFrame : 104 ≤ (p - (seedWrapperContext s - 112#64)).toNat) :
    (seedUpdateEntered (seedWrapperUpdateEntry s)).mem.cells p = s.mem.cells p := by
  have passed := seedWrapperInit_effect (seedWrapperEntered s)
  have init := seedInitCall_result (seedWrapperInitEntry s) inv
  have args := seedWrapperUpdate_effect (seedWrapperInitReturn s)
  have callerSP : (seedWrapperInitReturn s).reg 2#5 = seedWrapperContext s :=
    (init.kept 2#5 (by decide) (by decide)).trans (passed.1.sp.trans (enter_stack s 208))
  have initContext : (seedWrapperInitEntry s).reg 10#5 = seedWrapperContext s :=
    passed.1.ctx.trans (enter_stack s 208)
  have updateBase : savedBase (seedWrapperUpdateEntry s) = seedWrapperContext s - 112#64 := by
    rw [savedBase, show (seedWrapperUpdateEntry s).reg 2#5 = _ from args.1.sp, callerSP]
  have keptUpdate := enter_outside (seedWrapperUpdateEntry s) 0 p (by rw [updateBase]; exact updateFrame)
  have keptInit : (seedWrapperInitReturn s).mem.cells p = (seedWrapperInitEntry s).mem.cells p :=
    init.outside p (by rw [initContext]; exact initWrites)
  rw [show (seedUpdateEntered (seedWrapperUpdateEntry s)).mem.cells p = _ from keptUpdate,
    show (seedWrapperUpdateEntry s).mem = _ from args.1.mem, keptInit,
    show (seedWrapperInitEntry s).mem = _ from passed.1.mem]
  exact enter_outside s 208 p caller

private theorem descriptorWord (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedInitInput (seedWrapperInitEntry s)) (geometry : WrapperSeedGeometry s seed)
    (offset : Nat) (fits : offset = 8 ∨ offset = 16) :
    (seedUpdateEntered (seedWrapperUpdateEntry s)).mem.read64 (seedWrapperDescriptor s + BitVec.ofNat 64 offset) =
      s.mem.read64 (seedWrapperDescriptor s + BitVec.ofNat 64 offset) := by
  apply read64_eq_of_cells
  intro j
  have index : offset - 8 + j.val < 16 := by rcases fits with rfl | rfl <;> have := j.isLt <;> omega
  have address : seedWrapperDescriptor s + BitVec.ofNat 64 offset + BitVec.ofNat 64 j.val =
      seedWrapperDescriptor s + 8#64 + BitVec.ofNat 64 (offset - 8 + j.val) := by
    rcases fits with rfl | rfl
    · simp
    · rw [show 16 - 8 = 8 by decide, BitVec.ofNat_add, BitVec.add_assoc (seedWrapperDescriptor s)]
      rw [BitVec.add_assoc (seedWrapperDescriptor s), ← BitVec.add_assoc 8#64]
      rfl
  rw [address]
  have apart := geometry.descriptorAway _ index
  exact updateEntry_outside s inv _ apart.1 apart.2.1 apart.2.2

set_option maxRecDepth 8192 in
theorem seedWrapper_updateSource (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedInitInput (seedWrapperInitEntry s)) (geometry : WrapperSeedGeometry s seed) :
    seedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry s)) = seedWrapperSource s := by
  have view := wrapperUpdateEntry_view s inv
  rw [seedUpdateInput, view.src, descriptorWord s seed inv geometry 8 (.inl rfl)]
  rfl

private theorem updateCtx_count_zero (s : CPU) (inv : SeedInitInput (seedWrapperInitEntry s)) :
    (seedUpdateEntered (seedWrapperUpdateEntry s)).mem.read64 (seedWrapperContext s + 64#64) = 0#64 := by
  have passed := seedWrapperInit_effect (seedWrapperEntered s)
  have init := seedInitCall_result (seedWrapperInitEntry s) inv
  have args := seedWrapperUpdate_effect (seedWrapperInitReturn s)
  have initContext : (seedWrapperInitEntry s).reg 10#5 = seedWrapperContext s :=
    passed.1.ctx.trans (enter_stack s 208)
  have updateBase : savedBase (seedWrapperUpdateEntry s) = seedWrapperContext s - 112#64 := by
    rw [savedBase, show (seedWrapperUpdateEntry s).reg 2#5 = _ from args.1.sp, show (seedWrapperInitReturn s).reg 2#5 = seedWrapperContext s from
      (init.kept 2#5 (by decide) (by decide)).trans (passed.1.sp.trans (enter_stack s 208))]
  have same : (seedUpdateEntered (seedWrapperUpdateEntry s)).mem.read64 (seedWrapperContext s + 64#64) =
      (seedWrapperUpdateEntry s).mem.read64 (seedWrapperContext s + 64#64) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    apply enter_outside
    rw [updateBase]
    exact belowFrame _ _ _ (by have := j.isLt; omega) (by decide)
  rw [same, show (seedWrapperUpdateEntry s).mem = _ from args.1.mem, ← initContext]
  exact init.zero

set_option maxRecDepth 8192 in
theorem seedWrapper_updateInput (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedInitInput (seedWrapperInitEntry s)) (geometry : WrapperSeedGeometry s seed) :
    SeedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry s)) := by
  let opened := seedUpdateEntered (seedWrapperUpdateEntry s)
  have view : WrapperUpdateEntryView s opened := wrapperUpdateEntry_view s inv
  have src : seedUpdateInput opened = seedWrapperSource s := seedWrapper_updateSource s seed inv geometry
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [contextCount, view.ctx]
    exact updateCtx_count_zero s inv
  · rw [view.src, descriptorWord s seed inv geometry 16 (.inr rfl)]
    exact geometry.length
  · intro i hi
    rw [contextBuffer, view.ctx, src]
    exact (geometry.sourceAway i hi).2.2.2.2
  · intro i hi
    rw [contextCount, view.ctx, src]
    exact (geometry.sourceAway i hi).2.2.2.1

theorem finalEntry_context (s : CPU) (inv : SeedInitInput (seedWrapperInitEntry s))
    (input : SeedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry s)))
    (saved : SeedUpdateSaved (seedWrapperUpdateEntry s)) :
    (seedFinalizeEntered (seedWrapperFinalEntry s)).reg 10#5 = seedWrapperContext s ∧
      (seedWrapperFinalEntry s).reg 2#5 = seedWrapperContext s := by
  have afterInit := seedInitCall_result (seedWrapperInitEntry s) inv
  have updated := seedUpdateCall_result (seedWrapperUpdateEntry s) input saved
  have passed := (seedWrapperInit_effect (seedWrapperEntered s)).1
  have before := (seedWrapperUpdate_effect (seedWrapperInitReturn s)).1
  have last := (seedWrapperFinal_effect (seedWrapperUpdateReturn s)).1
  have updateSP : (seedWrapperUpdateReturn s).reg 2#5 = seedWrapperContext s :=
    updated.stack.trans (before.sp.trans ((afterInit.kept 2#5 (by decide) (by decide)).trans
      (passed.sp.trans (enter_stack s 208))))
  exact ⟨(enter_keeps _ 0 10#5 (by decide)).trans (last.ctx.trans updateSP), last.sp.trans updateSP⟩

private theorem finalFrame_keeps_word (s : CPU) (sp : (seedWrapperFinalEntry s).reg 2#5 = seedWrapperContext s)
    (offset : Nat) (fit : offset + 8 ≤ 200) :
    (seedFinalizeEntered (seedWrapperFinalEntry s)).mem.read64 (seedWrapperContext s + BitVec.ofNat 64 offset) =
      (seedWrapperUpdateReturn s).mem.read64 (seedWrapperContext s + BitVec.ofNat 64 offset) := by
  have finish := (seedWrapperFinal_effect (seedWrapperUpdateReturn s)).1
  rw [← show (seedWrapperFinalEntry s).mem = (seedWrapperUpdateReturn s).mem from finish.mem]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply enter_outside
  rw [savedBase, sp]
  exact belowFrame _ _ _ (by have := j.isLt; omega) (by decide)

private theorem finalFrame_keeps_byte (s : CPU) (sp : (seedWrapperFinalEntry s).reg 2#5 = seedWrapperContext s)
    (offset : Nat) (fit : offset < 200) :
    (seedFinalizeEntered (seedWrapperFinalEntry s)).mem.read8 (seedWrapperContext s + BitVec.ofNat 64 offset) =
      (seedWrapperUpdateReturn s).mem.read8 (seedWrapperContext s + BitVec.ofNat 64 offset) := by
  have finish := (seedWrapperFinal_effect (seedWrapperUpdateReturn s)).1
  rw [← show (seedWrapperFinalEntry s).mem = (seedWrapperUpdateReturn s).mem from finish.mem]
  apply read8_of_cell
  apply enter_outside
  rw [savedBase, sp]
  exact belowFrame _ _ _ fit (by decide)

theorem seedWrapper_finalCount (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedInitInput (seedWrapperInitEntry s)) (geometry : WrapperSeedGeometry s seed)
    (saved : SeedUpdateSaved (seedWrapperUpdateEntry s)) :
    let opened := seedFinalizeEntered (seedWrapperFinalEntry s)
    opened.mem.read64 (opened.reg 10#5 + 64#64) = 32#64 := by
  have ready := seedWrapper_updateInput s seed inv geometry
  have finish := finalEntry_context s inv ready saved
  have count := (seedUpdateCall_result (seedWrapperUpdateEntry s) ready saved).count
  rw [contextCount, (wrapperUpdateEntry_view s inv).ctx] at count
  change (seedFinalizeEntered (seedWrapperFinalEntry s)).mem.read64 (_ + 64#64) = _
  rw [finish.1, finalFrame_keeps_word s finish.2 64 (by decide)]
  exact count

set_option maxRecDepth 8192 in
theorem seedWrapper_finalCopied (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedInitInput (seedWrapperInitEntry s)) (geometry : WrapperSeedGeometry s seed)
    (saved : SeedUpdateSaved (seedWrapperUpdateEntry s)) :
    SeedPrefixAvailable (seedFinalizeEntered (seedWrapperFinalEntry s)) seed := by
  let update := seedUpdateEntered (seedWrapperUpdateEntry s)
  have ready := seedWrapper_updateInput s seed inv geometry
  have finish := finalEntry_context s inv ready saved
  have copied := (seedUpdateCall_result (seedWrapperUpdateEntry s) ready saved).bytes
  have pointer : update.reg 10#5 = seedWrapperContext s := (wrapperUpdateEntry_view s inv).ctx
  have source : seedUpdateInput update = seedWrapperSource s := seedWrapper_updateSource s seed inv geometry
  intro i
  unfold seedBuffer
  rw [finish.1, ← show BitVec.ofNat 64 72 = 72#64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
    finalFrame_keeps_byte s finish.2 _ (by have := i.isLt; omega),
    BitVec.ofNat_add, ← BitVec.add_assoc]
  have data := copied i.val i.isLt
  have got : (seedWrapperUpdateReturn s).mem.read8
      (seedWrapperContext s + 72#64 + BitVec.ofNat 64 i.val) =
      update.mem.read8 (seedWrapperSource s + BitVec.ofNat 64 i.val) := by
    change (seedWrapperUpdateReturn s).mem.read8
      (contextBuffer update + BitVec.ofNat 64 i.val) = _ at data
    rw [contextBuffer, pointer, source] at data
    exact data
  rw [got, ← geometry.seedBytes i]
  have part := geometry.sourceAway i.val i.isLt
  exact read8_of_cell _ (updateEntry_outside s inv _ part.1 part.2.1 part.2.2.1)

attribute [local irreducible] seedWrapperUpdateReturn seedFinalizeEntered seedWrapperInitReturn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem ivUpdate_unchanged (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedInitInput (seedWrapperInitEntry s)) (geometry : WrapperSeedGeometry s seed)
    (saved : SeedUpdateSaved (seedWrapperUpdateEntry s)) (i : Fin 8) :
    (seedWrapperUpdateReturn s).mem.read64 (seedWrapperContext s + wordOffset i.val) = initial.words.get i := by
  let start := seedWrapperInitEntry s
  let before := seedWrapperUpdateEntry s
  let update := seedUpdateEntered before
  have initialized : SeedInitResult start (seedWrapperInitReturn s) := by
    rw [seedWrapperInitReturn]
    exact seedInitCall_result start inv
  have clear := seedWrapper_updateInput s seed inv geometry
  have updateView := wrapperUpdateEntry_view s inv
  have copied : SeedUpdateCallResult before (seedWrapperUpdateReturn s) := by
    rw [seedWrapperUpdateReturn]
    exact seedUpdateCall_result before clear saved
  have initView := (seedWrapperInit_effect (seedWrapperEntered s)).1
  have started : start.reg 10#5 = seedWrapperContext s := initView.ctx.trans (enter_stack s 208)
  have positioned : before.reg 2#5 = seedWrapperContext s := by
    have eq := (enter_stack before 0).symm.trans updateView.sp
    change before.reg 2#5 - 112#64 = seedWrapperContext s - 112#64 at eq
    have add := congrArg (· + 112#64) eq
    simpa only [BitVec.sub_add_cancel] using add
  have updating : before.mem = (seedWrapperInitReturn s).mem :=
    (seedWrapperUpdate_effect (seedWrapperInitReturn s)).1.mem
  have initWord : (seedWrapperInitReturn s).mem.read64 (seedWrapperContext s + wordOffset i.val) =
      initial.words.get i := by
    have word := initialized.words i
    rw [started] at word
    exact word
  have same :
      (seedWrapperUpdateReturn s).mem.read64 (seedWrapperContext s + wordOffset i.val) =
      before.mem.read64 (seedWrapperContext s + wordOffset i.val) := by
    apply read64_eq_of_cells
    intro j
    have numeric : ∀ (a b : Fin 8),
        8 ≤ (wordOffset a.val + BitVec.ofNat 64 b.val - 64#64).toNat ∧
        32 ≤ (wordOffset a.val + BitVec.ofNat 64 b.val - 72#64).toNat := by decide +kernel
    have room := numeric i j
    let p := seedWrapperContext s + wordOffset i.val + BitVec.ofNat 64 j.val
    have ctx : update.reg 10#5 = seedWrapperContext s := updateView.ctx
    have retained : (seedWrapperUpdateReturn s).mem.cells p = update.mem.cells p := by
      apply copied.outside p
      · rw [contextCount, ctx]
        unfold p
        rw [eqAddressOffset]
        exact room.1
      · rw [contextBuffer, ctx]
        unfold p
        rw [eqAddressOffset]
        exact room.2
    change (seedWrapperUpdateReturn s).mem.cells p = before.mem.cells p
    rw [retained]
    refine enter_outside before 0 p ?_
    rw [savedBase, positioned]
    unfold p
    rw [BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
    exact belowFrame _ _ _ (by have := i.isLt; have := j.isLt; omega) (by decide)
  exact same.trans ((congrArg (fun m : Arm64.Memory => m.read64 (seedWrapperContext s + wordOffset i.val))
    updating).trans initWord)

private theorem initialHash_fromWords (s : CPU)
    (words : ∀ i : Fin 8, s.mem.read64 (s.reg 10#5 + wordOffset i.val) = initial.words.get i) :
    inputHash s = initial := by
  let assemble (f : Fin 8 → BitVec 64) : Crypto.Reference.SHA512Block.State :=
    ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩
  have left : inputHash s = assemble (fun i => s.mem.read64 (s.reg 10#5 + wordOffset i.val)) := by
    unfold inputHash assemble
    dsimp only
    rw [show wordOffset (0 : Fin 8).val = 0#64 from rfl, BitVec.add_zero]
    rfl
  have right : assemble (fun i => initial.words.get i) = initial := by decide +kernel
  exact left.trans ((congrArg assemble (funext words)).trans right)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem seedWrapper_finalIV (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedInitInput (seedWrapperInitEntry s)) (geometry : WrapperSeedGeometry s seed)
    (saved : SeedUpdateSaved (seedWrapperUpdateEntry s)) :
    inputHash (seedFinalizeEntered (seedWrapperFinalEntry s)) = initial := by
  have ready := seedWrapper_updateInput s seed inv geometry
  have finish := finalEntry_context s inv ready saved
  apply initialHash_fromWords
  intro i
  rw [finish.1, wordOffset, finalFrame_keeps_word s finish.2 _ (by have := i.isLt; omega)]
  exact ivUpdate_unchanged s seed inv geometry saved i

end Crypto.SHA512Block.RISCV64
