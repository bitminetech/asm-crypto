import Proofs.SHA512OneShot.ARM64CallerExtraBlock

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (firstPadBlock)
open Crypto.ARM64.Imported (runDecoded address_delta)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_byte writeWords_canRead writeWords_canWrite)

abbrev Invocation.preparedLength {base : Word} (call : Invocation base) :=
  finalPrepared (callerFinalizeStarted call.view call.message) (BitVec.ofNat 64 call.message.bytes.size)

structure PreparedLengthMemory (s t : Arm64.State) (n : Nat) : Prop where
  short : n < 112 → t.mem = s.mem
  zeros : 112 ≤ n → ∀ j < 112, t.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 j) = 0#8
  canRead : ∀ p width, s.mem.canRead p width = true → t.mem.canRead p width = true
  canWrite : ∀ p width, s.mem.canWrite p width = true → t.mem.canWrite p width = true
  status : t.status = s.status

private theorem clearWords_zero (m : Arm64.Memory) (buf : Word) (j : Nat) (fits : j < 112) :
    (Crypto.HMACSHA256.ARM64.writeWords m buf (fun _ => 0#64) 14).read8 (buf + BitVec.ofNat 64 j) = 0#8 := by
  let i := j / 8
  let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have num : 8 * i + k.val = j := by dsimp [i, k]; omega
  have loc : buf + BitVec.ofNat 64 j = buf + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, num]
  rw [loc, writeWords_byte _ _ _ 14 i k (by dsimp [i]; omega) (by decide)]
  exact (show ∀ k : Fin 8, (0#64).extractLsb' (8 * k.val) 8 = 0#8 by decide +kernel) k

private theorem clearIndexSlot (s : Arm64.State) :
    (runDecoded clearIndex s).readReg64 .x10 = 0#64 ∧
      (runDecoded clearIndex s).mem = s.mem ∧
      (runDecoded clearIndex s).readReg64 .x21 = s.readReg64 .x21 := ⟨rfl, rfl, rfl⟩

theorem linkedFinished {s t : Arm64.State} {events} (path : LinkedReplay s events t) :
    t.status = .Running := by
  induction path with
  | nil _ h => exact h
  | step _ _ _ _ _ ih => exact ih

private theorem clearIndexStatus (s : Arm64.State) : (runDecoded clearIndex s).status = s.status := rfl

set_option maxRecDepth 8192 in
theorem callerPreparedLength_memory {base : Word} (call : Invocation base) :
    PreparedLengthMemory call.padded call.preparedLength ((BitVec.ofNat 64 call.message.bytes.size).toNat % 128) := by
  let s := call.padded
  let count := BitVec.ofNat 64 call.message.bytes.size
  let n := count.toNat % 128
  let t := call.preparedLength
  have ready := callerPrepareLength call
  have guard := padBranch_effect s count ready.bytes
  have eq : t = prepareLength s n := rfl
  by_cases short : n < 112
  · have result : t.mem = s.mem := by
      rw [eq, prepareLength, if_pos short, show (decidePadding s).mem = _ from guard.memory]
    refine ⟨fun _ => result, fun h => False.elim ((Nat.not_le_of_gt short) h),
      fun p bytes grant => result.symm ▸ grant, fun p bytes grant => result.symm ▸ grant, ?_⟩
    rw [show call.preparedLength = _ from eq, prepareLength, if_pos short]
    exact guard.status
  · have long := Nat.le_of_not_gt short
    let branch := decidePadding s
    let called := enterExtraBlock s
    let back := returnExtraBlock s
    let opened := clearAfterExtra s
    have native := extraCall_effect branch
    have result := runCompressor_result [firstPadBlock call.message.bytes.data] called (ready.prepared long) native.count
    have stack := clearIndexSlot back
    have proof := clearPrefix_effect opened stack.1 (ready.grant long) 14 (by decide)
    obtain ⟨_, path⟩ := callerExtraPath call long
    have mem : t.mem = Crypto.HMACSHA256.ARM64.writeWords back.mem (s.readReg64 .x21) (fun _ => 0#64) 14 := by
      have recovered : back.readReg64 .x21 = called.readReg64 .x21 := result.registers.regs 21 (by decide)
      have ptr : opened.readReg64 .x21 = s.readReg64 .x21 :=
        stack.2.2.trans (recovered.trans (native.buffer.trans guard.buffer))
      rw [eq, prepareLength, if_neg short, show (clearPrefix opened 14).mem = _ from proof.memory,
        show opened.mem = back.mem from stack.2.1, ptr]
    refine ⟨fun contrary => False.elim (short contrary), ?_, ?_, ?_, ?_⟩
    · intro _ j fits
      rw [show call.preparedLength.mem = _ from mem]
      exact clearWords_zero _ _ j fits
    · intro p bytes grant
      rw [show call.preparedLength.mem = _ from mem]
      apply writeWords_canRead
      exact path.keepsReadable p bytes (by rw [show called.mem = _ from native.memory, show branch.mem = _ from guard.memory]; exact grant)
    · intro p bytes grant
      rw [show call.preparedLength.mem = _ from mem, writeWords_canWrite]
      exact path.keepsWritable p bytes (by rw [show called.mem = _ from native.memory, show branch.mem = _ from guard.memory]; exact grant)
    · rw [show call.preparedLength = _ from eq, prepareLength, if_neg short]
      have pad := padBlock_result _ _ (callerPadInput call)
      have alive : s.status = .Running := pad.status.trans (callerFinalizeSite call).live
      exact proof.status.trans ((clearIndexStatus back).trans ((linkedFinished path).trans alive.symm))

structure PreparedLengthSite {base : Word} (call : Invocation base) : Prop where
  pc : call.preparedLength.pc = base + 512#64
  stack : call.preparedLength.sp = call.view.sp - 400#64
  context : call.preparedLength.readReg64 .x19 = call.view.sp - 304#64
  output : call.preparedLength.readReg64 .x20 = call.view.readReg64 .x1
  buffer : call.preparedLength.readReg64 .x21 = call.view.sp - 304#64 + 72#64
  grants : LengthGrants call.preparedLength (BitVec.ofNat 64 call.message.bytes.size)

private theorem belowBuffer (ctx : Word) (j : Fin 8) :
    128 ≤ (ctx + 64#64 + BitVec.ofNat 64 j.val - (ctx + 72#64)).toNat := by
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm ctx, BitVec.add_sub_cancel]
  exact (show ∀ j : Fin 8, 128 ≤ (64#64 + BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) j

set_option maxRecDepth 8192 in
theorem callerPreparedLength_site {base : Word} (call : Invocation base) : PreparedLengthSite call := by
  let t := call.preparedLength
  let s := call.padded
  let count := BitVec.ofNat 64 call.message.bytes.size
  let ctx := call.view.sp - 304#64
  have final := callerFinalizeSite call
  have prep := callerPrepareLength call
  have pad := padBlock_result _ _ (callerPadInput call)
  have opt := prepareLength_result s count (firstPadBlock call.message.bytes.data) prep
  have cell := callerPreparedLength_memory call
  have pc : s.pc = base + 464#64 := by rw [show s.pc = _ from pad.pc, final.pc, BitVec.add_assoc]; rfl
  have work : s.sp - 640#64 = call.memory.frame.base := by
    rw [show s.sp = _ from pad.stack, final.stack, BitVec.sub_sub]
    rfl
  have hash : s.readReg64 .x19 = ctx := pad.context.trans final.context
  have buffer : s.readReg64 .x21 = ctx + 72#64 := pad.buffer.trans final.buffer
  have c : t.readReg64 .x19 = ctx := opt.context.trans hash
  have buf : t.readReg64 .x21 = ctx + 72#64 := opt.buffer.trans buffer
  have root : ctx = call.memory.frame.base + 736#64 := by
    change call.view.sp - 304#64 = call.view.sp - 1040#64 + 736#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  refine ⟨?_, opt.stack.trans (pad.stack.trans final.stack), c, opt.output.trans (pad.output.trans final.destination),
    buf, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [show call.preparedLength.pc = _ from opt.cursor, pc, BitVec.add_assoc]
    rfl
  · change t.mem.read64 (t.readReg64 .x19 + 64#64) = count
    rw [c, ← show (callerFinalizeStarted call.view call.message).mem.read64 (ctx + 64#64) = count from
      (by rw [← show (callerFinalizeStarted call.view call.message).readReg64 .x19 = ctx from final.context]; exact (callerPadInput call).marker.stored)]
    apply read64_eq_of_cells
    intro j
    let p := ctx + 64#64 + BitVec.ofNat 64 j.val
    have pHere : p = call.memory.frame.base + BitVec.ofNat 64 (800 + j.val) := by
      unfold p
      rw [root, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc 736#64 64#64,
        ← show BitVec.ofNat 64 800 = 736#64 + 64#64 from rfl,
        ← BitVec.ofNat_add]
    have packed : 640 ≤ (p - call.memory.frame.base).toNat := by
      rw [pHere, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      omega
    have separate : 64 ≤ (p - ctx).toNat := by
      unfold p
      rw [BitVec.add_assoc, address_delta]
      exact (show ∀ j : Fin 8, 64 ≤ (64#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) j
    have past := belowBuffer ctx j
    have earlier : t.mem.cells p = s.mem.cells p := opt.outside p (fun _ => by rw [work]; exact packed)
      (by rw [hash]; exact separate) (by rw [buffer]; exact (by decide : 112 ≤ 128).trans past)
    exact earlier.trans (pad.outside p (by rw [final.buffer]; exact past))
  · rw [c, root, BitVec.add_assoc]
    apply cell.canRead
    apply pad.canRead
    exact finalStarted_keepsRead call _ _ (call.spanRead call.memory.frame call.caller.memory.frameValid
      (fun _ h => .inr (.inr (.inl h))) 800 8 (by change 800 + 8 ≤ 1040; decide))
  · rw [buf, root, BitVec.add_assoc, BitVec.add_assoc]
    apply cell.canWrite
    rw [pad.canWrite]
    exact finalStarted_keepsWrite call _ _ (call.spanWrite call.memory.frame call.caller.memory.frameValid
      (fun _ h => .inr h) 920 8 (by change 920 + 8 ≤ 1040; decide))
  · rw [buf, root, BitVec.add_assoc, BitVec.add_assoc]
    apply cell.canWrite
    rw [pad.canWrite]
    exact finalStarted_keepsWrite call _ _ (call.spanWrite call.memory.frame call.caller.memory.frameValid
      (fun _ h => .inr h) 928 8 (by change 928 + 8 ≤ 1040; decide))

end Crypto.SHA512OneShot.ARM64
