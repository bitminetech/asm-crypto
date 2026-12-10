import Proofs.BlsFpToBytes.ARMStandardEncoding
import Proofs.BlsFpToBytes.ARMStandardChild

namespace Crypto.BlsFpToBytes.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells restoreState return_code restored_register savedRegister
  writeWords writeWords_canRead writeWords_canWrite writeWords_outside writeWords_word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpCanonical.ARM64.StandardCall (FrameRestored)

private theorem locals_address (s : State) : locals s = (stackRegion s).base + 176#64 := by
  simp only [locals, stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem saved_outer_address (s : State) : s.sp - 96#64 = (stackRegion s).base + 224#64 := by
  simp only [stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

def nestedMemory {base : Word} (c : Invocation base) (w : Words) :=
  let n := (stackRegion c.cpu).base
  let child := frameMem (called c.cpu) 96#64
  let literal := writeWords child (n + 32#64) Crypto.BlsFpCanonical.ARM64.StandardCall.oneWord 6
  let multiplier := writeWords literal n
    (Crypto.BlsFpMul.ARM64.saveWord (Crypto.BlsFpCanonical.ARM64.StandardCall.called (called c.cpu))) 4
  Crypto.BlsFpNeg.ARM64.writeWords multiplier (locals c.cpu) w

theorem Invocation.nested_memory {base : Word} (c : Invocation base) {w : Words}
    (memory : (childFinish c).mem = Crypto.BlsFpNeg.ARM64.writeWords
      (Crypto.BlsFpMul.ARM64.frameMemory (Crypto.BlsFpCanonical.ARM64.StandardCall.called c.child.cpu))
      (scratchRegion c.cpu).base w) : (childFinish c).mem = nestedMemory c w := by
  have ready := Crypto.BlsFpCanonical.ARM64.StandardCall.call_ready c.child
  have stack : (Crypto.BlsFpCanonical.ARM64.StandardCall.called (called c.cpu)).sp - 32#64 =
      (stackRegion c.cpu).base := by
    change (Crypto.BlsFpCanonical.ARM64.StandardCall.called c.child.cpu).sp - 32#64 = _
    rw [ready.stack]
    change ((called c.cpu).sp - 144#64) - 32#64 = _
    rw [c.call_facts.stack, locals, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have literal : Crypto.BlsFpCanonical.ARM64.StandardCall.locals c.child.cpu =
      (stackRegion c.cpu).base + 32#64 := by
    change Crypto.BlsFpCanonical.ARM64.StandardCall.locals (called c.cpu) = _
    unfold Crypto.BlsFpCanonical.ARM64.StandardCall.locals
    rw [c.call_facts.stack, locals]
    simp only [stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [memory, nestedMemory, Crypto.BlsFpMul.ARM64.frameMemory]
  change Crypto.BlsFpNeg.ARM64.writeWords
      (writeWords (Crypto.BlsFpCanonical.ARM64.StandardCall.called (called c.cpu)).mem
        ((Crypto.BlsFpCanonical.ARM64.StandardCall.called (called c.cpu)).sp - 32#64) _ 4)
      (locals c.cpu) w = _
  rw [stack, show (Crypto.BlsFpCanonical.ARM64.StandardCall.called (called c.cpu)).mem = _ from ready.memory, literal]
  rfl

private theorem nested_read {base : Word} {c : Invocation base} {w : Words}
    (memory : (childFinish c).mem = nestedMemory c w) {p : Word} {n : Nat}
    (h : c.cpu.mem.canRead p n = true) : (childFinish c).mem.canRead p n = true := by
  rw [memory, nestedMemory, Crypto.BlsFpNeg.ARM64.writeWords, frameMem]
  apply writeWords_canRead
  apply writeWords_canRead
  apply writeWords_canRead
  apply writeWords_canRead
  exact c.call_facts.read h

private theorem nested_write {base : Word} {c : Invocation base} {w : Words}
    (memory : (childFinish c).mem = nestedMemory c w) {p : Word} {n : Nat}
    (h : c.cpu.mem.canWrite p n = true) : (childFinish c).mem.canWrite p n = true := by
  rw [memory, nestedMemory, Crypto.BlsFpNeg.ARM64.writeWords, frameMem]
  simpa only [writeWords_canWrite] using c.call_facts.write h

theorem Invocation.encode_result {base : Word} {c : Invocation base} {w : Words}
    (result : Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c))
    (memory : (childFinish c).mem = nestedMemory c w) : EncodingFacts (childFinish c) := by
  obtain ⟨_, stack, _, out⟩ := c.child_return result
  have align : (childFinish c).spAligned = true := by
    unfold State.spAligned
    rw [stack, locals, beq_iff_eq]
    exact stack_aligned_sub c.cpu.sp 144#64 (beq_iff_eq.mp c.stackAligned) (by decide)
  have src (off : Nat) (fit : off + 8 ≤ 48) :
      (childFinish c).mem.canRead ((childFinish c).sp + BitVec.ofNat 64 off) 8 = true := by
    rw [stack, locals_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact nested_read memory (caller_region_read _ _ c.stackValid c.readStack _ _
      (by change 176 + off + 8 ≤ 320; omega))
  have dst (i : Fin 6) :
      (childFinish c).mem.canWrite ((childFinish c).readReg64 .x19 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [out]
    exact nested_write memory (caller_region_write _ _ c.outputValid c.writeOutput _ _
      (by change 8 * i.val + 8 ≤ 48; have := i.isLt; omega))
  exact encode_effect _ align ⟨by simpa only [BitVec.add_zero] using src 0 (by decide),
    src 8 (by decide), src 16 (by decide), src 24 (by decide), src 32 (by decide), src 40 (by decide)⟩ dst

private theorem offset_delta (base : Word) (off start : Nat) (upper : off < 2 ^ 64) (lower : start ≤ off) :
    (base + BitVec.ofNat 64 off - (base + BitVec.ofNat 64 start)).toNat = off - start := by
  rw [bv_add_sub_add_left, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) lower, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem child_preserves_saved {base : Word} {c : Invocation base} {w : Words}
    (memory : (childFinish c).mem = nestedMemory c w) (off : Nat) (past : 224 ≤ off) (inside : off < 320) :
    (childFinish c).mem.cells ((stackRegion c.cpu).base + BitVec.ofNat 64 off) =
      (frameMem c.cpu 96#64).cells ((stackRegion c.cpu).base + BitVec.ofNat 64 off) := by
  let n := (stackRegion c.cpu).base
  let p := n + BitVec.ofNat 64 off
  have separation (start extent : Nat) (fit : start + extent ≤ 224) :
      extent ≤ (p - (n + BitVec.ofNat 64 start)).toNat := by
    rw [show p = _ from rfl, offset_delta _ _ _ (by omega) (by omega)]
    omega
  have saved : (called c.cpu).sp - 96#64 = n + 80#64 := by
    rw [c.call_facts.stack, locals]
    simp only [n, stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  change (childFinish c).mem.cells p = _
  rw [memory, nestedMemory, Crypto.BlsFpNeg.ARM64.writeWords, locals_address,
    writeWords_outside _ _ _ _ _ (separation 176 48 (by decide)),
    writeWords_outside _ _ _ _ _ (by simpa using separation 0 32 (by decide)),
    writeWords_outside _ _ _ _ _ (separation 32 48 (by decide)),
    frameMem, saved, writeWords_outside _ _ _ _ _ (separation 80 96 (by decide)), c.call_facts.memory]

private theorem encoded_saved_cell {base : Word} {c : Invocation base} {w : Words}
    (result : Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c))
    (memory : (childFinish c).mem = nestedMemory c w)
    (enc : EncodingFacts (childFinish c)) (off : Nat) (past : 224 ≤ off) (inside : off < 320) :
    (encoded (childFinish c)).mem.cells ((stackRegion c.cpu).base + BitVec.ofNat 64 off) =
      (frameMem c.cpu 96#64).cells ((stackRegion c.cpu).base + BitVec.ofNat 64 off) := by
  have position := caller_region_contains_offset _ c.stackValid off inside
  have outside : ¬(outputRegion c.cpu).Contains ((stackRegion c.cpu).base + BitVec.ofNat 64 off) :=
    fun hit => c.stackOutput _ ⟨position, hit⟩
  rw [enc.memory, (c.child_return result).2.2.2, Crypto.BlsFpNeg.ARM64.writeWords,
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.outputValid _ outside)]
  exact child_preserves_saved memory off past inside

def released (s : State) := Crypto.BlsFpCanonical.ARM64.StandardCall.released s

def finished {base : Word} (c : Invocation base) := runDecoded restore (encoded (childFinish c))

theorem Invocation.restore_grants {base : Word} {c : Invocation base} {w : Words}
    (result : Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c))
    (memory : (childFinish c).mem = nestedMemory c w) (enc : EncodingFacts (childFinish c)) :
    let leave := released (encoded (childFinish c))
    leave.sp = c.cpu.sp - 96#64 ∧ leave.spAligned = true ∧
      ∀ i : Fin 12, leave.mem.canRead (leave.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  let post := encoded (childFinish c)
  have ready : (released post).sp = c.cpu.sp - 96#64 := by
    change post.sp + 48#64 = _
    rw [show post.sp = _ from enc.stack, (c.child_return result).2.1]
    simp only [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have align := Crypto.BlsFpCanonical.ARM64.StandardCall.release_aligned post ready
    (stack_aligned_sub c.cpu.sp 96#64 (beq_iff_eq.mp c.stackAligned) (by decide))
  have readable (i : Fin 12) : (released post).mem.canRead ((released post).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [ready, saved_outer_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    change post.mem.canRead _ 8 = true
    rw [show post.mem = _ from enc.memory, Crypto.BlsFpNeg.ARM64.writeWords]
    apply writeWords_canRead
    exact nested_read memory (caller_region_read _ _ c.stackValid c.readStack _ _
      (by change 224 + 8 * i.val + 8 ≤ 320; have := i.isLt; omega))
  exact ⟨ready, align, readable⟩

theorem Invocation.restores {base : Word} {c : Invocation base} {w : Words}
    (result : Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c))
    (memory : (childFinish c).mem = nestedMemory c w) (enc : EncodingFacts (childFinish c)) :
    finished c = restoreState (released (encoded (childFinish c))) 96#64 := by
  let post := encoded (childFinish c)
  obtain ⟨_, align, readable⟩ := c.restore_grants result memory enc
  change runDecoded ([Arm64.Instr.addSubImm .W64 .ADD .sp .sp 48 false] ++
      Crypto.HMACSHA256.ARM64.restoreCode 96#64) post = restoreState (released post) 96#64
  rw [Crypto.Poly1305.ARM64.run_append, Crypto.BlsFpCanonical.ARM64.StandardCall.release_effect]
  exact return_code _ _ align readable

structure ReturnFacts {base : Word} (c : Invocation base) : Prop where
  saves : ∀ i : Fin 12, (finished c).readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  stack : (finished c).sp = c.cpu.sp
  pc : (finished c).pc = c.cpu.readReg64 .lr
  status : (finished c).status = .Running
  memory : (finished c).mem = (encoded (childFinish c)).mem

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem Invocation.return_facts {base : Word} {c : Invocation base} {w : Words}
    (result : Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c))
    (memory : (childFinish c).mem = nestedMemory c w) (enc : EncodingFacts (childFinish c)) : ReturnFacts c := by
  let post := encoded (childFinish c)
  let leave := released post
  have exit := c.restores result memory enc
  have sp : leave.sp = c.cpu.sp - 96#64 := (c.restore_grants result memory enc).1
  have saved (i : Fin 12) : leave.mem.read64 (leave.sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
    rw [sp]
    change post.mem.read64 _ = _
    have word := writeWords_word c.cpu.mem (c.cpu.sp - 96#64) (fun j => c.cpu.readReg64 (savedRegister j)) 12 i.val i.isLt (by decide)
    refine (read64_eq_of_cells (m := post.mem) (n := frameMem c.cpu 96#64) _ ?_).trans word
    intro j
    rw [saved_outer_address, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact encoded_saved_cell result memory enc _ (by omega) (by have := i.isLt; have := j.isLt; omega)
  have stack : (restoreState leave 96#64).sp = c.cpu.sp := by
    change leave.sp + 96#64 = _
    rw [sp, BitVec.sub_add_cancel]
  have pc : (restoreState leave 96#64).pc = c.cpu.readReg64 .lr := saved 1
  have status : (restoreState leave 96#64).status = .Running := enc.status.trans result.running
  have unchanged : (restoreState leave 96#64).mem = post.mem := rfl
  exact ⟨fun i => (congrArg (fun s => s.readReg64 (savedRegister i.val)) exit).trans
      ((restored_register leave 96#64 i).trans (saved i)),
    (congrArg State.sp exit).trans stack, (congrArg State.pc exit).trans pc,
    (congrArg State.status exit).trans status, (congrArg State.mem exit).trans unchanged⟩

end Crypto.BlsFpToBytes.ARM64.StandardCall
