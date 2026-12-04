import Proofs.KzgFrToBytes.ARMChild

namespace Crypto.Kzg.FrToBytes.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells restoreState return_code restored_register savedRegister
  writeWords writeWords_canRead writeWords_canWrite writeWords_outside writeWords_word)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)

private theorem locals_address (s : State) : locals s = (stackRegion s).base + 128#64 := by
  simp only [locals, stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem child_address (s : State) : locals s - 128#64 = (stackRegion s).base := by
  simp only [locals, stackRegion, BitVec.sub_sub]
  rfl

private theorem saved_child_address (s : State) : locals s - 96#64 = (stackRegion s).base + 32#64 := by
  simp only [locals, stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem saved_outer_address (s : State) : s.sp - 96#64 = (stackRegion s).base + 160#64 := by
  simp only [stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

def nestedMemory {base : Word} (c : Invocation base) (w : Words) :=
  let n := (stackRegion c.cpu).base
  let scratch := writeWords (frameMem (called c.cpu) 96#64) n Crypto.Kzg.FrCanonical.ARM64.oneWord 4
  writeLimbs scratch (locals c.cpu) w

theorem Invocation.nested_memory {base : Word} (c : Invocation base) {w : Words}
    (memory : (childFinish c).mem = writeLimbs (Crypto.Kzg.FrCanonical.ARM64.called c.child.cpu).mem
      (scratchRegion c.cpu).base w) : (childFinish c).mem = nestedMemory c w := by
  rw [memory, nestedMemory, (Crypto.Kzg.FrCanonical.ARM64.call_ready c.child).memory]
  change writeLimbs (writeWords (frameMem (called c.cpu) 96#64)
      ((called c.cpu).sp - 128#64) Crypto.Kzg.FrCanonical.ARM64.oneWord 4) (locals c.cpu) w = _
  rw [c.call_facts.stack, child_address]

private theorem nested_read {base : Word} {c : Invocation base} {w : Words}
    (memory : (childFinish c).mem = nestedMemory c w) {p : Word} {n : Nat}
    (h : c.cpu.mem.canRead p n = true) : (childFinish c).mem.canRead p n = true := by
  rw [memory, nestedMemory, writeLimbs, frameMem]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _
    (writeWords_canRead _ _ _ _ _ _ (c.call_facts.read h)))

private theorem nested_write {base : Word} {c : Invocation base} {w : Words}
    (memory : (childFinish c).mem = nestedMemory c w) {p : Word} {n : Nat}
    (h : c.cpu.mem.canWrite p n = true) : (childFinish c).mem.canWrite p n = true := by
  rw [memory, nestedMemory, writeLimbs, frameMem]
  simpa only [writeWords_canWrite] using c.call_facts.write h

theorem Invocation.encode_result {base : Word} {c : Invocation base} {w : Words}
    (result : Crypto.Kzg.FrCanonical.ARM64.Result c.child (childFinish c))
    (memory : (childFinish c).mem = nestedMemory c w) : EncodingFacts (childFinish c) := by
  obtain ⟨_, stack, _, out⟩ := c.child_return result
  have align : (childFinish c).spAligned = true := by
    unfold State.spAligned
    rw [stack, locals, beq_iff_eq]
    exact stack_aligned_sub c.cpu.sp 128#64 (beq_iff_eq.mp c.stackAligned) (by decide)
  have src (off : Nat) (fit : off + 8 ≤ 32) : (childFinish c).mem.canRead ((childFinish c).sp + BitVec.ofNat 64 off) 8 = true := by
    rw [stack, locals_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact nested_read memory (caller_region_read _ _ c.stackValid c.readStack _ _ (by change 128 + off + 8 ≤ 256; omega))
  have dst (off : Nat) (fit : off + 8 ≤ 32) :
      (childFinish c).mem.canWrite ((childFinish c).readReg64 .x19 + BitVec.ofNat 64 off) 8 = true := by
    rw [out]
    exact nested_write memory (caller_region_write _ _ c.outputValid c.writeOutput _ _ fit)
  exact encode_effect _ align ⟨by simpa only [BitVec.add_zero] using src 0 (by decide), src 8 (by decide),
      src 16 (by decide), src 24 (by decide)⟩
    ⟨by simpa only [BitVec.add_zero] using dst 0 (by decide), dst 8 (by decide), dst 16 (by decide), dst 24 (by decide)⟩

private theorem offset_delta (base : Word) (off start : Nat) (upper : off < 2 ^ 64) (lower : start ≤ off) :
    (base + BitVec.ofNat 64 off - (base + BitVec.ofNat 64 start)).toNat = off - start := by
  rw [bv_add_sub_add_left, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) lower, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem child_preserves_saved {base : Word} {c : Invocation base} {w : Words}
    (memory : (childFinish c).mem = nestedMemory c w) (off : Nat) (past : 160 ≤ off) (inside : off < 256) :
    (childFinish c).mem.cells ((stackRegion c.cpu).base + BitVec.ofNat 64 off) =
      (frameMem c.cpu 96#64).cells ((stackRegion c.cpu).base + BitVec.ofNat 64 off) := by
  let p := (stackRegion c.cpu).base + BitVec.ofNat 64 off
  have scratch : 32 ≤ (p - locals c.cpu).toNat := by
    rw [locals_address, show p = _ from rfl,
      show 128#64 = BitVec.ofNat 64 128 from rfl, offset_delta _ _ _ (by omega) (by omega)]
    omega
  have childFrame : 96 ≤ (p - ((called c.cpu).sp - 96#64)).toNat := by
    rw [c.call_facts.stack, saved_child_address, show p = _ from rfl,
      show 32#64 = BitVec.ofNat 64 32 from rfl, offset_delta _ _ _ (by omega) (by omega)]
    omega
  have childLocals : 32 ≤ (p - (stackRegion c.cpu).base).toNat := by
    rw [show p = _ from rfl, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
    omega
  change (childFinish c).mem.cells p = _
  rw [memory, nestedMemory, writeLimbs, writeWords_outside _ _ _ _ _ scratch,
    writeWords_outside _ _ _ _ _ childLocals, frameMem, writeWords_outside _ _ _ _ _ childFrame, c.call_facts.memory]

private theorem encoded_saved_cell {base : Word} {c : Invocation base} {w : Words}
    (result : Crypto.Kzg.FrCanonical.ARM64.Result c.child (childFinish c))
    (memory : (childFinish c).mem = nestedMemory c w)
    (enc : EncodingFacts (childFinish c)) (off : Nat) (past : 160 ≤ off) (inside : off < 256) :
    (encoded (childFinish c)).mem.cells ((stackRegion c.cpu).base + BitVec.ofNat 64 off) =
      (frameMem c.cpu 96#64).cells ((stackRegion c.cpu).base + BitVec.ofNat 64 off) := by
  have position := caller_region_contains_offset _ c.stackValid off inside
  have outside : ¬(outputRegion c.cpu).Contains ((stackRegion c.cpu).base + BitVec.ofNat 64 off) :=
    fun hit => c.stackOutput _ ⟨position, hit⟩
  rw [enc.memory, (c.child_return result).2.2.2, writeLimbs,
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.outputValid _ outside)]
  exact child_preserves_saved memory off past inside

def released (s : State) := Crypto.Kzg.FrCanonical.ARM64.released s

def finished {base : Word} (c : Invocation base) := runDecoded restore (encoded (childFinish c))

theorem Invocation.restore_grants {base : Word} {c : Invocation base} {w : Words}
    (result : Crypto.Kzg.FrCanonical.ARM64.Result c.child (childFinish c))
    (memory : (childFinish c).mem = nestedMemory c w) (enc : EncodingFacts (childFinish c)) :
    let leave := released (encoded (childFinish c))
    leave.sp = c.cpu.sp - 96#64 ∧ leave.spAligned = true ∧
      ∀ i : Fin 12, leave.mem.canRead (leave.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  let post := encoded (childFinish c)
  have ready : (released post).sp = c.cpu.sp - 96#64 := by
    change post.sp + 32#64 = _
    rw [show post.sp = _ from enc.stack, (c.child_return result).2.1]
    simp only [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have align := Crypto.Kzg.FrCanonical.ARM64.release_aligned post ready
    (stack_aligned_sub c.cpu.sp 96#64 (beq_iff_eq.mp c.stackAligned) (by decide))
  have readable (i : Fin 12) : (released post).mem.canRead ((released post).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [ready, saved_outer_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    change post.mem.canRead _ 8 = true
    rw [show post.mem = _ from enc.memory, writeLimbs]
    apply writeWords_canRead
    exact nested_read memory (caller_region_read _ _ c.stackValid c.readStack _ _
      (by change 160 + 8 * i.val + 8 ≤ 256; have := i.isLt; omega))
  exact ⟨ready, align, readable⟩

theorem Invocation.restores {base : Word} {c : Invocation base} {w : Words}
    (result : Crypto.Kzg.FrCanonical.ARM64.Result c.child (childFinish c))
    (memory : (childFinish c).mem = nestedMemory c w) (enc : EncodingFacts (childFinish c)) :
    finished c = restoreState (released (encoded (childFinish c))) 96#64 := by
  let post := encoded (childFinish c)
  obtain ⟨_, align, readable⟩ := c.restore_grants result memory enc
  change runDecoded ([Arm64.Instr.addSubImm .W64 .ADD .sp .sp 32 false] ++
      Crypto.HMACSHA256.ARM64.restoreCode 96#64) post = restoreState (released post) 96#64
  rw [Crypto.Poly1305.ARM64.run_append, Crypto.Kzg.FrCanonical.ARM64.release_effect]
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
    (result : Crypto.Kzg.FrCanonical.ARM64.Result c.child (childFinish c))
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

end Crypto.Kzg.FrToBytes.ARM64
