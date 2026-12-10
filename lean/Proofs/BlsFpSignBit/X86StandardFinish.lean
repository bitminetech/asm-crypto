import Proofs.BlsFpSignBit.X86StandardBody
import Proofs.BlsFpSignBit.X86StandardChild

namespace Crypto.BlsFpSignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.BlsFpSignBit.Standard
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word frame_saved_memory
  frame_saved_outside store64_outside returnCode return_run restoredState restored_stack_and_link
  restored_live restored_register restored_status)
open Crypto.BlsFpCanonical.X86_64.StandardCall (stack locals nestedEntry multiplyBase)
open Crypto.BlsFpMul.X86_64.StandardCall (readLimbs)
open Crypto.X86_64 (savedReg read64_write64)
open Crypto.BlsFpNeg (modulusWords)

def marked (s : Cpu) : Cpu := step mark s

theorem marked_facts (s : Cpu) (live : s.ms = none) :
    (marked s).mem = s.mem ∧ (marked s).regs.get .rsp = s.regs.get .rsp ∧
    (marked s).regs.get .rax = 0#64 ∧ (marked s).ms = none := by
  unfold marked mark
  rw [step_and_reg_op .d .rax false (.imm 0) live rfl]
  simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, Cpu.getReg,
    Cpu.readOperand, Value.trunc, Value.writeView, live]

def finished {base : Val} (c : Invocation base) : Cpu := execute afterCall (childFinish c)

structure ReturnFacts {base : Val} (c : Invocation base) : Prop where
  memory : (finished c).mem = (signed (childFinish c)).mem
  statusCode : (finished c).regs.get .rax = 0#64
  pc : (finished c).rip = c.cpu.mem.readSize .q (stack c.cpu)
  stack : (finished c).regs.get .rsp = stack c.cpu + 8#64
  live : (finished c).ms = none
  saved : ∀ i : Fin 6, (finished c).regs.get (savedReg i) = c.cpu.regs.get (savedReg i)

abbrev ChildResult {base : Val} (c : Invocation base) :=
  Crypto.BlsFpCanonical.X86_64.StandardCall.Result c.child (childFinish c)

theorem pool_location (base : Val) : (constantsRegion base).base = base + 68816#64 := by rfl

theorem Invocation.modulus_at_return {base : Val} (c : Invocation base) (result : ChildResult c) :
    readLimbs (childFinish c).mem (modulusPointer (childFinish c)) = modulusWords := by
  let pool := constantsRegion base
  have retained (off : Nat) (fits : off + 8 ≤ 56) :
      (childFinish c).mem.readSize .q (pool.base + BitVec.ofNat 64 off) =
        (called c.cpu).mem.readSize .q (pool.base + BitVec.ofNat 64 off) := by
    apply Mem.readN_congr _ _ _ 8
    intro i width
    let p := pool.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i
    have inside : pool.Contains p := by
      dsimp only [p]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.constantsValid _ (by change off + i < 56; omega)
    exact Crypto.BlsFpCanonical.X86_64.StandardCall.outside_writes c.child p
      (fun out => c.stackConstants p ⟨owned_wide _ _ ((scratch_room c).2 p (by change (Crypto.BlsFpCanonical.X86_64.StandardCall.outputRegion (called c.cpu)).Contains p at out; rw [output_ptr c] at out; exact out)), inside⟩)
      (fun stk => c.stackConstants p ⟨owned_wide _ _ (child_owned c p stk), inside⟩)
  have point : modulusPointer (childFinish c) = pool.base := by
    rw [modulusPointer_bits, (c.child_return result).1, continueAt, pool_location, BitVec.add_assoc]
    rfl
  rw [point]
  calc
    _ = readLimbs (called c.cpu).mem pool.base := by
      unfold readLimbs
      rw [show (childFinish c).mem.readSize .q pool.base = (called c.cpu).mem.readSize .q pool.base from
          by simpa only [BitVec.add_zero] using retained 0 (by decide),
        retained 8 (by decide), retained 16 (by decide), retained 24 (by decide),
        retained 32 (by decide), retained 40 (by decide)]
    _ = _ := by
      have word (off : Nat) (fits : off + 8 ≤ 56) := c.read_word _ c.constantsValid c.stackConstants off fits
      unfold readLimbs
      rw [show (called c.cpu).mem.readSize .q pool.base = c.cpu.mem.readSize .q pool.base from by simpa only [BitVec.add_zero] using word 0 (by decide), word 8 (by decide), word 16 (by decide), word 24 (by decide), word 32 (by decide), word 40 (by decide)]
      exact c.parentModulus

theorem Invocation.sign_facts {base : Val} (c : Invocation base) (result : ChildResult c) :
    SignFacts (childFinish c) :=
  sign_effect _ (c.child_return result).2.2.1 (c.modulus_at_return result)

theorem Invocation.sign_outside {base : Val} (c : Invocation base) (result : ChildResult c) (p : Val)
    (other : ¬(outputRegion c.cpu).Contains p) :
    (signed (childFinish c)).mem.read p = (childFinish c).mem.read p := by
  rw [(c.sign_facts result).memory, (c.child_return result).2.2.2]
  exact store64_outside _ _ _ _ (caller_outside_delta _ c.outputValid p other)

private theorem saves_address (s : Cpu) : savedBase s = (wideStack s).base + 232#64 := by
  simp only [savedBase, wideStack, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem parent_save_byte {base : Val} (c : Invocation base) (result : ChildResult c)
    (off : Nat) (bound : off < 56) :
    (signed (childFinish c)).mem.read (savedBase c.cpu + BitVec.ofNat 64 off) =
      (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).read (savedBase c.cpu + BitVec.ofNat 64 off) := by
  let p := savedBase c.cpu + BitVec.ofNat 64 off
  have pos : p = (wideStack c.cpu).base + BitVec.ofNat 64 (232 + off) := by
    simp only [p, saves_address, BitVec.ofNat_add, BitVec.add_assoc]
  have inStack : (wideStack c.cpu).Contains p := by
    rw [pos]
    exact caller_region_contains_offset _ c.stackValid _ (by change 232 + off < 288; omega)
  have addr : p.toNat = (wideStack c.cpu).base.toNat + 232 + off := by
    have limit := c.stackValid
    change (wideStack c.cpu).base.toNat + 288 ≤ 2 ^ 64 at limit
    rw [pos, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 232 + off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (wideStack c.cpu).base.toNat + (232 + off) < 2 ^ 64)]
    omega
  have childOutput : ¬(Crypto.BlsFpCanonical.X86_64.StandardCall.outputRegion c.child.cpu).Contains p := by
    change ¬(Crypto.BlsFpCanonical.X86_64.StandardCall.outputRegion (called c.cpu)).Contains p
    rw [output_ptr]
    intro h
    have outer := c.stackValid
    change (wideStack c.cpu).base.toNat + 288 ≤ 2 ^ 64 at outer
    have scratch : (scratchRegion c.cpu).base = (wideStack c.cpu).base + 176#64 := by
      simp only [scratchRegion, locals, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have hi := h.2
    change p.toNat < (scratchRegion c.cpu).base.toNat + 48 at hi
    have add : ((wideStack c.cpu).base + 176#64).toNat = (wideStack c.cpu).base.toNat + 176 := by
      rw [BitVec.toNat_add]
      change (_ + 176) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    rw [scratch, add, addr] at hi
    omega
  have childStack : ¬(Crypto.BlsFpCanonical.X86_64.StandardCall.ownedStack c.child.cpu).Contains p := by
    change ¬(Crypto.BlsFpCanonical.X86_64.StandardCall.ownedStack (called c.cpu)).Contains p
    unfold Crypto.BlsFpCanonical.X86_64.StandardCall.ownedStack
    rw [child_stack c]
    intro h
    have hi : p.toNat < (wideStack c.cpu).base.toNat + 168 := h.2
    omega
  have savedAway : 8 ≤ (p - nestedEntry c.cpu).toNat := by
    rw [pos, call_address, Crypto.ARM64.Imported.bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 232 + off < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 168 < 2 ^ 64)]
    omega
  rw [c.sign_outside result _ (fun h => c.stackOutput p ⟨inStack, h⟩)]
  exact (Crypto.BlsFpCanonical.X86_64.StandardCall.outside_writes c.child p childOutput childStack).trans (by
    change (called c.cpu).mem.read p = _
    rw [c.ready.memory, store64_outside _ _ _ _ savedAway])

private theorem parent_save_word {base : Val} (c : Invocation base) (result : ChildResult c)
    (off : Nat) (bound : off + 8 ≤ 56) :
    (signed (childFinish c)).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 off) =
      (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).readSize .q (savedBase c.cpu + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j byte
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact parent_save_byte c result _ (by omega)

private theorem original_link {base : Val} (c : Invocation base) :
    (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).readSize .q (stack c.cpu) =
      c.cpu.mem.readSize .q (stack c.cpu) := by
  apply Mem.readN_congr _ _ _ 8
  intro i fits
  have atLink : savedBase c.cpu + 48#64 = stack c.cpu := BitVec.sub_add_cancel _ _
  have place : stack c.cpu + BitVec.ofNat 64 i = savedBase c.cpu + BitVec.ofNat 64 (48 + i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, atLink]
  have later : 48 ≤ (stack c.cpu + BitVec.ofNat 64 i - savedBase c.cpu).toNat := by
    rw [place, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + i < 2 ^ 64)]
    omega
  have outside := frame_saved_outside .key c.cpu _ later
  rw [frame_saved_memory] at outside
  exact outside

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem Invocation.return_facts {base : Val} (c : Invocation base) (result : ChildResult c) : ReturnFacts c := by
  let signedState := signed (childFinish c)
  let mid := marked signedState
  have sign := c.sign_facts result
  have marked := marked_facts signedState sign.live
  have saves : mid.regs.get .rsp + 56#64 = savedBase c.cpu := by
    rw [marked.2.1, sign.stack, (c.child_return result).2.1, locals, stack, savedBase]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have link : mid.regs.get .rsp + 56#64 + 48#64 = stack c.cpu := by
    rw [saves]
    exact BitVec.sub_add_cancel _ _
  have live := marked.2.2.2
  have word : mid.mem.readSize .q (mid.regs.get .rsp + 56#64 + 48#64) = c.cpu.mem.readSize .q (stack c.cpu) := by
    rw [saves, marked.1, parent_save_word c result 48 (by decide),
      show savedBase c.cpu + 48#64 = stack c.cpu from BitVec.sub_add_cancel _ _]
    exact original_link c
  have shape : finished c = restoredState mid 56#64 4 := by
    have split : afterCall = signCode ++ [mark] ++ returnCode 56 4 := by
      simp only [afterCall, signCode, List.append_assoc, List.cons_append, List.nil_append]
    unfold finished
    rw [split, execute_append, execute_append]
    change execute (returnCode 56 4) mid = _
    exact return_run mid 56#64 4 live (by rw [word]; exact c.returnCanonical)
  obtain ⟨sp, ip, mem⟩ := restored_stack_and_link mid 56#64 4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [shape]
  · exact mem.trans marked.1
  · exact (restored_status _ _ _).trans marked.2.2.1
  · exact ip.trans word
  · rw [sp]
    calc
      _ = (mid.regs.get .rsp + 56#64 + 48#64) + 8#64 := by
        simp only [BitVec.add_assoc]
        rfl
      _ = _ := congrArg (· + 8#64) link
  · exact (restored_live _ _ _).trans live
  · intro i
    rw [restored_register, saves]
    change mid.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) = _
    rw [marked.1, parent_save_word c result _ (by unfold savedOffset; omega)]
    have original := frame_saved_word .key c.cpu i
    rw [frame_saved_memory] at original
    exact original

theorem Invocation.signed_word {base : Val} (c : Invocation base) (result : ChildResult c) :
    (finished c).mem.readSize .q (outputRegion c.cpu).base =
      reference (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes := by
  have sign := c.sign_facts result
  obtain ⟨_, sp, _, out⟩ := c.child_return result
  rw [(c.return_facts result).memory, sign.memory, sp, out, read64_write64]
  exact c.reference_after_sign result

end Crypto.BlsFpSignBit.X86_64.StandardCall
