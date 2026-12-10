import Proofs.BlsFpSignBit.RISCVStandardBody
import Proofs.BlsFpSignBit.RISCVStandardChild
import Proofs.Poly1305.RISCV64AeadGatePath

namespace Crypto.BlsFpSignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.BlsFpSignBit.Standard
open Crypto.RISCV64 (CPU Addr Reg BorrowAgreement)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (frameBase frameMemory frame_words frame_exit after_frame_memory
  savedReg restored_stack saved_register_restored reserve frame_held)
open Crypto.Poly1305.RISCV64 (Op execute align_link)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

def mark (s : CPU) : CPU := (s.advance 2).put 10#5 0#64

theorem mark_effect (s : CPU) : execute [scalar (.addi 10 0 0) 2] s = mark s := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, mark, zero]

theorem mark_stack (s : CPU) : (mark s).reg 2#5 = s.reg 2#5 := by
  change ((s.advance 2).put 10#5 0#64).reg 2#5 = _
  rw [Crypto.RISCV64.reg_put]
  rfl

theorem mark_memory (s : CPU) : (mark s).mem = s.mem := rfl

attribute [local irreducible] mark

def afterCall : List Op := body ++ [scalar (.addi 10 0 0) 2] ++ Crypto.BlsFpCanonical.RISCV64.StandardCall.epilogue

def finished {base : Addr} (c : Invocation base) := execute afterCall (childFinish c)

theorem Invocation.finish_memory {base : Addr} (c : Invocation base) :
    (finished c).mem = (signed (childFinish c)).mem := by
  rw [finished, afterCall, execute_append, execute_append, mark_effect, frame_exit, after_frame_memory]
  exact mark_memory _

attribute [local irreducible] childFinish finished

theorem pool_location (base : Addr) : (constantsRegion base).base = base + BitVec.ofInt 64 riscvModulusDelta := rfl

set_option maxRecDepth 16000 in
theorem Invocation.modulus_at_return {base : Addr} (c : Invocation base) {w : Words}
    (product : Product c w) (result : ChildResult c) :
    readLimbs (childFinish c).mem (modulusPointer (childFinish c)) = modulusWords := by
  let pool := constantsRegion base
  have inPool (p : Addr) (inside : pool.Contains p) : ¬(stackRegion c.cpu).Contains p :=
    fun stk => c.scopeSeparated p (.inr (.inl inside)) (.inr stk)
  have retained (off : Nat) (fits : off + 8 ≤ 56) :
      (childFinish c).mem.read64 (pool.base + BitVec.ofNat 64 off) =
        (called c.cpu).mem.read64 (pool.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    let p := pool.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val
    have inside : pool.Contains p := by
      dsimp only [p]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.constantsValid _ (by
        change off + i.val < 56
        have := i.isLt
        omega)
    unfold childFinish
    apply Crypto.BlsFpCanonical.RISCV64.StandardCall.outside_writes c.child product p
    · change ¬(Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion (called c.cpu)).Contains p
      rw [child_output]
      exact fun hit => inPool p inside (c.scratch_region.2 p hit)
    · exact fun hit => inPool p inside (c.child_stack_region.2 p hit)
  have point : modulusPointer (childFinish c) = pool.base := by
    rw [modulusPointer, (c.child_return result).1, continueAt, pool_location, BitVec.add_assoc]
    rfl
  rw [point]
  calc
    _ = readLimbs (called c.cpu).mem pool.base := by
      unfold readLimbs
      rw [show (childFinish c).mem.read64 pool.base = (called c.cpu).mem.read64 pool.base from
          by simpa only [BitVec.add_zero] using retained 0 (by decide),
        retained 8 (by decide), retained 16 (by decide), retained 24 (by decide),
        retained 32 (by decide), retained 40 (by decide)]
    _ = _ := (c.read_words _ c.constantsValid
      (fun p ⟨onStack, inPool⟩ => c.scopeSeparated p (.inr (.inl inPool)) (.inr onStack))
      (by change 48 ≤ 56; decide)).trans c.constants

theorem Invocation.sign_facts {base : Addr} (c : Invocation base) {w : Words}
    (product : Product c w) (result : ChildResult c) : SignFacts (childFinish c) :=
  sign_effect _ (c.modulus_at_return product result)

theorem Invocation.sign_outside {base : Addr} (c : Invocation base) {w : Words}
    (product : Product c w) (result : ChildResult c) (p : Addr)
    (other : ¬(outputRegion c.cpu).Contains p) :
    (signed (childFinish c)).mem.cells p = (childFinish c).mem.cells p := by
  rw [(c.sign_facts product result).memory, (c.child_return result).2.2]
  exact write64_cells_outside _ _ _ _ (caller_outside_delta _ c.outputValid p other)

set_option maxRecDepth 16000 in
private theorem parent_saved_byte {base : Addr} (c : Invocation base) {w : Words} (product : Product c w)
    (result : ChildResult c) (p : Addr) (inside : (saveRegion c.cpu).Contains p) :
    (signed (childFinish c)).mem.cells p = (frameMemory c.cpu).cells p := by
  have lo : (saveRegion c.cpu).base.toNat ≤ p.toNat := inside.1
  rw [c.save_address] at lo
  have room := c.stackRoom
  have out : ¬(Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion c.child.cpu).Contains p := by
    change ¬(Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion (called c.cpu)).Contains p
    rw [child_output]
    intro taken
    have hi : p.toNat < (frameBase c.cpu).toNat + 48 := taken.2
    rw [c.frame_address] at hi
    omega
  have stack : ¬(Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion c.child.cpu).Contains p := by
    change ¬(Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion (called c.cpu)).Contains p
    rw [c.child_stack]
    intro taken
    have hi : p.toNat < (stackRegion c.cpu).base.toNat + 240 := taken.2
    rw [c.bottom_address] at hi
    omega
  rw [c.sign_outside product result p (fun h => c.stackOutput p ⟨c.save_region.2 _ inside, h⟩)]
  have preserved : (childFinish c).mem.cells p = (called c.cpu).mem.cells p := by
    unfold childFinish
    exact Crypto.BlsFpCanonical.RISCV64.StandardCall.outside_writes c.child product p out stack
  exact preserved.trans
    (congrArg (fun m : Arm64.Memory => m.cells p) c.ready.memory)

private theorem parent_saved_word {base : Addr} (c : Invocation base) {w : Words} (product : Product c w)
    (result : ChildResult c) (i : Fin 13) :
    (signed (childFinish c)).mem.read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) =
      c.cpu.reg (savedReg i) := by
  have preserve : (signed (childFinish c)).mem.read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) =
      (frameMemory c.cpu).read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    apply parent_saved_byte c product result
    rw [BitVec.ofNat_add, ← BitVec.add_assoc (frameBase c.cpu) (BitVec.ofNat 64 48),
      BitVec.add_assoc (frameBase c.cpu + BitVec.ofNat 64 48), ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.save_region.1 _ (by change 8 * i.val + j.val < 104; have := i.isLt; have := j.isLt; omega)
  rw [preserve, frame_words, BitVec.ofNat_add, ← BitVec.add_assoc, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  change (reserve c.cpu).reg (savedReg i) = c.cpu.reg (savedReg i)
  unfold reserve
  have nonzero : savedReg i ≠ (0 : Reg) := (show ∀ j : Fin 13, savedReg j ≠ 0 by decide +kernel) i
  exact (show (c.cpu.put 2#5 (frameBase c.cpu)).reg (savedReg i) = _ by
    rw [Crypto.RISCV64.reg_put, if_neg nonzero, if_neg (frame_held c.cpu i).2])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem restored_a0 (s : CPU) :
    (Crypto.BlsFpCanonical.RISCV64.StandardCall.afterFrame s).reg 10#5 = s.reg 10#5 := by
  rw [← frame_exit]
  exact Crypto.Poly1305.RISCV64.execute_keeps_register _ _ _ (by decide +kernel)

theorem marked_a0 (s : CPU) : (mark s).reg 10#5 = 0#64 := by
  unfold mark
  change ((s.advance 2).put 10#5 0#64).reg 10#5 = _
  rw [Crypto.RISCV64.reg_put]
  rfl

structure ReturnFacts {base : Addr} (c : Invocation base) : Prop where
  statusCode : (finished c).reg 10#5 = 0#64
  pc : (finished c).pc = c.cpu.reg 1#5
  sp : (finished c).reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, (finished c).reg (savedReg i) = c.cpu.reg (savedReg i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem Invocation.return_facts {base : Addr} (c : Invocation base) {w : Words}
    (product : Product c w) (result : ChildResult c) : ReturnFacts c := by
  let mid := mark (signed (childFinish c))
  have facts := c.sign_facts product result
  have sp : mid.reg 2#5 = frameBase c.cpu := by
    change (mark (signed (childFinish c))).reg 2#5 = _
    rw [mark_stack]
    exact facts.stack.trans (c.child_return result).2.1
  have midMemory : mid.mem = (signed (childFinish c)).mem := mark_memory _
  have shape : finished c = Crypto.BlsFpCanonical.RISCV64.StandardCall.afterFrame mid := by
    rw [finished, afterCall, execute_append, execute_append, mark_effect, frame_exit]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [shape]
  · rw [restored_a0]
    exact marked_a0 _
  · change mid.mem.read64 (mid.reg 2#5 + 48#64) &&& (-2#64) = _
    rw [sp, midMemory, show (signed (childFinish c)).mem.read64 (frameBase c.cpu + 48#64) = c.cpu.reg 1#5 from parent_saved_word c product result 0]
    exact align_link _ c.returnAlign
  · rw [restored_stack, sp, frameBase, BitVec.sub_add_cancel]
  · intro i
    rw [saved_register_restored, sp, midMemory]
    exact parent_saved_word c product result i

theorem Invocation.signed_word {base : Addr} (c : Invocation base) {w : Words}
    (product : Product c w) (result : ChildResult c) :
    (finished c).mem.read64 (outputRegion c.cpu).base =
      reference (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes := by
  have sign := c.sign_facts product result
  obtain ⟨_, sp, out⟩ := c.child_return result
  rw [c.finish_memory, sign.memory, sp, out]
  have written := writeWords_word (childFinish c).mem (outputRegion c.cpu).base
    (fun _ => signWord (readLimbs (childFinish c).mem (frameBase c.cpu))) 1 0 (by decide) (by decide)
  have atOutput : ((childFinish c).mem.write64 (outputRegion c.cpu).base
        (signWord (readLimbs (childFinish c).mem (frameBase c.cpu)))).read64 (outputRegion c.cpu).base =
      signWord (readLimbs (childFinish c).mem (frameBase c.cpu)) := by
    simpa only [writeWords, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using written
  exact atOutput.trans (c.reference_after_sign result)

set_option maxRecDepth 16000 in
theorem Invocation.finished_frame {base : Addr} (c : Invocation base) {w : Words} (product : Product c w)
    (result : ChildResult c) (p : Addr) (other : ¬(scope base c.cpu).exclusive p) :
    (finished c).mem.cells p = c.cpu.mem.cells p := by
  have noScratch : ¬(Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion c.child.cpu).Contains p := by
    change ¬(Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion (called c.cpu)).Contains p
    rw [child_output]
    exact fun hit => other (.inr (c.scratch_region.2 _ hit))
  have noStack : ¬(Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion c.child.cpu).Contains p :=
    fun hit => other (.inr (c.child_stack_region.2 _ hit))
  rw [c.finish_memory, c.sign_outside product result p (fun out => other (.inl out))]
  have preserved : (childFinish c).mem.cells p = (called c.cpu).mem.cells p := by
    unfold childFinish
    exact Crypto.BlsFpCanonical.RISCV64.StandardCall.outside_writes c.child product p noScratch noStack
  exact preserved.trans
    (c.frame _ (fun hit => other (.inr (c.save_region.2 _ hit))))

end Crypto.BlsFpSignBit.RISCV64.StandardCall
