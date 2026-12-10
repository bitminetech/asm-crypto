import Proofs.BlsFpToBytes.RISCVStandardChild

namespace Crypto.BlsFpToBytes.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg BorrowAgreement)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (frameBase frameMemory frame_words frame_exit after_frame_memory
  savedReg restored_stack saved_register_restored reserve frame_held)
open Crypto.Poly1305.RISCV64 (Op execute align_link)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE)

def finished {base : Addr} (c : Invocation base) := execute afterCall (childFinish c)

theorem Invocation.finish_memory {base : Addr} (c : Invocation base) :
    (finished c).mem = (encoded (childFinish c)).mem := by
  rw [finished, afterCall, execute_append, frame_exit]
  exact after_frame_memory _

attribute [local irreducible] childFinish finished

set_option maxRecDepth 16000 in
private theorem parent_saved_byte {base : Addr} (c : Invocation base) {w : Words} (product : Product c w)
    (result : ChildResult c) (p : Addr) (inside : (saveRegion c.cpu).Contains p) :
    (encoded (childFinish c)).mem.cells p = (frameMemory c.cpu).cells p := by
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
  have outside : ¬(Region.mk ((childFinish c).reg 9#5) 48).Contains p := by
    rw [(c.child_return result).2.2]
    exact fun h => c.stackOutput p ⟨c.save_region.2 _ inside, h⟩
  have enc := encoding_facts _ (c.encoding_input result)
  rw [enc.frame p outside]
  have preserved : (childFinish c).mem.cells p = (called c.cpu).mem.cells p := by
    unfold childFinish
    exact Crypto.BlsFpCanonical.RISCV64.StandardCall.outside_writes c.child product p out stack
  exact preserved.trans
    (congrArg (fun m : Arm64.Memory => m.cells p) c.ready.memory)

private theorem parent_saved_word {base : Addr} (c : Invocation base) {w : Words} (product : Product c w)
    (result : ChildResult c) (i : Fin 13) :
    (encoded (childFinish c)).mem.read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) =
      c.cpu.reg (savedReg i) := by
  have preserve : (encoded (childFinish c)).mem.read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) =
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

structure ReturnFacts {base : Addr} (c : Invocation base) : Prop where
  pc : (finished c).pc = c.cpu.reg 1#5
  sp : (finished c).reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, (finished c).reg (savedReg i) = c.cpu.reg (savedReg i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem Invocation.return_facts {base : Addr} (c : Invocation base) {w : Words}
    (product : Product c w) (result : ChildResult c) : ReturnFacts c := by
  let mid := encoded (childFinish c)
  have facts := encoding_facts _ (c.encoding_input result)
  have sp : mid.reg 2#5 = frameBase c.cpu := (facts.regs 2 (by decide) (by decide)).trans (c.child_return result).2.1
  have shape : finished c = Crypto.BlsFpCanonical.RISCV64.StandardCall.afterFrame mid := by
    rw [finished, afterCall, execute_append, frame_exit]
    rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [shape]
  · change mid.mem.read64 (mid.reg 2#5 + 48#64) &&& (-2#64) = _
    rw [sp, show mid.mem.read64 (frameBase c.cpu + 48#64) = c.cpu.reg 1#5 from parent_saved_word c product result 0]
    exact align_link _ c.returnAlign
  · rw [restored_stack, sp, frameBase, BitVec.sub_add_cancel]
  · intro i
    rw [saved_register_restored, sp]
    exact parent_saved_word c product result i

theorem Invocation.encoded_bytes {base : Addr} (c : Invocation base) (result : ChildResult c) :
    (readLimbs (finished c).mem (outputRegion c.cpu).base).bytes.toList =
      reference (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes := by
  have enc := encoding_facts _ (c.encoding_input result)
  obtain ⟨_, sp, out⟩ := c.child_return result
  rw [c.finish_memory, ← out, enc.words, bytes_reversed, sp]
  have canonical := result.bytes
  change (readLimbs (childFinish c).mem (Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion (called c.cpu)).base).bytes =
    Crypto.BlsFpCanonical.referenceBytes
      (readLimbs (called c.cpu).mem (Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion (called c.cpu)).base).bytes at canonical
  rw [child_output, child_input, c.read_words _ c.inputValid c.stackInput (by change 48 ≤ 48; decide)] at canonical
  have valid : ofLE (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes < Crypto.BlsFpNeg.modulus := by
    rw [ofLE_words]
    exact c.inputCanonical
  rw [show frameBase c.cpu = (scratchRegion c.cpu).base from rfl, canonical, reverse_normalized _ valid]

set_option maxRecDepth 16000 in
theorem Invocation.finished_frame {base : Addr} (c : Invocation base) {w : Words} (product : Product c w)
    (result : ChildResult c) (p : Addr) (other : ¬(scope base c.cpu).exclusive p) :
    (finished c).mem.cells p = c.cpu.mem.cells p := by
  have noOutput : ¬(Region.mk ((childFinish c).reg 9#5) 48).Contains p := by
    rw [(c.child_return result).2.2]
    exact fun out => other (.inl out)
  have noScratch : ¬(Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion c.child.cpu).Contains p := by
    change ¬(Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion (called c.cpu)).Contains p
    rw [child_output]
    exact fun hit => other (.inr (c.scratch_region.2 _ hit))
  have noStack : ¬(Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion c.child.cpu).Contains p :=
    fun hit => other (.inr (c.child_stack_region.2 _ hit))
  have cert := encoding_facts _ (c.encoding_input result)
  rw [c.finish_memory, cert.frame _ noOutput]
  have preserved : (childFinish c).mem.cells p = (called c.cpu).mem.cells p := by
    unfold childFinish
    exact Crypto.BlsFpCanonical.RISCV64.StandardCall.outside_writes c.child product p noScratch noStack
  exact preserved.trans
    (c.frame _ (fun hit => other (.inr (c.save_region.2 _ hit))))

end Crypto.BlsFpToBytes.RISCV64.StandardCall
