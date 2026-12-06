import Proofs.SHA512OneShot.RISCV64FinalizeBlocks
import Proofs.SHA512OneShot.RISCV64LengthStage
import Proofs.SHA512Block.RISCV64SeedCompressionCall
import Proofs.SHA512Block.RISCV64SeedAfterCompression

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def digestCall (s : CPU) := execute enterSeedCompressor (writeEncodedLength s)
def digestReturn (s : CPU) := runCompressor 1 (digestCall s)
def digestStart (s : CPU) := execute digestReset (digestReturn s)
def finishDigest (s : CPU) := emitDigest (digestStart s) 8

structure FinalDigestResult (s out : CPU) (block : Block) : Prop where
  cursor : out.pc = s.pc + 152#64
  stack : out.reg 2#5 = s.reg 2#5
  digest : ∀ i : Fin 64, out.mem.read8 (s.reg 9#5 + BitVec.ofNat 64 i.val) =
    (compress block (inputHash (digestCall s))).bytes[i.val].toBitVec

set_option maxRecDepth 8192 in
theorem finishDigest_result (s : CPU) (bytes : BitVec 64) (block : Block)
    (count : s.mem.read64 (s.reg 8#5 + 64#64) = bytes)
    (input : CompressorInput (digestCall s) [block])
    (separate : DigestDisjoint (digestStart s)) :
    FinalDigestResult s (finishDigest s) block := by
  let lengthWritten := writeEncodedLength s
  let entry := digestCall s
  have stored := writeEncodedLength_result s bytes count
  have call := enterSeedCompressor_effect lengthWritten
  have compressor : OneBlockResult entry (digestReturn s) block := runCompressor_one entry block input
  have ctx : entry.reg 8#5 = entry.reg 10#5 := call.preservedContext.trans call.context.symm
  have output : entry.reg 9#5 = s.reg 9#5 :=
    call.preservedOutput.trans (stored.regs _ (Or.inr (Or.inl rfl)))
  have result := emitAfterCompression entry (digestReturn s) block compressor ctx separate
  refine ⟨?_, result.2.1.trans (call.stack.trans (stored.regs _ (Or.inr (Or.inr (Or.inr rfl))))), ?_⟩
  · have pc : (finishDigest s).pc = entry.reg 1#5 + 44#64 := result.2.2
    have lr : entry.reg 1#5 = lengthWritten.pc + 10#64 := call.returns
    rw [pc, lr, show lengthWritten.pc = _ from stored.cursor]
    simp [BitVec.add_assoc]
  · intro i
    rw [← output]
    exact result.1 i

theorem digestCall_eq (s : CPU) : digestCall s = execute enterSeedCompressor (writeEncodedLength s) := rfl
theorem digestReturn_eq (s : CPU) : digestReturn s = runCompressor 1 (digestCall s) := rfl
theorem finishDigest_eq (s : CPU) : finishDigest s = emitDigest (execute digestReset (digestReturn s)) 8 := rfl

attribute [local irreducible] digestReturn digestCall writeEncodedLength

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem finishDigest_outside (s : CPU) (bytes : BitVec 64) (block : Block)
    (count : s.mem.read64 (s.reg 8#5 + 64#64) = bytes)
    (input : CompressorInput (digestCall s) [block]) (separate : DigestDisjoint (digestStart s))
    (p : Addr) (frame : outsideFrame (digestCall s) p)
    (length : 16 ≤ (p - (s.reg 18#5 + 112#64)).toNat)
    (hash : 64 ≤ (p - s.reg 8#5).toNat) (output : 64 ≤ (p - s.reg 9#5).toNat) :
    (finishDigest s).mem.cells p = s.mem.cells p := by
  let lengthWritten := writeEncodedLength s
  let entry := digestCall s
  have stored := writeEncodedLength_result s bytes count
  have call := enterSeedCompressor_effect lengthWritten
  have core : digestReturn s = runCompressor 1 entry := digestReturn_eq s
  have compressor : OneBlockResult entry (digestReturn s) block := by
    rw [core]
    exact runCompressor_one entry block input
  have shape : entry = execute enterSeedCompressor lengthWritten := digestCall_eq s
  have atHash : entry.reg 10#5 = s.reg 8#5 :=
    (congrArg (fun u => u.reg 10#5) shape).trans (call.context.trans (stored.regs _ (Or.inl rfl)))
  have destination : entry.reg 9#5 = s.reg 9#5 :=
    (congrArg (fun u => u.reg 9#5) shape).trans (call.preservedOutput.trans (stored.regs _ (Or.inr (Or.inl rfl))))
  have hashFrame : 64 ≤ (p - entry.reg 10#5).toNat :=
    (congrArg (fun a : Addr => 64 ≤ (p - a).toNat) atHash).mpr hash
  have outFrame : 64 ≤ (p - entry.reg 9#5).toNat :=
    (congrArg (fun a : Addr => 64 ≤ (p - a).toNat) destination).mpr output
  have same : (finishDigest s).mem.cells p = entry.mem.cells p := by
    rw [finishDigest_eq]
    change DigestDisjoint (execute digestReset (digestReturn s)) at separate
    exact emitAfterCompression_outside entry (digestReturn s) block compressor separate p frame hashFrame outFrame
  have prepared : entry.mem = lengthWritten.mem := (congrArg CPU.mem shape).trans call.memory
  exact same.trans ((congrArg (fun mem => mem.cells p) prepared).trans (stored.outside p length))

end Crypto.SHA512OneShot.RISCV64
