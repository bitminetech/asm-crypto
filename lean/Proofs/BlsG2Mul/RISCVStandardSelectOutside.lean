import Proofs.BlsG2Mul.RISCVStandardBitSelect

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

attribute [local irreducible] Crypto.BlsG2MulProfileImage.riscvInstructions execute

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem chosen_outside (s : CPU) (i : Fin 256)
    (index : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (dv : (scratchRegion s).Valid) (sv : (inputRegion s).Valid)
    (apart : (scratchRegion s).Disjoint (inputRegion s))
    (p : BitVec 64) (outside : ¬(scratchRegion s).Contains p) :
    (chosen s).mem.cells p = s.mem.cells p := by
  let mid := execute bitArgs s
  let bit := (Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (s.reg 18#5)).value.testBit i.val
  have eff := bit_effect s i index
  have dest : mid.reg 28#5 = s.reg 2#5 + 288#64 := eff.1
  have source : mid.reg 29#5 = s.reg 20#5 := eff.2.1
  have mem : mid.mem = s.mem := eff.2.2.2.2.1
  have dst : (dstRegion mid).Valid := by simpa only [dstRegion, scratchRegion, dest] using dv
  have src : (srcRegion mid).Valid := by simpa only [srcRegion, inputRegion, source] using sv
  have sep : (dstRegion mid).Disjoint (srcRegion mid) := by
    simpa only [dstRegion, srcRegion, scratchRegion, inputRegion, dest, source] using apart
  have away : ¬(dstRegion mid).Contains p := by simpa only [dstRegion, scratchRegion, dest] using outside
  have memory := prefix_memory_disjoint mid bit eff.2.2.1 eff.2.2.2.1 dst src sep 36 (by decide)
  change (selectPrefix mid 36).mem.cells p = s.mem.cells p
  rw [memory, writeWords_outside _ _ _ _ _ (caller_outside_delta _ dst _ away), mem]

#print axioms chosen_outside
end Crypto.BlsG2Mul.Standard.RISCV64
