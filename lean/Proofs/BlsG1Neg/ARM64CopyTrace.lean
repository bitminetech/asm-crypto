import Proofs.BlsG1Neg.ARM64CopySeries
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsG1Neg.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

def pairEvents (pc sp src dst : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, src, 8⟩, ⟨false, src + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨true, dst, 8⟩, ⟨true, dst + 8#64, 8⟩]⟩]

set_option maxRecDepth 8192 in
theorem pair_events (s : Arm64.State)
    (grant : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) 2) :
    decodedEvents copyPair s = pairEvents s.pc s.sp (s.readReg64 .x11) (s.readReg64 .x12) := by
  have zero := grant 0 (by decide)
  have one := grant 1 (by decide)
  obtain ⟨r0, w0⟩ := zero
  obtain ⟨r1, w1⟩ := one
  change s.mem.canRead (s.regs.regs 11#5 + 0#64) 8 = true at r0
  change s.mem.canRead (s.regs.regs 11#5 + 8#64) 8 = true at r1
  change s.mem.canWrite (s.regs.regs 12#5 + 0#64) 8 = true at w0
  change s.mem.canWrite (s.regs.regs 12#5 + 8#64) 8 = true at w1
  rw [BitVec.add_zero] at r0 w0
  simp (config := {decide := true}) [copyPair, decodedEvents, pairEvents, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, r0, r1, w0, w1]

def pairEventsSeries (n : Nat) (pc sp src dst : Word) : List InstructionObservation :=
  match n with
  | 0 => []
  | n + 1 => pairEvents pc sp src dst ++ pairEventsSeries n (pc + 8#64) sp (src + 16#64) (dst + 16#64)

theorem series_events (n : Nat) (s : Arm64.State)
    (grant : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) (2 * n)) :
    decodedEvents (pairCode n) s = pairEventsSeries n s.pc s.sp (s.readReg64 .x11) (s.readReg64 .x12) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have before : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) 2 :=
      fun i inside => grant i (by omega)
    have first := pair_events s before
    have effect := copy_pairs 1 s before
    change runDecoded (copyPair ++ []) s = copyPairState s at effect
    rw [List.append_nil] at effect
    obtain ⟨sp, _, pc⟩ := pair_frame s
    obtain ⟨src, dst⟩ := pair_cursors s
    rw [pairCode, decodedEvents_append, first, effect, ih _ (next_grants grant), pc, sp, src, dst]
    rfl

end Crypto.BlsG1Neg.ARM64
