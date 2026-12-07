import Proofs.SHA512Blocks.BoundaryEffect
import Proofs.HMACSHA256.ARM64Ranges
import Proofs.SHA512Block.X86BlockPublicReplay
import Proofs.Ed25519PublicKey.RISCV64BorrowedSegments

namespace Crypto.SHA512Blocks

namespace ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private theorem loadObservation (s : Arm64.State)
    (readable : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    decodedEvents [countLoad] s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, [⟨false, s.readReg64 .x2, 8⟩]⟩] := by
  have effect := countLoad_effect s readable
  change [instructionObservation countLoad s] = _
  unfold instructionObservation
  change ([⟨s.pc, (runDecoded [countLoad] s).pc, s.sp, (runDecoded [countLoad] s).sp,
    dataAccesses countLoad s⟩] : List InstructionObservation) = _
  rw [effect]
  simp (config := {decide := true}) [countLoad, dataAccesses, Arm64.evalAddrMode,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.RegFile.read]

theorem countLoad_public {s t : Arm64.State}
    (a : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (b : t.mem.canRead (t.readReg64 .x2) 8 = true)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (address : s.readReg64 .x2 = t.readReg64 .x2) :
    decodedEvents [countLoad] s = decodedEvents [countLoad] t := by
  rw [loadObservation s a, loadObservation t b, pc, stack, address]

end ARM64

namespace X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64 (blockObservation)

theorem countLoad_public {s t : Cpu} (pc : s.rip = t.rip)
    (address : s.regs.get .rdx = t.regs.get .rdx) :
    blockObservation [countLoad] s = blockObservation [countLoad] t := by
  have observe (u : Cpu) : blockObservation [countLoad] u =
      [(u.rip, countLoad, [⟨false, u.regs.get .rdx, 8⟩])] := by
    simp [blockObservation, countLoad, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
  rw [observe, observe, pc, address]

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)

theorem countLoad_public {s t : CPU} (pc : s.pc = t.pc) (address : s.reg 12#5 = t.reg 12#5) :
    observePolyCode [countLoad] s = observePolyCode [countLoad] t := by
  change ([[.fetch s.pc 2, .read (s.reg 12#5 + 0#64) .double]] : List (List Access)) =
    [[.fetch t.pc 2, .read (t.reg 12#5 + 0#64) .double]]
  rw [pc, address]

end RISCV64

end Crypto.SHA512Blocks
