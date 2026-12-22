import Proofs.Secp256k1Sign.ARMOne
import Proofs.Secp256k1Sign.ARMSeedWrite
import Proofs.Secp256k1Sign.Literal
import Proofs.Secp256k1Sign.ARMMacCopy
import Proofs.Secp256k1Sign.ARMBlocks

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64 instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open ECDH.ARM64 (Reads)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

open Crypto.HMACSHA256.ARM64 (writeWords)

def seedPad : List Instr :=
  [.str .X64 .xzr (.Offset .sp 184)]

theorem pad_bytes (os) : span os 53 1 = seedPad := by cases os <;> decide +kernel

structure SeedPadded (s t : State) : Prop where
  memory : t.mem = s.mem.write64 (s.sp + 184#64) 0
  pc : t.pc = s.pc + 4#64
  stack : t.sp = s.sp
  live : t.status = s.status
  regs : t.regs = s.regs

theorem pad_effect (s : State) (al : s.spAligned = true)
    (w : s.mem.canWrite (s.sp + 184#64) 8 = true) :
    SeedPadded s (runDecoded seedPad s) := by
  unfold State.spAligned at al
  constructor <;> simp (config := {decide := true}) [seedPad,runDecoded,execInstWithSvc,execStr,
    State.spAligned,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    State.readReg,State.readReg64,Memory.writeSized,State.setMem,State.advancePC,w,al]

theorem pad_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (al : s.spAligned = true) (bl : t.spAligned = true)
    (w : s.mem.canWrite (s.sp + 184#64) 8 = true) (x : t.mem.canWrite (t.sp + 184#64) 8 = true) :
    decodedEvents seedPad s = decodedEvents seedPad t := by
  simp [seedPad,decodedEvents,instructionObservation,dataAccesses,evalAddrMode,pc,sp]
  have a := pad_effect s al w
  have b := pad_effect t bl x
  exact ⟨a.pc.trans ((congrArg (· + 4#64) pc).trans b.pc.symm),
    a.stack.trans (sp.trans b.stack.symm)⟩

end Crypto.Secp256k1.Sign.ARM64
