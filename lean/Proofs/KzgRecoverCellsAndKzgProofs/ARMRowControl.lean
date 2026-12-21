import Proofs.KzgRecoverCellsAndKzgProofs.ARMRowOps

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)

theorem branch (s : State) :
    runDecoded (code .test) s =
      (s.setPState (AddWithCarry64 (s.readReg64 .x26) (~~~s.readReg64 .x25) true).2).setPC
        (s.pc + if (s.readReg64 .x26).toNat < (s.readReg64 .x25).toNat
          then 8#64 else 36#64) :=
  Ascending.Control.branch s

theorem advance (s : State) :
    runDecoded (code .back) s =
      (s.writeReg64 .x26 (s.readReg64 .x26 + 1)).setPC (s.pc + (-28#64)) :=
  Ascending.Control.advance s

theorem events (s : State) :
    decodedEvents (code .test) s = observations s.pc s.sp (runDecoded (code .test) s).pc [[]] ∧
    decodedEvents (code .back) s = observations s.pc s.sp (runDecoded (code .back) s).pc [[]] :=
  Ascending.Control.events s

theorem same_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (i : s.readReg64 .x26 = t.readReg64 .x26) (n : s.readReg64 .x25 = t.readReg64 .x25) :
    decodedEvents (code .test) s = decodedEvents (code .test) t ∧
    decodedEvents (code .back) s = decodedEvents (code .back) t :=
  Ascending.Control.same_trace s t pc sp i n
#print axioms branch
#print axioms advance
#print axioms same_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
