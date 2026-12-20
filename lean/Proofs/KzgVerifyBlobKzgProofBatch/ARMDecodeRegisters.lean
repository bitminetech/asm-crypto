import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerRegisters

set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay routineImage)
open Calls (program)


namespace PointArgs

theorem preserves (proof : Bool) (p : Placement) (base : BitVec 64) (s : State) (grant : Readable proof s) :
    Preserves s (launch proof p base s) := by
  obtain ⟨align,read⟩ := grant
  cases proof <;> constructor <;> simp (config := {decide := true}) [launch,Calls.entered,State.setPC,ops,src,slot,runDecoded,execInstWithSvc,
    execDataProc3,execMoveWide,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,Reg.x0,Reg.x1,
    Reg.x9,Reg.x10,Reg.x21,Reg.x22,Reg.x26,State.spAligned] at align read ⊢
  all_goals simp [align,read]

end PointArgs

namespace Parse
theorem preserves (p : Placement) (base : BitVec 64) (s : State) :
    Preserves s (launch p base s) := by
  constructor <;> rfl

end Parse

variable {s u : State} {p : Placement} {base : BitVec 64}

theorem Validate.Stage.preserves {r : PointRow} {args body}
    (run : Validate.Stage r p base s args body u) : Preserves s u := by
  cases run with
  | call start path =>
    exact (PointArgs.preserves r.proof p base s start.read).trans
      (Preserves.saved path.result.saved)

theorem Parse.Stage.preserves {r : BlobRow} {args body}
    (run : Parse.Stage r p base s args body u) : Preserves s u :=
  (Parse.preserves p base s).trans
    (Preserves.stable run.parser.abi.nonvolatile)

#print axioms PointArgs.preserves
#print axioms Parse.preserves
#print axioms Validate.Stage.preserves
#print axioms Parse.Stage.preserves
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
