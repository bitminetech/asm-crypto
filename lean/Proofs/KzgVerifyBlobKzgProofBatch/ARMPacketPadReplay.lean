import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketPad

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad

open Arm64 (State)
open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.BlsFp12CyclotomicPow.ARM64 (zero_prefix_trace writeZeroEvents)

def padEvents (pc sp dst : Address) : List InstructionObservation :=
  ⟨pc,pc+4#64,sp,sp,[]⟩ :: writeZeroEvents 3 (pc+4#64) sp dst


open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Dispatch (Placement)

theorem pad_linked {p : Placement} (placed : p ∈ arm64ShaCalls) {base : Address} (s : State)
    (pc : s.pc = base + 1392#64)
    (live : s.status = .Running) (loaded : (Calls.program p base).CodeLoaded s.mem)
    (write : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x28 + 824#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    LinkedExecution (fun _ : Unit => Calls.program p base) s (padEvents s.pc s.sp (s.readReg64 .x28 + 824#64))
      (runDecoded padCode s) := by
  have h := pad_effect s write
  have linked := PointArgs.sequence (p := p) (start := 1392) (instructions := padCode)
    (pad_checked placed) pc loaded (h.2.1.trans live)
  have head : decodedEvents zeroStart s = [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩] := rfl
  rw [padCode,decodedEvents_append,head,zero_start,zero_prefix_trace _ 3 write] at linked
  exact linked

#print axioms pad_linked

end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad
