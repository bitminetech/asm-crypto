import Proofs.KzgVerifyImpl.ARMPad

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64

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

theorem pad_linked {base : Address} (second : Bool) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (padPC second))
    (live : s.status = .Running) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (write : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x22 + padOffset second + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    LinkedExecution (imageAt base) s (padEvents s.pc s.sp (s.readReg64 .x22 + padOffset second))
      (runDecoded (padCode second) s) := by
  have h := pad_effect second s write
  obtain ⟨_,path⟩ := fragment_replay (pad_checked second) pc loaded (h.2.1.trans live)
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
    (checkStraightLine_permitted (pad_checked second))
  have head : decodedEvents (zeroStart second) s = [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩] := by
    cases second <;> rfl
  rw [replay_observes path, padCode, decodedEvents_append, head,zero_start,
    zero_prefix_trace _ 3 write] at linked
  exact linked

#print axioms pad_linked

end Crypto.Kzg.VerifyImpl.ARM64
