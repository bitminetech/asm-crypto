import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketPadReplay

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)

open Differences (pairs)
open Crypto.HMACSHA256.ARM64 (writeWords)

def cpu (s : State) := runDecoded padCode s
def log (s : State) : Events := padEvents s.pc s.sp (s.readReg64 .x28 + 824#64)

structure Start (ctx : Context) (r : Region) (s : State) : Prop where
  pc : s.pc = ctx.base + 1392#64
  dst : s.readReg64 .x28 = pairs r
  profile : ctx.profile ∈ arm64ShaCalls
  image : (Calls.program ctx.profile ctx.base).CodeLoaded s.mem
  live : s.status = .Running

  write : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x28 + 824#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

variable {ctx : Context} {s t : State} {r : Region}

theorem Start.run (h : Start ctx r s) :
    LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s (log s) (cpu s) := by
  exact pad_linked h.profile s h.pc h.live h.image h.write

theorem Start.state (h : Start ctx r s) :
    (cpu s).pc = ctx.base + 1408#64 ∧ (cpu s).sp = s.sp ∧
    (cpu s).mem = writeWords s.mem (pairs r + 824#64) (fun _ => 0#64) 6 := by
  obtain ⟨ram,_,last,stack,_⟩ := pad_effect s h.write
  rw [h.dst] at ram
  refine ⟨?_,stack,ram⟩
  unfold cpu
  rw [last,h.pc,BitVec.add_assoc]
  rfl

theorem Start.trace (h : Start ctx r s) (g : Start ctx r t)
    (stack : s.sp = t.sp) : log s = log t :=
  by rw [log,log,h.pc,g.pc,h.dst,g.dst,stack]

theorem length (s : State) : (log s).length ≤ 26 := by
  change 4 ≤ 26
  decide

#print axioms Start.run
#print axioms Start.state
#print axioms Start.trace
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad
