import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketCountOps

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount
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

open Differences (pairs Sums Counted)

structure Start (ctx : Context) (r : Region) (s : State) : Prop where
  pc : s.pc = ctx.base + 1104#64
  work : s.readReg64 .x23 = r.base + 8#64
  profile : ctx.profile ∈ arm64ShaCalls
  image : (Calls.program ctx.profile ctx.base).CodeLoaded s.mem
  live : s.status = .Running
  write : s.mem.canWrite (s.readReg64 .x23 + 524928#64) 8 = true

variable {ctx : Context} {s t : State} {r : Region} {v : Input} {a : Batch}

theorem Start.run (h : Start ctx r s) :
    LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s (log s) (cpu s) := by
  exact PointArgs.sequence (linked h.profile) h.pc h.image ((effect s h.write).2.2.1.trans h.live)

theorem Start.state (h : Start ctx r s) :
    (cpu s).pc = ctx.base + 1120#64 ∧ (cpu s).sp = s.sp ∧
    (cpu s).readReg64 .x28 = pairs r ∧ (cpu s).readReg64 .x23 = r.base + 8#64 ∧
    (cpu s).mem = s.mem.write64 (pairs r) 2#64 := by
  obtain ⟨last,sp,_,dst,work,ram⟩ := effect s h.write
  have eq : s.readReg64 .x23 + 524928#64 = pairs r := by rw [h.work,BitVec.add_assoc];rfl
  rw [eq] at dst ram
  refine ⟨?_,sp,dst,work.trans h.work,ram⟩
  rw [last,h.pc,BitVec.add_assoc]
  rfl

theorem Start.trace (h : Start ctx r s) (g : Start ctx r t)
    (stack : s.sp = t.sp) : log s = log t := by
  have pc := h.pc.trans g.pc.symm
  have work := h.work.trans g.work.symm
  have ws := h.write
  have wt := g.write
  rw [work] at ws
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at work ws wt
  simp (config := {decide := true}) [log,ops,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,execMoveWide,evalAddSub,addWithCarry64_add,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,pc,work,ws,wt,stack,BitVec.add_assoc]

theorem length (s : State) : (log s).length ≤ 5 := by
  change 4 ≤ 5
  decide

#print axioms Start.run
#print axioms Start.state
#print axioms Start.trace
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount
