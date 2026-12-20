import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 52000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

def gate : List Instr :=
  [.ldr .W64 .X64 false .x27 (.Offset .sp 32),.cbz .W64 false .x25 68]
def branch (s : State) := runDecoded gate s
def log (s : State) := decodedEvents gate s

theorem linked {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checkStraightLine (Calls.program p) 584 gate = true := by
  have all : arm64ShaCalls.all (fun q => checkStraightLine (Calls.program q) 584 gate) = true := by decide +kernel
  exact List.all_eq_true.mp all _ profile

structure Guard (ctx : Context) (n : Nat) (s : State) : Prop where
  profile : ctx.profile ∈ arm64ShaCalls
  pc : s.pc = ctx.base + 584#64
  count : (s.readReg64 .x25).toNat = n
  image : (Calls.program ctx.profile ctx.base).CodeLoaded s.mem
  live : s.status = .Running
  align : s.spAligned = true
  read : s.mem.canRead (s.sp+32#64) 8 = true

variable {ctx : Context} {n : Nat} {s t : State}

theorem Guard.effect (h : Guard ctx n s) :
    branch s = ((s.writeReg64 .x27 (s.mem.read64 (s.sp + 32#64))).setPC
      (ctx.base + if n = 0 then 656#64 else 592#64)) := by
  have align := h.align
  have zero : s.readReg64 .x25 = 0#64 ↔ n = 0 := by
    rw [← h.count];exact ⟨fun eq => by rw [eq];rfl,fun eq => BitVec.eq_of_toNat_eq eq⟩
  simp (config := {decide := true}) [branch,gate,runDecoded,execInstWithSvc,execLdr,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,State.setPC,align,h.read,h.pc,BitVec.add_assoc] at zero ⊢
  split <;> split <;> simp_all

theorem Guard.run (h : Guard ctx n s) :
    LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s (log s) (branch s) := by
  apply PointArgs.sequence (linked h.profile) h.pc h.image
  change (branch s).status = .Running
  rw [h.effect]
  exact h.live

theorem Guard.record (h : Guard ctx n s) :
    log s = [⟨s.pc,s.pc+4#64,s.sp,s.sp,[⟨false,s.sp+32#64,8⟩]⟩,
      ⟨s.pc+4#64,(branch s).pc,s.sp,s.sp,[]⟩] := by
  have align := h.align
  simp (config := {decide := true}) [branch,gate,log,decodedEvents,instructionObservation,dataAccesses,
    runDecoded,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.advancePC,State.setPC,
    State.writeReg,State.writeReg64,align,h.read]
  split <;> rfl

theorem Guard.trace (h : Guard ctx n s) (g : Guard ctx n t) (stack : s.sp = t.sp) :
    log s = log t := by
  rw [h.record,g.record,h.effect,g.effect,stack,h.pc,g.pc]
  rfl

#print axioms linked
#print axioms Guard.effect
#print axioms Guard.record
#print axioms Guard.run
#print axioms Guard.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed
