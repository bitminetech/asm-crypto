import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Records (Context Events)


structure Start (ctx : Context) (s : State) : Prop extends Step ctx s where
  live : s.status = .Running
  read : Readable s
  write : Writable s
  last : s.mem.canWrite (s.sp+64#64) 8 = true

def loadedArgs (s : State) := runDecoded payload s
def scaled (s : State) := runDecoded strides (loadedArgs s)
def stored (s : State) := runDecoded slots (scaled s)

theorem cpu_eq (s : State) : cpu s = runDecoded finish (stored s) := by
  unfold cpu ops stored scaled loadedArgs
  rw [run_append,run_append,run_append]

attribute [local irreducible] loadedArgs scaled stored cpu
variable {ctx : Context} {s t : State}

theorem Start.payload (h : Start ctx s) :
    let t := loadedArgs s
    t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x1 + s.mem.read64 (s.readReg64 .x1 + 8#64) ∧
    t.readReg64 .x21 = s.readReg64 .x2 + s.mem.read64 (s.readReg64 .x2 + 8#64) ∧
    t.readReg64 .x22 = s.readReg64 .x3 + s.mem.read64 (s.readReg64 .x3 + 8#64) ∧
    t.readReg64 .x23 = s.readReg64 .x23 + 8#64 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.pc = s.pc + 28#64 ∧ t.status = s.status ∧
    t.mem = s.mem := by
  rw [loadedArgs]
  exact payload_effect s h.read

theorem Start.strides (_h : Start ctx s) :
    let t := scaled s
    Keep (loadedArgs s) t ∧ t.mem = (loadedArgs s).mem ∧ t.pc = (loadedArgs s).pc + 16#64 ∧
    t.readReg64 .x9 = (loadedArgs s).readReg64 .x23 + 532480#64 ∧
    t.readReg64 .x10 = 144#64 * (loadedArgs s).readReg64 .x25 ∧
    t.readReg64 .x11 = (loadedArgs s).readReg64 .x25 <<< 5 := by
  rw [scaled]
  exact strides_effect (loadedArgs s)

theorem Start.canStore (h : Start ctx s) : Writable (scaled s) := by
  have sp := h.strides.1.1.trans h.payload.1
  have ram := h.strides.2.1.trans h.payload.2.2.2.2.2.2.2.2.2.2
  simp only [Writable,State.spAligned,sp,ram]
  exact h.write

theorem Start.slots (h : Start ctx s) :
    let t := stored s
    Keep (scaled s) t ∧ t.mem = slotMem (scaled s) ∧ t.pc = (scaled s).pc + 60#64 ∧
    t.readReg64 .x9 = (scaled s).readReg64 .x9 + (scaled s).readReg64 .x10 + (scaled s).readReg64 .x10 + (scaled s).readReg64 .x11 + (scaled s).readReg64 .x11 + (scaled s).readReg64 .x11 + (scaled s).readReg64 .x11 + (scaled s).readReg64 .x10 := by
  rw [stored]
  exact slots_effect (scaled s) h.canStore

theorem Start.canFinish (h : Start ctx s) :
    (stored s).spAligned = true ∧ (stored s).mem.canWrite ((stored s).sp+64#64) 8 = true := by
  have sp := h.slots.1.1.trans (h.strides.1.1.trans h.payload.1)
  have ram := h.strides.2.1.trans h.payload.2.2.2.2.2.2.2.2.2.2
  simp only [State.spAligned,sp,h.slots.2.1,slotMem,canWrite_write64,ram]
  exact ⟨h.write.1,h.last⟩

theorem Start.finish (h : Start ctx s) :
    let t := cpu s
    Keep (stored s) t ∧ t.pc = (stored s).pc + 20#64 ∧
    t.readReg64 .x26 = 0 ∧
    t.mem = (stored s).mem.write64 ((stored s).sp + 64#64)
      ((stored s).readReg64 .x9 + 160#64 * (stored s).readReg64 .x25 + 88#64) := by
  rw [cpu_eq]
  exact finish_effect (stored s) h.canFinish.1 h.canFinish.2


#print axioms Start.payload
#print axioms Start.strides
#print axioms Start.slots
#print axioms Start.finish
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
