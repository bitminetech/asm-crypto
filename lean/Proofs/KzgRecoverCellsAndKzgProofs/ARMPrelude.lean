import Proofs.KzgRecoverCellsAndKzgProofs.ARMPending

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (code)
open Crypto.Kzg.BatchImages.ARM64
open BatchResult (required)

variable {l : Layout} {v : Input} {s t : State}

theorem advanceTrace (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (ptr : s.readReg64 .x20 = t.readReg64 .x20)
    (rs : s.mem.canRead (s.readReg64 .x20 + 16) 8 = true)
    (rt : t.mem.canRead (t.readReg64 .x20 + 16) 8 = true) :
    decodedEvents (code .advance) s = decodedEvents (code .advance) t := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at rs rt ptr
  rw [ptr] at rs
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execLdr,
    execAddSubImm,evalAddSub,addWithCarry64_add,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,pc,sp,rs,rt,ptr]

def prelude (s : State) := front s ++ decodedEvents (code .advance) (guarded s)

theorem Entry.prelude (h : Entry l v s) (g : Entry l v t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    prelude s = prelude t := by
  have pos : (guarded s).pc = (guarded t).pc := by rw [h.branch.1,g.branch.1,pc]
  have stk : stack s = stack t := by simp only [stack,sp]
  have eq : bank (guarded s) = bank (guarded t) := by rw [h.guardedArgs,g.guardedArgs,initial,initial,stk]
  have read {s : State} (e : Entry l v s) :
      (guarded s).mem.canRead ((guarded s).readReg64 .x20 + 16) 8 = true := by
    have i : (guarded s).readReg64 .x20 = l.indices.area.base := congrArg Registers.indices e.guardedArgs
    rw [e.branch.2,i]
    exact BatchImages.header_read e.space.valid.indices (e.read .indices) 16 (by decide)
  exact congrArg₂ List.append (h.frontTrace g pc sp)
    (advanceTrace pos (congrArg Registers.top eq) (congrArg Registers.indices eq) (read h) (read g))

#print axioms advanceTrace
#print axioms Entry.prelude
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
