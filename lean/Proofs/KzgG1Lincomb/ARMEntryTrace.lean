import Proofs.KzgG1Lincomb.ARMReserve

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure Public (c d : Context) : Prop where
  req : c.req = d.req
  stack : c.frame = d.frame
  base : c.base = d.base
  scalars : c.req.xs (view c.entry) = c.req.xs (view d.entry)
variable {c d : Context}
open Arm64
open Crypto.HMACSHA256.ARM64 (enter_code save_code_events)
open Crypto.Poly1305.ARM64 (subImm reserve_locals)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length enteredState)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals)
open Crypto.X25519.Mul.ARM64 (mov)


theorem args_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (size : s.readReg64 .x2 = t.readReg64 .x2)
    (work : s.readReg64 .x3 = t.readReg64 .x3)
    (a : s.mem.canRead (s.readReg64 .x2) 8 = true) (b : t.mem.canRead (t.readReg64 .x2) 8 = true)
    (l : s.mem.canRead (s.readReg64 .x3) 8 = true) (r : t.mem.canRead (t.readReg64 .x3) 8 = true)
    (dest : (runDecoded pointers s).pc = (runDecoded pointers t).pc) :
    decodedEvents pointers s = decodedEvents pointers t := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x2,Reg.x3] at size work a b l r
  simp (config := {decide := true}) [pointers,setupOps,runDecoded,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execLdr,Memory.readSized,MemWidth.bytes,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,Reg.x2,Reg.x3,a,b,l,r,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    execBitfield,evalBitfield,execMoveWide,addWithCarry64_add,carry64_sub_ge,shiftVal,shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,State.setPState,ConditionHolds,BitVec.add_assoc,BitVec.lt_def] at dest ⊢
  all_goals simp only [pc,sp,size,work] at dest ⊢
  all_goals try rw [dest]
  all_goals simp only [eq_self,true_and,and_true]
  all_goals simp only [apply_ite (fun u : State => u.sp),ite_self]

theorem entry_public (same : Public c d) (h : Ready c c.entry) (g : Ready d d.entry)
    (ls : Live c.entry) (lt : Live d.entry) (ic : c.req.Inputs (view c.entry)) (id : d.req.Inputs (view d.entry)) :
    entryEvents c = entryEvents d ∧ (entryEvents c).length ≤ 32 := by
  have pc : c.entry.pc = d.entry.pc := same.base
  have sp : c.entry.sp = d.entry.sp := congrArg Stack.top same.stack
  unfold entryEvents
  constructor
  · have enter : decodedEvents (Crypto.HMACSHA256.ARM64.saveCode 96#64) c.entry =
        decodedEvents (Crypto.HMACSHA256.ARM64.saveCode 96#64) d.entry := by
      rw [save_code_events _ _ h.stackAligned h.frameAligned h.saveWrite,
        save_code_events _ _ g.stackAligned g.frameAligned g.saveWrite]
      simp [pc,sp]
    have dest := (initial_effect h ls ic).pc
    have dest' := (initial_effect g lt id).pc
    rw [captured,capture_bytes,Crypto.Poly1305.ARM64.run_append,
      enter_code _ _ h.stackAligned h.frameAligned h.saveWrite,same.req,same.base] at dest
    rw [captured,capture_bytes,Crypto.Poly1305.ARM64.run_append,
      enter_code _ _ g.stackAligned g.frameAligned g.saveWrite] at dest'
    rw [capture_bytes,decodedEvents_append,decodedEvents_append,enter,
      enter_code _ _ h.stackAligned h.frameAligned h.saveWrite,
      enter_code _ _ g.stackAligned g.frameAligned g.saveWrite]
    apply congrArg (decodedEvents (Crypto.HMACSHA256.ARM64.saveCode 96#64) d.entry ++ ·)
    apply args_public
    · simp [enteredState,pc]
    · simp [enteredState,sp]
    · exact congrArg Request.count same.req
    · exact congrArg Request.work same.req
    · exact h.countRead
    · exact g.countRead
    · exact h.workRead
    · exact g.workRead
    · exact dest.trans dest'.symm
  · rw [decodedEvents_length];decide +kernel


#print axioms entry_public

end Crypto.Kzg.G1Lincomb.ARM64
