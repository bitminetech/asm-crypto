import Proofs.KzgBatchInverse.ARMEntryTrace
import Proofs.KzgFft.ARMReserve

set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : State}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

variable {d : Context}
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length enteredState)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals)
open Crypto.X25519.Mul.ARM64 (mov)


theorem args_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (size : s.readReg64 .x1 = t.readReg64 .x1) (inv : s.readReg64 .x3 = t.readReg64 .x3)
    (a : s.mem.canRead (s.readReg64 .x1) 8 = true) (b : t.mem.canRead (t.readReg64 .x1) 8 = true)
    (e : s.mem.canRead (s.readReg64 .x3) 8 = true) (f : t.mem.canRead (t.readReg64 .x3) 8 = true) :
    decodedEvents pointers s = decodedEvents pointers t := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at size inv a b e f
  simp (config := {decide := true}) [pointers,setupOps,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,execLdr,Memory.readSized,MemWidth.bytes,checkAddrSPAligned,
    AddrMode.baseReg,checkRegSPAligned,evalAddrMode,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.setMem,State.setPC,State.advancePC,RegFile.read,RegFile.write,a,b,e,f,pc,sp]
  all_goals simp [size,inv]

theorem entry_public (same : Public c d) (h : Ready c c.entry) (g : Ready d d.entry)
    (ls : Live c.entry) (lt : Live d.entry) :
    entryEvents c = entryEvents d ∧ (entryEvents c).length ≤ 24 := by
  have pc : c.entry.pc = d.entry.pc := same.base
  have sp : c.entry.sp = d.entry.sp := congrArg Stack.top same.stack
  unfold entryEvents
  constructor
  · have eq := BatchInverse.ARM64.initial_observations c.entry h.stackAligned h.frameAligned h.saveWrite
    rw [pc,sp,← BatchInverse.ARM64.initial_observations d.entry g.stackAligned g.frameAligned g.saveWrite] at eq
    have shape : BatchInverse.ARM64.initial = callerEnter 64 ++ [mov .x19 .x2,mov .x20 .x0] := rfl
    rw [shape,decodedEvents_append,decodedEvents_append] at eq
    have enter := List.append_inj_left eq (by rw [decodedEvents_length,decodedEvents_length])
    rw [capture_bytes,decodedEvents_append,decodedEvents_append,enter,
      enter_caller _ _ h.stackAligned h.frameAligned h.saveWrite,
      enter_caller _ _ g.stackAligned g.frameAligned g.saveWrite]
    apply congrArg (decodedEvents (callerEnter 64) d.entry ++ ·)
    apply args_public
    · simp [reserveLocals,enteredState,pc]
    · simp [reserveLocals,enteredState,sp]
    · exact congrArg Request.count same.req
    · exact congrArg Request.flag same.req
    · exact h.countRead
    · exact g.countRead
    · exact h.flagRead
    · exact g.flagRead
  · rw [decodedEvents_length];decide +kernel


#print axioms entry_public
end Crypto.Kzg.Fft.ARM64
