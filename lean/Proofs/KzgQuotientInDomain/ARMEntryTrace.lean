import Proofs.KzgBatchInverse.ARMEntryTrace
import Proofs.KzgQuotientInDomain.ARMReserve

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length enteredState)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals)
open Crypto.X25519.Mul.ARM64 (mov)

theorem args_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents pointers s = decodedEvents pointers t := by
  simp (config := {decide := true}) [decodedEvents,pointers,setupOps,instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.advancePC, BitVec.add_assoc,pc,sp]

theorem entry_public (same : Public c d) (h : Ready c c.entry) (g : Ready d d.entry)
    (ls : Live c.entry) (lt : Live d.entry) :
    entryEvents c.entry = entryEvents d.entry ∧ (entryEvents c.entry).length ≤ 24 := by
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
    apply args_public <;> simp [reserveLocals,enteredState,pc,sp]
  · rw [decodedEvents_length];decide +kernel

end Crypto.Kzg.QuotientInDomain.ARM64
