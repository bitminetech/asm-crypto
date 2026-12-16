import Proofs.KzgQuotientInDomain.ARMBody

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

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}

def tickCode (b : Bool) := if b then advance else next
def tickAt (b : Bool) : Nat := if b then 240 else 104
def tickOut (b : Bool) : Nat := if b then 252 else 116
def tickBack (b : Bool) := startPC (if b then .diff else .sub)
def destination (b : Bool) (i : Nat) := if i + 1 < 4096 then tickBack b else tickOut b

def tickEvents (b : Bool) (s : State) := decodedEvents (tickCode b) s
def tick (b : Bool) (s : State) := runDecoded (tickCode b) s

theorem tick_test (hi : i < 4096) :
    (BitVec.ofNat 64 i + 1#64 < 4096#64) ↔ i + 1 < 4096 := by
  rw [BitVec.lt_def,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem tick_public (b : Bool) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (idx : s.readReg64 .x26 = t.readReg64 .x26) :
    tickEvents b s = tickEvents b t ∧ (tickEvents b s).length ≤ 5 := by
  change s.regs.regs 26#5 = t.regs.regs 26#5 at idx
  cases b <;> simp (config := {decide := true}) [tickEvents,tickCode,next_bytes,nextOps,
    advance_bytes,advanceOps,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    execAddSubImm,evalAddSub,State.readReg,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,State.setPState,pc,sp,State.readReg64,RegFile.read,RegFile.write,idx]
  all_goals split <;> exact ⟨rfl,rfl⟩

theorem tick_path {b : Bool} (h : AtIndex c s i (tickAt b)) (live : (tick b s).status = .Running) :
    c.Path s (tickEvents b s) (tick b s) := by
  have r := h.running.active.ready
  cases b
  · exact segment fragments.nextOK h.pc r.code live
  · exact segment fragments.advanceOK h.pc r.code live

end Crypto.Kzg.QuotientInDomain.ARM64
