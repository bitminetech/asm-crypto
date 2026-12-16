import Proofs.KzgFft.ARMJoint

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

inductive Edge where
  | start
  | stageGuard
  | reset
  | pairNext
  | stageNext
  | inverseGuard
  | scaleStart
  | scaleNext

namespace Edge

def code : Edge → List Instr
  | .start => Crypto.Kzg.Fft.ARM64.start
  | .stageGuard => Crypto.Kzg.Fft.ARM64.stageGuard
  | .reset => Crypto.Kzg.Fft.ARM64.reset
  | .pairNext => Crypto.Kzg.Fft.ARM64.pairNext
  | .stageNext => Crypto.Kzg.Fft.ARM64.stageNext
  | .inverseGuard => Crypto.Kzg.Fft.ARM64.inverseGuard
  | .scaleStart => Crypto.Kzg.Fft.ARM64.scaleStart
  | .scaleNext => Crypto.Kzg.Fft.ARM64.scaleNext

def entry : Edge → Nat
  | .start => 56
  | .stageGuard => 64
  | .reset => 68
  | .pairNext => 212
  | .stageNext => 224
  | .inverseGuard => 236
  | .scaleStart => 280
  | .scaleNext => 320

def result (e : Edge) (s : State) := runDecoded e.code s
def trace (e : Edge) (s : State) := decodedEvents e.code s
variable {c : Context} {s t : State}

theorem checked (e : Edge) : linearCheck e.entry e.code = true := by
  cases e with
  | start => exact fragments.startOK
  | stageGuard => exact fragments.stageGuardOK
  | reset => exact fragments.resetOK
  | pairNext => exact fragments.pairNextOK
  | stageNext => exact fragments.stageNextOK
  | inverseGuard => exact fragments.inverseGuardOK
  | scaleStart => exact fragments.scaleStartOK
  | scaleNext => exact fragments.scaleNextOK

theorem path (e : Edge) (h : Running c s)
    (pc : s.pc = c.base + BitVec.ofNat 64 e.entry)
    (live : (e.result s).status = .Running) :
    c.Path s (e.trace s) (e.result s) := by
  have r := h.active.ready
  exact segment (r := .main) rfl e.checked pc r.code live

theorem equal_trace (e : Edge) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (dest : (e.result s).pc = (e.result t).pc) :
    e.trace s = e.trace t ∧ (e.trace s).length ≤ 8 := by
  cases e <;> simp (config := {decide := true}) [trace,result,runDecoded,code,
    start_bytes,startOps,
    stageGuard_bytes,stageGuardOps,
    reset_bytes,resetOps,
    pairNext_bytes,pairNextOps,
    stageNext_bytes,stageNextOps,
    inverseGuard_bytes,inverseGuardOps,
    scaleStart_bytes,scaleStartOps,
    scaleNext_bytes,scaleNextOps,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    execAddSubImm,execAddSubShift,execMoveWide,execBitfield,evalAddSub,State.readReg,State.writeReg,
    State.writeReg64,State.advancePC,State.setPC,State.setPState,pc,sp,State.readReg64,RegFile.read,RegFile.write] at dest ⊢
  all_goals first | exact ⟨dest,by split_ifs <;> rfl⟩ | exact dest | split_ifs <;> rfl

end Edge
end Crypto.Kzg.Fft.ARM64
