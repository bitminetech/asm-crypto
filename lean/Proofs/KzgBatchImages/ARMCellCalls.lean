import Proofs.KzgBatchImages.CellRoutine
import Proofs.ARM64.LinkedExecution
import Proofs.Poly1305.ARM64Linked

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 46000000
namespace Crypto.Kzg.BatchImages.CellRoutine.ARM64.Calls

open Arm64 (State)
open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (InstructionObservation address_delta instructionObservation loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state decodeAt)

def calls : CellRoutine → List Call
  | .verify => Crypto.KzgVerifyCellKzgProofBatch.Image.arm64Calls
  | .recover => Crypto.KzgRecoverCellsAndKzgProofs.Image.arm64Calls

def bytes : CellRoutine → List (Array UInt8)
  | .verify => Crypto.KzgVerifyCellKzgProofBatch.Image.arm64Instructions
  | .recover => Crypto.KzgRecoverCellsAndKzgProofs.Image.arm64Instructions

def program (p : CellRoutine) (base : Address) : Arm64.Program :=
  {Arm64.Program.ofSvc Arm64.noSyscalls with
    base := base
    code := (bytes p).flatMap fun x => x.toList.map UInt8.toBitVec}

def branch (c : Call) := Arm64.Instr.bl (BitVec.ofInt 64 (c.2.2 - c.1))
def site (p : CellRoutine) (c : Call) :=
  decide (decodeAt (program p) c.1 = some (branch c))

theorem all_sites (p : CellRoutine) : checked (calls p) (site p) = true := by
  cases p <;> decide +kernel

def entered (c : Call) (base : Address) (s : State) :=
  (s.writeReg64 .lr (link 4 c base)).setPC (target c base)

theorem call_effect {base : Address} (c : Call) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 c.1) :
    execute (branch c) s = entered c base s := by
  unfold branch
  rw [call_state]
  change (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + _) = _
  rw [pc,destination,BitVec.add_assoc,← BitVec.ofNat_add]
  rfl

def callLog (c : Call) (base sp : Address) : List InstructionObservation :=
  [⟨base + BitVec.ofNat 64 c.1,target c base,sp,sp,[]⟩]

theorem call_replay {base : Address} {p : CellRoutine} {c : Call} (s : State)
    (member : c ∈ calls p)
    (pc : s.pc = base + BitVec.ofNat 64 c.1)
    (loaded : (program p base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (fun _ : Unit => program p base) s (callLog c base s.sp) (entered c base s) := by
  obtain ⟨fit,ok⟩ := extract (all_sites p) member
  have offset : (s.pc - base).toNat = c.1 := by
    rw [pc,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  have declared : (program p base).fetch s.pc = some (branch c) := by
    change (((program p base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [offset]
    exact of_decide_eq_true ok
  have edge : LinkedExecution (fun _ : Unit => program p base) s [instructionObservation (branch c) s]
      (execute (branch c) s) :=
    .step (routine := ()) (.call _) live declared
      (loaded_fetch_of_fetch loaded declared) (.nil _ (by rw [call_effect c s pc];exact live))
  have obs : [instructionObservation (branch c) s] = callLog c base s.sp := by
    change [(⟨s.pc,(execute (branch c) s).pc,s.sp,(execute (branch c) s).sp,[]⟩ : InstructionObservation)] = _
    rw [call_effect c s pc,pc]
    rfl
  rw [obs,call_effect c s pc] at edge
  exact edge

#print axioms all_sites
#print axioms call_effect
#print axioms call_replay
end Crypto.Kzg.BatchImages.CellRoutine.ARM64.Calls
