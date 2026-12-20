import Proofs.KzgVerifyBlobKzgProofBatch.Dispatch
import Proofs.ARM64.LinkedExecution
import Proofs.Poly1305.ARM64Linked

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 46000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calls
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 (State)
open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (InstructionObservation address_delta instructionObservation loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state decodeAt)

def program (p : Placement) (base : Address) : Arm64.Program :=
  {Arm64.Program.ofSvc Arm64.noSyscalls with
    base := base
    code := (arm64Instructions.set arm64ShaIndex p.2.2).flatMap fun x => x.toList.map UInt8.toBitVec}

def branch (p : Placement) (c : Call) := Arm64.Instr.bl (BitVec.ofInt 64 (delta p c - c.1))
def site (p : Placement) (c : Call) :=
  decide (decodeAt (program p) c.1 = some (branch p c))

theorem all_sites : checked arm64ShaCalls arm64Calls site = true := by decide +kernel

def entered (p : Placement) (c : Call) (base : Address) (s : State) :=
  (s.writeReg64 .lr (link 4 c base)).setPC (target p c base)

theorem call_effect {base : Address} (p : Placement) (c : Call) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 c.1) :
    execute (branch p c) s = entered p c base s := by
  unfold branch
  rw [call_state]
  change (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + _) = _
  rw [pc,destination,BitVec.add_assoc,← BitVec.ofNat_add]
  rfl

def callLog (p : Placement) (c : Call) (base sp : Address) : List InstructionObservation :=
  [⟨base + BitVec.ofNat 64 c.1,target p c base,sp,sp,[]⟩]

theorem call_replay {base : Address} {p : Placement} {c : Call} (s : State)
    (placed : p ∈ arm64ShaCalls) (member : c ∈ arm64Calls)
    (pc : s.pc = base + BitVec.ofNat 64 c.1)
    (loaded : (program p base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (fun _ : Unit => program p base) s (callLog p c base s.sp) (entered p c base s) := by
  obtain ⟨fit,ok⟩ := extract all_sites placed member
  have offset : (s.pc - base).toNat = c.1 := by
    rw [pc,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  have declared : (program p base).fetch s.pc = some (branch p c) := by
    change (((program p base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [offset]
    exact of_decide_eq_true ok
  have edge : LinkedExecution (fun _ : Unit => program p base) s [instructionObservation (branch p c) s]
      (execute (branch p c) s) :=
    .step (routine := ()) (.call _) live declared
      (loaded_fetch_of_fetch loaded declared) (.nil _ (by rw [call_effect p c s pc];exact live))
  have obs : [instructionObservation (branch p c) s] = callLog p c base s.sp := by
    change [(⟨s.pc,(execute (branch p c) s).pc,s.sp,(execute (branch p c) s).sp,[]⟩ : InstructionObservation)] = _
    rw [call_effect p c s pc,pc]
    rfl
  rw [obs,call_effect p c s pc] at edge
  exact edge

#print axioms all_sites
#print axioms call_effect
#print axioms call_replay
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calls
