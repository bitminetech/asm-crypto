import Proofs.KzgBatchImages.CellRoutine
import Proofs.KzgBatchImages.X86Start
import Proofs.BlsG1Uncompress.X86WrapperFamily

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 46000000
namespace Crypto.Kzg.BatchImages.CellRoutine.X86_64.Calls

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.Linked (LinkedReplay Family)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsG1Uncompress.X86_64 (wrapperFamily)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)

def calls (adx : Bool) : CellRoutine → List Call
  | .verify => if adx then Crypto.KzgVerifyCellKzgProofBatch.Image.x86ADXCalls else Crypto.KzgVerifyCellKzgProofBatch.Image.x86Calls
  | .recover => if adx then Crypto.KzgRecoverCellsAndKzgProofs.Image.x86ADXCalls else Crypto.KzgRecoverCellsAndKzgProofs.Image.x86Calls

def bytes (adx : Bool) : CellRoutine → List (Array UInt8)
  | .verify => if adx then Crypto.KzgVerifyCellKzgProofBatch.Image.x86ADXInstructions else Crypto.KzgVerifyCellKzgProofBatch.Image.x86Instructions
  | .recover => if adx then Crypto.KzgRecoverCellsAndKzgProofs.Image.x86ADXInstructions else Crypto.KzgRecoverCellsAndKzgProofs.Image.x86Instructions

def family (adx : Bool) (p : CellRoutine) (base : Val) : Family Unit :=
  {wrapperFamily base with bytes := fun _ => bytes adx p, decoder := fun _ => decodeChunk}

def call (c : Call) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (c.2.2 - c.1 - 5))), 5⟩

def site (adx : Bool) (p : CellRoutine) (c : Call) :=
  decide (decodeAt decodeChunk (bytes adx p) c.1 = some (call c))

theorem all_sites (adx : Bool) (p : CellRoutine) : checked (calls adx p) (site adx p) = true := by
  cases adx <;> cases p <;> decide +kernel

def entered (c : Call) (base : Val) (s : Cpu) :=
  { s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (link 5 c base)
    rip := target c base }

theorem call_effect {base : Val} (c : Call) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 c.1) (live : s.ms = none)
    (can : canonical (target c base) = true) :
    step (call c) s = entered c base s := by
  have resume : s.rip + 5#64 = link 5 c base := by
    rw [pc,link,BitVec.ofNat_add,BitVec.add_assoc]
  have dest : s.rip + 5#64 + BitVec.ofInt 64 (c.2.2 - c.1 - 5) = target c base := by
    rw [resume,link,target,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add]
    congr 2
    omega
  unfold call
  rw [step_call_rel _ live (by rw [dest]; exact can),dest,resume]
  rfl

def callPush (s : Cpu) : List DataAccess := [⟨true, s.regs.get .rsp - 8#64, 8⟩]

theorem call_replay {base : Val} {rights : Authority} {adx : Bool} {p : CellRoutine} {c : Call} (s : Cpu)
    (member : c ∈ calls adx p)
    (pc : s.rip = base + BitVec.ofNat 64 c.1)
    (image : loaded (bytes adx p) base s) (live : s.ms = none)
    (can : canonical (target c base) = true)
    (authority : PermittedAccesses rights s (call c) (callPush s)) :
    LinkedReplay (family adx p base) rights s
      [(s.rip,call c,callPush s)] (entered c base s) := by
  obtain ⟨fit,ok⟩ := extract (all_sites adx p) member
  have dec : decodeAt decodeChunk (bytes adx p) c.1 = some (call c) := of_decide_eq_true ok
  have fetch := fetch_loaded image pc fit dec
  rw [← call_effect c s pc live can]
  exact .step (family := family adx p base) (r := ()) live fetch (.call _) rfl authority (.nil _)

#print axioms all_sites
#print axioms call_effect
#print axioms call_replay
end Crypto.Kzg.BatchImages.CellRoutine.X86_64.Calls
