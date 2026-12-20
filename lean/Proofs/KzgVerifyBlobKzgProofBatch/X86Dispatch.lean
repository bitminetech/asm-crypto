import Proofs.KzgVerifyBlobKzgProofBatch.Dispatch
import Proofs.KzgVerifyBlobKzgProofBatch.X86Code
import Proofs.BlsG1Uncompress.X86WrapperFamily

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 46000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calls
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.Linked (LinkedReplay Family)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsG1Uncompress.X86_64 (wrapperFamily)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)

def bytes (adx : Bool) (p : Placement) :=
  if adx then x86ADXInstructions.set x86ADXShaIndex p.2.2
  else x86Instructions.set x86ShaIndex p.2.2

def profiles (adx : Bool) := if adx then x86ADXShaCalls else x86ShaCalls
def calls (adx : Bool) := if adx then x86ADXCalls else x86Calls

def family (adx : Bool) (p : Placement) (base : Val) : Family Unit :=
  {wrapperFamily base with bytes := fun _ => bytes adx p, decoder := fun _ => decodeChunk}

def call (p : Placement) (c : Call) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (delta p c - c.1 - 5))), 5⟩

def site (adx : Bool) (p : Placement) (c : Call) :=
  decide (decodeAt decodeChunk (bytes adx p) c.1 = some (call p c))

theorem all_sites (adx : Bool) : checked (profiles adx) (calls adx) (site adx) = true := by
  cases adx <;> decide +kernel

def entered (p : Placement) (c : Call) (base : Val) (s : Cpu) :=
  { s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (link 5 c base)
    rip := target p c base }

theorem call_effect {base : Val} (p : Placement) (c : Call) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 c.1) (live : s.ms = none)
    (can : canonical (target p c base) = true) :
    step (call p c) s = entered p c base s := by
  have resume : s.rip + 5#64 = link 5 c base := by
    rw [pc,link,BitVec.ofNat_add,BitVec.add_assoc]
  have dest : s.rip + 5#64 + BitVec.ofInt 64 (delta p c - c.1 - 5) = target p c base := by
    rw [resume,link,target,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add]
    congr 2
    omega
  unfold call
  rw [step_call_rel _ live (by rw [dest]; exact can),dest,resume]
  rfl

def callPush (s : Cpu) : List DataAccess := [⟨true, s.regs.get .rsp - 8#64, 8⟩]

theorem call_replay {base : Val} {rights : Authority} {adx : Bool} {p : Placement} {c : Call} (s : Cpu)
    (placed : p ∈ profiles adx) (member : c ∈ calls adx)
    (pc : s.rip = base + BitVec.ofNat 64 c.1)
    (image : loaded (bytes adx p) base s) (live : s.ms = none)
    (can : canonical (target p c base) = true)
    (authority : PermittedAccesses rights s (call p c) (callPush s)) :
    LinkedReplay (family adx p base) rights s
      [(s.rip,call p c,callPush s)] (entered p c base s) := by
  obtain ⟨fit,ok⟩ := extract (all_sites adx) placed member
  have dec : decodeAt decodeChunk (bytes adx p) c.1 = some (call p c) := of_decide_eq_true ok
  have fetch := fetch_loaded image pc fit dec
  rw [← call_effect p c s pc live can]
  exact .step (family := family adx p base) (r := ()) live fetch (.call _) rfl authority (.nil _)

#print axioms all_sites
#print axioms call_effect
#print axioms call_replay
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calls
