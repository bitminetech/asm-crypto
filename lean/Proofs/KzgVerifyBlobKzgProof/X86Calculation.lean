import Proofs.KzgVerifyBlobKzgProof.X86Linked
import Proofs.KzgVerifyBlobKzgProof.Step
import Proofs.BlsG1Uncompress.X86WrapperFamily
import Proofs.BlsG1Uncompress.X86HalfwordReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Wrapper.Follow
open Crypto.KzgVerifyBlobKzgProof.Image

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay Family)
open Crypto.X86_64.FieldReplay (Replay loaded decodeAt fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsG1Uncompress.X86_64 (wrapperFamily)


inductive Calculation where
  | challenge | evaluate

def callPC : Calculation → Nat
  | .challenge => 136
  | .evaluate => 172

def returnPC : Calculation → Nat
  | .challenge => 141
  | .evaluate => 177

def argPC : Calculation → Nat
  | .challenge => 109
  | .evaluate => 141

theorem call_offsets (c : Calculation) : callPC c + 5 = returnPC c ∧
    callPC c = (match c with
    | .challenge => x86ChallengeCall
    | .evaluate => x86EvaluateCall) := by
  cases c <;> decide +kernel


def delta (c : Calculation) (adx : Bool) : Int :=
  match c with
  | .challenge => if adx then x86ADXChallengeDelta else x86ChallengeDelta
  | .evaluate => if adx then x86ADXEvaluateDelta else x86EvaluateDelta

def call (site : Calculation) (adx : Bool) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (delta site adx - (callPC site) - 5))), 5⟩

def target (site : Calculation) (adx : Bool) (base : Val) :=
  base + BitVec.ofInt 64 (delta site adx)

theorem call_decodes (adx : Bool) (site : Calculation) :
    decodeAt decodeChunk (bytes adx) (callPC site) = some (call site adx) := by
  cases site <;> cases adx <;> decide +kernel

theorem call_effect {base : Val} (adx : Bool) (site : Calculation) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (callPC site)) (live : s.ms = none)
    (can : canonical (target site adx base) = true) :
    step (call site adx) s = { s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 ((callPC site) + 5))
      rip := target site adx base } := by
  have resume : s.rip + 5#64 = base + BitVec.ofNat 64 ((callPC site) + 5) := by
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  have dest : s.rip + 5#64 + BitVec.ofInt 64 (delta site adx - (callPC site) - 5) = target site adx base := by
    rw [resume, target, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 2
    omega
  unfold call
  rw [step_call_rel _ live (by rw [dest]; exact can), dest, resume]
  rfl

def callPush (s : Cpu) : List DataAccess := [⟨true, s.regs.get .rsp - 8#64, 8⟩]

theorem call_replay {base : Val} {rights : Authority} (adx : Bool) (site : Calculation) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (callPC site))
    (image : loaded (bytes adx) base s) (live : s.ms = none)
    (authority : PermittedAccesses rights s (call site adx) (callPush s)) :
    LinkedReplay (profileWrapperFamily adx base) rights s
      [(s.rip, call site adx, callPush s)] (step (call site adx) s) := by
  have fit : (callPC site) < 2^64 := by cases site <;> decide +kernel
  have fetch := fetch_loaded image pc fit (call_decodes adx site)
  exact .step (family := profileWrapperFamily adx base) (r := ()) live fetch (.call _) rfl authority (.nil _)

#print axioms call_offsets
#print axioms call_decodes
#print axioms call_effect
#print axioms call_replay

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Wrapper.Follow
