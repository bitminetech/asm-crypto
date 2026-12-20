import Proofs.KzgVerifyBlobKzgProof.ARMLinked
import Proofs.KzgVerifyBlobKzgProof.Step
import Proofs.AES128CTR.ARM64Registers
import Proofs.BlsG2Neg.ARM64Trace

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Wrapper.Follow
open Crypto.KzgVerifyBlobKzgProof.Image

open Arm64 (State)
open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (InstructionObservation address_delta dataAccesses instructionObservation
  loaded_fetch_of_fetch runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm call_state checkStraightLine_permitted fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG2Neg.ARM64 (replay_observes)


inductive Calculation where
  | challenge | evaluate

def callPC : Calculation → Nat
  | .challenge => 144
  | .evaluate => 176

def returnPC : Calculation → Nat
  | .challenge => 148
  | .evaluate => 180

def argPC : Calculation → Nat
  | .challenge => 116
  | .evaluate => 148

theorem call_offsets (c : Calculation) : callPC c + 4 = returnPC c ∧
    callPC c = (match c with
    | .challenge => arm64ChallengeCall
    | .evaluate => arm64EvaluateCall) := by
  cases c <;> decide +kernel


def delta : Calculation → Int
  | .challenge => arm64ChallengeDelta
  | .evaluate => arm64EvaluateDelta

def branch (c : Calculation) := Arm64.Instr.bl (BitVec.ofInt 64 (delta c - callPC c))

theorem call_decodes (c : Calculation) :
    Crypto.Poly1305.ARM64.decodeAt program (callPC c) = some (branch c) := by
  cases c <;> decide +kernel

def entered (c : Calculation) (base : Address) (s : State) :=
  (s.writeReg64 .lr (base + BitVec.ofNat 64 (returnPC c))).setPC (base + BitVec.ofInt 64 (delta c))

theorem call_effect {base : Address} (c : Calculation) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (callPC c)) :
    execute (branch c) s = entered c base s := by
  unfold branch
  rw [call_state]
  have dest : BitVec.ofNat 64 (callPC c) + BitVec.ofInt 64 (delta c - callPC c) =
      BitVec.ofInt 64 (delta c) := by
    rw [← BitVec.ofInt_natCast,← BitVec.ofInt_add]
    congr 1
    omega
  change (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + _) = _
  rw [pc,BitVec.add_assoc,BitVec.add_assoc,dest,← BitVec.ofNat_add,(call_offsets c).1]
  rfl

def callLog (c : Calculation) (base sp : Address) : List InstructionObservation :=
  [⟨base + BitVec.ofNat 64 (callPC c),base + BitVec.ofInt 64 (delta c),sp,sp,[]⟩]

theorem call_replay {base : Address} (c : Calculation) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (callPC c))
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (callLog c base s.sp) (entered c base s) := by
  have fit : callPC c < 2^64 := by cases c <;> decide
  have offset : (s.pc - base).toNat = callPC c := by
    rw [pc,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  have declared : (imageAt base .wrapper).fetch s.pc = some (branch c) := by
    change (((imageAt base .wrapper).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [offset]
    exact call_decodes c
  have edge : LinkedExecution (imageAt base) s [instructionObservation (branch c) s] (execute (branch c) s) :=
    .step (routine := Image.wrapper) (.call _) live declared
      (loaded_fetch_of_fetch loaded declared) (.nil _ (by rw [call_effect c s pc];exact live))
  have obs : [instructionObservation (branch c) s] = callLog c base s.sp := by
    change [(⟨s.pc,(execute (branch c) s).pc,s.sp,(execute (branch c) s).sp,[]⟩ : InstructionObservation)] = _
    rw [call_effect c s pc,pc]
    rfl
  rw [obs,call_effect c s pc] at edge
  exact edge

#print axioms call_offsets
#print axioms call_decodes
#print axioms call_effect
#print axioms call_replay

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Wrapper.Follow
