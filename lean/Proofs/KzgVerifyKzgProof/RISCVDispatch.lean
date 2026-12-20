import Proofs.KzgVerifyKzgProof.RISCVLinked
import Proofs.KzgVerifyKzgProof.Step
import Proofs.AES128CTR.RISCV64PublicFragment
import Proofs.AES128CTR.RISCV64OperandGrants

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Wrapper
open Crypto.KzgVerifyKzgProof.Image

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment observations observations_length runDecoded run_append)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)


def callPC : Phase → Nat
  | .commitment => 68
  | .z => 80
  | .y => 92
  | .proof => 104
  | .verify => 126

def returnPC : Phase → Nat
  | .commitment => 72
  | .z => 84
  | .y => 96
  | .proof => 108
  | .verify => 130

def argPC : Phase → Nat
  | .commitment => 60
  | .z => 74
  | .y => 86
  | .proof => 98
  | .verify => 110

theorem call_offsets (c : Phase) : callPC c + 4 = returnPC c ∧
    callPC c = (match c with
    | .commitment => riscvCommitmentCall
    | .z => riscvZCall
    | .y => riscvYCall
    | .proof => riscvProofCall
    | .verify => riscvVerifyCall) := by
  cases c <;> decide +kernel


def delta : Phase → Int
  | .commitment | .proof => riscvG1Delta
  | .z | .y => riscvScalarDelta
  | .verify => riscvVerifyDelta

def call (c : Phase) : Op :=
  .core (.core (.core (.jal 1 (BitVec.ofInt 64 (delta c - callPC c)))))

def entered (c : Phase) (base : Addr) (s : CPU) :=
  {s.put 1#5 (base + BitVec.ofNat 64 (returnPC c)) with pc := base + BitVec.ofInt 64 (delta c)}

theorem call_checked (c : Phase) : checkFragment (callPC c) [call c] = true := by
  cases c <;> decide +kernel

theorem call_effect {base : Addr} (c : Phase) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (callPC c)) :
    runDecoded [call c] s = entered c base s := by
  change {s.put 1#5 (s.pc + 4#64) with pc := s.pc + BitVec.ofInt 64 (delta c - callPC c)} = _
  have dest : BitVec.ofNat 64 (callPC c) + BitVec.ofInt 64 (delta c - callPC c) =
      BitVec.ofInt 64 (delta c) := by
    rw [← BitVec.ofInt_natCast,← BitVec.ofInt_add]
    congr 1
    omega
  rw [pc,BitVec.add_assoc,BitVec.add_assoc,dest,← BitVec.ofNat_add,(call_offsets c).1]
  rfl

theorem call_replay {base : Addr} (c : Phase) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (callPC c)) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s) :
    Replay base s [[.fetch s.pc 4]] (entered c base s) := by
  have grants : DataGrants [call c] s := by
    apply DataGrants.no_memory
    cases c <;> decide +kernel
  have a := fragment_replay (call_checked c) pc image code grants
  rw [call_effect c s pc] at a
  exact a

#print axioms call_offsets
#print axioms call_checked
#print axioms call_effect
#print axioms call_replay

end Crypto.Kzg.VerifyKzgProof.RISCV64.Wrapper
