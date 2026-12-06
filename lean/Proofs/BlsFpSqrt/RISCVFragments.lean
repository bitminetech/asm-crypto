import Proofs.BlsFpSqrt.RISCVCalls
import Proofs.BlsFpSqrt.RISCVDecision
import Proofs.BlsFpSqrt.RISCVReturn
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsFpSqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (Op execute scalar Replay checkFragment fragment_replay CodeGrants DataGrants loaded)
open Crypto.BlsG1Neg.RISCV64 (copyWord)

abbrev Checked := checkFragment riscvInstructions

def squareSetup : List Op :=
  [scalar (.addi 10 2 48) 2, scalar (.add 11 0 2) 2, scalar (.add 12 0 2) 2]

theorem spans_checked :
    Checked 0 (entry ++ [call 0]) = true ∧
    Checked 46 (squareSetup ++ [call 1]) = true ∧
    Checked 56 compareHead = true ∧ Checked 66 scanStep = true ∧
    Checked 92 [reject] = true ∧ Checked 96 copySetup = true ∧
    Checked 102 copyWord = true ∧ Checked 120 (finish 0) = true ∧
    Checked 152 (finish 10) = true := by decide +kernel

theorem wrapper_fragment {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : Checked off ops = true)
    (site : s.pc = base + BitVec.ofNat 64 off)
    (code : loaded riscvInstructions base s)
    (rights : CodeGrants riscvInstructions base s) (data : DataGrants ops s) :
    ∃ events, Replay riscvInstructions base s ops events (execute ops s) :=
  fragment_replay checked site code rights data

end Crypto.BlsFpSqrt.RISCV64
