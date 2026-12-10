import Proofs.BlsFpSqrt.RISCVStandardInvocation
import Proofs.BlsFpSqrt.RISCVDecision
import Proofs.BlsFpSqrt.RISCVReturn
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpSqrt.RISCV64 (compareHead scanStep reject copySetup finish)
open Crypto.Poly1305.RISCV64 (Op execute scalar Replay checkFragment fragment_replay CodeGrants DataGrants loaded)
open Crypto.BlsG1Neg.RISCV64 (copyWord)

abbrev Checked := checkFragment Crypto.BlsFpSqrt.Standard.riscvInstructions

theorem spans_checked :
    Checked 0 (entry ++ [call 0]) = true ∧
    Checked 48 (squareArguments ++ [call 1]) = true ∧
    Checked 58 compareHead = true ∧ Checked 68 scanStep = true ∧
    Checked 94 [reject] = true ∧ Checked 98 copySetup = true ∧
    Checked 104 copyWord = true ∧ Checked 122 (finish 0) = true ∧
    Checked 154 (finish 10) = true := by decide +kernel

theorem wrapper_fragment {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : Checked off ops = true)
    (site : s.pc = base + BitVec.ofNat 64 off)
    (code : loaded Crypto.BlsFpSqrt.Standard.riscvInstructions base s)
    (rights : CodeGrants Crypto.BlsFpSqrt.Standard.riscvInstructions base s) (data : DataGrants ops s) :
    ∃ events, Replay Crypto.BlsFpSqrt.Standard.riscvInstructions base s ops events (execute ops s) :=
  fragment_replay checked site code rights data

end Crypto.BlsFpSqrt.RISCV64.Standard
