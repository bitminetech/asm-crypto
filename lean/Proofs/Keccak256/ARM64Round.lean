import Proofs.Keccak256.ARM64Code
import Proofs.Keccak256.RoundProgram
import Proofs.Keccak256.WordFrame

namespace Crypto.Keccak256.ARM64

open EthLib.Cryptography.Hash.Keccak

def register : Arm64.Reg → Option Location
  | .gpr r => if r = 31 then none else some (.register r.toNat)
  | _ => none

def stack (offset : BitVec 64) : Option Location :=
  (stackWord offset).map Location.stack

def roundInstruction : Arm64.Instr → Option (List Assignment)
  | .ldr .W64 .X64 false rt (.Offset .sp offset) => do
    return [⟨← register rt, .read (← stack offset)⟩]
  | .ldr .W64 .X64 false rt (.PostIndex .x6 8#64) => do
    let table := Location.register 6
    return [⟨table, .add (.read table) (.literal 8)⟩, ⟨← register rt, .roundConstant⟩]
  | .ldp .W64 false a b (.Offset .sp offset) => do
    return [⟨← register a, .read (← stack offset)⟩, ⟨← register b, .read (← stack (offset + 8#64))⟩]
  | .str .X64 rt (.Offset .sp offset) => do
    return [⟨← stack offset, .read (← register rt)⟩]
  | .extr .W64 rd rn rm count => do
    guard (rn = rm ∧ count < 64)
    return [⟨← register rd, .rotate (.read (← register rn)) ((64 - count) % 64)⟩]
  | .logicalShift .W64 op dst lhs rhs .LSL 0 => do
    let a := Term.read (← register lhs)
    let b := Term.read (← register rhs)
    let value ← match op with
      | .EOR => some (.xor a b)
      | .BIC => some (.and a (.not b))
      | _ => none
    return [⟨← register dst, value⟩]
  | _ => none

def roundCode : Option (List Arm64.Instr) := do
  let body := (← decoded).filter fun (offset, _) => 0xe8 ≤ offset && offset < 0x594
  return body.map Prod.snd

def roundProgram : Option (List Assignment) := do
  return (← (← roundCode).mapM roundInstruction).flatten

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem round_checked : (roundProgram.map matchesRound).getD false = true := by decide +kernel

theorem round_computes (input : Location → UInt64) (i : Fin ROUNDS) :
    ∃ steps, roundProgram = some steps ∧
      ofLanes (fun lane => runWords RC[i] steps input (.stack lane)) =
        round i (ofLanes (fun lane => input (.stack lane))) :=
  identified_round round_checked input i

end Crypto.Keccak256.ARM64
