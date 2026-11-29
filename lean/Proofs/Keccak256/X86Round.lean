import Proofs.Keccak256.X86Code
import Proofs.Keccak256.RoundProgram

namespace Crypto.Keccak256.X86_64

open X86
open EthLib.Cryptography.Hash.Keccak

def location : Operand → Option Location
  | .reg r => some (.register r.index.val)
  | .mem ea => do
    guard (ea.base = some .rsp ∧ ea.index = none ∧ ea.ripRel = false ∧ ea.seg = none ∧
      ea.disp.toNat % 8 = 0 ∧ ea.disp.toNat < 400)
    return .stack (ea.disp.toNat / 8)
  | _ => none

def roundInstruction (instr : Instr) : Option Assignment := do
  guard (!instr.op.lockIllegal)
  match instr.op with
  | .mov .q dst (.mem ea) =>
    guard (wellFormed2 dst (.mem ea))
    if ea.base = some .rsi ∧ ea.index = none ∧ ea.disp = 0 ∧ !ea.ripRel ∧ ea.seg = none then
      return ⟨← location dst, .roundConstant⟩
    return ⟨← location dst, .read (← location (.mem ea))⟩
  | .mov .q dst src => do
    guard (wellFormed2 dst src)
    return ⟨← location dst, .read (← location src)⟩
  | .bin op .q dst src =>
    guard (wellFormed2 dst src)
    let out ← location dst
    let a := Term.read out
    let b := Term.read (← location src)
    let value ← match op with
      | .xor => some (.xor a b)
      | .and => some (.and a b)
      | _ => none
    return ⟨out, value⟩
  | .un .not .q dst =>
    let out ← location dst
    return ⟨out, .not (.read out)⟩
  | .rot .rol .q dst (.imm8 count) =>
    let out ← location dst
    return ⟨out, .rotate (.read out) (count.toNat % 64)⟩
  | _ => none

def roundCode : Option (List Instr) := do
  let body := (← decoded).filter fun (offset, _) => 0xf5 ≤ offset && offset < 0x6a4
  return body.map Prod.snd

def roundProgram : Option (List Assignment) := do
  (← roundCode).mapM roundInstruction

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem round_checked : (roundProgram.map matchesRound).getD false = true := by decide +kernel

theorem round_computes (input : Location → UInt64) (i : Fin ROUNDS) :
    ∃ steps, roundProgram = some steps ∧
      ofLanes (fun lane => runWords RC[i] steps input (.stack lane)) =
        round i (ofLanes (fun lane => input (.stack lane))) :=
  identified_round round_checked input i

end Crypto.Keccak256.X86_64
