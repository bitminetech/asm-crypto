import EthLib.Cryptography.Hash.Keccak
import Models.Keccak256Image
import Proofs.HMACSHA256.LinkedCalls
import Proofs.HMACSHA256.CodeLayout

namespace Crypto.Keccak256

open Crypto.HMACSHA256
open EthLib.Cryptography.Hash.Keccak

def roundConstant (table : Array UInt8) (i : Fin ROUNDS) : Option UInt64 :=
  ((Routine.mk 0 table).readLittle (8 * i.val) 8).map UInt64.ofNat

/-- Every chunk is decoded at byte zero and must be consumed in full. The
result associates that instruction with its offset in the concatenated image. -/
def decodeSequence {Instr : Type} (decode : Array UInt8 → Option Instr) (width : Instr → Nat)
    (limit offset : Nat) : List (Array UInt8) → Option (List (Nat × Instr))
  | [] => if offset = limit then some [] else none
  | bytes :: rest => do
    let instr ← decode bytes
    guard (0 < width instr ∧ width instr = bytes.size)
    let tail ← decodeSequence decode width limit (offset + width instr) rest
    return (offset, instr) :: tail

def instructionAt {Instr : Type} (decoded : Option (List (Nat × Instr))) (offset : Nat) : Option Instr := do
  let instruction ← (← decoded).find? (fun entry => entry.1 == offset)
  return instruction.2

/-- A decoded sequence has contiguous fall-through by construction. Check
that its only return is the recorded final instruction and all explicit edges
stay at instruction starts inside the function. -/
def leafLayout {Instr : Type} (decoded : Option (List (Nat × Instr)))
    (flow : Nat → Instr → Option Flow) (returnOffset : Nat) : Bool := ((do
  let code ← decoded
  let sites ← code.mapM fun (offset, instr) => (flow offset instr).map fun f => (offset, f)
  let targets := sites.map Prod.fst
  let returns := sites.filterMap fun (offset, f) => if f = .ret then some offset else none
  return returns == [returnOffset] && targets.getLast? == some returnOffset &&
    sites.all fun (_, f) => match f with
      | .branch dst | .jump dst => targets.any fun offset => (offset : Int) == dst
      | .call _ => false
      | _ => true) : Option Bool).getD false

set_option maxHeartbeats 6000000 in
theorem ARM64.roundConstants_match : ∀ i : Fin ROUNDS,
    roundConstant ARM64.constants i = some RC[i] := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem X86_64.roundConstants_match : ∀ i : Fin ROUNDS,
    roundConstant X86_64.constants i = some RC[i] := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem RISCV64.roundConstants_match : ∀ i : Fin ROUNDS,
    roundConstant RISCV64.constants i = some RC[i] := by decide +kernel

end Crypto.Keccak256
