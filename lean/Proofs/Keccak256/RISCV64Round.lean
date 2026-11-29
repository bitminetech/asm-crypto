import Proofs.Keccak256.RISCV64Code
import Proofs.Keccak256.RoundProgram
import Proofs.Keccak256.WordFrame

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Reg)
open EthLib.Cryptography.Hash.Keccak

def slot (r : Reg) : Location := .register r.toNat

def reg (r : Reg) : Term :=
  if r = 0#5 then .literal 0 else .read (slot r)

def stack (offset : BitVec 64) : Option Location :=
  (stackWord offset).map Location.stack

def roundInstruction : Op → Option Assignment
  | .core (.scalar ⟨.load .double dst base offset, _⟩) => do
    if base = 2#5 then return ⟨slot dst, .read (← stack offset)⟩
    if base = 17#5 ∧ offset = 0#64 then return ⟨slot dst, .roundConstant⟩
    none
  | .core (.scalar ⟨.store .double src base offset, _⟩) => do
    guard (base = 2#5)
    return ⟨← stack offset, reg src⟩
  | .core (.scalar ⟨.xor dst a b, _⟩) => some ⟨slot dst, .xor (reg a) (reg b)⟩
  | .core (.scalar ⟨.or dst a b, _⟩) => some ⟨slot dst, .or (reg a) (reg b)⟩
  | .core (.scalar ⟨.and dst a b, _⟩) => some ⟨slot dst, .and (reg a) (reg b)⟩
  | .core (.scalar ⟨.add dst base a, _⟩) => if base = 0#5 then some ⟨slot dst, reg a⟩ else none
  | .core (.scalar ⟨.slli dst src n, _⟩) => some ⟨slot dst, .left (reg src) n.toNat⟩
  | .core (.scalar ⟨.srli dst src n, _⟩) => some ⟨slot dst, .right (reg src) n.toNat⟩
  | .xorImmediate dst src imm =>
    if imm = BitVec.allOnes 64 then some ⟨slot dst, .not (reg src)⟩ else none
  | _ => none

def roundCode : Option (List Op) := decoded.map fun code =>
  (code.filter fun (offset, _) => 0xc0 ≤ offset && offset < 0x528).map Prod.snd

def roundProgram : Option (List Assignment) := roundCode.bind (List.mapM roundInstruction)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem round_checked : (roundProgram.map matchesRound).getD false = true := by decide +kernel

theorem round_computes (input : Location → UInt64) (i : Fin ROUNDS) :
    ∃ steps, roundProgram = some steps ∧
      ofLanes (fun lane => runWords RC[i] steps input (.stack lane)) =
        round i (ofLanes (fun lane => input (.stack lane))) :=
  identified_round round_checked input i

end Crypto.Keccak256.RISCV64
