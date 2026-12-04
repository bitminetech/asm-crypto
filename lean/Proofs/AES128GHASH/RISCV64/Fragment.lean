import Proofs.AES128GHASH.RISCV64.Linked
import Proofs.AES128CTR.RISCV64Fragments

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants executableAt)
open Crypto.Keccak256 (byteLength)

def GhashOp.linear : GhashOp → Bool
  | .mask => true
  | .aes op => op.linear

theorem GhashOp.linear_pc (op : GhashOp) (linear : op.linear = true) (s : CPU) :
    (op.step s).pc = s.pc + BitVec.ofNat 64 op.width := by
  cases op with
  | mask => rfl
  | aes inner => exact inner.linear_pc linear s

def GhashOp.fetchOnly : GhashOp → Bool
  | .aes (.loadUnsignedWord ..) => false
  | .aes (.core (.core (.core (.scalar ⟨.load .., _⟩)))) => false
  | .aes (.core (.core (.core (.scalar ⟨.store .., _⟩)))) => false
  | _ => true

theorem GhashOp.register_effect (op : GhashOp) (checked : op.fetchOnly = true) (s : CPU) :
    op.accesses s = [.fetch s.pc op.width] ∧ (op.step s).mem = s.mem := by
  cases op with
  | mask => exact ⟨rfl,rfl⟩
  | aes inner =>
    cases inner with
    | loadUnsignedWord => cases checked
    | setIfZero | xorImmediate => exact ⟨rfl,rfl⟩
    | branchNonnegative =>
      refine ⟨rfl, ?_⟩
      simp only [GhashOp.step, Crypto.AES128CTR.RISCV64.Op.step]
      split <;> rfl
    | core poly =>
      cases poly with
      | mul | sltu => exact ⟨rfl,rfl⟩
      | core cha =>
        cases cha with
        | addImmediateWord => exact ⟨rfl,rfl⟩
        | core hmac =>
          cases hmac with
          | sub | lui | jal => exact ⟨rfl,rfl⟩
          | scalar instr =>
            obtain ⟨legacy, width⟩ := instr
            cases legacy <;> first
            | exact ⟨rfl,rfl⟩
            | (cases checked <;> done)
            | refine ⟨rfl, ?_⟩
              simp only [GhashOp.step, Crypto.AES128CTR.RISCV64.Op.step,
                Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
                Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
              split <;> rfl

def checkRegisterPath : Nat → List GhashOp → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (decodeAt off = some op ∧ off % 2 = 0 ∧ off + op.width ≤ byteLength imageBytes ∧ off < 2 ^ 64 ∧ 0 < op.width) &&
      op.fetchOnly && (tail.isEmpty || op.linear) && checkRegisterPath (off + op.width) tail

theorem check_cycle : checkRegisterPath 0x208 cycleCode = true := by decide +kernel

def observations : List GhashOp → CPU → List (List Access)
  | [], _ => []
  | op :: rest, s => op.accesses s :: observations rest (op.step s)

theorem replay_register_path {base : Addr} {s : CPU} {off : Nat} {ops : List GhashOp}
    (checked : checkRegisterPath off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (code : loaded base s)
    (entry : CodeGrants imageBytes base s) :
    Replay base s ops (observations ops s) (runGhash ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil s
  | cons op later ih =>
    simp only [checkRegisterPath, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded, even, range, bound, _⟩, localOp⟩, next⟩, rest⟩ := checked
    have fetched := fetch_loaded code pc bound decoded
    obtain ⟨access, mem⟩ := op.register_effect localOp s
    have allowed : (op.accesses s).all (Access.permitted s.mem) = true := by
      rw [access]
      simpa using executableAt entry off op.width pc even range
    cases later with
    | nil => exact .step fetched allowed (.nil _)
    | cons second remaining =>
      have moved := op.linear_pc (by simpa using next) s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      have keepsCode : loaded base (op.step s) := by unfold loaded; rw [mem]; exact code
      have keepsEntry : CodeGrants imageBytes base (op.step s) :=
        ⟨entry.align, by rw [mem]; exact entry.executable⟩
      exact .step fetched allowed (ih rest moved keepsCode keepsEntry)

theorem replay_cycle {base : Addr} {s : CPU}
    (pc : s.pc = base + 0x208#64) (code : loaded base s) (entry : CodeGrants imageBytes base s) :
    Replay base s cycleCode (observations cycleCode s) (cycle s) := by
  rw [← run_cycle_code]
  exact replay_register_path check_cycle pc code entry

#print axioms replay_cycle
end AES128GHASH.RV64
