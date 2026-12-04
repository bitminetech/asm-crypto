import Proofs.AES128GHASH.RISCV64.BorrowStep

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants executableAt)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)

def checkMemoryFragment : Nat → List GhashOp → Bool
  | _, [] => true
  | off, op :: rest =>
      decide (decodeAt off = some op ∧ off % 2 = 0 ∧
        off + op.width ≤ byteLength imageBytes ∧ off < 2 ^ 64) &&
      (rest.isEmpty || op.linear) && checkMemoryFragment (off + op.width) rest

theorem GhashOp.fetch_head (op : GhashOp) (s : CPU) :
    op.accesses s = .fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op with
  | mask => rfl
  | aes op =>
    cases op with
    | core op =>
      cases op with
      | core op =>
        cases op with
        | core op => cases op <;> rfl
        | addImmediateWord => rfl
      | mul | sltu => rfl
    | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl

def OperandGrants : List GhashOp → CPU → Prop
  | [], _ => True
  | op :: rest, s =>
      ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      OperandGrants rest (op.step s)

theorem code_grants_after {base : Addr} {s : CPU} (entry : CodeGrants imageBytes base s)
    (op : GhashOp) : CodeGrants imageBytes base (op.step s) := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s)
    (·.x) base (byteLength imageBytes)
  exact ⟨entry.align, by simpa only [Arm64.Memory.canExec, same] using entry.executable⟩

theorem code_loaded_after {base : Addr} {s : CPU} {op : GhashOp} (code : loaded base s)
    (entry : CodeGrants imageBytes base s)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) : loaded base (op.step s) := by
  intro j inside
  have exec := (allPerm_true_iff _ _ _ _).mp entry.executable j inside
  have noWrite : ((s.mem.perm (base + BitVec.ofNat 64 j)).w &&
      !(s.mem.perm (base + BitVec.ofNat 64 j)).x) = false := by simp [exec]
  change UInt8.ofBitVec ((op.step s).mem.read8 (base + BitVec.ofNat 64 j)) = _
  rw [read8_of_cell _ (op.protected_cell s _ allowed noWrite)]
  exact code j inside

theorem replay_memory_fragment {base : Addr} {s : CPU} {off : Nat} {ops : List GhashOp}
    (checked : checkMemoryFragment off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (code : loaded base s)
    (entry : CodeGrants imageBytes base s) (data : OperandGrants ops s) :
    Replay base s ops (observations ops s) (runGhash ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil s
  | cons op rest ih =>
    simp only [checkMemoryFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨parsed, even, fits, bound⟩, straight⟩, more⟩ := checked
    have fetched := fetch_loaded code pc bound parsed
    have executable := executableAt entry off op.width pc even fits
    have allowed : (op.accesses s).all (Access.permitted s.mem) = true := by
      rw [op.fetch_head s, List.all_cons, Bool.and_eq_true]
      exact ⟨executable, data.1⟩
    cases rest with
    | nil => exact .step fetched allowed (.nil _)
    | cons next rest =>
      have moved := op.linear_pc (by simpa using straight) s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      exact .step fetched allowed
        (ih more moved (code_loaded_after code entry allowed) (code_grants_after entry op) data.2)

#print axioms replay_memory_fragment
end AES128GHASH.RV64
