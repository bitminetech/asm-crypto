import Proofs.AES128GCMAD.RISCVSerial
import Proofs.AES128CTR.RISCV64Fragments
import Proofs.RISCV64.SailBorrowPlacement

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort (ChunkCodePlacement OperandMemory RAMWindow data_window_of_scope)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk runDecoded observations DataGrants)
open Crypto.Keccak256 (DecodedBytes byteLength decodeSequence instructionAt decodedBytes)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Poly1305.RISCV64 (CodeGrants executableAt)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)

private def program := decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions

def checkFragment : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (instructionAt program off = some op ∧ off % 2 = 0 ∧ off + op.width ≤ byteLength instructions ∧ off < 2 ^ 64) &&
      (tail.isEmpty || op.linear) && checkFragment (off + op.width) tail

private theorem parsed_site {off : Nat} {op : Op} (selected : instructionAt program off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width instructions 0 off op) := by
  unfold instructionAt program at selected
  obtain ⟨sites, parsed, found⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨entry, lookup, val⟩ := Option.bind_eq_some_iff.mp found
  have same : entry = (off, op) := Prod.ext (by simpa using List.find?_some lookup) (Option.some.inj val)
  have present := List.mem_of_find?_eq_some lookup
  rw [same] at present
  exact decodedBytes parsed present

def OperandGrants : List Op → CPU → Prop
  | [], _ => True
  | op :: tail, s => OperandMemory s (op.accesses s) ∧ OperandGrants tail (op.step s)

theorem Serial.keeps_placement {base : Addr} {start out : CPU} {events : List (List Access)}
    (run : Serial base start events out) {addr : Addr} {bytes : List (Array UInt8)}
    (place : ChunkCodePlacement bytes addr start.mem) : ChunkCodePlacement bytes addr out.mem := by
  have perms := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm run.keeps_permission (·.x) addr (byteLength bytes + 2)
  exact ⟨place.window, by simpa only [Arm64.Memory.canExec, perms] using place.executable, place.packed⟩

set_option maxRecDepth 11500 in
theorem wrapper_fragment {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment off ops = true) (pc : s.pc = base + BitVec.ofNat 64 off) (code : Code base s)
    (placement : ChunkCodePlacement instructions base s.mem) (operands : OperandGrants ops s) :
    Serial base s (observations ops s) (runDecoded ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨parsed, _, _, _⟩, straight⟩, rest⟩ := checked
    obtain ⟨site⟩ := parsed_site parsed
    have first : Serial base s [op.accesses s] (op.step s) := .step site pc code placement operands.1 (.nil _)
    cases tail with
    | nil => exact first
    | cons next later =>
      have nextPc := op.linear_pc (by simpa using straight) s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPc
      have image := first.keeps_code code (fun i fit =>
        (allPerm_true_iff s.mem (·.x) _ _).mp placement.executable i (by omega))
      exact first.append (ih rest nextPc image (first.keeps_placement placement) operands.2)

private theorem fetch_head (op : Op) (s : CPU) :
    op.accesses s = .fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op with
  | core core =>
    cases core with
    | core core =>
      cases core with
      | core instruction => cases instruction <;> rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl

theorem wrapper_exec {base : Addr} {s : CPU} (aligned : base.toNat % 2 = 0)
    (placement : ChunkCodePlacement instructions base s.mem) : CodeGrants instructions base s := by
  refine ⟨aligned, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i fits
  exact (allPerm_true_iff _ _ _ _).mp placement.executable i (by omega)

set_option maxRecDepth 11500 in
theorem wrapper_fragment_data {base : Addr} {s : CPU} {off : Nat} {ops : List Op} {scope : BorrowScope}
    (checked : checkFragment off ops = true) (pc : s.pc = base + BitVec.ofNat 64 off) (code : Code base s)
    (aligned : base.toNat % 2 = 0) (placement : ChunkCodePlacement instructions base s.mem)
    (permissions : ScopedPermissions scope s.mem) (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (data : DataGrants ops s) : Serial base s (observations ops s) (runDecoded ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨parsed, even, fits, _⟩, straight⟩, rest⟩ := checked
    obtain ⟨site⟩ := parsed_site parsed
    have permit : (op.accesses s).all (Access.permitted s.mem) = true := by
      conv_lhs => rw [fetch_head op s]
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨executableAt (wrapper_exec aligned placement) off op.width pc even fits, data.1⟩
    have operand : OperandMemory s (op.accesses s) :=
      ⟨permit, fun a h cost => data_window_of_scope
        (permitted_access_borrow permissions a (List.all_eq_true.mp permit a h)) ram cost⟩
    have first : Serial base s [op.accesses s] (op.step s) := .step site pc code placement operand (.nil _)
    cases tail with
    | nil => exact first
    | cons next later =>
      have nextPc := op.linear_pc (by simpa using straight) s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPc
      have image := first.keeps_code code (fun i fit =>
        (allPerm_true_iff s.mem (·.x) _ _).mp placement.executable i (by omega))
      exact first.append (ih rest nextPc image (first.keeps_placement placement)
        (permissions.preserved (op.permissions s)) data.2)

theorem Serial.borrowed_accesses {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : Serial base s events out) {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction run with
  | nil => simp
  | @step s out op off tail _ _ _ _ operands _ ih =>
    intro e seen a belongs
    rcases List.mem_cons.mp seen with rfl | later
    · exact permitted_access_borrow permissions a (List.all_eq_true.mp operands.permitted a belongs)
    · exact ih (permissions.preserved (op.permissions s)) e later a belongs

def decodedFragment (start count : Nat) : List Op :=
  (((instructions.drop start).take count).mapM decodeChunk).getD []

end Crypto.AES128GCMAD.RISCV64
