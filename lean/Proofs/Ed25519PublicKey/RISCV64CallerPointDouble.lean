import Proofs.Ed25519PublicKey.RISCV64PointMulCallArgs
import Proofs.Ed25519PublicKey.RISCV64PointMulEntryAdmission
import Proofs.Ed25519PublicKey.RISCV64PointMulSail
import Proofs.Ed25519PublicKey.RISCV64PointMulLoop

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.RISCV64.SailPort

theorem pointSnapshot_pc (s : CPU) (reg : Reg) (off n : Nat) :
    (execute (snapshotCode reg off n) s).pc = s.pc + BitVec.ofNat 64 (6 * n) := by
  have pair (s : CPU) (n : Nat) : (execute (snapshotPair reg off n) s).pc = s.pc + 6#64 := by
    change (s.pc + 4#64 + 2#64) = _
    rw [BitVec.add_assoc]
    rfl
  induction n with
  | zero => simp [snapshotCode, execute]
  | succ n ih =>
    rw [snapshotCode, execute_append, pair, ih, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

theorem pointMulEntry_pc (s : CPU) : (pointMulEntry s).pc = s.pc + 172#64 := by
  have pointers (s : CPU) : (execute pointMulPointers s).pc = s.pc + 4#64 := by
    change s.pc + 2#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have index (s : CPU) : (execute scalarIndexCode s).pc = s.pc + 4#64 := rfl
  unfold pointMulEntry pointMulEntryCode pointMulBaseSnapshot
  simp only [execute_append, index]
  rw [(neutralCode_effect _).pc, pointSnapshot_pc, pointers, (caller_enter_execution s 384).2.1]
  simp only [BitVec.add_assoc]
  rfl

theorem pointDoubleCall_fromText {s : CPU} {base : Addr}
    (text : CallerText pointMulInstructions base 386 s) (pc : s.pc = base + 172#64)
    (even : s.pc.toNat % 2 = 0) :
    SegmentAccess pointDoubleCallImage pointDoubleCall s (doubleEntry s) := by
  have image : pointMulInstructions.take 69 ++ pointDoubleCallImage ++ pointMulInstructions.drop 72 =
      pointMulInstructions := by decide +kernel
  exact segmentFromLoadedText base (pointMulInstructions.take 69) pointDoubleCallImage
    (pointMulInstructions.drop 72) pointDoubleCall pc even (by rw [image]; exact text.loaded)
    386 text.ram text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

theorem pointAddCall_fromText {s : CPU} {base : Addr}
    (text : CallerText pointMulInstructions base 386 s) (pc : s.pc = base + 180#64)
    (even : s.pc.toNat % 2 = 0) :
    SegmentAccess pointAddCallImage pointAddCall s (addEntry s) := by
  have image : pointMulInstructions.take 72 ++ pointAddCallImage ++ pointMulInstructions.drop 76 =
      pointMulInstructions := by decide +kernel
  exact segmentFromLoadedText base (pointMulInstructions.take 72) pointAddCallImage
    (pointMulInstructions.drop 76) pointAddCall pc even (by rw [image]; exact text.loaded)
    386 text.ram text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

theorem pointMul_firstCall {s : CPU} (entry : PointMulEntryMemory s)
    {P : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions P s.mem) :
    let cursor := pointMulEntry s
    SegmentAccess pointDoubleCallImage pointDoubleCall cursor (doubleEntry cursor) ∧
      (doubleEntry cursor).pc = s.pc + 896#64 := by
  dsimp only
  have entered := pointMulEntry_borrowed s (pointMulEntry_fromMemory entry) rights
  obtain ⟨_, replay⟩ := entered
  have text := entry.text.native replay
  have pc := pointMulEntry_pc s
  have even : (pointMulEntry s).pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven s.pc 172 entry.even (by decide)
  refine ⟨pointDoubleCall_fromText text pc even, ?_⟩
  rw [(doubleEntry_args _).pc, pc, BitVec.add_assoc]
  rfl

end Crypto.Ed25519.PublicKey.RISCV64
