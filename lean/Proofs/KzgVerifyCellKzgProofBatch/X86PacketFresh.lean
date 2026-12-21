import Proofs.KzgVerifyCellKzgProofBatch.X86PacketMoves

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open X86 Crypto.Baseline
open Blocks (Context Installed)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.ChaCha20.X86_64 (execute accessed)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Sum.VectorCopy (Walk)
open Crypto.Kzg.ShiftVals.X86_64
open private copyPair copy_pair_memory from Proofs.KzgShiftVals.X86Copy

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)

structure Separate (p q : Val) (n : Nat) : Prop where
  src : (copiedRegion p n).Valid
  dst : (copiedRegion q n).Valid
  apart : (copiedRegion p n).Disjoint (copiedRegion q n)

variable {p q : Val} {n i j : Nat}

theorem Separate.fresh (h : Separate p q n) (m : Arm64.Memory) (len : j ≤ n) (inRange : i < n) :
    (copyWords m q p j).read64 (p + BitVec.ofNat 64 (8 * i)) =
      m.read64 (p + BitVec.ofNat 64 (8 * i)) := by
  apply read64_eq_of_cells
  intro k
  apply writeWords_outside
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have hit := caller_region_contains_offset _ h.src (8 * i + k.val) (by
    change 8 * i + k.val < 8 * n
    omega)
  have outside : ¬(copiedRegion q n).Contains (p + BitVec.ofNat 64 (8 * i + k.val)) :=
    fun bad => h.apart _ ⟨hit,bad⟩
  have far := caller_outside_delta _ h.dst _ outside
  change 8 * n ≤ _ at far
  exact Nat.le_trans (Nat.mul_le_mul_left 8 len) far

theorem Separate.step (h : Separate p q n) {m : Arm64.Memory} {t : Cpu} (small : i < n)
    (mem : byteView t.mem = copyWords m q p i) :
    byteView (t.mem.writeSize .q (q + BitVec.ofNat 64 (8 * i))
      (t.mem.readSize .q (p + BitVec.ofNat 64 (8 * i)))) = copyWords m q p (i+1) := by
  rw [byteView_write64,byteView_read64,mem,h.fresh m (by omega) small]
  rfl

#print axioms Separate.fresh
#print axioms Separate.step
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
