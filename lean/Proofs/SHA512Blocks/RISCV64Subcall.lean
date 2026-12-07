import Proofs.SHA512Blocks.RISCV64Placement
import Proofs.SHA512Blocks.MemoryWriteEncoding

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.Reference.SHA512Blocks (readState sha512Blocks)
open Crypto.ChaCha20 (readBytes)

def snapshot (s : CPU) (count : Word) : Arguments :=
  ⟨count, readBytes s.mem (s.reg 11#5) (128 * count.toNat), readBytes s.mem (s.reg 10#5) 64⟩

private theorem capturedByte (m : Arm64.Memory) (p : Word) (size : Nat) (i : Fin size) :
    (readBytes m p size)[i.val].toBitVec = m.read8 (p + BitVec.ofNat 64 i.val) := by
  simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]

structure Subcall (s : CPU) (count : Word) : Prop where
  geometry : EntryMemory (addresses s) count (frame s) (code s) (constants s) (link s)
  native : NativeMemory s count.toNat
  countWord : s.mem.read64 (s.reg 12#5) = count
  returnEven : (s.reg 1#5).toNat % 2 = 0
  table : ∀ i : Fin 80, s.mem.read64 ((constants s).base + wordOffset i.val) = roundConstant i

theorem Subcall.encoding {s : CPU} {count : Word} (call : Subcall s count) :
    Encoded s.mem.read8 (addresses s) (snapshot s count) := by
  refine ⟨fun i => (capturedByte _ _ _ i).symm, fun i => (capturedByte _ _ _ i).symm, ?_⟩
  intro i
  have countBytes := read64_bytes s.mem (s.reg 12#5)
  rw [call.countWord] at countBytes
  have one := congrArg (fun v : Vector UInt8 8 => v[i.val].toBitVec) countBytes
  exact (capturedByte _ _ _ i).symm.trans one.symm

theorem Subcall.operands {s : CPU} {count : Word} (call : Subcall s count) :
    Operands s (snapshot s count) :=
  operands_fromEntry call.geometry call.encoding call.table

private theorem size (s : CPU) (count : Word) : (argumentBlocks (snapshot s count)).length = count.toNat :=
  Crypto.Reference.SHA512Blocks.readBlocks_length _ _

theorem Subcall.reference {s : CPU} {count : Word} (call : Subcall s count) (i : Fin 8) :
    (returned s count.toNat).reg 10#5 = 0#64 ∧
      (returned s count.toNat).mem.read64 (s.reg 10#5 + wordOffset i.val) =
        (sha512Blocks (readState (snapshot s count).state) (snapshot s count).data.toArray count.toNat).2.words.get i :=
  returned_reference call.operands i

set_option maxRecDepth 8192 in
theorem Subcall.publicTrace {s t : CPU} {count : Word} {a b : BorrowScope}
    (left : Subcall s count) (right : Subcall t count)
    (rightsS : ScopedPermissions a s.mem) (rightsT : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11, 12] s t) :
    ∃ trace : List (List Access),
      BorrowedSailTrace a.protected s trace (returned s count.toNat) ∧
      BorrowedSailTrace b.protected t trace (returned t count.toNat) ∧ trace.length ≤ 16400 * count.toNat + 64 := by
  have agree : (argumentBlocks (snapshot s count)).length = (argumentBlocks (snapshot t count)).length := by
    rw [size, size]
  have aMemory : NativeMemory s (argumentBlocks (snapshot s count)).length := by rw [size]; exact left.native
  have bMemory : NativeMemory t (argumentBlocks (snapshot t count)).length := by rw [size]; exact right.native
  have counts : (counted s).reg 12#5 = (counted t).reg 12#5 := by
    rw [counted_value _ left.operands.countApart, counted_value _ right.operands.countApart,
      left.countWord, right.countWord]
  obtain ⟨trace, x, y, cost⟩ := returned_sailTracePublic _ _ agree
    (native_fromMemory aMemory left.operands rightsS) (native_fromMemory bMemory right.operands rightsT)
    (admitted_inputs left.operands) (admitted_inputs right.operands) rightsS rightsT same counts
  rw [size] at x y cost
  exact ⟨trace, x, y, cost⟩

end Crypto.SHA512Blocks.RISCV64
