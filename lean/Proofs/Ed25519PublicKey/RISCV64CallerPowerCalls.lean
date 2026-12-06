import Proofs.Ed25519PublicKey.RISCV64CallerPowerControl
import Proofs.Ed25519PublicKey.RISCV64PowerRoundGeometry

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes)
open Crypto.X25519.Mul.RISCV64 (stackBase)

private abbrev mul := FieldOperation.mul

theorem PointByteArea.fullRead {s : CPU} {p : Addr} {n : Nat} (area : PointByteArea s p n) :
    s.mem.canRead p n = true := caller_read_of_bytes _ _ _ area.read

theorem PointByteArea.fullWrite {s : CPU} {p : Addr} {n : Nat} (area : PointByteArea s p n) :
    s.mem.canWrite p n = true := caller_write_of_bytes _ _ _ area.write

theorem fieldMul_fromAreas {s : CPU}
    (text : CallerText mul.image s.pc 660 s) (even : s.pc.toNat % 2 = 0)
    (left : PointByteArea s (s.reg 11#5) 32) (right : PointByteArea s (s.reg 12#5) 32)
    (target : PointByteArea s (s.reg 10#5) 32) (scratch : PointByteArea s (s.reg 2#5 - 64#64) 64) :
    SegmentAccess mul.image mul.program s (execute mul.program s) := by
  have grants : FieldMulBytes s := ⟨⟨⟨left.aligned, left.fullRead⟩, ⟨right.aligned, right.fullRead⟩,
    ⟨target.aligned, target.fullWrite⟩, left.ram, right.ram, target.ram⟩,
    scratch.fullRead, scratch.fullWrite, scratch.aligned, scratch.ram⟩
  exact fieldMul_fromMemory grants text even (by decide +kernel)

structure PowerCallArgs (s out : CPU) (rightOffset : Addr) : Prop where
  stack : out.reg 2#5 = s.reg 2#5
  left : out.reg 11#5 = s.reg 2#5 + 32#64
  right : out.reg 12#5 = s.reg 2#5 + rightOffset
  dst : out.reg 10#5 = s.reg 2#5 + 32#64
  pc : out.pc = s.pc + (if rightOffset = 0 then 264#64 else 298#64)
  link : out.reg 1#5 = s.pc + 10#64
  memory : out.mem = s.mem

set_option maxRecDepth 8192 in
theorem powerSquare_args (s : CPU) : PowerCallArgs s (powerSquareEntry s) 32#64 := by
  constructor <;>
    simp (config := {decide := true}) [powerSquareEntry, squareCall, execute, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.reg_zero, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]
  all_goals rfl

set_option maxRecDepth 8192 in
theorem powerProduct_args (s : CPU) : PowerCallArgs s (powerProductEntry s) 0#64 := by
  constructor <;>
    simp (config := {decide := true}) [powerProductEntry, productCall, execute, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.reg_zero, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]
  all_goals rfl

set_option maxRecDepth 8192 in
theorem powerSquare_fromText {base : Addr} {s : CPU}
    (text : CallerText powerInstructions base 176 s) (pc : s.pc = base + 70#64)
    (even : base.toNat % 2 = 0) :
    SegmentAccess powerSquareCallImage squareCall s (powerSquareEntry s) := by
  have split : powerInstructions.take 30 ++ powerSquareCallImage ++ powerInstructions.drop 34 =
      powerInstructions := by decide +kernel
  have atPC : s.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 70 even (by decide)
  have empty : dataEvents squareCall s = [] := rfl
  exact segmentFromLoadedText base (powerInstructions.take 30) powerSquareCallImage (powerInstructions.drop 34)
    squareCall pc atPC (by rw [split]; exact text.loaded) 176 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => by rw [empty] at h; exact False.elim (List.not_mem_nil h))
    (fun a h => by rw [empty] at h; exact False.elim (List.not_mem_nil h))

set_option maxRecDepth 8192 in
theorem powerProduct_fromText {base : Addr} {s : CPU}
    (text : CallerText powerInstructions base 176 s) (pc : s.pc = base + 104#64)
    (even : base.toNat % 2 = 0) :
    SegmentAccess powerProductCallImage productCall s (powerProductEntry s) := by
  have split : powerInstructions.take 41 ++ powerProductCallImage ++ powerInstructions.drop 45 =
      powerInstructions := by decide +kernel
  have atPC : s.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 104 even (by decide)
  have empty : dataEvents productCall s = [] := rfl
  exact segmentFromLoadedText base (powerInstructions.take 41) powerProductCallImage (powerInstructions.drop 45)
    productCall pc atPC (by rw [split]; exact text.loaded) 176 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => by rw [empty] at h; exact False.elim (List.not_mem_nil h))
    (fun a h => by rw [empty] at h; exact False.elim (List.not_mem_nil h))

end Crypto.Ed25519.PublicKey.RISCV64
