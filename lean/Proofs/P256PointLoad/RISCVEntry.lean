import Models.P256PointLoadImage
import Proofs.Poly1305.RISCV64Fragments
import Proofs.X25519Add.RISCV64Frames
import Proofs.KzgFrFromDigest.RISCVCode

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.Kzg.FrFromDigest.RISCV64 (saved)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

def enter : List Op :=
  scalar (.addi 2 2 (-240#64)) 2 ::
    saved.zipIdx.map (fun (r, i) => scalar (.store .double r 2 (BitVec.ofNat 64 (128 + 8 * i))) 2)

def setup : List Op :=
  [scalar (.add 9 0 11) 2, scalar (.add 18 0 10) 2, scalar (.auipc 27 4096) 4,
   scalar (.addi 27 27 712) 4, scalar (.addi 10 0 5) 2]

def testTag : List Op :=
  [scalar (.load .byte 5 18 0) 4, scalar (.addi 6 0 4) 2, scalar (.branch .ne 5 6 964) 4]

def leave : List Op :=
  saved.zipIdx.map (fun (r, i) => scalar (.load .double r 2 (BitVec.ofNat 64 (128 + 8 * i))) 2) ++
    [scalar (.addi 2 2 240) 2, scalar .ret 2]

private def decodedSlice (i count : Nat) :=
  ((PointLoadImage.RISCV64.instructions.drop i).take count).mapM decodeChunk

theorem entry_images : decodedSlice 0 14 = some enter ∧ decodedSlice 14 5 = some setup ∧
    decodedSlice 19 3 = some testTag ∧ decodedSlice 316 15 = some leave := by decide +kernel

structure Setup (s t : CPU) : Prop where
  input : t.reg 18 = s.reg 10
  output : t.reg 9 = s.reg 11
  pool : t.reg 27 = s.pc + 4812#64
  code : t.reg 10 = 5#64
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  pc : t.pc = s.pc + 14#64

set_option linter.unusedSimpArgs false in
theorem setup_effect (s : CPU) : Setup s (execute setup s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  constructor <;> simp (config := {decide := true}) [setup, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    zero, BitVec.add_assoc]

structure TagDecision (s t : CPU) : Prop where
  pc : t.pc = s.pc + (if s.mem.read8 (s.reg 18) = 4#8 then 10#64 else 970#64)
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9
  pool : t.reg 27 = s.reg 27
  code : t.reg 10 = s.reg 10
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem

private theorem byte_compare (tag : BitVec 8) : (tag.zeroExtend 64 = 4#64) ↔ tag = 4#8 := by
  constructor
  · intro same
    have low := congrArg (BitVec.setWidth 8) same
    simpa [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64)] using low
  · rintro rfl
    rfl

set_option linter.unusedSimpArgs false in
theorem tag_decision (s : CPU) : TagDecision s (execute testTag s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  constructor <;> simp (config := {decide := true}) [testTag, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken,
    zero, byte_compare, BitVec.add_assoc]
  all_goals try split <;> try simp_all
  all_goals
    first
    | change ((((s.advance 4).put 5 ((s.mem.read8 (s.reg 18)).zeroExtend 64)).advance 2).put 6 4).reg _ = _
      simp (config := {decide := true})
    | simp only [BitVec.add_assoc]
      rfl

end Crypto.P256.PointLoad.RISCV64
