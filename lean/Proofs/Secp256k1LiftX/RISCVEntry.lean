import Proofs.Secp256k1LiftX.RISCVLayout
import Proofs.Poly1305.RISCV64Fragments
import Proofs.X25519Add.RISCV64Frames
import Proofs.KzgFrFromDigest.RISCVCode

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.Kzg.FrFromDigest.RISCV64 (saved)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

def enter : List Op :=
  scalar (.addi 2 2 (-304#64)) 2 ::
    saved.zipIdx.map (fun (r, i) => scalar (.store .double r 2 (BitVec.ofNat 64 (192 + 8 * i))) 2)

def setup : List Op :=
  [scalar (.add 9 0 11) 2, scalar (.add 18 0 10) 2, scalar (.auipc 27 4096) 4,
   scalar (.addi 27 27 72) 4, scalar (.addi 10 0 5) 2]

def testTag : List Op :=
  [scalar (.load .byte 19 18 0) 4, scalar (.addi 5 19 (-2#64)) 4, scalar (.addi 6 0 1) 2,
   scalar (.branch .ltu 6 5 630) 4]

def leave : List Op :=
  saved.zipIdx.map (fun (r, i) => scalar (.load .double r 2 (BitVec.ofNat 64 (192 + 8 * i))) 2) ++
    [scalar (.addi 2 2 304) 2, scalar .ret 2]

private def decodedSlice (i count : Nat) :=
  ((LiftXImage.RISCV64.instructions.drop i).take count).mapM decodeChunk

theorem entry_images : decodedSlice 0 14 = some enter ∧ decodedSlice 14 5 = some setup ∧
    decodedSlice 19 4 = some testTag ∧ decodedSlice 223 15 = some leave := by decide +kernel

structure Setup (s t : CPU) : Prop where
  input : t.reg 18 = s.reg 10
  output : t.reg 9 = s.reg 11
  pool : t.reg 27 = s.pc + 4172#64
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

def accepted (tag : BitVec 8) : Prop := tag = 2#8 ∨ tag = 3#8

instance (tag : BitVec 8) : Decidable (accepted tag) := by unfold accepted; infer_instance

structure TagDecision (s t : CPU) : Prop where
  pc : t.pc = s.pc + (if accepted (s.mem.read8 (s.reg 18#5)) then 14#64 else 640#64)
  tag : t.reg 19 = (s.mem.read8 (s.reg 18)).zeroExtend 64
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9
  pool : t.reg 27 = s.reg 27
  code : t.reg 10 = s.reg 10
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem

private theorem accept_tag (b : BitVec 8) :
    (1#64).ult (b.setWidth 64 + 18446744073709551614#64) = true ↔ ¬ accepted b := by
  have check : ∀ t : BitVec 8,
      (1#64).ult (t.setWidth 64 + 18446744073709551614#64) = true ↔ ¬ (t = 2#8 ∨ t = 3#8) := by decide +kernel
  exact check b

theorem tag_decision (s : CPU) : TagDecision s (execute testTag s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  by_cases ok : accepted (s.mem.read8 (s.reg 18#5)) <;>
    constructor <;> simp (config := {decide := true}) [testTag, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken,
    zero, accept_tag, ok, BitVec.add_assoc]
  all_goals
    change ((((((s.advance 4).put 19 ((s.mem.read8 (s.reg 18)).setWidth 64)).advance 4).put 5 (((s.mem.read8 (s.reg 18)).setWidth 64) + 18446744073709551614#64)).advance 2).put 6 1).reg _ = _
    simp (config := {decide := true})
end Crypto.Secp256k1.LiftX.RISCV64
