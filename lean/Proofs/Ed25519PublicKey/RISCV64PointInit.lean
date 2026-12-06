import Proofs.Ed25519PublicKey.RISCV64PointSnapshot
import Proofs.Ed25519PublicKey.RISCV64PointFieldResult
import Proofs.Ed25519PublicKey.LiteralPool
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.Ed25519.PublicKey (PointWords neutral)

def pointMulPointers : List Op := [scalar (.add 8 0 10) 2, scalar (.add 9 0 11) 2]
def pointMulBaseSnapshot := snapshotCode 12#5 256 16

def neutralGroup (first : Addr) (off : Nat) : List Op :=
  [scalar (.addi 5 0 first) 2,
    scalar (.store .double 5 2 (BitVec.ofNat 64 off)) 2,
    scalar (.store .double 0 2 (BitVec.ofNat 64 (off + 8))) 2,
    scalar (.store .double 0 2 (BitVec.ofNat 64 (off + 16))) 2,
    scalar (.store .double 0 2 (BitVec.ofNat 64 (off + 24))) 2]

def neutralCode := neutralGroup 0#64 0 ++ neutralGroup 1#64 32 ++
  neutralGroup 1#64 64 ++ neutralGroup 0#64 96

def scalarIndexCode : List Op := [scalar (.addi 18 0 255#64) 4]

private def code := Ed25519PublicKeyImage.RISCV64.point_mul
def pointMulEntryImage := code.take 69
def pointMulEntryCode := callerEnter 384 ++ pointMulPointers ++ pointMulBaseSnapshot ++ neutralCode ++ scalarIndexCode
def pointMulEntry (s : CPU) := execute pointMulEntryCode s

theorem pointMulEntry_decodes : checkFragment pointMulEntryImage 0 pointMulEntryCode = true := by
  decide +kernel

theorem pointMulInit_decodes :
    ((code.drop 14).take 2).mapM decodeChunk = some pointMulPointers ∧
      ((code.drop 16).take 32).mapM decodeChunk = some pointMulBaseSnapshot ∧
      ((code.drop 48).take 20).mapM decodeChunk = some neutralCode ∧
      ((code.drop 68).take 1).mapM decodeChunk = some scalarIndexCode := by decide +kernel

def neutralWord (i : Nat) : Addr := if i = 4 ∨ i = 8 then 1#64 else 0#64

structure NeutralView (s out : CPU) : Prop where
  mem : out.mem = writeWords s.mem (s.reg 2#5) neutralWord 16
  stack : out.reg 2#5 = s.reg 2#5
  destination : out.reg 8#5 = s.reg 8#5
  scalar : out.reg 9#5 = s.reg 9#5
  pc : out.pc = s.pc + 40#64

private theorem neutralGroup_effect (s : CPU) (first : Addr) (off : Nat) :
    let out := execute (neutralGroup first off) s
    out.mem = writeWords s.mem (s.reg 2#5 + BitVec.ofNat 64 off)
      (fun i => if i = 0 then first else 0#64) 4 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧ out.pc = s.pc + 10#64 := by
  simp (config := {decide := true}) [neutralGroup, writeWords, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, CPU.advance,
    CPU.put, CPU.write, CPU.reg, BitVec.ofNat_add, BitVec.add_assoc]

private def fillNeutral (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute (neutralGroup (neutralWord (4 * n)) (32 * n)) (fillNeutral s n)

private theorem neutral_expand (m : Arm64.Memory) (base : Addr) (n : Nat) :
    writeWords (writeWords m base neutralWord (4 * n)) (base + BitVec.ofNat 64 (32 * n))
      (fun i => if i = 0 then neutralWord (4 * n) else 0#64) 4 =
        writeWords m base neutralWord (4 * (n + 1)) := by
  have off : 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 := by omega
  have x1 : neutralWord (4 * n + 1) = 0#64 := by simp [neutralWord]; omega
  have x2 : neutralWord (4 * n + 1 + 1) = 0#64 := by simp [neutralWord]; omega
  have x3 : neutralWord (4 * n + 1 + 1 + 1) = 0#64 := by simp [neutralWord]; omega
  have address (k : Nat) :
      base + BitVec.ofNat 64 (32 * n) + BitVec.ofNat 64 (8 * k) =
        base + BitVec.ofNat 64 (8 * (4 * n + k)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, ← Nat.mul_assoc]
  rw [off]
  simp only [writeWords, if_neg (by decide : ¬ 1 = 0), if_neg (by decide : ¬ 2 = 0),
    if_neg (by decide : ¬ 3 = 0), x1, x2, x3]
  have a0 : base + BitVec.ofNat 64 (32 * n) = base + BitVec.ofNat 64 (8 * (4 * n)) := by
    rw [← Nat.mul_assoc]
  have a1 := address 1
  have a2 := address 2
  have a3 := address 3
  rw [BitVec.add_zero, a3, a2, a1, a0]
  rfl

private theorem neutralPrefix (s : CPU) (n : Nat) :
    let out := fillNeutral s n
    out.mem = writeWords s.mem (s.reg 2#5) neutralWord (4 * n) ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      out.pc = s.pc + BitVec.ofNat 64 (10 * n) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, by simp [fillNeutral]⟩
  | succ n ih =>
    let before := fillNeutral s n
    have group := neutralGroup_effect before (neutralWord (4 * n)) (32 * n)
    change (execute (neutralGroup (neutralWord (4 * n)) (32 * n)) before).mem = _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨?_, group.2.1.trans ih.2.1, group.2.2.1.trans ih.2.2.1, group.2.2.2.1.trans ih.2.2.2.1, ?_⟩
    · rw [group.1, show before.mem = _ from ih.1, show before.reg 2#5 = _ from ih.2.1, neutral_expand]
    · change (execute (neutralGroup (neutralWord (4 * n)) (32 * n)) before).pc = _
      rw [group.2.2.2.2, show before.pc = _ from ih.2.2.2.2, Nat.mul_succ,
        BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem neutralCode_effect (s : CPU) : NeutralView s (execute neutralCode s) := by
  have equal : execute neutralCode s = fillNeutral s 4 := by
    simp only [neutralCode, execute_append]
    rfl
  rw [equal]
  have view := neutralPrefix s 4
  exact ⟨view.1, view.2.1, view.2.2.1, view.2.2.2.1, view.2.2.2.2⟩

end Crypto.Ed25519.PublicKey.RISCV64
