import Proofs.Ed25519PublicKey.RISCV64NativeCode
import Proofs.Ed25519PublicKey.RISCV64PointCalls

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64 (execute Op)
open Crypto.SHA512Block.RISCV64 (scalar)

def scalarLoopLatch : List NativeOp :=
  [.core (.core (.core (scalar (.addi 18 18 (-1#64)) 2))),
    .core (.core (.branchNonnegative 18#5 (-82#64)))]

def pointDoubleCall : List Op :=
  [scalar (.add 10 0 2) 2, scalar (.add 11 0 2) 2, .core (.core (.jal 1#5 720#64))]

def pointAddCall : List Op :=
  [scalar (.addi 10 2 128#64) 2, scalar (.add 11 0 2) 2, scalar (.addi 12 2 256#64) 2,
    .core (.core (.jal 1#5 198#64))]

def pointMulInstructions := Ed25519PublicKeyImage.RISCV64.point_mul

def pointDoubleCallImage := (pointMulInstructions.drop 69).take 3
def pointAddCallImage := (pointMulInstructions.drop 72).take 4
def scalarDecrementImage := (pointMulInstructions.drop 93).take 1
def scalarDecrementCode : List Op := [scalar (.addi 18 18 (-1#64)) 2]
def scalarDecremented (s : CPU) := execute scalarDecrementCode s

theorem scalarLoopLatch_decodes : ((pointMulInstructions.drop 93).take 2).mapM decodeNative =
    some scalarLoopLatch := by decide +kernel

theorem pointMulCalls_decoded :
    ((pointMulInstructions.drop 69).take 3).mapM Crypto.Poly1305.RISCV64.decodeChunk = some pointDoubleCall ∧
      ((pointMulInstructions.drop 72).take 4).mapM Crypto.Poly1305.RISCV64.decodeChunk = some pointAddCall := by
  decide +kernel

def afterScalarLatch (s : CPU) := scalarLoopLatch.foldl (fun state i => i.step state) s

private theorem scalarCounter : ∀ i : Fin 256,
    (0 ≤ (BitVec.ofNat 64 i.val + (-1#64)).toInt) ↔ 0 < i.val := by decide +kernel

private theorem pcReg (s : CPU) (pc : Addr) (r : Crypto.RISCV64.Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

set_option maxRecDepth 8192 in
theorem scalarLoopLatch_effect (s : CPU) (i : Fin 256) (observed : s.reg 18#5 = BitVec.ofNat 64 i.val) :
    let out := afterScalarLatch s
    out.pc = s.pc + (if 0 < i.val then -80#64 else 6#64) ∧
      out.reg 18#5 = BitVec.ofNat 64 i.val - 1#64 ∧
      out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 := by
  let mid := (s.advance 2).put 18#5 (s.reg 18#5 + (-1#64))
  have decl : afterScalarLatch s = (Crypto.AES128CTR.RISCV64.Op.branchNonnegative 18#5 (-82#64)).step mid := rfl
  have index : mid.reg 18#5 = BitVec.ofNat 64 i.val + (-1#64) := by simp [mid, observed]
  dsimp only
  rw [decl]
  simp only [Crypto.AES128CTR.RISCV64.Op.step, index]
  by_cases more : 0 < i.val
  · rw [if_pos ((scalarCounter i).mpr more)]
    refine ⟨?_, ?_, rfl, ?_⟩
    · simp [mid, more, BitVec.add_assoc]
    · exact (pcReg mid _ _).trans (index.trans (BitVec.sub_eq_add_neg _ _).symm)
    · exact (pcReg mid _ _).trans (by simp (config := {decide := true}) [mid])
  · rw [if_neg (fun yes => more ((scalarCounter i).mp yes))]
    refine ⟨?_, ?_, rfl, ?_⟩
    · simp [mid, more, BitVec.add_assoc]
    · exact index.trans (BitVec.sub_eq_add_neg _ _).symm
    · simp (config := {decide := true}) [mid]

end Crypto.Ed25519.PublicKey.RISCV64
