import Proofs.SHA512Blocks.RISCV64CallerDecode
import Proofs.SHA512Block.RISCV64SeedSailPhases

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op checkFragment decodeChunk execute)
open Crypto.SHA512Block.RISCV64 (SegmentAccess SeedPhase)
open Crypto.RISCV64.SailPort
open Crypto.SHA512CallerRebindImage.RISCV64

def shortCallImage := (final.drop 77).take 3

def countDispatch (delta : BitVec 64) : Crypto.Poly1305.RISCV64.Op := .core (.core (.jal 1#5 delta))
def shortDispatch := countDispatch 84#64

def shortCallCode := [storeCount, pointCount, shortDispatch]

theorem shortCall_checked :
    checkFragment shortCallImage 0 shortCallCode = true ∧
      (shortCallImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem shortCall_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < shortCallImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk shortCallImage s i := by
  have size : shortCallImage.length = 3 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · sail_decode16 (0xf4b2#16) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk shortCallImage[i]!) 0)
  · sail_decode16 (0x10b0#16) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk shortCallImage[i]!) 1)
  · sail_decode32 (0x54000ef#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk shortCallImage[i]!) 2)

theorem shortCall_sail (s : CPU)
    (site : SegmentAccess shortCallImage shortCallCode s (execute shortCallCode s)) :
    SeedPhase s (execute shortCallCode s) :=
  SeedPhase.segment site shortCall_checked.1 shortCall_checked.2 shortCall_decode

theorem shortCall_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU)
    (site : SegmentAccess shortCallImage shortCallCode s (execute shortCallCode s)) :
    Crypto.SHA512Block.RISCV64.ScopedSeedPhase scope s (execute shortCallCode s) :=
  Crypto.SHA512Block.RISCV64.ScopedSeedPhase.segment site shortCall_checked.1 shortCall_checked.2 shortCall_decode

structure FinalCallView (s out : CPU) (advance : BitVec 64 := 88#64) : Prop where
  target : out.pc = s.pc + advance
  link : out.reg 1#5 = s.pc + 8#64
  stack : out.reg 2#5 = s.reg 2#5
  countPointer : out.reg 12#5 = s.reg 2#5 + 104#64
  countWord : out.mem.read64 (out.reg 12#5) = s.reg 12#5

private theorem dispatch_effect (s : CPU) (delta : BitVec 64) :
    (countDispatch delta).step s = {s.put 1#5 (s.pc + 4#64) with pc := s.pc + delta} := rfl

set_option maxRecDepth 8192 in
theorem countCall_effect (s : CPU) (delta : BitVec 64) :
    FinalCallView s (execute [storeCount, pointCount, countDispatch delta] s) (4#64 + delta) := by
  let before := execute [storeCount, pointCount] s
  have position : before.pc = s.pc + 4#64 := by
    change (s.pc + 2#64) + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have args := count_prepared s
  have actual : execute [storeCount, pointCount, countDispatch delta] s = {before.put 1#5 (before.pc + 4#64) with pc := before.pc + delta} :=
    dispatch_effect before delta
  have a : ({before.put 1#5 (before.pc + 4#64) with pc := before.pc + delta}).reg 12#5 = before.reg 12#5 := by
    change (before.put 1#5 (before.pc + 4#64)).reg 12#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (by decide), if_neg (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [actual]
    change before.pc + delta = _
    rw [position, BitVec.add_assoc]
  · rw [actual]
    change (before.put 1#5 (before.pc + 4#64)).reg 1#5 = _
    rw [Crypto.RISCV64.reg_put, if_pos rfl, position, BitVec.add_assoc]
    rfl
  · rw [actual]
    change (before.put 1#5 (before.pc + 4#64)).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (by decide), if_neg (by decide)]
    exact args.2.2
  · exact (congrArg (fun t : CPU => t.reg 12#5) actual).trans (a.trans args.1)
  · rw [actual, a]
    exact args.2.1

theorem shortCall_effect (s : CPU) : FinalCallView s (execute shortCallCode s) :=
  countCall_effect s 84#64

end Crypto.SHA512Blocks.RISCV64.Caller
