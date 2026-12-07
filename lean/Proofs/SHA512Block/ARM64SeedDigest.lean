import Proofs.SHA512Block.RISCV64GroupEffect
import Proofs.SHA512Block.ARM64SeedLength
import Proofs.SHA512Block.Endian

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add carry64_sub_ge)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.RISCV64 (wordOffset)

def digestWordCode : List Arm64.Instr :=
  [.ldr .W64 .X64 false .x11 (.RegOffset .x19 .x10 .UXTX 0),
    .dataProc1 .W64 .REV .x11 .x11,
    .str .X64 .x11 (.RegOffset .x20 .x10 .UXTX 0),
    .addSubImm .W64 .ADD .x10 .x10 8#12 false,
    .addSubImm .W64 .SUBS .xzr .x10 64#12 false, .bCond .CC (-20#64)]

def digestWordImage := (Crypto.SHA512SeedImage.ARM64.final.drop 43).take 6

theorem digestWord_decodes :
    checkStraightLine (routineImage digestWordImage) 0 digestWordCode = true := by decide +kernel

def digestInputAddr (s : Arm64.State) := s.readReg64 .x19 + s.readReg64 .x10
def digestOutputAddr (s : Arm64.State) := s.readReg64 .x20 + s.readReg64 .x10

structure DigestWordGrant (s : Arm64.State) : Prop where
  read : s.mem.canRead (digestInputAddr s) 8 = true
  write : s.mem.canWrite (digestOutputAddr s) 8 = true

structure DigestWordView (s out : Arm64.State) (i : Fin 8) : Prop where
  memory : out.mem = s.mem.write64 (digestOutputAddr s) (Arm64.rev64 (s.mem.read64 (digestInputAddr s)))
  index : out.readReg64 .x10 = wordOffset (i.val + 1)
  ctx : out.readReg64 .x19 = s.readReg64 .x19
  target : out.readReg64 .x20 = s.readReg64 .x20
  stack : out.sp = s.sp
  status : out.status = s.status
  pc : out.pc = s.pc + (if i.val + 1 < 8 then 0#64 else 24#64)

private theorem incIndex : ∀ i : Fin 8, wordOffset i.val + 8#64 = wordOffset (i.val + 1) :=
  by decide +kernel
private theorem loopBit : ∀ i : Fin 8,
    Arm64.ConditionHolds .CC ((Arm64.AddWithCarry64 (wordOffset (i.val + 1)) (~~~64#64) true).2) =
      decide (i.val + 1 < 8) := by decide +kernel

private def digestMoves := digestWordCode.take 4
private def digestLatch := digestWordCode.drop 4

private def movedDigest (s : Arm64.State) : Arm64.State :=
  let word := Arm64.rev64 (s.mem.read64 (digestInputAddr s))
  (((s.writeReg64 .x11 word).writeReg64 .x10 (s.readReg64 .x10 + 8#64)).setMem
    (s.mem.write64 (digestOutputAddr s) word)).setPC (s.pc + 16#64)

set_option maxHeartbeats 1800000 in
private theorem moves_effect (s : Arm64.State) (access : DigestWordGrant s) :
    runDecoded digestMoves s = movedDigest s := by
  obtain ⟨rd, wr⟩ := access
  simp (config := {decide := true}) [digestInputAddr, digestOutputAddr, Arm64.State.readReg64,
    Arm64.RegFile.read] at rd wr
  simp (config := {decide := true}) [digestMoves, digestWordCode, movedDigest, digestInputAddr, digestOutputAddr,
    runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.evalAddrMode,
    Arm64.extendVal, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.execAddSubImm, Arm64.evalAddSub,
    addWithCarry64_add, rd, wr, BitVec.add_assoc]
  funext r
  by_cases h : r = 11#5 <;> simp [h]

private theorem latchEffect (s : Arm64.State) (i : Fin 8) (counter : s.readReg64 .x10 = wordOffset (i.val + 1)) :
    runDecoded digestLatch s =
      (s.setPState (Arm64.AddWithCarry64 (wordOffset (i.val + 1)) (~~~64#64) true).2).setPC
        (s.pc + if i.val + 1 < 8 then -16#64 else 8#64) := by
  have count : s.readReg .W64 .x10 = wordOffset (i.val + 1) := counter
  have bit := loopBit i
  change Arm64.ConditionHolds .CC
      (Arm64.AddWithCarry64 (wordOffset (i.val + 1)) 18446744073709551551#64 true).2 = _ at bit
  have pc (p : Word) : p + 4#64 + (-20#64) = p + (-16#64) := by rw [BitVec.add_assoc]; rfl
  by_cases cont : i.val + 1 < 8 <;>
    simp [digestLatch, digestWordCode, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.setPC,
      Arm64.State.writeReg, pc, bit, count, cont, BitVec.add_assoc]

private theorem run_append (xs ys : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  induction xs generalizing s <;> simp_all [runDecoded]

set_option maxRecDepth 8192 in
theorem digestWord_effect (s : Arm64.State) (i : Fin 8) (counter : s.readReg64 .x10 = wordOffset i.val)
    (access : DigestWordGrant s) : DigestWordView s (runDecoded digestWordCode s) i := by
  have shape : digestWordCode = digestMoves ++ digestLatch := rfl
  rw [shape, run_append, moves_effect s access]
  have current : (movedDigest s).readReg64 .x10 = wordOffset (i.val + 1) := by
    change s.readReg64 .x10 + 8#64 = _
    rw [counter, incIndex]
  rw [latchEffect (movedDigest s) i current]
  refine ⟨rfl, current, rfl, rfl, rfl, rfl, ?_⟩
  change s.pc + 16#64 + _ = _
  rw [BitVec.add_assoc]
  split <;> rfl

end Crypto.SHA512Block.ARM64
