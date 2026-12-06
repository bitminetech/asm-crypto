import Proofs.SHA512OneShot.ARM64LengthEncoding
import Proofs.SHA512Block.ARM64SeedDigestReference
import Proofs.SHA512Block.ARM64SeedFinalBody
import Proofs.SHA512OneShot.ARM64UpdateBlocks

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (nativeSaved decoded_register_frame)
open Crypto.Reference.SHA512Block (Word Block State compress)
open Crypto.SHA512Block.ARM64
open Crypto.SHA512Block.RISCV64 (wordOffset)

def writeLength (s : Arm64.State) := runDecoded seedLengthCode s
def enterLastBlock (s : Arm64.State) := runDecoded seedCallCode (writeLength s)
def returnLastBlock (s : Arm64.State) := oneBlockReturn (enterLastBlock s)
def digestStart (s : Arm64.State) := runDecoded digestInitialize (returnLastBlock s)
def finalDigest (s : Arm64.State) := emitDigest (digestStart s) 8

structure FinalDigestInput (s : Arm64.State) (length : Word) (block : Block) : Prop where
  grants : LengthGrants s length
  compression : OneBlockInput (enterLastBlock s)
  message : initialBlock (enterLastBlock s) = block
  output : DigestOutputGrant (digestStart s)

structure FinalDigestResult (s out : Arm64.State) (block : Block) : Prop where
  cursor : out.pc = s.pc + 68#64
  stack : out.sp = s.sp
  digest : ∀ i : Fin 64, out.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 i.val) =
    (compress block (inputHash (enterLastBlock s))).bytes[i.val].toBitVec

private theorem aroundCall (s : Arm64.State) (r : Arm64.Reg) (p : r = .x19 ∨ r = .x20) :
    (runDecoded seedCallCode s).readReg64 r = s.readReg64 r := by
  rcases p with rfl | rfl <;>
    simp (config := {decide := true}) [seedCallCode, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.execMoveWide,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setPC,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem openedOutput (s : Arm64.State) : (runDecoded digestInitialize s).readReg64 .x20 = s.readReg64 .x20 := rfl
private theorem openedContext (s : Arm64.State) : (runDecoded digestInitialize s).readReg64 .x19 = s.readReg64 .x19 := rfl
private theorem openedStack (s : Arm64.State) : (runDecoded digestInitialize s).sp = s.sp := rfl
private theorem openedPC (s : Arm64.State) : (runDecoded digestInitialize s).pc = s.pc + 4#64 := rfl
private theorem openedMem (s : Arm64.State) : (runDecoded digestInitialize s).mem = s.mem := rfl

attribute [local irreducible] oneBlockReturn

set_option maxRecDepth 8192 in
theorem finalDigest_result (s : Arm64.State) (length : Word) (block : Block) (ready : FinalDigestInput s length block) :
    FinalDigestResult s (finalDigest s) block := by
  let stored := writeLength s
  let call := enterLastBlock s
  let ret := returnLastBlock s
  let out := digestStart s
  have wrote := length_effect s length ready.grants
  have route := seedCall_effect stored
  have core := runOneBlock_result call ready.compression
  have output : out.readReg64 .x20 = s.readReg64 .x20 :=
    (openedOutput ret).trans ((core.kept.regs 20 (by decide)).trans ((aroundCall stored .x20 (Or.inr rfl)).trans wrote.output))
  have hash : out.readReg64 .x19 = hashAddress call := (openedContext ret).trans
    ((core.kept.regs 19 (by decide)).trans ((aroundCall stored .x19 (Or.inl rfl)).trans route.context.symm))
  have atOutput : out.pc = s.pc + 44#64 := by
    rw [show out.pc = _ from openedPC ret, show ret.pc = _ from core.returns,
      show call.readReg64 .lr = _ from route.link, show stored.pc = _ from wrote.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have frame : out.sp = s.sp := (openedStack ret).trans (core.stack.trans (route.stack.trans wrote.stack))
  have done := emitDigest_effect out ready.output 8 (by decide)
  refine ⟨?_, done.stack.trans frame, ?_⟩
  · change (emitDigest out 8).pc = _
    rw [done.pc, if_pos rfl, atOutput, BitVec.add_assoc]
    rfl
  · intro i
    have actual (j : Fin 8) : out.mem.read64 (out.readReg64 .x19 + wordOffset j.val) =
        (compress block (inputHash call)).words.get j := by
      rw [show out.mem = _ from openedMem ret, hash]
      have native := core.digest j
      rw [show initialBlock call = block from ready.message] at native
      exact native
    have bytes := emitDigest_reference out ready.output (compress block (inputHash call)) actual i
    rw [output] at bytes
    exact bytes

end Crypto.SHA512OneShot.ARM64
