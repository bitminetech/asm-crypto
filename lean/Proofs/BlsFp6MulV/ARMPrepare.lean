import Proofs.BlsFp6MulV.ARMCode
import Proofs.BlsFp2MulNr.ARMPath
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.BlsFp6MulV.ARM64

open Crypto.X25519.Add (Word)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm callerEnter enter_caller reserveLocals run_append call_state)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

set_option maxRecDepth 16000

def input (s : Arm64.State) := s.readReg64 .x1
def output (s : Arm64.State) := s.readReg64 .x0
def temporary (s : Arm64.State) := s.sp - 192#64

def arguments (s : Arm64.State) := runDecoded prepare s
def childEntry (s : Arm64.State) := runDecoded [call] (arguments s)
def afterChild (s : Arm64.State) := Crypto.BlsFp2MulNr.ARM64.complete (childEntry s)

structure Prepared (s out : Arm64.State) : Prop where
  target : output out = temporary s
  source : input out = input s + 192#64
  savedDst : out.readReg64 .x19 = output s
  savedSrc : out.readReg64 .x20 = input s
  sp : out.sp = temporary s
  cursor : out.pc = s.pc + 48#64
  memory : out.mem = frameMem s 96#64
  live : out.status = s.status

theorem prepared (s : Arm64.State)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Prepared s (arguments s) := by
  rw [arguments, prepare, run_append, enter_caller _ _ aligned frameAligned writable]
  constructor <;> simp (config := {decide := true}) [input, output, temporary,
    reserveLocals, enteredState, runDecoded, move, addImm, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, addWithCarry64_add, BitVec.sub_sub, BitVec.add_assoc]

private theorem direct_branch (s : Arm64.State) (delta : Word) :
    Crypto.BlsFp2MulNr.ARM64.Branch s (runDecoded [.bl delta] s) delta := by
  change Crypto.BlsFp2MulNr.ARM64.Branch s (Crypto.ChaCha20.ARM64.execute (.bl delta) s) delta
  rw [call_state]
  refine ⟨rfl, ?_, ?_, rfl, ?_, rfl⟩
  · simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.lr]
  · intro r h
    cases r with
    | gpr r =>
      have different : r ≠ 30#5 := fun e => h (congrArg Arm64.Reg.gpr e)
      simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
        Arm64.RegFile.read, Arm64.RegFile.write, different]
    | sp => rfl
    | xzr => rfl
  · rfl

theorem child_branch (s : Arm64.State) :
    Crypto.BlsFp2MulNr.ARM64.Branch (arguments s) (childEntry s)
      (BitVec.ofInt 64 (arm64CalleeDelta - arm64CallOffset)) :=
  direct_branch _ _

theorem placed_child (s : Arm64.State) (p : Prepared s (arguments s)) :
    (childEntry s).pc = s.pc + BitVec.ofInt 64 arm64CalleeDelta ∧
    (childEntry s).readReg64 .lr = s.pc + 52#64 ∧
    (childEntry s).mem = frameMem s 96#64 ∧
    (childEntry s).sp = temporary s ∧ input (childEntry s) = input s + 192#64 ∧
    output (childEntry s) = temporary s ∧ (childEntry s).status = s.status := by
  have jump := child_branch s
  refine ⟨?_, ?_, jump.mem.trans p.memory, jump.sp.trans p.sp,
    (jump.registers .x1 (by decide)).trans p.source,
    (jump.registers .x0 (by decide)).trans p.target, jump.live.trans p.live⟩
  · rw [jump.target, p.cursor, BitVec.add_assoc]; rfl
  · rw [jump.link, p.cursor, BitVec.add_assoc]; rfl

end Crypto.BlsFp6MulV.ARM64
