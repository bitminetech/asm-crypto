import Proofs.BlsFp2MulNr.ARMCode
import Proofs.BlsFpAdd.ARMSerial
import Proofs.BlsFpSub.ARMSerial
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.BlsFp2MulNr.ARM64

open Crypto.X25519.Add (Word)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm callerEnter enter_caller reserveLocals run_append call_state)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

set_option maxRecDepth 16000

def input (s : Arm64.State) := s.readReg64 .x1
def output (s : Arm64.State) := s.readReg64 .x0
def temporary (s : Arm64.State) := s.sp - 144#64

def subArgs (s : Arm64.State) := runDecoded beforeSub s
def subEntry (s : Arm64.State) := runDecoded [subtractCall] (subArgs s)
def afterSub (s : Arm64.State) := Crypto.BlsFpSub.ARM64.execute (subEntry s)
def addArgs (s : Arm64.State) := runDecoded beforeAdd (afterSub s)
def addEntry (s : Arm64.State) := runDecoded [additionCall] (addArgs s)
def afterAdd (s : Arm64.State) := Crypto.BlsFpAdd.ARM64.execute (addEntry s)

structure Prepared (s out : Arm64.State) : Prop where
  target : output out = temporary s
  left : input out = input s
  right : out.readReg64 .x2 = input s + 48#64
  savedDst : out.readReg64 .x19 = output s
  savedSrc : out.readReg64 .x20 = input s
  sp : out.sp = temporary s
  cursor : out.pc = s.pc + 52#64
  memory : out.mem = frameMem s 96#64
  live : out.status = s.status

theorem prepared (s : Arm64.State)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Prepared s (subArgs s) := by
  rw [subArgs, beforeSub, run_append, enter_caller _ _ aligned frameAligned writable]
  constructor <;> simp (config := {decide := true}) [input, output, temporary,
    reserveLocals, enteredState, runDecoded, move, addImm, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, addWithCarry64_add, BitVec.sub_sub, BitVec.add_assoc]

structure AdditionArgs (s t : Arm64.State) : Prop where
  target : output t = s.readReg64 .x19 + 48#64
  left : input t = s.readReg64 .x20
  right : t.readReg64 .x2 = s.readReg64 .x20 + 48#64
  cursor : t.pc = s.pc + 12#64
  memory : t.mem = s.mem
  sp : t.sp = s.sp
  live : t.status = s.status

theorem addition_args (s : Arm64.State) : AdditionArgs s (runDecoded beforeAdd s) := by
  constructor <;> simp (config := {decide := true}) [beforeAdd, input, output, runDecoded, addImm,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

structure Branch (s t : Arm64.State) (delta : Word) : Prop where
  target : t.pc = s.pc + delta
  link : t.readReg64 .lr = s.pc + 4#64
  registers : ∀ r : Arm64.Reg, r ≠ .lr → t.readReg64 r = s.readReg64 r
  mem : t.mem = s.mem
  sp : t.sp = s.sp
  live : t.status = s.status

private theorem direct_branch (s : Arm64.State) (delta : Word) :
    Branch s (runDecoded [.bl delta] s) delta := by
  change Branch s (Crypto.ChaCha20.ARM64.execute (.bl delta) s) delta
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

theorem subtract_branch (s : Arm64.State) :
    Branch (subArgs s) (subEntry s) (BitVec.ofInt 64 (arm64SubDelta - arm64SubCallOffset)) :=
  direct_branch _ _

theorem addition_branch (s : Arm64.State) :
    Branch (addArgs s) (addEntry s) (BitVec.ofInt 64 (arm64AddDelta - arm64AddCallOffset)) :=
  direct_branch _ _

def saved (r : Nat) : Bool := r == 18 || r == 19 || r == 20

theorem sub_registers (s : Arm64.State) :
    RegisterFrame saved s (Crypto.BlsFpSub.ARM64.execute s) :=
  decoded_register_frame _ _ s (by decide +kernel)

theorem add_registers (s : Arm64.State) :
    RegisterFrame saved s (Crypto.BlsFpAdd.ARM64.execute s) :=
  decoded_register_frame _ _ s (by decide +kernel)

end Crypto.BlsFp2MulNr.ARM64
