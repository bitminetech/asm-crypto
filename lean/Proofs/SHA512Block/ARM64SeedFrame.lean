import Proofs.SHA512Block.ARM64SeedCompressionCall
import Proofs.AES128CTR.ARM64CallReturn

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave enter_caller reserveLocals checkStraightLine routineImage)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode enteredState restoreState frameMem enter_code return_code
  savedRegister restored_register)
open Crypto.Reference.SHA512Block (Word)

inductive SeedRoutine
  | wrapper | update | finalize

def SeedRoutine.image : SeedRoutine → Word → Arm64.Program
  | .wrapper => routineImage Crypto.SHA512SeedImage.ARM64.entry
  | .update => routineImage Crypto.SHA512SeedImage.ARM64.update
  | .finalize => seedFinalProgram

def SeedRoutine.save : SeedRoutine → List Arm64.Instr
  | .wrapper => callerEnter 208#12
  | .update | .finalize => saveCode 96#64

def SeedRoutine.restore : SeedRoutine → List Arm64.Instr
  | .wrapper => callerLeave 208#12
  | .update | .finalize => restoreCode 96#64

def SeedRoutine.restoreOffset : SeedRoutine → Nat
  | .wrapper => 76
  | .update => 196
  | .finalize => 200

def SeedRoutine.locals : SeedRoutine → Word
  | .wrapper => 208#64
  | .update | .finalize => 0#64

theorem seedFrames_decodes (f : SeedRoutine) :
    checkStraightLine f.image 0 f.save = true ∧ checkStraightLine f.image f.restoreOffset f.restore = true := by
  cases f <;> decide +kernel

structure SeedFrameGrants (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  bottom : (s.sp - 96#64) &&& 15#64 = 0#64
  write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure SeedFrameView (f : SeedRoutine) (s out : Arm64.State) : Prop where
  memory : out.mem = frameMem s 96#64
  stack : out.sp = s.sp - 96#64 - f.locals
  status : out.status = s.status
  first : out.readReg64 .x0 = s.readReg64 .x0
  second : out.readReg64 .x1 = s.readReg64 .x1

theorem seedFrame_enter (f : SeedRoutine) (s : Arm64.State) (ready : SeedFrameGrants s) :
    SeedFrameView f s (runDecoded f.save s) := by
  cases f
  · rw [SeedRoutine.save, enter_caller s _ ready.aligned ready.bottom ready.write]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    rw [SeedRoutine.save, enter_code s _ ready.aligned ready.bottom ready.write]
    exact ⟨rfl, by simp [enteredState, SeedRoutine.locals], rfl, rfl, rfl⟩

structure SeedFrameReturn (f : SeedRoutine) (s ready : Arm64.State) : Prop where
  aligned : (s.sp - 96#64) &&& 15#64 = 0#64
  stack : ready.sp = s.sp - 96#64 - f.locals
  read : ∀ i : Fin 12, ready.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  words : ∀ i : Fin 12, ready.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
    s.readReg64 (savedRegister i.val)
  status : ready.status = s.status

structure SeedFrameRestored (s ready out : Arm64.State) : Prop where
  memory : out.mem = ready.mem
  stack : out.sp = s.sp
  returns : out.pc = s.readReg64 .lr
  status : out.status = s.status
  registers : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

theorem restoreFromWords (s ready : Arm64.State) (bytes : Word) (aligned : (s.sp - bytes) &&& 15#64 = 0#64)
    (space : ready.sp = s.sp - bytes)
    (read : ∀ i : Fin 12, ready.mem.canRead (s.sp - bytes + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (words : ∀ i : Fin 12, ready.mem.read64 (s.sp - bytes + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val)) (status : ready.status = s.status) :
    SeedFrameRestored s ready (runDecoded (restoreCode bytes) ready) := by
  have good : ready.spAligned = true := by
    change (ready.sp &&& 15#64 == 0#64) = true
    rw [space, aligned]
    rfl
  rw [return_code ready _ good (by rw [space]; exact read)]
  refine ⟨rfl, ?_, ?_, status, ?_⟩
  · change ready.sp + bytes = s.sp
    rw [space, BitVec.sub_add_cancel]
  · have link := words ⟨1, by decide⟩
    change ready.mem.read64 (ready.sp + 8#64) = s.readReg64 .lr
    rw [space]
    exact link
  · intro i
    rw [restored_register, space]
    exact words i

theorem seedFrame_leave (f : SeedRoutine) (s ready : Arm64.State) (frame : SeedFrameReturn f s ready) :
    SeedFrameRestored s ready (runDecoded f.restore ready) := by
  cases f
  · obtain ⟨pc, sp, live, memory, regs⟩ := Crypto.AES128CTR.ARM64.caller_restores s ready 208#12
      frame.aligned frame.read frame.words frame.stack frame.status
    exact ⟨memory, sp, pc, live, regs⟩
  all_goals
    exact restoreFromWords s ready 96#64 frame.aligned (by simpa [SeedRoutine.locals] using frame.stack)
      frame.read frame.words frame.status

end Crypto.SHA512Block.ARM64
