import Proofs.P256PointLoad.ARMEntry
import Proofs.P256PointLoad.ByteView
import Proofs.Poly1305.ARM64Replay
import Proofs.HMACSHA256.ARM64Return

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation caller_region_read caller_outside_delta)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine checkStraightLine_permitted fragment_replay Replay run_append
  reserveLocals releaseLocals enter_caller leave_caller)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem savedRegister writeWords_word writeWords_canRead
  writeWords_outside restored_register)
open Crypto.Baseline (Region)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def codeImage := routineImage PointLoadImage.ARM64.instructions

def tagPrefix := enter ++ setup ++ testTag

def tagDispatch (s : State) : State := runDecoded tagPrefix s

def opened (s : State) : State := reserveLocals (enteredState s 96#64) 128

theorem tag_prefix_checked : checkStraightLine codeImage 0 tagPrefix = true := by decide +kernel

theorem return_checked : checkStraightLine codeImage 468 leave = true := by decide +kernel

structure EntryMemory (s : State) : Prop where
  aligned : s.spAligned = true
  savesAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  saveWritable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  tagReadable : s.mem.canRead (s.readReg64 .x0) 1 = true

structure TagPrefix (s t : State) : Prop where
  pc : t.pc = s.pc + (if (frameMem s 96#64).read8 (s.readReg64 .x0) = 4#8 then 60#64 else 468#64)
  input : t.readReg64 .x20 = s.readReg64 .x0
  output : t.readReg64 .x19 = s.readReg64 .x1
  modulus : t.readReg64 .x28 = s.pc + 0x1148#64
  statusCode : t.readReg64 .x0 = 5#64
  memory : t.mem = frameMem s 96#64
  stack : t.sp = s.sp - 224#64
  running : t.status = s.status

theorem tag_prefix_effect (s : State) (entry : EntryMemory s) : TagPrefix s (tagDispatch s) := by
  unfold tagDispatch tagPrefix
  rw [run_append, run_append, show runDecoded enter s = opened s from
    enter_caller s 128 entry.aligned entry.savesAligned entry.saveWritable]
  let start := runDecoded setup (opened s)
  have setupView := setup_effect (opened s)
  have inputPtr : start.readReg64 .x20 = s.readReg64 .x0 := setupView.input.trans rfl
  have outputPtr : start.readReg64 .x19 = s.readReg64 .x1 := setupView.output.trans rfl
  have stack : start.sp = s.sp - 224#64 := by
    rw [setupView.stack]
    change s.sp - 96#64 - 128#64 = _
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have memory : start.mem = frameMem s 96#64 := setupView.memory.trans rfl
  have startPC : start.pc = s.pc + 48#64 := by
    rw [setupView.pc]
    change s.pc + 28#64 + 4#64 + 16#64 = _
    simp only [BitVec.add_assoc]
    rfl
  have live : start.status = s.status := setupView.running.trans rfl
  have grants : start.mem.canRead (start.regs.regs 20#5) 1 = true := by
    have full : start.mem.canRead (start.readReg64 .x20) 1 = true := by
      rw [inputPtr, memory]
      exact writeWords_canRead _ _ _ _ _ _ entry.tagReadable
    exact full
  have tag := tag_decision start grants
  refine ⟨?_, tag.input.trans inputPtr, tag.output.trans outputPtr, ?_, tag.statusCode.trans setupView.statusCode,
    tag.memory.trans memory, tag.stack.trans stack, tag.running.trans live⟩
  · rw [tag.pc, startPC, memory, inputPtr]
    split <;> simp only [BitVec.add_assoc] <;> rfl
  · rw [tag.modulus, setupView.modulus]
    change s.pc + 28#64 + 4#64 + 0x1128#64 = _
    simp only [BitVec.add_assoc]
    rfl

structure ReturnEffect (s t : State) : Prop where
  output : t.readReg64 .x0 = s.readReg64 .x0
  pc : t.pc = s.mem.read64 (s.sp + 136#64)
  stack : t.sp = s.sp + 224#64
  memory : t.mem = s.mem
  running : t.status = s.status
  saves : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp + 128#64 + BitVec.ofNat 64 (8 * i.val))

theorem leave_effect (s : State) (aligned : ((s.sp + 128#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 128#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ReturnEffect s (runDecoded leave s) := by
  rw [show runDecoded leave s = _ from leave_caller s 128 aligned readable]
  constructor
  · simp [releaseLocals, Crypto.HMACSHA256.ARM64.restoreState, Crypto.HMACSHA256.ARM64.restoreRegs,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
      Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28,
      Arm64.Reg.x29, Arm64.Reg.lr]
  · change s.mem.read64 (s.sp + 128#64 + 8#64) = _
    rw [BitVec.add_assoc]
    rfl
  · change s.sp + 128#64 + 96#64 = _
    rw [BitVec.add_assoc]
    rfl
  · rfl
  · rfl
  · intro i
    exact restored_register (releaseLocals s 128) 96#64 i

def savedRegion (s : State) : Region := ⟨s.sp - 96#64, 96⟩

structure TagRejectMemory (s : State) : Prop extends EntryMemory s where
  savesValid : (savedRegion s).Valid
  savesReadable : ∀ p, (savedRegion s).Contains p → s.mem.canRead p 1 = true
  separateTag : ¬ (savedRegion s).Contains (s.readReg64 .x0)

private theorem saved_cell {s : State} (valid : (savedRegion s).Valid) {p : BitVec 64}
    (outside : ¬ (savedRegion s).Contains p) : (frameMem s 96#64).cells p = s.mem.cells p :=
  writeWords_outside _ _ _ 12 _ (caller_outside_delta _ valid p outside)

theorem tag_preserved (s : State) (entry : TagRejectMemory s) :
    (frameMem s 96#64).read8 (s.readReg64 .x0) = s.mem.read8 (s.readReg64 .x0) := by
  unfold Arm64.Memory.read8
  rw [saved_cell entry.savesValid entry.separateTag]

structure TagRejection (s t : State) : Prop where
  statusCode : t.readReg64 .x0 = 5#64
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  running : t.status = .Running
  outside : ∀ p, ¬ (savedRegion s).Contains p → t.mem.cells p = s.mem.cells p

theorem bad_tag_replay {base : BitVec 64} (s : State) (entry : TagRejectMemory s)
    (start : s.pc = base) (active : s.status = .Running) (image : (codeImage base).CodeLoaded s.mem)
    (invalid : s.mem.read8 (s.readReg64 .x0) ≠ 4#8) :
    ∃ events out, Replay (codeImage base) s (tagPrefix ++ leave) events out ∧
      TagRejection s out ∧ reference (bytesAt s.mem (s.readReg64 .x0)) = none := by
  let decision := tagDispatch s
  let out := runDecoded leave decision
  have view := tag_prefix_effect s entry.toEntryMemory
  have decisionLive : decision.status = .Running := view.running.trans active
  have branch : decision.pc = base + 468#64 := by
    rw [view.pc, tag_preserved s entry, if_neg invalid, start]
  have frame : decision.sp + 128#64 = s.sp - 96#64 := by
    rw [view.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have alignment : ((decision.sp + 128#64) &&& 15#64 == 0#64) = true := by
    rw [frame, entry.savesAligned]
    rfl
  have reads (i : Fin 12) : decision.mem.canRead (decision.sp + 128#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frame, view.memory]
    exact writeWords_canRead _ _ _ _ _ _ (caller_region_read _ _ entry.savesValid entry.savesReadable _ 8
      (by have := i.isLt; change 8 * i.val + 8 ≤ 96; omega))
  have tail := leave_effect decision alignment reads
  obtain ⟨before, dispatch⟩ := fragment_replay tag_prefix_checked (by simpa using start) image decisionLive
  have imageAtTail := dispatch.keeps_code (checkStraightLine_permitted tag_prefix_checked) image
  obtain ⟨after, returned⟩ := fragment_replay return_checked branch imageAtTail (tail.running.trans decisionLive)
  have returnedStack : out.sp = s.sp := by
    rw [tail.stack, view.stack]
    exact BitVec.sub_add_cancel _ _
  have returns : out.pc = s.readReg64 .lr := by
    rw [tail.pc, show decision.sp + 136#64 = decision.sp + 128#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
      frame, view.memory]
    exact writeWords_word _ _ _ 12 1 (by decide) (by decide)
  have saved (i : Fin 12) : out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) := by
    rw [tail.saves, frame, view.memory]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have keeps (p : BitVec 64) (outside : ¬ (savedRegion s).Contains p) : out.mem.cells p = s.mem.cells p := by
    rw [tail.memory, view.memory]
    exact saved_cell entry.savesValid outside
  refine ⟨before ++ after, out, dispatch.append returned,
    ⟨tail.output.trans view.statusCode, returns, returnedStack, saved, tail.running.trans decisionLive, keeps⟩, ?_⟩
  have badTag : UInt8.ofBitVec (s.mem.read8 (s.readReg64 .x0)) ≠ 4 := by
    intro eq
    exact invalid (congrArg UInt8.toBitVec eq)
  simp [reference, tag_at, badTag]

end Crypto.P256.PointLoad.ARM64
