import Proofs.Ed25519PointMul.ARM64Loop
import Proofs.Ed25519PublicKey.NeutralPointWords

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (enter_caller reserveLocals run_append)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem savedRegister writeWords writeWords_outside)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PublicKey (neutralWordValue)
open Crypto.Ed25519.PublicKey.ARM64
  (snapshotCoordinate snapshotSrc snapshotDst CoordinateSnapshotGrant snapshotCoordinate_effect copiedCoordinate)

def stackRegion (s : State) : Region := ⟨s.sp - 1216#64, 1216⟩
def calleeSave (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def inputPoint (s : State) : Region := ⟨s.readReg64 .x1, 128⟩
def inputScalar (s : State) : Region := ⟨s.readReg64 .x0, 32⟩
def outputPoint (s : State) : Region := ⟨s.readReg64 .x2, 128⟩

structure Invocation (base : Word) where
  cpu : State
  entry : cpu.pc = base
  running : cpu.status = .Running
  wrapper : (pointMulProgram base).CodeLoaded cpu.mem
  stackFits : 1216 ≤ cpu.sp.toNat
  stackAligned : cpu.spAligned = true
  stackRead : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  inputFits : (inputPoint cpu).Valid
  inputRead : ∀ p, (inputPoint cpu).Contains p → cpu.mem.canRead p 1 = true
  inputSeparate : (stackRegion cpu).Disjoint (inputPoint cpu)
  inputValid : WellFormed (pointAt cpu (inputPoint cpu).base)
  scalarFits : (inputScalar cpu).Valid
  scalarRead : ∀ p, (inputScalar cpu).Contains p → cpu.mem.canRead p 1 = true
  scalarSeparate : (stackRegion cpu).Disjoint (inputScalar cpu)
  outputFits : (outputPoint cpu).Valid
  outputWrite : ∀ p, (outputPoint cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputSeparate : (stackRegion cpu).Disjoint (outputPoint cpu)
  outputInput : (outputPoint cpu).Disjoint (inputPoint cpu)
  outputScalar : (outputPoint cpu).Disjoint (inputScalar cpu)
  link : (cpu.readReg64 .lr).toNat % 4 = 0
  workspace : RoundWorkspace base { cpu with sp := cpu.sp - 480#64 }
  coefficientStack : (stackRegion cpu).Disjoint (PointAdd.ARM64.coefficientRegion (addBase base))

theorem stackFits {base : Word} (c : Invocation base) : (stackRegion c.cpu).Valid := by
  have low : 1216#64 ≤ c.cpu.sp := c.stackFits
  unfold Region.Valid stackRegion
  rw [BitVec.toNat_sub_of_le low]
  have top := c.cpu.sp.isLt
  change 1216 ≤ c.cpu.sp.toNat at low
  change c.cpu.sp.toNat - 1216 + 1216 ≤ 2^64
  omega

def saved (s : State) := runDecoded mulSave s
def pointers (s : State) := runDecoded mulPointerCode (saved s)

structure EntryHead (s out : State) : Prop where
  pc : out.pc = s.pc + 44#64
  live : out.status = s.status
  stack : out.sp = s.sp - 480#64
  copy : out.readReg64 .x15 = out.sp
  input : out.readReg64 .x1 = s.readReg64 .x1
  result : out.readReg64 .x19 = s.readReg64 .x2
  scalar : out.readReg64 .x20 = s.readReg64 .x0
  memory : out.mem = frameMem s 96#64

theorem saveSlots {base : Word} (c : Invocation base) (j : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have slot : c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * j.val) =
      (stackRegion c.cpu).base + BitVec.ofNat 64 (1120 + 8 * j.val) := by
    unfold stackRegion
    simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
    bv_omega
  rw [slot]
  exact caller_region_write _ _ (stackFits c) c.stackWrite _ _
    (by change 1120 + 8 * j.val + 8 ≤ 1216; have := j.isLt; omega)

theorem savedShape {base : Word} (c : Invocation base) :
    saved c.cpu = reserveLocals (enteredState c.cpu 96#64) 384#12 := by
  refine enter_caller c.cpu 384#12 c.stackAligned ?_ (saveSlots c)
  rw [BitVec.sub_eq_add_neg]
  exact PointAdd.ARM64.addAligned16 _ _ (beq_iff_eq.mp c.stackAligned) (by decide)

private theorem pointerRegisters (s : State) :
    let out := runDecoded mulPointerCode s
    out.sp = s.sp ∧ out.readReg64 .x15 = s.sp ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
      out.readReg64 .x19 = s.readReg64 .x2 ∧ out.readReg64 .x20 = s.readReg64 .x0 ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.pc = s.pc + 12#64 := by
  simp (config := {decide := true}) [mulPointerCode, runDecoded, execInstWithSvc,
    execLogicalShift, evalLogical, execAddSubImm, evalAddSub, addWithCarry64_add,
    shiftVal, shift64, State.readReg64, State.readReg, State.writeReg64,
    State.writeReg, State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc]

theorem entryHead {base : Word} (c : Invocation base) : EntryHead c.cpu (pointers c.cpu) := by
  have h := pointerRegisters (saved c.cpu)
  have sp : (saved c.cpu).sp = c.cpu.sp - 480#64 := by
    rw [savedShape c]
    change c.cpu.sp - 96#64 - 384#64 = _
    bv_omega
  have sPC : (saved c.cpu).pc = c.cpu.pc + 32#64 := by
    rw [savedShape c]
    change c.cpu.pc + 28#64 + 4#64 = _
    bv_omega
  have a0 : (saved c.cpu).readReg64 .x0 = c.cpu.readReg64 .x0 := by rw [savedShape c]; rfl
  have a1 : (saved c.cpu).readReg64 .x1 = c.cpu.readReg64 .x1 := by rw [savedShape c]; rfl
  have a2 : (saved c.cpu).readReg64 .x2 = c.cpu.readReg64 .x2 := by rw [savedShape c]; rfl
  have smem : (saved c.cpu).mem = frameMem c.cpu 96#64 := by rw [savedShape c]; rfl
  have slive : (saved c.cpu).status = c.cpu.status := by rw [savedShape c]; rfl
  refine ⟨?_, h.2.2.2.2.2.2.1.trans slive, h.1.trans sp, h.2.1.trans h.1.symm,
    h.2.2.1.trans a1, h.2.2.2.1.trans a2, h.2.2.2.2.1.trans a0, h.2.2.2.2.2.1.trans smem⟩
  change (runDecoded mulPointerCode (saved c.cpu)).pc = _
  rw [h.2.2.2.2.2.2.2, sPC, BitVec.add_assoc]
  rfl

theorem entryReplay {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution (image base) c.cpu events (pointers c.cpu) ∧ events.length = 11 := by
  have live : (saved c.cpu).status = .Running := by rw [savedShape c]; exact c.running
  obtain ⟨pre, pPath, pCount⟩ := localFragment pointMul_decodes.1
    (show c.cpu.pc = base + 0#64 by rw [BitVec.add_zero]; exact c.entry) c.wrapper live
  have pc : (saved c.cpu).pc = base + 32#64 := by
    rw [savedShape c]
    change c.cpu.pc + 28#64 + 4#64 = _
    rw [c.entry, BitVec.add_assoc]
    rfl
  obtain ⟨tail, tPath, tCount⟩ := localFragment pointMul_decodes.2.1 pc
    (pPath.keeps_code c.wrapper) ((entryHead c).live.trans c.running)
  exact ⟨_, pPath.append tPath, by rw [List.length_append, pCount, tCount]; rfl⟩

end Crypto.Ed25519.PointMul.ARM64
