import Proofs.KzgFrFromBytes.ARMDecision

namespace Crypto.Kzg.FrFromBytes.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem restoreCode restoreState restoreRegs return_code restored_register savedRegister writeWords_word writeWords_canRead)
open Crypto.Kzg.FrFromDigest.ARM64 (locals)
open Crypto.Poly1305.ARM64 (run_append)

def released (s : State) : State := (s.writeReg64 .sp (s.sp + 32#64)).setPC (s.pc + 4#64)

theorem release_effect (s : State) :
    runDecoded [.addSubImm .W64 .ADD .sp .sp 32 false] s = released s := by
  simp [released, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.State.advancePC, addWithCarry64_add]

theorem release_aligned (s : State) {stack : Word} (rest : (released s).sp = stack)
    (aligned : stack &&& 15#64 = 0#64) : (released s).spAligned = true := by
  unfold State.spAligned
  rw [rest, aligned]
  rfl

def statusState (s : State) (status : BitVec 16) : State :=
  (s.writeReg64 .x0 (status.zeroExtend 64)).setPC (s.pc + 4#64)

theorem status_effect (s : State) (code : BitVec 16) :
    runDecoded [.moveWide .W64 .MOVZ .x0 code 0] s = statusState s code := by
  simp [statusState, runDecoded, execInstWithSvc, execMoveWide, State.readReg, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, Reg.x0]

structure Returned (s out : State) (code : BitVec 16) : Prop where
  output : out.readReg64 .x0 = code.zeroExtend 64
  pc : out.pc = s.mem.read64 (s.sp + 40#64)
  stack : out.sp = s.sp + 128#64
  memory : out.mem = s.mem
  status : out.status = s.status
  saves : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp + 32#64 + BitVec.ofNat 64 (8 * i.val))

set_option maxRecDepth 16000 in
theorem tail_effect (s : State) (code : BitVec 16)
    (align : (s.sp + 32#64) &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 32#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Returned s (runDecoded (tail code) s) code := by
  let u := released (statusState s code)
  have split : tail code = ([.moveWide .W64 .MOVZ .x0 code 0] ++ [.addSubImm .W64 .ADD .sp .sp 32 false]) ++
      restoreCode 96#64 := rfl
  have aligned : u.spAligned = true := release_aligned _ rfl align
  have reads : ∀ i : Fin 12, u.mem.canRead (u.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := readable
  rw [split, run_append, run_append, status_effect, release_effect, return_code _ _ aligned reads]
  change Returned s (restoreState u 96#64) code
  constructor
  · simp [u, released, statusState, restoreState, restoreRegs, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23,
      Reg.x24, Reg.x25, Reg.x26, Reg.x27, Reg.x28, Reg.x29, Reg.lr]
  · change s.mem.read64 (s.sp + 32#64 + 8#64) = _
    rw [BitVec.add_assoc]; rfl
  · change s.sp + 32#64 + 96#64 = _
    rw [BitVec.add_assoc]; rfl
  · rfl
  · rfl
  · intro i
    exact restored_register _ _ i

private theorem local_to_frame (s : State) : locals s + 32#64 = s.sp - 96#64 := by
  simp only [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

def rejection (s : State) : State := runDecoded (tail 10) (decided s)

structure Rejection {base : Word} (c : Invocation base) : Prop where
  errorCode : (rejection c.cpu).readReg64 .x0 = 10#64
  returned : (rejection c.cpu).pc = c.cpu.readReg64 .lr
  stack : (rejection c.cpu).sp = c.cpu.sp
  registers : ∀ i : Fin 12, (rejection c.cpu).readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  running : (rejection c.cpu).status = .Running
  memory : (rejection c.cpu).mem = frameMem c.cpu 96#64
  keeps : ∀ p, ¬(stackRegion c.cpu).Contains p → (rejection c.cpu).mem.cells p = c.cpu.mem.cells p

set_option maxHeartbeats 3000000 in
theorem reject_effect {base : Word} (c : Invocation base) : Rejection c := by
  let s := c.cpu
  have stack := decision_stack s
  have mem := decision_memory s
  have align : ((decided s).sp + 32#64) &&& 15#64 = 0#64 := by
    rw [stack, local_to_frame]
    exact c.savedAligned
  have readable (i : Fin 12) :
      (decided s).mem.canRead ((decided s).sp + 32#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [stack, mem, BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold frameMem
    apply writeWords_canRead
    exact caller_region_read _ _ c.stackValid c.readStack _ 8
      (by change 32 + 8 * i.val + 8 ≤ 128; have := i.isLt; omega)
  have final : Returned (decided s) (rejection s) 10 := tail_effect (decided s) 10 align readable
  have saved (i : Fin 12) :
      (rejection s).readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) := by
    rw [final.saves, stack, local_to_frame, mem]
    exact writeWords_word s.mem (s.sp - 96#64) (fun j => s.readReg64 (savedRegister j)) 12 i.val i.isLt (by decide)
  have memory := final.memory.trans mem
  refine ⟨final.output, ?_, ?_, saved, final.status.trans ((decision_status s).trans c.live),
    memory, fun p outside => (congrArg (fun m : Arm64.Memory => m.cells p) memory).trans (frame_keeps c p outside)⟩
  · rw [final.pc, stack, mem]
    rw [show locals s + 40#64 = s.sp - 96#64 + BitVec.ofNat 64 (8 * 1) by
      rw [← local_to_frame, BitVec.add_assoc]; rfl]
    exact writeWords_word s.mem (s.sp - 96#64) (fun j => s.readReg64 (savedRegister j)) 12 1 (by decide) (by decide)
  · rw [final.stack, stack]
    change s.sp - 128#64 + 128#64 = s.sp
    exact BitVec.sub_add_cancel _ _

theorem reject_no_output_write {base : Word} (c : Invocation base) (p : Word)
    (inside : (outputRegion c.cpu).Contains p) :
    (rejection c.cpu).mem.cells p = c.cpu.mem.cells p :=
  (reject_effect c).keeps p (fun stack => c.stackOutput p ⟨stack, inside⟩)

end Crypto.Kzg.FrFromBytes.ARM64
