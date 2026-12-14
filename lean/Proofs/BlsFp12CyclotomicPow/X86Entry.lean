import Proofs.BlsFp12CyclotomicPow.X86Straight
import Proofs.X86_64.Memory64

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 6500000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (Event DataByte byteView byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller caller_enter_execution entered_caller_state execute_append)
open Crypto.HMACSHA256.X86_64 (saveRegister pushedMemory savedBase frame_saved_memory frame_saved_outside)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.KzgBitReversal.X86_64 (move)

def captureState (s : Cpu) := execute capture s

structure Pointers (initial curr : Cpu) : Prop where
  output : curr.regs.get .rbx = (resultRegion initial).base
  operand : curr.regs.get .rbp = (baseRegion initial).base
  word : curr.regs.get .r12 = exponent initial
  stack : curr.regs.get .rsp = initial.regs.get .rsp - 632#64

structure Captured (initial out : Cpu) : Prop where
  pointers : Pointers initial out
  pc : out.rip = initial.rip + 26#64
  memory : out.mem = pushedMemory initial 6
  live : out.ms = none

def moveState (s : Cpu) (dst src : GPR) : Cpu :=
  {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64}

theorem move_eval (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (move dst src) s = moveState s dst src :=
  Crypto.HMACSHA256.X86_64.move_reg s dst src 3 live

theorem capture_partition : capture =
    callerEnter 584#64 7 ++ [move .rbx .rdx, move .rbp .rdi, Crypto.Poly1305.X86_64.loadWord .r12 .rsi 0 3] := rfl

theorem savedArea_base (s : Cpu) : (savedArea s).base = savedBase s := by
  change s.regs.get .rsp - 3560#64 + 3512#64 = s.regs.get .rsp - 48#64
  bv_omega

theorem savedArea_valid {base : Val} (c : Invocation base) : (savedArea c.cpu).Valid :=
  slice_valid _ 3512 48 c.stackValid (by change 3512 + 48 ≤ 3560; decide) (by decide)

theorem savedArea_inside {base : Val} (c : Invocation base) (p : Val) :
    (savedArea c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 3512 48 c.stackValid (by change 3512 + 48 ≤ 3560; decide) (by decide) p

theorem pushed_outside {base : Val} (c : Invocation base) (p : Val)
    (away : ¬(savedArea c.cpu).Contains p) : (pushedMemory c.cpu 6).read p = c.cpu.mem.read p := by
  have d := caller_outside_delta _ (savedArea_valid c) p away
  rw [savedArea_base] at d
  rw [← frame_saved_memory .entry]
  exact frame_saved_outside .entry c.cpu p d

theorem pushed_exponent {base : Val} (c : Invocation base) :
    (pushedMemory c.cpu 6).readSize .q (exponentRegion c.cpu).base = exponent c.cpu := by
  unfold exponent
  rw [byteView_read64, byteView_read64]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells _
  intro j
  have read := pushed_outside c ((exponentRegion c.cpu).base + BitVec.ofNat 64 j.val) (fun spill =>
    c.stackExponent _ ⟨savedArea_inside c _ spill,
      caller_region_contains_offset _ c.exponentValid j.val j.isLt⟩)
  simp only [byteView, Arm64.Memory.ofFn, read]

theorem capture_effect {base : Val} (c : Invocation base) : Captured c.cpu (captureState c.cpu) := by
  let s := c.cpu
  rw [captureState, capture_partition, execute_append, caller_enter_execution _ _ _ c.live]
  let q := enteredCaller s 584#64 7
  obtain ⟨live, pc, regs, memory⟩ := entered_caller_state s 584#64 7
  have running : q.ms = none := live.trans c.live
  let mid := moveState (moveState q .rbx .rdx) .rbp .rdi
  have shape : execute [move .rbx .rdx, move .rbp .rdi, Crypto.Poly1305.X86_64.loadWord .r12 .rsi 0 3] q =
      step (Crypto.Poly1305.X86_64.loadWord .r12 .rsi 0 3) mid := by
    change step _ (step _ (step _ q)) = _
    rw [move_eval q .rbx .rdx running, move_eval (moveState q .rbx .rdx) .rbp .rdi running]
  rw [shape]
  have loaded : step (Crypto.Poly1305.X86_64.loadWord .r12 .rsi 0 3) mid =
      {mid with regs := mid.regs.set .r12 (mid.mem.readSize .q (mid.regs.get .rsi)), rip := mid.rip + 3#64} := by
    simp [Crypto.Poly1305.X86_64.loadWord, Crypto.ChaCha20.X86_64.fromReg, step, Cpu.stopped, show mid.ms = none from running,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, wellFormed2, Operand.isMem, Cpu.readMem]
  rw [loaded]
  change q.regs = s.regs.set .rsp (callerStack s 584#64) at regs
  have exponentRead := pushed_exponent c
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, memory, running⟩
  · simp (config := {decide := true}) [mid, moveState, resultRegion, BlsFp12Mul.whole, regs, s, Regs.get_set_ne]
  · simp (config := {decide := true}) [mid, moveState, baseRegion, BlsFp12Mul.whole, regs, s, Regs.get_set_ne]
  · simp only [Regs.get_set_same]
    change mid.mem.readSize .q (mid.regs.get .rsi) = _
    have inPtr : mid.regs.get .rsi = (exponentRegion s).base := by
      simp (config := {decide := true}) [mid, moveState, regs, exponentRegion, Regs.get_set_ne]
    rw [inPtr]
    change q.mem.readSize .q (exponentRegion s).base = _
    rw [memory]
    exact exponentRead
  · simp (config := {decide := true}) [mid, moveState, regs, callerStack, BitVec.sub_sub, Regs.get_set_ne, s]
  · change q.rip + 3#64 + 3#64 + 3#64 = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl

end Crypto.BlsFp12CyclotomicPow.X86_64
