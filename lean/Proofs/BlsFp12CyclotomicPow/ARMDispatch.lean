import Proofs.BlsFp12CyclotomicPow.ARMEntry
import Proofs.BlsFp12CyclotomicPow.ARMMultiply

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (savedRegister decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay run_append call_state)
open Crypto.ARM64.Linked (replay_linked PureOperation)

theorem fragment {base : Word} {c : Invocation base} {s : Arm64.State} {offset : Nat} {ops : List Arm64.Instr}
    (ctx : Context c s) (checked : checkStraightLine program offset ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 offset) (live : (runDecoded ops s).status = .Running) :
    ∃ events, LinkedExecution base s events (runDecoded ops s) := by
  obtain ⟨events, replay⟩ := fragment_replay checked pc (ctx.code .wrapper) live
  exact ⟨events, replay_linked (imageAt := Image.program base) (routine := .wrapper)
    (by simpa only [Image.program] using replay) (checkStraightLine_permitted checked)⟩

theorem fragment_exact {base : Word} {c : Invocation base} {s : Arm64.State} {offset : Nat} {ops : List Arm64.Instr}
    (ctx : Context c s) (checked : checkStraightLine program offset ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 offset) (live : (runDecoded ops s).status = .Running) :
    LinkedExecution base s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events, trace⟩ := fragment_replay checked pc (ctx.code .wrapper) live
  have exactEvents := BlsFp12CyclotomicSquare.ARM64.observed trace
  rw [← exactEvents]
  exact replay_linked (imageAt := Image.program base) (routine := .wrapper)
    (by simpa only [Image.program] using trace) (checkStraightLine_permitted checked)

theorem wrapper_positive {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (entered : Captured c s) :
    let next := runDecoded [positive] s
    LinkedExecution base s [instructionObservation positive s] next ∧
    next.pc = base + (if exponent c.cpu = 0#64 then 44#64 else 244#64) ∧
    next.mem = s.mem ∧ next.status = s.status ∧ next.sp = s.sp ∧ next.regs = s.regs := by
  have facts : let next := runDecoded [positive] s
      next.pc = base + (if exponent c.cpu = 0#64 then 44#64 else 244#64) ∧
      next.mem = s.mem ∧ next.status = s.status ∧ next.sp = s.sp ∧ next.regs = s.regs := by
    dsimp only
    rw [positive_effect, entered.exponent]
    by_cases zero : exponent c.cpu = 0#64 <;>
      simp [zero, Arm64.State.advancePC, Arm64.State.setPC, entered.pc, BitVec.add_assoc]
  exact ⟨wrapper_step (offset := 40) entered.pc (by decide) entered.live (ctx.code .wrapper)
    branch_sites.1 (.localStep (by decide)) (facts.2.2.1.trans entered.live), facts⟩

theorem arm_link_alignment (base : Word) (offset : Nat) (baseAlign : base.toNat % 4 = 0)
    (offsetAlign : offset % 4 = 0) (room : offset < 2^64) :
    (base + BitVec.ofNat 64 offset).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt room, Nat.add_mod, baseAlign, offsetAlign]

theorem square_args_effect (s : Arm64.State) :
    runDecoded squareArgs s = ((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1
      (s.readReg64 .x19)).setPC (s.pc + 8#64) := by
  simp (config := {decide := true}) [squareArgs, runDecoded, Crypto.Poly1305.ARM64.addImm,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc]

theorem multiply_args_effect (s : Arm64.State) :
    runDecoded multiplyArgs s = (((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1
      (s.readReg64 .x19)).writeReg64 .x2 (s.readReg64 .x20)).setPC (s.pc + 12#64) := by
  simp (config := {decide := true}) [multiplyArgs, squareArgs, runDecoded, Crypto.Poly1305.ARM64.addImm,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc]

structure LoopRegisters {base : Word} (c : Invocation base) (s : Arm64.State) : Prop where
  dst : s.readReg64 .x19 = (resultRegion c.cpu).base
  src : s.readReg64 .x20 = (baseRegion c.cpu).base
  exp : s.readReg64 .x21 = exponent c.cpu
  stack : s.sp = (saveArea c.cpu).base
  aligned : s.sp.toNat % 16 = 0
  stackAligned : s.spAligned = true
  live : s.status = .Running
  saved : SavesFrame c (Crypto.HMACSHA256.ARM64.enteredState c.cpu 96#64) s
  platform : PlatformFrame c.cpu s

structure SquareDispatch {base : Word} (c : Invocation base) (s out : Arm64.State) (events : List InstructionObservation) : Prop where
  run : LinkedExecution base s events out
  ready : SquareReady c out
  link : out.readReg64 .lr = base + 568#64
  memory : out.mem = s.mem
  regs : LoopRegisters c out
  counter : out.readReg64 .x22 = s.readReg64 .x22
  observation : events =
    decodedEvents squareArgs s ++ [instructionObservation squareCall (runDecoded squareArgs s)]

structure MultiplyDispatch {base : Word} (c : Invocation base) (s out : Arm64.State) (events : List InstructionObservation) : Prop where
  run : LinkedExecution base s events out
  ready : MultiplyReady c out
  link : out.readReg64 .lr = base + 592#64
  memory : out.mem = s.mem
  regs : LoopRegisters c out
  counter : out.readReg64 .x22 = s.readReg64 .x22
  observation : events =
    decodedEvents multiplyArgs s ++ [instructionObservation multiplyCall (runDecoded multiplyArgs s)]

theorem dispatch_square {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (regs : LoopRegisters c s) (pc : s.pc = base + 556#64) :
    ∃ events, SquareDispatch c s (execute squareCall (runDecoded squareArgs s)) events := by
  let args := runDecoded squareArgs s
  let child := execute squareCall args
  have argState : args = ((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1
      (s.readReg64 .x19)).setPC (s.pc + 8#64) := square_args_effect s
  have argPc : args.pc = base + BitVec.ofNat 64 arm64SquareOffset := by
    rw [argState]
    change s.pc + 8#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have argLive : args.status = .Running := by rw [argState]; exact regs.live
  have childState : child = (args.writeReg64 .lr (args.pc + 4#64)).setPC (args.pc +
      BitVec.ofInt 64 (arm64SquareDelta - arm64SquareOffset)) := by
    simp only [child, squareCall, call_state]
  have link : child.readReg64 .lr = base + 568#64 := by
    rw [childState]
    change args.pc + 4#64 = _
    rw [argPc, BitVec.add_assoc]
    rfl
  have childLive : child.status = .Running := by rw [childState]; exact argLive
  have facts : LoopRegisters c child := by
    rw [childState, argState]
    exact ⟨regs.dst, regs.src, regs.exp, regs.stack, regs.aligned, regs.stackAligned, regs.live, regs.saved, ⟨regs.platform.register, regs.platform.vectors, regs.platform.fpsr, regs.platform.thread⟩⟩
  have constAlign : base.toNat % 4 = 0 := (codeLoaded_iff.mp (ctx.code .wrapper)).1
  have lrAlign : (child.readReg64 .lr).toNat % 4 = 0 := by
    rw [link]
    exact arm_link_alignment base 568 constAlign (by decide) (by decide)
  have ready : SquareReady c child := by
    refine ⟨square_target argPc, childLive, facts.stack, ?_, ?_, facts.aligned, facts.stackAligned, lrAlign⟩
    · rw [childState, argState]; exact regs.dst
    · rw [childState, argState]; exact regs.dst
  have trace := fragment_exact (offset := 556) ctx straight_line_fragments.2.2.2.2.2.1 pc argLive
  have call := wrapper_step argPc (by decide) argLive ((ctx.advance trace).code .wrapper)
    call_sites.1 (.call _) childLive
  refine ⟨_, trace.append call, ready, ?_, ?_, facts, ?_, rfl⟩
  · exact link
  · change child.mem = s.mem
    rw [childState, argState]
    rfl
  · change child.readReg64 .x22 = s.readReg64 .x22
    rw [childState, argState]
    rfl

theorem dispatch_multiply {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (regs : LoopRegisters c s) (pc : s.pc = base + 576#64) :
    ∃ events, MultiplyDispatch c s (execute multiplyCall (runDecoded multiplyArgs s)) events := by
  let args := runDecoded multiplyArgs s
  let child := execute multiplyCall args
  have argState : args = (((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1
      (s.readReg64 .x19)).writeReg64 .x2 (s.readReg64 .x20)).setPC (s.pc + 12#64) := multiply_args_effect s
  have argPc : args.pc = base + BitVec.ofNat 64 arm64MultiplyOffset := by
    rw [argState]
    change s.pc + 12#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have argLive : args.status = .Running := by rw [argState]; exact regs.live
  have childState : child = (args.writeReg64 .lr (args.pc + 4#64)).setPC (args.pc +
      BitVec.ofInt 64 (arm64MultiplyDelta - arm64MultiplyOffset)) := by
    simp only [child, multiplyCall, call_state]
  have link : child.readReg64 .lr = base + 592#64 := by
    rw [childState]
    change args.pc + 4#64 = _
    rw [argPc, BitVec.add_assoc]
    rfl
  have childLive : child.status = .Running := by rw [childState]; exact argLive
  have facts : LoopRegisters c child := by
    rw [childState, argState]
    exact ⟨regs.dst, regs.src, regs.exp, regs.stack, regs.aligned, regs.stackAligned, regs.live, regs.saved, ⟨regs.platform.register, regs.platform.vectors, regs.platform.fpsr, regs.platform.thread⟩⟩
  have constAlign : base.toNat % 4 = 0 := (codeLoaded_iff.mp (ctx.code .wrapper)).1
  have lrAlign : (child.readReg64 .lr).toNat % 4 = 0 := by
    rw [link]
    exact arm_link_alignment base 592 constAlign (by decide) (by decide)
  have ready : MultiplyReady c child := by
    refine ⟨multiply_target argPc, childLive, facts.stack, ?_, ?_, ?_, facts.aligned, facts.stackAligned, lrAlign⟩
    · rw [childState, argState]; exact regs.dst
    · rw [childState, argState]; exact regs.dst
    · rw [childState, argState]; exact regs.src
  have trace := fragment_exact (offset := 576) ctx straight_line_fragments.2.2.2.2.2.2.1 pc argLive
  have call := wrapper_step argPc (by decide) argLive ((ctx.advance trace).code .wrapper)
    call_sites.2 (.call _) childLive
  refine ⟨_, trace.append call, ready, ?_, ?_, facts, ?_, rfl⟩
  · exact link
  · change child.mem = s.mem
    rw [childState, argState]
    rfl
  · change child.readReg64 .x22 = s.readReg64 .x22
    rw [childState, argState]
    rfl

end Crypto.BlsFp12CyclotomicPow.ARM64
