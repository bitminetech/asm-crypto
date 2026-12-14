import Proofs.BlsFp12CyclotomicPow.ARMSeekRun
import Proofs.BlsFp12CyclotomicPow.ARMZeroPath
import Proofs.BlsFp12CyclotomicPow.ARMEntryTrace
import Proofs.BlsFp12CyclotomicPow.ARMControlTrace
import Proofs.BlsFp12CyclotomicPow.ARMRoundTrace

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 950000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (values element fromFp12)
open Crypto.HMACSHA256.ARM64 (enteredState restoreCode savedRegister frameReturnEvents)

structure NativeResult {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : values out.mem (resultRegion c.cpu).base =
    reference (element c.cpu.mem (baseRegion c.cpu).base) (exponent c.cpu)
  pc : out.pc = c.cpu.readReg64 .lr
  sp : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : PlatformFrame c.cpu out
  status : out.readReg64 .x0 = 0#64
  frame : ∀ p, ¬(parameters base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

def headerEvents {base : Word} (c : Invocation base) : List InstructionObservation :=
  captureEvents c.cpu.pc c.cpu.sp (exponentRegion c.cpu).base ++
  [⟨base + 44#64, base + (if exponent c.cpu = 0#64 then 48#64 else 224#64),
    (scratch c.cpu).base, (scratch c.cpu).base, []⟩]

def bodyEvents {base : Word} (c : Invocation base) (rounds : List InstructionObservation) :
    List InstructionObservation :=
  if exponent c.cpu = 0#64 then
    zeroEvents (base + 48#64) (scratch c.cpu).base (resultRegion c.cpu).base (constantRegion base .one).base ++
      [⟨base+220#64,base+344#64,(scratch c.cpu).base,(scratch c.cpu).base,[]⟩]
  else
    (positiveEvents (base + 224#64) (scratch c.cpu).base (baseRegion c.cpu).base (resultRegion c.cpu).base ++
      seekEvents (base + 252#64) (scratch c.cpu).base (topBit (exponent c.cpu))) ++ rounds

def returnEvents {base : Word} (c : Invocation base) : List InstructionObservation :=
  releaseEvents (base + 344#64) (scratch c.cpu).base (c.cpu.readReg64 .lr)

structure Observe.Call {base : Word} (c : Invocation base) (events : List InstructionObservation) : Prop where
  stages : ∃ rounds,
    events = (headerEvents c ++ bodyEvents c rounds) ++ returnEvents c ∧
    if topBit (exponent c.cpu) = 0 then rounds = []
    else ∃ s out, Observe.Iterations c (topBit (exponent c.cpu) - 1) s out rounds

theorem zero_exit {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (regs : LoopRegisters c s) (pc : s.pc = base + 220#64) :
    ∃ t, LinkedExecution base s
      ([⟨base+220#64,base+344#64,(scratch c.cpu).base,(scratch c.cpu).base,[]⟩] ++ returnEvents c) t ∧
      RestoredWrapper c.cpu s t := by
  have jump := wrapper_step (offset := 220) pc (by decide) regs.live
    (ctx.code .wrapper) branch_sites.2.1 (.localStep (by decide)) regs.live
  change LinkedExecution base s
    [⟨s.pc,s.pc+124#64,s.sp,s.sp,[]⟩] (s.setPC (s.pc+124#64)) at jump
  rw [pc,BitVec.add_assoc,show 220#64 + 124#64 = 344#64 from rfl,regs.stack] at jump
  have exitRegs : LoopRegisters c (s.setPC (base+344#64)) :=
    ⟨regs.dst,regs.src,regs.exp,regs.stack,regs.aligned,regs.stackAligned,regs.live,regs.saved,
       regs.platform.register,regs.platform.vectors,regs.platform.fpsr,regs.platform.thread⟩
  obtain ⟨final, abi⟩ := finish_wrapper (ctx.advance jump) exitRegs rfl
  refine ⟨_,?_,abi.pc,abi.stack,abi.live,abi.saved,abi.mem,abi.platform,abi.status⟩
  have path := jump.append final
  rw [exitRegs.stack] at path
  exact path

theorem serial {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ NativeResult c out ∧ Observe.Call c events := by
  let entered := runDecoded capture c.cpu
  let branched := runDecoded [positive] entered
  obtain ⟨captureRun, captured⟩ := entry c
  have entryCtx := (initial_context c).advance captureRun
  obtain ⟨branchRun, branchPc, branchMem, branchLive, branchSp, branchRegs⟩ :=
    wrapper_positive entryCtx captured
  have started : LinkedExecution base c.cpu (headerEvents c) branched := by
    have raw := captureRun.append branchRun
    rw [capture_trace c, positive_trace, captured.pc, captured.exponent, captured.stack] at raw
    by_cases zero : exponent c.cpu = 0#64 <;>
      simpa [headerEvents, zero, BitVec.add_assoc] using raw
  have current := (initial_context c).advance started
  have rsp : branched.sp = (scratch c.cpu).base := branchSp.trans captured.stack
  have entryAligned : c.cpu.sp.toNat % 16 = 0 := by
    have h : c.cpu.sp &&& 15#64 = 0#64 := by simpa [Arm64.State.spAligned] using c.stackAligned
    have eq := congrArg BitVec.toNat h
    rw [BitVec.toNat_and] at eq
    exact (Nat.and_two_pow_sub_one_eq_mod _ 4).symm ▸ eq
  have aligned : branched.sp.toNat % 16 = 0 := by
    rw [rsp, scratch_base]
    exact align16_sub _ _ entryAligned (by decide)
  have spill : SavesFrame c (enteredState c.cpu 96#64) branched :=
    SavesFrame.of_memory (branchMem.trans captured.memory)
  have branchedRegisters : branched.regs = entered.regs := branchRegs
  have gprs (r : BitVec 5) : branched.readReg64 (.gpr r) = entered.readReg64 (.gpr r) := by
    simp only [Arm64.State.readReg64, branchedRegisters]
  have platform : PlatformFrame c.cpu branched :=
    (platform_of_frame (s := c.cpu) (ops := capture) (fun n => n == 18) rfl (by decide +kernel)).trans
      (platform_of_frame (s := entered) (ops := [positive]) (fun n => n == 18) rfl (by decide +kernel))
  have ready : LoopRegisters c branched :=
    ⟨(gprs 19#5).trans captured.destination, (gprs 20#5).trans captured.input,
      (gprs 21#5).trans captured.exponent, rsp, aligned,
      by simpa [Arm64.State.spAligned] using align16_mask _ aligned,
      branchLive.trans captured.live, spill, platform⟩
  by_cases zero : exponent c.cpu = 0#64
  · have pc : branched.pc = base + 48#64 := by simpa [zero] using branchPc
    obtain ⟨seed, seedPc, seedRegs, one⟩ := seed_zero current ready pc
    obtain ⟨t,final,abi⟩ := zero_exit (current.advance seed) seedRegs seedPc
    let run := started.append (seed.append final)
    have frame := ((initial_context c).advance run).frame
    refine ⟨_, _, run, ⟨?_, abi.pc, abi.stack, abi.live, abi.saved, abi.platform, abi.status, frame⟩, ?_⟩
    · rw [abi.mem,one]
      simp [reference, zero]
    · refine ⟨[], ?_, by simp [zero, topBit]⟩
      simp only [bodyEvents, returnEvents, zero, if_true, pc, ready.stack, List.append_assoc]
  · have pc : branched.pc = base + 224#64 := by simpa [zero] using branchPc
    obtain ⟨copied, seed, seeded⟩ := seed_positive current ⟨pc, ready⟩
    obtain ⟨scan, decision⟩ := seek_rounds (current.advance seed) seeded zero
    let scanned := (started.append seed).append scan
    have actual : ∃ out rounds, LinkedExecution base c.cpu
          ((headerEvents c ++ bodyEvents c []) ++ rounds) out ∧ LoopDone c out ∧
          (if topBit (exponent c.cpu) = 0 then rounds = []
            else ∃ s, Observe.Iterations c (topBit (exponent c.cpu) - 1) s out rounds) := by
      have head : LinkedExecution base c.cpu (headerEvents c ++ bodyEvents c [])
          (runDecoded seek copied) := by
        have exactEvents := scanned
        change LinkedExecution base c.cpu
          ((headerEvents c ++ positiveEvents branched.pc branched.sp (baseRegion c.cpu).base (resultRegion c.cpu).base) ++
            seekEvents copied.pc copied.sp (topBit (exponent c.cpu)))
          (runDecoded seek copied) at exactEvents
        simpa only [bodyEvents, if_neg zero, List.append_nil, List.append_assoc, pc, ready.stack,
          seeded.pc, seeded.regs.stack] using exactEvents
      by_cases top : topBit (exponent c.cpu) = 0
      · exact ⟨_, [], by simpa using head, by simpa only [top, if_true] using decision, by simp [top]⟩
      · rw [if_neg top] at decision
        obtain ⟨out, rounds, loop, result, observed⟩ := finish_low_bits ((initial_context c).advance head) decision
        exact ⟨out, rounds, head.append loop, result, by simp only [if_neg top]; exact ⟨_, observed⟩⟩
    obtain ⟨done, rounds, run, readyOut, seen⟩ := actual
    obtain ⟨ending, abi⟩ := finish_wrapper ((initial_context c).advance run) readyOut.regs readyOut.pc
    let total := run.append ending
    have readyFrame := ((initial_context c).advance total).frame
    refine ⟨_, _, total, ⟨?_, abi.pc, abi.stack, abi.live, abi.saved, abi.platform, abi.status, readyFrame⟩, ?_⟩
    · rw [abi.mem]
      exact readyOut.accumulator
    · refine ⟨rounds, ?_, ?_⟩
      · simp only [bodyEvents, returnEvents, if_neg zero, List.append_nil, List.append_assoc,
          readyOut.pc, readyOut.regs.stack]
      · by_cases top : topBit (exponent c.cpu) = 0
        · simpa only [if_pos top] using seen
        · simp only [if_neg top] at seen ⊢
          obtain ⟨s, seen⟩ := seen
          exact ⟨s, done, seen⟩

#print axioms serial

end Crypto.BlsFp12CyclotomicPow.ARM64
