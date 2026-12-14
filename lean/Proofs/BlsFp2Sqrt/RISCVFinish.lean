import Proofs.BlsFp2Sqrt.RISCVExit
import Proofs.BlsFp2Sqrt.RISCVPlatform

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append observations_length linear_run_pc runDecoded)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)
open Crypto.Poly1305.RISCV64 (callerLeave scalar savedOffset)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)

private theorem status_trace (ok : Bool) {s t : CPU} (pc : s.pc = t.pc) :
    observations (statusInstructions ok) s = observations (statusInstructions ok) t :=
  sized_phase_public (show sizedPhaseChecked 48 [] [] (statusInstructions ok) = true by cases ok <;> decide +kernel)
    (by cases ok <;> decide +kernel) pc (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)

private theorem epilogue_trace {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations restoreBody s = observations restoreBody t := by
  let reload : List Op := frameSlots.map (fun slot => .core (scalar (.load .double slot.register 2#5 (savedOffset 192 slot)) 2))
  let tail : List Op := [.core (scalar (.addi 2#5 2#5 304#64) 2), .core (scalar .ret 2)]
  have shape : restoreBody = reload ++ tail := by decide +kernel
  have trace := sized_phase_public
    (show sizedPhaseChecked 304 [2] [] reload = true by decide +kernel) (by decide +kernel) pc
    (by intro r h; change r ∈ ([2] : List Reg) at h; rw [List.mem_singleton] at h; subst r; exact sp)
  have nextS : (runDecoded reload s).pc = s.pc+26#64 := linear_run_pc reload s (by decide +kernel)
  have nextT : (runDecoded reload t).pc = t.pc+26#64 := linear_run_pc reload t (by decide +kernel)
  have post := sized_phase_public
    (show sizedPhaseChecked 48 [] [] tail = true by decide +kernel) (by decide +kernel)
    (nextS.trans ((congrArg (·+26#64) pc).trans nextT.symm))
    (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  rw [shape, observations_append, observations_append, trace, post]

structure CallResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  status : out.reg 10#5 = if accepted c.cpu then 0#64 else 10#64
  value : ∀ result, reference (inputValue c.cpu) = some result → resultValues out.mem (outputArea c.cpu).base = result
  failure : accepted c.cpu = false → ∀ p, (outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r

private structure Finished {base : Addr} (c : Invocation base) (s out : CPU) : Prop where
  status : out.reg 10#5 = if accepted c.cpu then 0#64 else 10#64
  value : ∀ result, reference (inputValue c.cpu) = some result → resultValues out.mem (outputArea c.cpu).base = result
  failure : accepted c.cpu = false → ∀ p, (outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register

private theorem finish_one {base : Addr} {c : Invocation base} {s t : CPU}
    (root : RootComputed c s) (result : BeforeExit c s t) :
    let exit := runDecoded (statusInstructions (accepted c.cpu)) t
    let out := runDecoded restoreBody exit
    Native c t (observations (statusInstructions (accepted c.cpu)) t ++ observations restoreBody exit) out ∧
      Finished c s out := by
  let exit := runDecoded (statusInstructions (accepted c.cpu)) t
  let out := runDecoded restoreBody exit
  obtain ⟨status, packet⟩ := set_status result
  have restore := restore_run packet.ctx packet.pc packet.stack
  have safe := output_preserves_save root result
  have mem : ReadSame exit.mem (runDecoded capture c.cpu).mem (saveArea c.cpu) := by
    rw [show exit.mem = _ from packet.memory]; exact safe
  obtain ⟨pc,sp,memory,a0,saved⟩ := restored_contract packet.stack mem
  have stable : out.mem = t.mem := memory.trans packet.memory
  refine ⟨.append status (.segment (i := .wrapper) packet.ctx.mapped packet.ctx.scopePermissions wrapper_sail restore),
    ⟨a0.trans packet.code, ?_, ?_, ?_, pc, sp, saved⟩⟩
  · intro value fromRef
    rw [stable]
    exact result.result value fromRef
  · intro no p held
    rw [stable, result.failure no]
    have away : ¬(frame c.cpu).Contains p := fun h => c.stackOutput p ⟨h,held⟩
    exact (root.memory.frame p (fun h => away (child_inside c p h))
      (fun i h => away (slot_inside c i h))).trans (captured_outside c p away)
  · intro p _ stack output
    rw [stable]
    exact (result.frame p output).trans ((root.memory.frame p (fun h => stack (child_inside c p h))
      (fun i h => stack (slot_inside c i h))).trans (captured_outside c p stack))

theorem finish_pair {base : Addr} {c d : Invocation base} (pub : SamePublic c d) {s t : CPU}
    (rootS : RootComputed c s) (rootT : RootComputed d t) :
    ∃ x y trace, trace.length ≤ 99 ∧ Native c s trace x ∧ Native d t trace y ∧ Finished c s x ∧ Finished d t y := by
  obtain ⟨u,v,events,count,outS,outT,readyS,readyT⟩ := output_pair pub rootS rootT
  obtain ⟨finishS,valueS⟩ := finish_one rootS readyS
  obtain ⟨finishT,valueT⟩ := finish_one rootT readyT
  let q := runDecoded (statusInstructions (accepted c.cpu)) u
  let r := runDecoded (statusInstructions (accepted d.cpu)) v
  have pc : u.pc = v.pc := by rw [readyS.pc,readyT.pc,pub.status]
  have sts : observations (statusInstructions (accepted c.cpu)) u = observations (statusInstructions (accepted d.cpu)) v := by
    rw [← pub.status]
    exact status_trace (accepted c.cpu) pc
  have stageS := (set_status readyS).2
  have stageT := (set_status readyT).2
  have sp : q.reg 2#5 = r.reg 2#5 := by
    rw [show q.reg 2#5 = _ from stageS.stack, show r.reg 2#5 = _ from stageT.stack,work_address,work_address,pub.stack]
  have tail : observations restoreBody q = observations restoreBody r :=
    epilogue_trace (stageS.pc.trans stageT.pc.symm) sp
  rw [← sts,← tail] at finishT
  refine ⟨_,_,_,?_,.append outS finishS,.append outT finishT,valueS,valueT⟩
  rw [List.length_append,List.length_append,observations_length,observations_length]
  have size : (statusInstructions (accepted c.cpu)).length ≤ 2 := by cases accepted c.cpu <;> decide
  have endSize : restoreBody.length = 15 := rfl
  omega

def instructionBound : Nat := 1600000

theorem whole_pair {base : Addr} {c d : Invocation base} (same : SamePublic c d) :
    ∃ x y trace, trace.length ≤ instructionBound ∧
      Native c c.cpu trace x ∧ Native d d.cpu trace y ∧ CallResult c x ∧ CallResult d y := by
  obtain ⟨cap, kCap, capS, capT, aS, aT⟩ := capture_pair same
  obtain ⟨s1,t1,norm,kNorm,normS,normT,nS,nT⟩ :=
    norm_calls same aS aT (BodyMemory.captured c) (BodyMemory.captured d)
  obtain ⟨s2,t2,flag,kFlag,flagS,flagT,lS,lT⟩ := norm_flag_pair same nS nT
  obtain ⟨s3,t3,half,kHalf,halfS,halfT,hS,hT⟩ := midpoint_pair same lS lT
  obtain ⟨s4,t4,delta,kDelta,deltaS,deltaT,dS,dT⟩ := delta_pair same hS hT
  obtain ⟨s5,t5,root,kRoot,rootS,rootT,rS,rT⟩ := candidate_pair same dS dT
  obtain ⟨s6,t6,swap,kSwap,swapS,swapT,qS,qT⟩ := orient_pair same rS rT
  obtain ⟨s7,t7,imag,kImag,imagS,imagT,iS,iT⟩ := imaginary_pair same qS qT
  obtain ⟨x,y,ending,kEnding,lastS,lastT,vS,vT⟩ := finish_pair same iS iT
  have runS := Native.append (Native.append (Native.append (Native.append (Native.append (Native.append
    (Native.append (Native.append capS normS) flagS) halfS) deltaS) rootS) swapS) imagS) lastS
  have runT := Native.append (Native.append (Native.append (Native.append (Native.append (Native.append
    (Native.append (Native.append capT normT) flagT) halfT) deltaT) rootT) swapT) imagT) lastT
  have finish {k : Invocation base} {s out : CPU} {trace : List (List Access)}
      (native : Native k k.cpu trace out) (value : Finished k s out) : CallResult k out :=
    ⟨value.status,value.value,value.failure,value.frame,value.pc,value.stack,value.saved,native.platform⟩
  refine ⟨x,y,_,?_,runS,runT,finish runS vS,finish runT vT⟩
  simp only [List.length_append, instructionBound]
  have captureCount : capture.length = 18 := rfl
  omega

end Crypto.BlsFp2Sqrt.RISCV64
