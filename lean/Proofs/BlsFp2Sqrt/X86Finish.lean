import Proofs.BlsFp2Sqrt.X86Leave

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (restoredState restored_stack_and_link restored_live restored_status restored_register)
open Crypto.AES128CTR.X86_64 (observations observations_length caller_return_public)

structure CallResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  status : out.regs.get .rax = if accepted c.cpu then 0#64 else 10#64
  value : ∀ a, reference (inputValue c.cpu) = some a → resultValues out.mem (outputArea c.cpu).base = a
  failure : accepted c.cpu = false → ∀ p, (outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  live : out.ms = none

structure FinalState {base : Val} (c : Invocation base) (s out : Cpu) : Prop where
  status : out.regs.get .rax = if accepted c.cpu then 0#64 else 10#64
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  memory : out.mem = s.mem
  live : out.ms = none

set_option maxRecDepth 18000 in
theorem finish_state {base : Val} {c : Invocation base} {s t : Cpu} (root : RootComputed c s)
    (tail : BeforeExit c s t) :
    FinalState c t (execute leave (releaseStatus t base (accepted c.cpu))) := by
  let u := releaseStatus t base (accepted c.cpu)
  let out := execute leave u
  obtain ⟨_,ready⟩ := status_stage tail
  have cells := return_words root tail
  have sp : u.regs.get .rsp = c.cpu.regs.get .rsp-248#64 := by
    rw [ready.stack,tail.stack,work_address]
  have link : u.regs.get .rsp+200#64+48#64 = c.cpu.regs.get .rsp := by rw [sp]; bv_omega
  have canonicalReturn : canonical (u.mem.readSize .q (u.regs.get .rsp+200#64+48#64)) = true := by
    rw [link,ready.mem,cells.link]
    exact c.returnPC
  have executed : out = restoredState u 200#64 7 :=
    caller_leave_execution u 200#64 7 ready.live canonicalReturn
  obtain ⟨stack,pc,mem⟩ := restored_stack_and_link u 200#64 7
  change FinalState c t out
  rw [executed]
  refine ⟨(restored_status _ _ _).trans ready.result, ?_, ?_, ?_, mem.trans ready.mem,
    (restored_live _ _ _).trans ready.live⟩
  · rw [pc,link,ready.mem,cells.link]
  · rw [stack,sp]; bv_omega
  · intro i
    rw [restored_register,sp,ready.mem]
    have addr : c.cpu.regs.get .rsp-248#64+200#64 = c.cpu.regs.get .rsp-48#64 := by bv_omega
    rw [addr]
    exact cells.saved i

theorem finish_result {base : Val} {c : Invocation base} {s t out : Cpu} (root : RootComputed c s)
    (tail : BeforeExit c s t) (final : FinalState c t out)
    (walk : ∃ events, LinkedReplay (family base) c.authority c.cpu events out) :
    CallResult c out := by
  obtain ⟨_,path⟩ := walk
  have original (p : Val) (outside : ¬(frame c.cpu).Contains p) : s.mem.read p = c.cpu.mem.read p := by
    have noChild : ¬(childFrame c.cpu).Contains p := fun hit => outside
      (Crypto.HMACSHA256.regionSlice_inside _ _ _ (frame_valid c) (by change 0+1016 ≤ 1264; decide) p hit)
    have noSlot (i : Fin 4) : ¬(slot c.cpu i).Contains p := fun hit => outside (slot_inside c i p hit)
    exact (root.memory.frame p noChild noSlot).trans (captured_outside c p outside)
  refine ⟨final.status,?_ ,?_,?_,final.pc,final.stack,final.saved,path.keeps_platform,final.live⟩
  · intro value ref
    rw [final.memory]
    exact tail.result _ ref
  · intro no p held
    rw [final.memory,tail.failure no]
    exact original p (fun hit => c.stackOutput p ⟨hit,held⟩)
  · intro p _ outside output
    rw [final.memory]
    exact (tail.frame p output).trans (original p outside)

private theorem exit_trace_limit (base : Val) (yes : Bool) (s : Cpu) :
    (statusTrace base yes ++ observations leave s).length ≤ 10 := by
  rw [List.length_append,observations_length]
  change (statusTrace base yes).length+8 ≤ 10
  cases yes
  · change 1+8 ≤ 10; decide
  · change 2+8 ≤ 10; decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem finish_pair {base : Val} {c d : Invocation base} (pub : SamePublic c d)
    {s t u v : Cpu} (a : RootComputed c s) (b : RootComputed d t)
    (left : BeforeExit c s u) (right : BeforeExit d t v) :
    ∃ x y events, events.length ≤ 10 ∧ LinkedReplay (family base) c.authority u events x ∧
      LinkedReplay (family base) d.authority v events y ∧ FinalState c u x ∧ FinalState d v y := by
  let q := releaseStatus u base (accepted c.cpu)
  let r := releaseStatus v base (accepted d.cpu)
  obtain ⟨pa,ra⟩ := status_stage left
  obtain ⟨pb,rb⟩ := status_stage right
  have spA : q.regs.get .rsp = (workArea c.cpu).base := ra.stack.trans left.stack
  have spB : r.regs.get .rsp = (workArea d.cpu).base := rb.stack.trans right.stack
  have alike : q.regs.get .rsp = r.regs.get .rsp := by rw [spA,spB,work_address,work_address,pub.stack]
  have same : observations leave q = observations leave r := caller_return_public 200#64 7 (ra.pc.trans rb.pc.symm) alike ra.live rb.live
  have xa := leave_path ra.ctx ra.pc ra.live spA
  have xb := leave_path rb.ctx rb.pc rb.live spB
  have statusEq : statusTrace base (accepted c.cpu) = statusTrace base (accepted d.cpu) :=
    congrArg (statusTrace base) pub.status
  have pathA : LinkedReplay (family base) c.authority u
      (statusTrace base (accepted c.cpu) ++ observations leave q) (execute leave q) := pa.append xa
  have pathB : LinkedReplay (family base) d.authority v
      (statusTrace base (accepted c.cpu) ++ observations leave q) (execute leave r) := by
    rw [statusEq,same]
    exact pb.append xb
  exact ⟨execute leave q,execute leave r,_,exit_trace_limit base (accepted c.cpu) q,
    pathA,pathB,finish_state a left,finish_state b right⟩

end Crypto.BlsFp2Sqrt.X86_64
