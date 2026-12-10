import Proofs.BlsG1Add.X86StandardSerial
import Proofs.BlsG1Add.X86StandardProbeTrace
import Proofs.BlsG1Add.X86StandardFillTrace
import Proofs.BlsG1Add.X86StandardLoopTrace

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6100000

namespace Crypto.BlsG1Add.Standard.X86_64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode popInstruction)
open Crypto.AES128CTR.X86_64 (observations caller_return_public)

private theorem probe_phase_public {l m : Layout} {s t : Cpu} (pc : s.rip = t.rip)
    (ptr : SelectorPointers l s) (ptr' : SelectorPointers m t) (layoutEq : l = m)
    (ls : s.ms = none) (lt : t.ms = none) :
    probesTrace s = probesTrace t := by
  have ss : ProbeFacts .sameS s (probeS s) := probe_effect _ _ ls ptr.one
  have ts : ProbeFacts .sameS t (probeS t) := probe_effect _ _ lt ptr'.one
  have ps := ptr.after ss
  have qs := ptr'.after ts
  have pcS : (probeS s).rip = (probeS t).rip := by rw [ss.pc,ts.pc,pc]
  have su : ProbeFacts .sameU (probeS s) (probeU s) := probe_effect _ _ ss.live ps.one
  have tu : ProbeFacts .sameU (probeS t) (probeU t) := probe_effect _ _ ts.live qs.one
  have pu := ps.after su
  have qu := qs.after tu
  have pcU : (probeU s).rip = (probeU t).rip := by rw [su.pc,tu.pc,pcS]
  have sq : ProbeFacts .secondZero (probeU s) (probeQ s) := probe_effect _ _ su.live pu.one
  have tq : ProbeFacts .secondZero (probeU t) (probeQ t) := probe_effect _ _ tu.live qu.one
  have pq := pu.after sq
  have qq := qu.after tq
  have pcQ : (probeQ s).rip = (probeQ t).rip := by rw [sq.pc,tq.pc,pcU]
  unfold probesTrace
  rw [probe_public .sameS pc (ptr.work.trans ((congrArg Layout.work layoutEq).trans ptr'.work.symm)) ls lt,
    probe_public .sameU pcS (ps.work.trans ((congrArg Layout.work layoutEq).trans qs.work.symm)) ss.live ts.live,
    probe_public .secondZero pcU (pu.second.trans ((congrArg Layout.second layoutEq).trans qu.second.symm)) su.live tu.live,
    probe_public .firstZero pcQ (pq.first.trans ((congrArg Layout.first layoutEq).trans qq.first.symm)) sq.live tq.live]

private theorem release_public (frame : Val) (len : Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents (returnCode frame len) s = wrapperEvents (returnCode frame len) t := by
  have shape (q : Cpu) : wrapperEvents (returnCode frame len) q = observations (returnCode frame len) q := by
    apply observe_agrees
    intro i h v
    have kind : i ∈ [⟨.bin .add .q (.reg .rsp) (.imm frame),len⟩,popInstruction (.r15,2),
      popInstruction (.r14,2),popInstruction (.r13,2),popInstruction (.r12,2),
      popInstruction (.rbp,1),popInstruction (.rbx,1),⟨.ret,1⟩] := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [shape,shape]
  exact caller_return_public frame len pc stack ls lt

theorem status_exit_public (frame : Val) (len : Nat) {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents ([setImmediate .rax 0#64 5] ++ returnCode frame len) s =
    wrapperEvents ([setImmediate .rax 0#64 5] ++ returnCode frame len) t := by
  change wrapperEvents ([setImmediate .rax 0#64 5] ++ returnCode frame len) s =
    wrapperEvents ([setImmediate .rax 0#64 5] ++ returnCode frame len) t
  rw [wrapper_events_append,wrapper_events_append,execute_single,execute_single]
  have a := set_immediate s .rax 0#64 5 ls
  have b := set_immediate t .rax 0#64 5 lt
  have nextPC : (step (setImmediate .rax 0#64 5) s).rip = (step (setImmediate .rax 0#64 5) t).rip := by
    rw [a,b,pc]
  have nextSP : (step (setImmediate .rax 0#64 5) s).regs.get .rsp =
      (step (setImmediate .rax 0#64 5) t).regs.get .rsp := by
    rw [a,b,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_ne _ _ _ _ (by decide),sp]
  rw [release_public frame len nextPC nextSP
    ((congrArg Cpu.ms a).trans ls) ((congrArg Cpu.ms b).trans lt)]
  change [(s.rip,setImmediate .rax 0#64 5,[])] ++ _ = [(t.rip,setImmediate .rax 0#64 5,[])] ++ _
  rw [pc]

private theorem selector_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : Cpu} (frontA : SelectArrival a s) (frontB : SelectArrival b t)
    (readyA : Ready a s (readyLoop s)) (readyB : Ready b t (readyLoop t)) :
    selectorTrace s = selectorTrace t := by
  have layoutEq := same.layout
  have pc := frontA.pc.trans frontB.pc.symm
  have sp : s.regs.get .rsp = t.regs.get .rsp := by rw [frontA.stack,frontB.stack,layoutEq]
  have entry := entry_public pc sp frontA.live frontB.live
  have x := selector_entry s frontA.live
  have y := selector_entry t frontB.live
  have atStart : (selectorEntered s).rip = (selectorEntered t).rip := by rw [x.pc,y.pc,pc]
  have probesEq := probe_phase_public atStart readyA.start readyB.start layoutEq x.live y.live
  have fillPc : (probes (selectorEntered s)).rip = Image.selector.address base+417#64 := by
    rw [readyA.probes.pc,x.pc,frontA.pc,BitVec.add_assoc]
    rfl
  have fillPc' : (probes (selectorEntered t)).rip = (probes (selectorEntered s)).rip := by
    rw [readyA.probes.pc,readyB.probes.pc,atStart]
  have fillEq := materialize_public a fillPc fillPc' readyA.probes.live readyB.probes.live
    readyA.probes.pointers.work (by rw [readyA.probes.pointers.work,readyB.probes.pointers.work,layoutEq])
  have shared : PublicCopy (readyLoop s) (readyLoop t) := by
    refine ⟨readyA.state.pc.trans readyB.state.pc.symm,?_,?_,?_,?_,
      readyA.state.index.trans readyB.state.index.symm,readyA.state.count.trans readyB.state.count.symm⟩
    · rw [readyA.ptr.first,readyB.ptr.first,layoutEq]
    · rw [readyA.ptr.second,readyB.ptr.second,layoutEq]
    · rw [readyA.ptr.output,readyB.ptr.output,layoutEq]
    · rw [readyA.ptr.work,readyB.ptr.work,layoutEq]
  have rightsA := selection_rights a readyA.ptr
  have rightsB := selection_rights b readyB.ptr
  have loc : canonical (readyLoop s).rip = true := by
    rw [readyA.state.pc]
    exact ((a.codeRights .selector).code 551 (by decide +kernel)).1
  have loops := selection_public shared rightsA rightsB readyA.state.live readyB.state.live loc
    readyA.state.index readyB.state.index readyA.state.count readyB.state.count readyA.flags readyB.flags 18 (by decide)
  have la := selection_facts (readyLoop s) rightsA loc readyA.state.live readyA.state.index readyA.state.count readyA.flags 18 (by decide)
  have lb := selection_facts (readyLoop t) rightsB (shared.pc ▸ loc) readyB.state.live readyB.state.index readyB.state.count readyB.flags 18 (by decide)
  have returnPC : (selectedState s).rip = (selectedState t).rip := by
    change (selectLoop (readyLoop s) 18).rip = (selectLoop (readyLoop t) 18).rip
    rw [la.pc,lb.pc,shared.pc]
  have returnStack : (selectedState s).regs.get .rsp = (selectedState t).regs.get .rsp := by
    change (selectLoop (readyLoop s) 18).regs.get .rsp = (selectLoop (readyLoop t) 18).regs.get .rsp
    rw [la.stack,lb.stack,readyA.ptr.stack,readyB.ptr.stack,layoutEq]
  have finish : wrapperEvents selectorRelease (selectedState s) =
      wrapperEvents selectorRelease (selectedState t) :=
    status_exit_public 8#64 4 returnPC returnStack la.live lb.live
  have prelude := congrArg₂ List.append (congrArg₂ List.append entry probesEq) fillEq
  exact congrArg₂ List.append (congrArg₂ List.append prelude loops) finish

theorem serial_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : Cpu} {e f : List Event} (left : Transcript a s e) (right : Transcript b t f) :
    e = f := by
  obtain ⟨_,priorA,_,frontA,earlyA,readyA,foundA,_,copyReadyA,copyDoneA,_,rfl⟩ := left.parts
  obtain ⟨_,priorB,_,frontB,earlyB,readyB,foundB,_,copyReadyB,copyDoneB,_,rfl⟩ := right.parts
  have resultTrace := result_copy_public copyReadyA copyReadyB same.layout
  have finishTrace := status_exit_public 728#64 7 (copyDoneA.pc.trans copyDoneB.pc.symm)
    ((copyDoneA.stack.trans foundA.stack).trans ((congrArg Layout.work same.layout).trans
      (copyDoneB.stack.trans foundB.stack).symm)) copyDoneA.live copyDoneB.live
  change wrapperEvents release (resultCopied priorA) = wrapperEvents release (resultCopied priorB) at finishTrace
  rw [front_public a b same earlyA earlyB,selector_public a b same frontA.ready frontB.ready readyA readyB,
    resultTrace,finishTrace]

end Crypto.BlsG1Add.Standard.X86_64
