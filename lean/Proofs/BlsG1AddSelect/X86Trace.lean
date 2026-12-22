import Proofs.BlsG1AddSelect.X86Serial
import Proofs.BlsG1AddSelect.X86FillTrace
import Proofs.BlsG1Add.X86StandardSerialTrace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1AddSelect.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.BlsG1Add.Standard.X86_64 hiding Invocation scopeAt SelectorPointers selection_rights SamePublic Ready
  materialize_public fill_rights

private theorem probe_phase_public {l m : Layout} {s t : Cpu} {sp sp' : Val} (pc : s.rip = t.rip)
    (ptr : SelectorPointers l sp s) (ptr' : SelectorPointers m sp' t) (layoutEq : l = m)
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
  rw [probe_public .sameS pc (ptr.work.trans ((congrArg BlsG1AddSelect.Layout.work layoutEq).trans ptr'.work.symm)) ls lt,
    probe_public .sameU pcS (ps.work.trans ((congrArg BlsG1AddSelect.Layout.work layoutEq).trans qs.work.symm)) ss.live ts.live,
    probe_public .secondZero pcU (pu.second.trans ((congrArg BlsG1AddSelect.Layout.second layoutEq).trans qu.second.symm)) su.live tu.live,
    probe_public .firstZero pcQ (pq.first.trans ((congrArg BlsG1AddSelect.Layout.first layoutEq).trans qq.first.symm)) sq.live tq.live]

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  layoutEq : layout s = layout t
  link : s.mem.readSize .q (link s).base = t.mem.readSize .q (link t).base

theorem selector_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ra : BeforeReturn a) (rb : BeforeReturn b) : selectorTrace a.cpu = selectorTrace b.cpu := by
  let s := a.cpu
  let t := b.cpu
  have readyA := ra.ready
  have readyB := rb.ready
  have layoutEq := same.layoutEq
  have pc := same.pc
  have sp : s.regs.get .rsp = t.regs.get .rsp := same.stack
  have entry := entry_public pc sp a.live b.live
  have x := selector_entry s a.live
  have y := selector_entry t b.live
  have atStart : (selectorEntered s).rip = (selectorEntered t).rip := by rw [x.pc,y.pc,pc]
  have probesEq := probe_phase_public atStart readyA.start readyB.start layoutEq x.live y.live
  have fillPc : (probes (selectorEntered s)).rip = base+417#64 := by
    rw [readyA.probes.pc,x.pc,a.pc,BitVec.add_assoc]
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
    exact (a.codeRights.code 551 (by decide +kernel)).1
  have loops := selection_public shared rightsA rightsB readyA.state.live readyB.state.live loc
    readyA.state.index readyB.state.index readyA.state.count readyB.state.count readyA.flags readyB.flags 18 (by decide)
  have la := selection_facts (readyLoop s) rightsA loc readyA.state.live readyA.state.index readyA.state.count readyA.flags 18 (by decide)
  have lb := selection_facts (readyLoop t) rightsB (shared.pc ▸ loc) readyB.state.live readyB.state.index readyB.state.count readyB.flags 18 (by decide)
  have returnPC : (selectedState s).rip = (selectedState t).rip := by
    change (selectLoop (readyLoop s) 18).rip = (selectLoop (readyLoop t) 18).rip
    rw [la.pc,lb.pc,shared.pc]
  have returnStack : (selectedState s).regs.get .rsp = (selectedState t).regs.get .rsp := by
    change (selectLoop (readyLoop s) 18).regs.get .rsp = (selectLoop (readyLoop t) 18).regs.get .rsp
    rw [la.stack,lb.stack,readyA.ptr.stack,readyB.ptr.stack,same.stack]
  have finish : wrapperEvents selectorRelease (selectedState s) =
      wrapperEvents selectorRelease (selectedState t) :=
    status_exit_public 8#64 4 returnPC returnStack la.live lb.live
  have prelude := congrArg₂ List.append (congrArg₂ List.append entry probesEq) fillEq
  exact congrArg₂ List.append (congrArg₂ List.append prelude loops) finish

end Crypto.BlsG1AddSelect.X86_64
