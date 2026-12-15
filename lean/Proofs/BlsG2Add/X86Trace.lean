import Proofs.BlsG2Add.X86CoreTrace
import Proofs.BlsG2Add.X86Count
import Proofs.BlsG2Add.X86FillTrace
import Proofs.BlsG2Add.X86SelectTrace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 7400000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.AES128CTR.X86_64 (observations ctrAccesses caller_return_public)
open Crypto.HMACSHA256.X86_64 (returnCode popInstruction)

private theorem entry_observed (s : Cpu) (live : s.ms = none) :
    wrapperEvents doubleArguments s =
      [(s.rip,address .rdi (.first 0),[]),(s.rip+3#64,address .rsi (.temporary 0),[])] := by
  change [(s.rip,_,[]),((step (address .rdi (.first 0)) s).rip,_,[])] = _
  rw [show step (address .rdi (.first 0)) s = _ from lea_reg s .rdi .rbx 0 3 live]

private theorem double_public {base : Val} {a b : Invocation base} (same : SamePublic a.cpu b.cpu)
    {s t u v : Cpu} {es fs : List Event}
    (beforeA : AtWrapper a s 1248) (beforeB : AtWrapper b t 1248)
    (one : DoubleHandoff a s u es) (two : DoubleHandoff b t v fs) : es = fs := by
  obtain ⟨x,e,hx,tx,rfl⟩ := one.child
  obtain ⟨y,f,hy,ty,rfl⟩ := two.child
  have pc := beforeA.ready.pc.trans beforeB.ready.pc.symm
  have lhs := double_arguments s beforeA.ready.live
  have rhs := double_arguments t beforeB.ready.live
  have sp := beforeA.ready.pointers.workspace.trans ((congrArg Layout.work same.layout).trans beforeB.ready.pointers.workspace.symm)
  have atCall : (doubleReady s).rip = (doubleReady t).rip :=
    lhs.2.2.2.2.1.trans ((congrArg (·+7#64) pc).trans rhs.2.2.2.2.1.symm)
  have stack : (doubleReady s).regs.get .rsp = (doubleReady t).regs.get .rsp :=
    lhs.2.2.1.trans (sp.trans rhs.2.2.1.symm)
  have applies : BlsG2Double.X86_64.SamePublic x.cpu y.cpu := by
    rw [hx,hy]
    have la := one.entered
    have lb := two.entered
    exact ⟨la.pc.trans lb.pc.symm,
      la.stack.trans ((congrArg (·-8#64) (congrArg Layout.work same.layout)).trans lb.stack.symm),
      la.input.trans ((congrArg Layout.first same.layout).trans lb.input.symm),
      la.output.trans ((congrArg Layout.work same.layout).trans lb.output.symm),
      la.link.trans lb.link.symm⟩
  rw [entry_observed _ beforeA.ready.live,entry_observed _ beforeB.ready.live,pc,atCall,stack,
    BlsG2Double.X86_64.transcript_public x y applies tx ty]

private theorem release_agrees (s : Cpu) : wrapperEvents release s = observations release s := by
  apply observe_agrees
  intro i h q
  have kind : i ∈ [zeroReg .rax,⟨.bin .add .q (.reg .rsp) (.imm 1064#64),7⟩,popInstruction (.r15,2),
      popInstruction (.r14,2),popInstruction (.r13,2),popInstruction (.r12,2),
      popInstruction (.rbp,1),popInstruction (.rbx,1),⟨.ret,1⟩] := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem leave_public {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : wrapperEvents release s = wrapperEvents release t := by
  let a := step (zeroReg .rax) s
  let b := step (zeroReg .rax) t
  have left : a = _ := step_xor_reg_reg (s := s) (len := 2) .d .rax .rax ls
  have right : b = _ := step_xor_reg_reg (s := t) (len := 2) .d .rax .rax lt
  have aLive : a.ms = none := by rw [left]; exact ls
  have bLive : b.ms = none := by rw [right]; exact lt
  have after : a.rip = b.rip := by rw [left,right,pc]
  have sp : a.regs.get .rsp = b.regs.get .rsp := by
    rw [left,right,Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .rsp by decide),
      Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .rsp by decide),stack]
  rw [release_agrees,release_agrees]
  change (s.rip,zeroReg .rax,[]) :: observations (returnCode 1064#64 7) a =
    (t.rip,zeroReg .rax,[]) :: observations (returnCode 1064#64 7) b
  rw [pc,caller_return_public _ _ after sp aLive bLive]

theorem call_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {u v : Cpu} {es fs : List Event} (one : CallRoute a u es) (two : CallRoute b v fs) : es = fs := by
  obtain ⟨l,s,stepsA,ds,coreA,enteredA,doubledA,scanA,fillA,_,rfl⟩ := one.phases
  obtain ⟨r,t,bs,dt,coreB,enteredB,doubledB,scanB,fillB,_,rfl⟩ := two.phases
  let p := firstScanned s
  let q := firstScanned t
  let x := preparedSelection (testedBoth s)
  let y := preparedSelection (testedBoth t)
  have startPC := doubledA.ready.ready.pc.trans doubledB.ready.ready.pc.symm
  have src := doubledA.ready.ready.pointers.first.trans ((congrArg Layout.first same.layout).trans
    doubledB.ready.ready.pointers.first.symm)
  have other := doubledA.ready.ready.pointers.second.trans ((congrArg Layout.second same.layout).trans
    doubledB.ready.ready.pointers.second.symm)
  have ls := doubledA.ready.ready.live
  have lt := doubledB.ready.ready.live
  have first := scan_public .rbx .r10 ls lt startPC src
  have pa := scan_value s .rbx .r10 ls
  have pb := scan_value t .rbx .r10 lt
  have secondPC : p.rip = q.rip := pa.2.2.1.trans ((congrArg (·+107#64) startPC).trans pb.2.2.1.symm)
  have secondPtr : p.regs.get .rbp = q.regs.get .rbp :=
    (scan_keeps s .rbx .r10 .rbp ls (by decide) (by decide) (by decide)).trans
      (other.trans (scan_keeps t .rbx .r10 .rbp lt (by decide) (by decide) (by decide)).symm)
  have second := scan_public .rbp .r11 pa.2.2.2 pb.2.2.2 secondPC secondPtr
  have inf : infinityAddress a.cpu = infinityAddress b.cpu := congrArg (fun l => l.work+288#64) same.layout
  have fillPC := scanA.ready.ready.pc.trans scanB.ready.ready.pc.symm
  have fill := fill_public scanA.ready.ready.live scanB.ready.ready.live fillPC inf fillA fillB
  obtain ⟨portsA,readyA,_,_⟩ := selector_resources a scanA.ready fillA (rfl : x = _)
  obtain ⟨portsB,readyB,_,_⟩ := selector_resources b scanB.ready fillB (rfl : y = _)
  have stack := portsA.work.trans ((congrArg Layout.work same.layout).trans portsB.work.symm)
  have ptr (r : GPR) (h : r ∈ ([.r13,.rsp,.rbx,.rbp,.r12] : List GPR)) : x.regs.get r = y.regs.get r := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact portsA.infinity.trans (inf.trans portsB.infinity.symm)
    · exact stack
    · exact portsA.first.trans ((congrArg Layout.first same.layout).trans portsB.first.symm)
    · exact portsA.second.trans ((congrArg Layout.second same.layout).trans portsB.second.symm)
    · exact portsA.output.trans ((congrArg Layout.destination same.layout).trans portsB.output.symm)
  have start := fillA.pc.trans fillB.pc.symm
  have chosen := selection_public readyA readyB start ptr 36 (by decide)
  have resultsA := selector_loop x readyA 36 (by decide)
  have resultsB := selector_loop y readyB 36 (by decide)
  have releasePC : (selectionCPU 36 x).rip = (selectionCPU 36 y).rip := by rw [resultsA.pc,resultsB.pc,start]
  have releaseStack : (selectionCPU 36 x).regs.get .rsp = (selectionCPU 36 y).regs.get .rsp :=
    (resultsA.kept .rsp (by decide) (by decide) (by decide)).trans
      (stack.trans (resultsB.kept .rsp (by decide) (by decide) (by decide)).symm)
  have returned := leave_public releasePC releaseStack resultsA.live resultsB.live
  rw [core_public same coreA coreB,double_public same enteredA enteredB doubledA doubledB,
    identityEvents,identityEvents,first,
    show selectorEvents (scanCode .rbp .r11) (firstScanned s) = selectorEvents (scanCode .rbp .r11) (firstScanned t) from second,
    fill,show selectEvents (preparedSelection (testedBoth s)) 36 = selectEvents (preparedSelection (testedBoth t)) 36 from chosen,
    show wrapperEvents release (selectionCPU 36 (preparedSelection (testedBoth s))) =
      wrapperEvents release (selectionCPU 36 (preparedSelection (testedBoth t))) from returned]

end Crypto.BlsG2Add.X86_64
