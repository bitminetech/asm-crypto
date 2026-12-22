import Proofs.BlsG1AddSelect.X86Entry
import Proofs.BlsG1Add.X86StandardProbePlan

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 20000

namespace Crypto.BlsG1AddSelect.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid)
open Crypto.BlsG1Add (x86SelectInstructions)
open Crypto.BlsG1Add.Standard.X86_64 hiding Invocation scopeAt family selector_replay SelectorPointers ProbesDone
  probe_path run_probes selector_pointers entry_path

structure SelectorPointers (l : Layout) (entry : Val) (s : Cpu) : Prop where
  first : s.regs.get .rbx = l.first
  second : s.regs.get .rbp = l.second
  output : s.regs.get .r12 = l.out
  work : s.regs.get .r13 = l.work
  stack : s.regs.get .rsp = entry - 56#64
  one : s.regs.get .r15 = 1#64

theorem SelectorPointers.after {l : Layout} {entry : Val} {s t : Cpu} {p : Probe} (known : SelectorPointers l entry s)
    (scan : ProbeFacts p s t) : SelectorPointers l entry t := by
  have keep (r : GPR) (a : r ≠ .rcx) (b : r ≠ .rdx) (c : r ≠ .rax) (d : r ≠ .r8)
      (e : r ≠ .r9) (f : r ≠ .r10) (g : r ≠ .r11) : t.regs.get r = s.regs.get r :=
    scan.stable r a b c d (by cases p <;> assumption)
  constructor
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans known.first
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans known.second
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans known.output
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans known.work
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans known.stack
  · exact (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans known.one


theorem selector_pointers {base : Val} (c : Invocation base) :
    SelectorPointers (layout c.cpu) (c.cpu.regs.get .rsp) (selectorEntered c.cpu) := by
  have f := selector_entry c.cpu c.live
  exact ⟨f.first,f.second,f.output,f.work,f.stack,f.one⟩

private theorem work_read {base : Val} (c : Invocation base) (offset : Nat) (bound : offset+8 ≤ 432) :
    ReadWord c.authority ((layout c.cpu).work+BitVec.ofNat 64 offset) := by
  intro j byte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have valid : (layout c.cpu).workHead.Valid :=
    slice_valid _ 0 432 c.resources.workspace (by change 432 ≤ 720; decide) (by decide)
  have hit := caller_region_contains_offset (layout c.cpu).workHead valid (offset+j) (by change _ < 432; omega)
  apply c.readHead
  simpa [Layout.workHead,Layout.workspace,slice] using hit

private theorem source_read {base : Val} (c : Invocation base) (second : Bool) (offset : Nat) (bound : offset+8 ≤ 144) :
    ReadWord c.authority ((layout c.cpu).input second+BitVec.ofNat 64 offset) := by
  intro j byte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact c.readInput second _ (caller_region_contains_offset _ (c.resources.inputs second) _ (by change _ < 144; omega))

private theorem probe_windows {base : Val} (c : Invocation base) {s : Cpu} (ptr : SelectorPointers (layout c.cpu) (c.cpu.regs.get .rsp) s) (p : Probe) :
    (∀ i : Fin 6, ReadWord c.authority (p.left s+BitVec.ofNat 64 (8*i.val))) ∧
    (p.compare = true → ∀ i : Fin 6, ReadWord c.authority (p.right s+BitVec.ofNat 64 (8*i.val))) := by
  have work (off : Nat) (i : Fin 6) (ok : off+8*i.val+8 ≤ 432) :
      ReadWord c.authority ((layout c.cpu).work + BitVec.ofNat 64 off+BitVec.ofNat 64 (8*i.val)) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact work_read c _ ok
  have input (second : Bool) (i : Fin 6) :
      ReadWord c.authority ((layout c.cpu).input second+96#64+BitVec.ofNat 64 (8*i.val)) := by
    rw [BitVec.add_assoc,show 96#64 = BitVec.ofNat 64 96 from rfl,← BitVec.ofNat_add]
    exact source_read c second _ (by have := i.isLt; omega)
  cases p
  · constructor
    · intro i
      simpa only [Probe.left,Probe.ptr,Probe.offsets,ptr.work] using work 192 i (by have := i.isLt; omega)
    · intro _ i
      simpa only [Probe.right,Probe.ptr,Probe.offsets,ptr.work] using work 240 i (by have := i.isLt; omega)
  · constructor
    · intro i
      simpa only [Probe.left,Probe.ptr,Probe.offsets,ptr.work] using work 96 i (by have := i.isLt; omega)
    · intro _ i
      simpa only [Probe.right,Probe.ptr,Probe.offsets,ptr.work] using work 144 i (by have := i.isLt; omega)
  · exact ⟨fun i => by simpa only [Probe.left,Probe.ptr,Probe.offsets,ptr.second,Layout.input,if_true] using input true i,
      fun h => by cases h⟩
  · exact ⟨fun i => by simpa only [Probe.left,Probe.ptr,Probe.offsets,ptr.first,Layout.input,if_false,Bool.false_eq_true] using input false i,
      fun h => by cases h⟩

theorem probe_path {base : Val} (c : Invocation base) {s : Cpu} (p : Probe) (live : s.ms = none)
    (ptr : SelectorPointers (layout c.cpu) (c.cpu.regs.get .rsp) s) (mapped : loaded x86SelectInstructions base s)
    (pc : s.rip = base+BitVec.ofNat 64 p.offset) :
    LinkedReplay (family base) c.authority s (wrapperEvents p.body s) (execute p.body s) := by
  obtain ⟨left,right⟩ := probe_windows c ptr p
  obtain ⟨events,run,_,rfl⟩ := selector_replay (probe_sites p) pc mapped
    c.codeRights (probe_data p c.authority s live left right) (probe_effect p s live ptr.one).live
  exact run

structure ProbesDone (l : Layout) (entry : Val) (s t : Cpu) : Prop where
  pointers : SelectorPointers l entry t
  memory : t.mem = s.mem
  pc : t.rip = s.rip+381#64
  flags : ∀ p : Probe, t.regs.get p.flag = if p.answer s then 1 else 0
  live : t.ms = none

theorem run_probes {base : Val} (c : Invocation base) {s : Cpu} (ptr : SelectorPointers (layout c.cpu) (c.cpu.regs.get .rsp) s)
    (live : s.ms = none) (mapped : loaded x86SelectInstructions base s) (pc : s.rip = base+36#64) :
    LinkedReplay (family base) c.authority s (probesTrace s) (probes s) ∧
      ProbesDone (layout c.cpu) (c.cpu.regs.get .rsp) s (probes s) := by
  have ss : ProbeFacts .sameS s (probeS s) := probe_effect _ _ live ptr.one
  have ptrS := ptr.after ss
  have ppS : (probeS s).rip = base+167#64 := by rw [ss.pc,pc,BitVec.add_assoc]; rfl
  have su : ProbeFacts .sameU (probeS s) (probeU s) := probe_effect _ _ ss.live ptrS.one
  have ptrU := ptrS.after su
  have ppU : (probeU s).rip = base+295#64 := by rw [su.pc,ppS,BitVec.add_assoc]; rfl
  have sq : ProbeFacts .secondZero (probeU s) (probeQ s) := probe_effect _ _ su.live ptrU.one
  have ptrQ := ptrU.after sq
  have ppQ : (probeQ s).rip = base+356#64 := by rw [sq.pc,ppU,BitVec.add_assoc]; rfl
  have sp : ProbeFacts .firstZero (probeQ s) (probes s) := probe_effect _ _ sq.live ptrQ.one
  have runS := probe_path c .sameS live ptr mapped pc
  have runU := probe_path c .sameU ss.live ptrS (runS.keeps_code c.codeRights mapped) ppS
  have runQ := probe_path c .secondZero su.live ptrU ((runS.append runU).keeps_code c.codeRights mapped) ppU
  have runP := probe_path c .firstZero sq.live ptrQ (((runS.append runU).append runQ).keeps_code c.codeRights mapped) ppQ
  refine ⟨((runS.append runU).append runQ).append runP,
    ⟨ptrQ.after sp,sp.memory.trans (sq.memory.trans (su.memory.trans ss.memory)),?_,?_,sp.live⟩⟩
  · rw [sp.pc,sq.pc,su.pc,ss.pc]
    simp only [BitVec.add_assoc]
    rfl
  · intro p
    cases p
    · rw [sp.stable _ (by decide) (by decide) (by decide) (by decide) (by decide),
        sq.stable _ (by decide) (by decide) (by decide) (by decide) (by decide),
        su.stable _ (by decide) (by decide) (by decide) (by decide) (by decide),ss.flag]
    · rw [sp.stable _ (by decide) (by decide) (by decide) (by decide) (by decide),
        sq.stable _ (by decide) (by decide) (by decide) (by decide) (by decide),su.flag]
      simp [Probe.answer,Probe.left,Probe.right,Probe.ptr,ptrS.work,ptr.work,ss.memory]
    · rw [sp.stable _ (by decide) (by decide) (by decide) (by decide) (by decide),sq.flag]
      simp [Probe.answer,Probe.compare,Probe.left,Probe.ptr,ptrU.second,ptr.second,su.memory,ss.memory]
    · rw [sp.flag]
      simp [Probe.answer,Probe.compare,Probe.left,Probe.ptr,ptrQ.first,ptr.first,sq.memory,su.memory,ss.memory]

end Crypto.BlsG1AddSelect.X86_64
