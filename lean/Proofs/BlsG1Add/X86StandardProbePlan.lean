import Proofs.BlsG1Add.X86StandardSelectorEntry
import Proofs.BlsG1Add.X86StandardPredicates

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5600000

namespace Crypto.BlsG1Add.Standard.X86_64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Double (pointRegion)

structure SelectorPointers (l : Layout) (s : Cpu) : Prop where
  first : s.regs.get .rbx = l.first
  second : s.regs.get .rbp = l.second
  output : s.regs.get .r12 = l.work+576#64
  work : s.regs.get .r13 = l.work
  stack : s.regs.get .rsp = l.work - 64#64
  one : s.regs.get .r15 = 1#64

theorem SelectorPointers.after {l : Layout} {s t : Cpu} {p : Probe} (known : SelectorPointers l s)
    (scan : ProbeFacts p s t) : SelectorPointers l t := by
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

theorem selector_pointers {base : Val} (c : Invocation base) {s : Cpu} (front : SelectArrival c s) :
    SelectorPointers (layout c.cpu) (selectorEntered s) := by
  have facts := selector_entry s front.live
  exact ⟨facts.first.trans front.first,facts.second.trans front.second,
    facts.output.trans (congrArg (·+576#64) front.work),facts.work.trans front.work,
    by rw [facts.stack,front.stack,BitVec.sub_sub]; rfl,facts.one⟩

private theorem work_read {base : Val} (c : Invocation base) (offset : Nat) (bound : offset+8 ≤ 720) :
    ReadWord c.authority ((layout c.cpu).work+BitVec.ofNat 64 offset) := by
  intro j byte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  apply c.readStack _ (work_inside c _ _)
  exact caller_region_contains_offset (workRegion (layout c.cpu)) (layout_valid c).work _ (by change _ < 720; omega)

private theorem source_read {base : Val} (c : Invocation base) (second : Bool) (offset : Nat) (bound : offset+8 ≤ 144) :
    ReadWord c.authority (source (layout c.cpu) second+BitVec.ofNat 64 offset) := by
  intro j byte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact c.readSource second _ (caller_region_contains_offset _ (c.sourceValid second) _ (by change _ < 144; omega))

private theorem probe_windows {base : Val} (c : Invocation base) {s : Cpu} (ptr : SelectorPointers (layout c.cpu) s) (p : Probe) :
    (∀ i : Fin 6, ReadWord c.authority (p.left s+BitVec.ofNat 64 (8*i.val))) ∧
    (p.compare = true → ∀ i : Fin 6, ReadWord c.authority (p.right s+BitVec.ofNat 64 (8*i.val))) := by
  have work (off : Nat) (i : Fin 6) (ok : off+8*i.val+8 ≤ 720) :
      ReadWord c.authority ((layout c.cpu).work + BitVec.ofNat 64 off+BitVec.ofNat 64 (8*i.val)) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact work_read c _ ok
  have input (second : Bool) (i : Fin 6) :
      ReadWord c.authority (source (layout c.cpu) second+96#64+BitVec.ofNat 64 (8*i.val)) := by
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
  · exact ⟨fun i => by simpa only [Probe.left,Probe.ptr,Probe.offsets,ptr.second,source,if_true] using input true i,
      fun h => by cases h⟩
  · exact ⟨fun i => by simpa only [Probe.left,Probe.ptr,Probe.offsets,ptr.first,source,if_false,Bool.false_eq_true] using input false i,
      fun h => by cases h⟩

theorem probe_path {base : Val} (c : Invocation base) {s : Cpu} (p : Probe) (live : s.ms = none)
    (ptr : SelectorPointers (layout c.cpu) s) (placed : Placed base s)
    (pc : s.rip = Image.selector.address base+BitVec.ofNat 64 p.offset) :
    LinkedReplay (family base) c.authority s (wrapperEvents p.body s) (execute p.body s) := by
  obtain ⟨left,right⟩ := probe_windows c ptr p
  obtain ⟨events,run,_,rfl⟩ := selector_replay (probe_sites p) pc (placed.images .selector)
    (c.codeRights .selector) (probe_data p c.authority s live left right) (probe_effect p s live ptr.one).live
  exact run

def probeS (s : Cpu) := execute (Probe.body .sameS) s
def probeU (s : Cpu) := execute (Probe.body .sameU) (probeS s)
def probeQ (s : Cpu) := execute (Probe.body .secondZero) (probeU s)
def probes (s : Cpu) := execute (Probe.body .firstZero) (probeQ s)

def probesTrace (s : Cpu) := wrapperEvents (Probe.body .sameS) s ++
  wrapperEvents (Probe.body .sameU) (probeS s) ++ wrapperEvents (Probe.body .secondZero) (probeU s) ++
  wrapperEvents (Probe.body .firstZero) (probeQ s)

structure ProbesDone (l : Layout) (s t : Cpu) : Prop where
  pointers : SelectorPointers l t
  memory : t.mem = s.mem
  pc : t.rip = s.rip+381#64
  flags : ∀ p : Probe, t.regs.get p.flag = if p.answer s then 1 else 0
  live : t.ms = none

theorem run_probes {base : Val} (c : Invocation base) {s : Cpu} (ptr : SelectorPointers (layout c.cpu) s)
    (live : s.ms = none) (placed : Placed base s) (pc : s.rip = Image.selector.address base+36#64) :
    LinkedReplay (family base) c.authority s (probesTrace s) (probes s) ∧
      ProbesDone (layout c.cpu) s (probes s) := by
  have ss : ProbeFacts .sameS s (probeS s) := probe_effect _ _ live ptr.one
  have ptrS := ptr.after ss
  have ppS : (probeS s).rip = Image.selector.address base+167#64 := by rw [ss.pc,pc,BitVec.add_assoc]; rfl
  have su : ProbeFacts .sameU (probeS s) (probeU s) := probe_effect _ _ ss.live ptrS.one
  have ptrU := ptrS.after su
  have ppU : (probeU s).rip = Image.selector.address base+295#64 := by rw [su.pc,ppS,BitVec.add_assoc]; rfl
  have sq : ProbeFacts .secondZero (probeU s) (probeQ s) := probe_effect _ _ su.live ptrU.one
  have ptrQ := ptrU.after sq
  have ppQ : (probeQ s).rip = Image.selector.address base+356#64 := by rw [sq.pc,ppU,BitVec.add_assoc]; rfl
  have sp : ProbeFacts .firstZero (probeQ s) (probes s) := probe_effect _ _ sq.live ptrQ.one
  have runS := probe_path c .sameS live ptr placed pc
  have runU := probe_path c .sameU ss.live ptrS (placed.after runS c.codeRights) ppS
  have runQ := probe_path c .secondZero su.live ptrU (placed.after (runS.append runU) c.codeRights) ppU
  have runP := probe_path c .firstZero sq.live ptrQ (placed.after ((runS.append runU).append runQ) c.codeRights) ppQ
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

end Crypto.BlsG1Add.Standard.X86_64
