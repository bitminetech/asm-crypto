import Proofs.BlsG1Add.X86StandardMaterialize
import Proofs.BlsG1Add.X86StandardReturn

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6300000

namespace Crypto.BlsG1Add.Standard.X86_64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (copiedRegion slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.ARM64.Imported (caller_outside_delta)

def readyLoop (s : Cpu) := materialized (probes (selectorEntered s))
def selectedState (s : Cpu) := selectLoop (readyLoop s) 18
def selectorOut (s : Cpu) := execute selectorRelease (selectedState s)

def selectorTrace (s : Cpu) := wrapperEvents selectorEnter s ++ probesTrace (selectorEntered s) ++
  wrapperEvents materialize (probes (selectorEntered s)) ++ loopTrace (readyLoop s) 18 ++
  wrapperEvents selectorRelease (selectedState s)

private theorem work_extent {base : Val} (c : Invocation base) (off : Nat) (fits : off+144 ≤ 720) :
    (pointRegion ((layout c.cpu).work+BitVec.ofNat 64 off)).Valid :=
  slice_valid _ off 144 (layout_valid c).work fits (by decide)

private theorem work_inside_at {base : Val} (c : Invocation base) (off : Nat) (fits : off+144 ≤ 720)
    (p : Val) (hit : (pointRegion ((layout c.cpu).work+BitVec.ofNat 64 off)).Contains p) :
    (stackRegion c.cpu).Contains p :=
  work_inside c p (slice_inside _ off 144 (layout_valid c).work fits (by decide) p hit)

theorem selection_rights {base : Val} (c : Invocation base) {s : Cpu} (ptr : SelectorPointers (layout c.cpu) s) :
    SelectionRights s c.authority := by
  have apartWork (off : Nat) (fits : off+144 ≤ 576) :
      (pointRegion ((layout c.cpu).work+576#64)).Disjoint
        (pointRegion ((layout c.cpu).work+BitVec.ofNat 64 off)) := by
    intro p hit
    exact slices_disjoint (workRegion (layout c.cpu)) off 144 576 144 (layout_valid c).work fits
      (by change _ ≤ 720; decide) (by decide) (by decide) p ⟨hit.2,hit.1⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k
    change (pointRegion (k.address s)).Valid
    cases k <;> simp only [Candidate.address,ptr.first,ptr.second,ptr.work]
    · exact c.sourceValid false
    · exact c.sourceValid true
    · exact work_extent c 576 (by decide)
    · exact work_extent c 288 (by decide)
    · exact infinity_valid c
  · exact ptr.output.symm ▸ work_extent c 576 (by decide)
  · intro k
    change s.regs.get .r12 = k.address s ∨ (pointRegion (s.regs.get .r12)).Disjoint (pointRegion (k.address s))
    cases k <;> simp only [Candidate.address,ptr.first,ptr.second,ptr.work,ptr.output]
    · exact .inr (fun p h => c.stackSource false p ⟨work_inside_at c 576 (by decide) p h.1,h.2⟩)
    · exact .inr (fun p h => c.stackSource true p ⟨work_inside_at c 576 (by decide) p h.1,h.2⟩)
    · exact .inl trivial
    · exact .inr (apartWork 288 (by decide))
    · exact .inr (by simpa using apartWork 0 (by decide))
  · intro k p
    change (pointRegion (k.address s)).Contains p → _
    cases k <;> simp only [Candidate.address,ptr.first,ptr.second,ptr.work]
    · exact c.readSource false p
    · exact c.readSource true p
    · exact fun hit => c.readStack p (work_inside_at c 576 (by decide) p hit)
    · exact fun hit => c.readStack p (work_inside_at c 288 (by decide) p hit)
    · exact fun hit => c.readStack p (infinity_inside c p hit)
  · rw [ptr.output]
    exact fun p hit => c.writeStack p (work_inside_at c 576 (by decide) p hit)

structure Ready {base : Val} (c : Invocation base) (s t : Cpu) : Prop where
  ptr : SelectorPointers (layout c.cpu) t
  start : SelectorPointers (layout c.cpu) (selectorEntered s)
  state : Materialized c (probes (selectorEntered s)) t
  probes : ProbesDone (layout c.cpu) (selectorEntered s) (probes (selectorEntered s))
  flags : FlagsFor t (Probe.firstZero.answer (selectorEntered s)) (Probe.secondZero.answer (selectorEntered s))
    (Probe.sameU.answer (selectorEntered s)) (Probe.sameS.answer (selectorEntered s))
  frame : ∀ p, ¬(pointRegion (layout c.cpu).work).Contains p → ¬(selectorSaved s).Contains p → t.mem.read p = s.mem.read p

structure SelectorResult {base : Val} (c : Invocation base) (s t : Cpu) : Prop where
  memory : byteView t.mem = selectionMemory (readyLoop s)
    (choice (Probe.firstZero.answer (selectorEntered s)) (Probe.secondZero.answer (selectorEntered s))
      (Probe.sameU.answer (selectorEntered s)) (Probe.sameS.answer (selectorEntered s))) 18
  stack : t.regs.get .rsp = (layout c.cpu).work
  pc : t.rip = resume base 806
  output : t.regs.get .r12 = (layout c.cpu).destination
  status : t.regs.get .rax = 0#64
  live : t.ms = none
  frame : ∀ p, ¬(pointRegion ((layout c.cpu).work+576#64)).Contains p →
    ¬(pointRegion (layout c.cpu).work).Contains p → ¬(selectorSaved s).Contains p → t.mem.read p = s.mem.read p

attribute [local irreducible] execute selectorEntered probes materialized selectLoop

theorem run_selector {base : Val} (c : Invocation base) {s : Cpu} (front : Front c s) :
    LinkedReplay (family base) c.authority s (selectorTrace s) (selectorOut s) ∧
      Ready c s (readyLoop s) ∧ SelectorResult c s (selectorOut s) := by
  let start := selectorEntered s
  let examined := probes start
  let t := readyLoop s
  obtain ⟨_,entered,_,rfl⟩ := entry_path c front.ready
  have first := selector_entry s front.ready.live
  have pointers := selector_pointers c front.ready
  have pc : start.rip = Image.selector.address base+36#64 := by rw [first.pc,front.ready.pc]
  obtain ⟨probed,probesDone⟩ := run_probes c pointers first.live (front.ready.placed.after entered c.codeRights) pc
  have afterProbes := entered.append probed
  have atFill : examined.rip = Image.selector.address base+417#64 := by
    rw [probesDone.pc,pc,BitVec.add_assoc]
    rfl
  obtain ⟨filled,fill⟩ := materialize_path c (front.ready.placed.after afterProbes c.codeRights)
    atFill probesDone.live probesDone.pointers.work
  change Materialized c examined t at fill
  have prep := afterProbes.append filled
  have keep (r : GPR) (a : r ≠ .rcx) (b : r ≠ .rax) (d : r ≠ .rdi) (e : r ≠ .r14) :
      t.regs.get r = examined.regs.get r := fill.stable r a b d e
  have readyPtrs : SelectorPointers (layout c.cpu) t := by
    constructor
    · exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans probesDone.pointers.first
    · exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans probesDone.pointers.second
    · exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans probesDone.pointers.output
    · exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans probesDone.pointers.work
    · exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans probesDone.pointers.stack
    · exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans probesDone.pointers.one
  have flag (p : Probe) : (t.regs.get p.flag != 0#64) = p.answer start := by
    rw [keep p.flag (by cases p <;> decide) (by cases p <;> decide) (by cases p <;> decide) (by cases p <;> decide),
      probesDone.flags p]
    cases p.answer start <;> decide
  have all : FlagsFor t (Probe.firstZero.answer start) (Probe.secondZero.answer start)
      (Probe.sameU.answer start) (Probe.sameS.answer start) := ⟨flag .firstZero,flag .secondZero,flag .sameU,flag .sameS⟩
  have frame (p : Val) (outside : ¬(pointRegion (layout c.cpu).work).Contains p) (saved : ¬(selectorSaved s).Contains p) :
      t.mem.read p = s.mem.read p := by
    rw [fill.frame p outside,probesDone.memory]
    exact selector_entry_outside c front.ready p saved
  have rights := selection_rights c readyPtrs
  have loc : canonical t.rip = true := by rw [fill.pc]; exact (c.codeRights .selector).code 551 (by decide +kernel) |>.1
  have loop := loop_path (front.ready.placed.after prep c.codeRights) (c.codeRights .selector) fill.pc
    rights fill.live fill.index fill.count all 18 (by decide)
  have work := prep.append loop
  have endLoop := selection_facts t rights loc fill.live fill.index fill.count all 18 (by decide)
  have stop : (selectedState s).rip = Image.selector.address base+623#64 := by
    change (selectLoop t 18).rip = _
    rw [endLoop.pc,if_pos rfl,fill.pc,BitVec.add_assoc]
    rfl
  have endFrame (p : Val) (output : ¬(pointRegion ((layout c.cpu).work+576#64)).Contains p)
      (middle : ¬(pointRegion (layout c.cpu).work).Contains p) (saved : ¬(selectorSaved s).Contains p) :
      (selectedState s).mem.read p = s.mem.read p := by
    change (selectLoop t 18).mem.read p = _
    rw [← byteView_read, endLoop.memory, selectionMemory,readyPtrs.output]
    have cells := writeWords_outside (byteView t.mem) ((layout c.cpu).work+576#64)
      (fun i => (byteView t.mem).read64 ((choice (Probe.firstZero.answer start) (Probe.secondZero.answer start)
        (Probe.sameU.answer start) (Probe.sameS.answer start)).address t+BitVec.ofNat 64 (8*i))) 18 p
      (caller_outside_delta _ (work_extent c 576 (by decide)) p output)
    exact (read8_of_cell p cells).trans ((byteView_read t.mem p).trans (frame p middle saved))
  have back : (selectedState s).mem.readSize .q (callSlot c.cpu).base = resume base 806 := by
    rw [← front.ready.link,front.ready.stack,← call_base]
    apply Crypto.BlsFp12CyclotomicPow.X86_64.read64_agree
    intro i
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ (call_slot_valid c) i.val i.isLt
    have spill := call_slot_inside c _ hit
    apply endFrame
    · exact fun d => (layout_valid c).spillWork _ ⟨spill,
        slice_inside _ 576 144 (layout_valid c).work (by change _ ≤ 720; decide) (by decide) _ d⟩
    · intro w
      exact (layout_valid c).spillWork _ ⟨spill,
        slice_inside _ 0 144 (layout_valid c).work (by change 144 ≤ 720; decide) (by decide) _ (infinity_slice _ ▸ w)⟩
    · intro saved
      have callSlice : callSlot c.cpu = slice (layout c.cpu).spill 56 8 := by
        rw [spill_slice]
        simp [callSlot,slice,BitVec.add_assoc]
      rw [selector_saved_slice c front.ready] at saved
      have sameHit : (slice (layout c.cpu).spill 56 8).Contains ((callSlot c.cpu).base+BitVec.ofNat 64 i.val) :=
        callSlice ▸ hit
      exact slices_disjoint _ 8 48 56 8 (spill_valid c)
        (by decide) (by change 64 ≤ 64; decide) (by decide) (by decide) _ ⟨saved,sameHit⟩

  have saved (p : Val) (hit : (selectorSaved s).Contains p) :
      (selectedState s).mem.read p = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).read p := by
    have outsideWork (off : Nat) (fit : off+144 ≤ 720) :
        ¬(pointRegion ((layout c.cpu).work+BitVec.ofNat 64 off)).Contains p :=
      fun works => (layout_valid c).spillWork p ⟨selector_saved_inside c front.ready p hit,
        slice_inside _ off 144 (layout_valid c).work fit (by decide) p works⟩
    change (selectLoop t 18).mem.read p = _
    rw [← byteView_read,endLoop.memory,selectionMemory,readyPtrs.output]
    have cells := writeWords_outside (byteView t.mem) ((layout c.cpu).work+576#64)
      (fun i => (byteView t.mem).read64 ((choice (Probe.firstZero.answer start) (Probe.secondZero.answer start)
        (Probe.sameU.answer start) (Probe.sameS.answer start)).address t+BitVec.ofNat 64 (8*i))) 18 p
      (caller_outside_delta _ (work_extent c 576 (by decide)) p (outsideWork 576 (by decide)))
    rw [read8_of_cell p cells,byteView_read,fill.frame p (by simpa using outsideWork 0 (by decide)),
      probesDone.memory,first.memory]
  have sp : (selectedState s).regs.get .rsp = (layout c.cpu).work-64#64 := endLoop.stack.trans readyPtrs.stack
  obtain ⟨_,exit,done,rfl⟩ := selector_release c front.ready (front.ready.placed.after work c.codeRights)
    stop sp endLoop.live back saved
  have final : SelectorExit c (selectedState s) (selectorOut s) := done
  exact ⟨work.append exit,⟨readyPtrs,pointers,fill,probesDone,all,frame⟩,
    ⟨by rw [final.memory]; exact endLoop.memory,done.stack,done.pc,done.output,done.status,done.live,
      fun p d w r => by rw [final.memory]; exact endFrame p d w r⟩⟩

end Crypto.BlsG1Add.Standard.X86_64
