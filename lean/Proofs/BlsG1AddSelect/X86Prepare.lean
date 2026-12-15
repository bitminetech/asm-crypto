import Proofs.BlsG1AddSelect.X86Fill
import Proofs.BlsG1Add.X86StandardSelectorDone

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG1AddSelect.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp12Conjugate (slice slice_inside)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add (x86SelectInstructions)
open Crypto.BlsG1Add.Standard.X86_64 hiding Invocation scopeAt family selector_replay materialize_path
  Materialized selector_pointers SelectorPointers ProbesDone run_probes entry_path selection_rights loop_path Ready

private theorem candidate_in_head {base : Val} (c : Invocation base) (offset : Nat) (fits : offset+144 ≤ 432)
    (p : Val) (hit : (pointRegion ((layout c.cpu).work+BitVec.ofNat 64 offset)).Contains p) :
    (layout c.cpu).workHead.Contains p := by
  have valid : (layout c.cpu).workHead.Valid :=
    Crypto.BlsFp12Conjugate.slice_valid _ 0 432 c.resources.workspace
      (by change 432 ≤ 720; decide) (by decide)
  apply slice_inside _ offset 144 valid fits (by decide)
  simpa [Layout.workHead,Layout.workspace,slice,pointRegion] using hit

theorem selection_rights {base : Val} (c : Invocation base) {s : Cpu} (ptr : SelectorPointers (layout c.cpu) (c.cpu.regs.get .rsp) s) :
    SelectionRights s c.authority := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k
    change (pointRegion (k.address s)).Valid
    cases k <;> simp only [Candidate.address,ptr.first,ptr.second,ptr.work]
    · exact c.resources.inputs false
    · exact c.resources.inputs true
    · exact copy_point_valid c.resources 576 (by decide)
    · exact copy_point_valid c.resources 288 (by decide)
    · exact infinity_valid c.resources
  · exact ptr.output.symm ▸ copy_point_valid c.resources 576 (by decide)
  · intro k
    change s.regs.get .r12 = k.address s ∨ (pointRegion (s.regs.get .r12)).Disjoint (pointRegion (k.address s))
    cases k <;> simp only [Candidate.address,ptr.first,ptr.second,ptr.work,ptr.output]
    · exact .inr (fun p h => c.resources.workInput false p ⟨c.resources.out_inside p h.1,h.2⟩)
    · exact .inr (fun p h => c.resources.workInput true p ⟨c.resources.out_inside p h.1,h.2⟩)
    · exact .inl rfl
    · exact .inr (c.resources.out_after 288 (by decide))
    · exact .inr (by simpa using c.resources.out_after 0 (by decide))
  · intro k p
    change (pointRegion (k.address s)).Contains p → _
    cases k <;> simp only [Candidate.address,ptr.first,ptr.second,ptr.work]
    · exact c.readInput false p
    · exact c.readInput true p
    · exact c.readEnd p
    · exact fun hit => c.readHead p (candidate_in_head c 288 (by decide) p hit)
    · exact fun hit => c.readHead p (candidate_in_head c 0 (by decide) p (by simpa using hit))
  · rw [ptr.output]
    exact c.writeOut

theorem loop_path {base : Val} {s : Cpu} {a : Authority} {fi si u v : Bool}
    (mapped : loaded x86SelectInstructions base s) (code : Crypto.X86_64.Linked.CodeAuthority x86SelectInstructions (base) a)
    (pc : s.rip = base+551#64)
    (rights : SelectionRights s a) (live : s.ms = none) (cursor : s.regs.get .rdi = 0#64)
    (count : s.regs.get .r14 = 18#64) (flags : FlagsFor s fi si u v)
    (n : Nat) (bound : n ≤ 18) : LinkedReplay (family base) a s (loopTrace s n) (selectLoop s n) := by
  have valid : canonical s.rip = true := by
    rw [pc]
    exact (code.code 551 (by decide +kernel)).1
  induction n with
  | zero => exact .nil _
  | succ k ih =>
    have head := ih (by omega)
    have old := selection_facts s rights valid live cursor count flags k (by omega)
    have now := selection_facts s rights valid live cursor count flags (k+1) bound
    have entry : (selectLoop s k).rip = (base)+BitVec.ofNat 64 551 := by
      rw [old.pc,if_neg (by omega : k ≠ 18)]; exact pc
    have loaded := head.keeps_code code mapped
    obtain ⟨events,walk,_,rfl⟩ := selector_replay selector_loop_fragment entry loaded code
      (iteration_grants _ _ old.live (loop_word_grants rights old (by omega))) now.live
    exact head.append walk


structure Ready {base : Val} (c : Invocation base) (t : Cpu) : Prop where
  ptr : SelectorPointers (layout c.cpu) (c.cpu.regs.get .rsp) t
  start : SelectorPointers (layout c.cpu) (c.cpu.regs.get .rsp) (selectorEntered c.cpu)
  state : Materialized c (probes (selectorEntered c.cpu)) t
  probes : ProbesDone (layout c.cpu) (c.cpu.regs.get .rsp) (selectorEntered c.cpu) (probes (selectorEntered c.cpu))
  flags : FlagsFor t (Probe.firstZero.answer (selectorEntered c.cpu)) (Probe.secondZero.answer (selectorEntered c.cpu))
    (Probe.sameU.answer (selectorEntered c.cpu)) (Probe.sameS.answer (selectorEntered c.cpu))
  frame : ∀ p, ¬(pointRegion (layout c.cpu).work).Contains p → ¬(selectorSaved c.cpu).Contains p →
    t.mem.read p = c.cpu.mem.read p

def beforeReturnTrace (s : Cpu) :=
  wrapperEvents selectorEnter s ++ probesTrace (selectorEntered s) ++
    wrapperEvents materialize (probes (selectorEntered s)) ++ loopTrace (readyLoop s) 18

structure BeforeReturn {base : Val} (c : Invocation base) : Prop where
  ready : Ready c (readyLoop c.cpu)
  result : LoopFacts (readyLoop c.cpu) (selectedState c.cpu) 18
    (Probe.firstZero.answer (selectorEntered c.cpu)) (Probe.secondZero.answer (selectorEntered c.cpu))
    (Probe.sameU.answer (selectorEntered c.cpu)) (Probe.sameS.answer (selectorEntered c.cpu))
  pc : (selectedState c.cpu).rip = base+623#64
  stack : (selectedState c.cpu).regs.get .rsp = c.cpu.regs.get .rsp-56#64

theorem prepare {base : Val} (c : Invocation base) :
    LinkedReplay (family base) c.authority c.cpu (beforeReturnTrace c.cpu) (selectedState c.cpu) ∧ BeforeReturn c := by
  let s := c.cpu
  let start := selectorEntered s
  let examined := probes start
  let t := readyLoop s
  have entered := entry_path c
  have first := selector_entry s c.live
  have pointers := selector_pointers c
  have pc : start.rip = base+36#64 := by rw [first.pc,c.pc]
  obtain ⟨probed,probesDone⟩ := run_probes c pointers first.live (entered.keeps_code c.codeRights c.image) pc
  have afterProbes := entered.append probed
  have atFill : examined.rip = base+417#64 := by
    rw [probesDone.pc,pc,BitVec.add_assoc]
    rfl
  obtain ⟨filled,fill⟩ := materialize_path c (afterProbes.keeps_code c.codeRights c.image)
    atFill probesDone.live probesDone.pointers.work
  change Materialized c examined t at fill
  have prep := afterProbes.append filled
  have keep (r : GPR) (a : r ≠ .rcx) (b : r ≠ .rax) (d : r ≠ .rdi) (e : r ≠ .r14) :
      t.regs.get r = examined.regs.get r := fill.stable r a b d e
  have readyPtrs : SelectorPointers (layout c.cpu) (c.cpu.regs.get .rsp) t := by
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
    exact entry_outside c p saved
  have rights := selection_rights c readyPtrs
  have loc : canonical t.rip = true := by rw [fill.pc]; exact c.codeRights.code 551 (by decide +kernel) |>.1
  have loop := loop_path (prep.keeps_code c.codeRights c.image) c.codeRights fill.pc
    rights fill.live fill.index fill.count all 18 (by decide)
  have work := prep.append loop
  have endLoop := selection_facts t rights loc fill.live fill.index fill.count all 18 (by decide)
  have stop : (selectedState s).rip = base+623#64 := by
    change (selectLoop t 18).rip = _
    rw [endLoop.pc,if_pos rfl,fill.pc,BitVec.add_assoc]
    rfl

  exact ⟨work,⟨⟨readyPtrs,pointers,fill,probesDone,all,frame⟩,endLoop,stop,endLoop.stack.trans readyPtrs.stack⟩⟩

end Crypto.BlsG1AddSelect.X86_64
