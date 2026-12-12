import Proofs.BlsKeyValidatePoint.X86Finite

set_option maxRecDepth 24000
set_option maxHeartbeats 450000

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Uncompress.X86_64 (callerEncoded callerOutput)
open Crypto.BlsG1InSubgroup.X86_64 (boolWord read_point_frame)
open Crypto.BlsG1Double (readPoint decode)
open Crypto.BlsFp12Conjugate (slice_valid slices_disjoint)

structure PredicateDone (adx : Bool) (base : Val) (rights : Authority) (s t : Cpu)
    (point : BlsG1Neg.Point) (events : List Event) : Prop where
  run : LinkedReplay (family adx base) rights s events t
  pc : t.rip = base + (if (decode point).inSubgroup then 131#64 else 414#64)
  stack : t.regs.get .rsp = s.regs.get .rsp - 216#64
  dst : t.regs.get .rbp = s.regs.get .rsi
  live : t.ms = none
  slots : KeptSlots s t
  output : ∀ p, (callerOutput s).Contains p → t.mem.read p = s.mem.read p
  point : readPoint (byteView t.mem) (pointSlot s).base = point

private theorem point_after_subgroup_entry {adx base rights initial prior child}
    (res : WrapperResources adx base rights initial)
    (entry : SubgroupEntered base initial prior child) {point : BlsG1Neg.Point}
    (stored : readPoint (byteView prior.mem) (pointSlot initial).base = point) :
    readPoint (byteView child.mem) (child.regs.get .rdi) = point := by
  rw [entry.point, ← stored]
  have valid : (pointSlot initial).Valid := by
    rw [point_slice]
    exact slice_valid _ _ _ res.extent (by change _ ≤ 2512; decide) (by decide)
  apply read_point_frame valid
  intro p hit
  change (pointSlot initial).Contains p at hit
  apply byteView_cells
  rw [entry.memory]
  apply childLink_frame res
  intro link
  exact slices_disjoint _ 2280 8 2288 144 res.extent (by decide)
    (by change _ ≤ 2512; decide) (by decide) (by decide) p ⟨link, point_slice initial ▸ hit⟩

private theorem finish_predicate {adx base rights initial prior child w priorEvents enterEvents subEs point}
    (res : Resources adx base rights initial) (parsed : Checked adx base rights initial prior point priorEvents)
    (entry : SubgroupEntered base initial prior child)
    (call : LinkedReplay (family adx base) rights prior enterEvents child)
    (spec : BlsG1Uncompress.reference (callerEncoded initial) = some point)
    (stored : readPoint (byteView child.mem) (child.regs.get .rdi) = point)
    (ret : SubgroupReturn (subgroup_caller res.wrapper res.subgroup res.parser.aligned (parsed.run.append call)
      entry spec stored res.literals) w subEs) :
    PredicateDone adx base rights initial (execute [predicateTest,predicateBranch] w) point
      (((priorEvents ++ enterEvents) ++ subEs) ++ predicateEvents (base + 116#64) (initial.regs.get .rsp - 216#64)) := by
  obtain ⟨pc, stack, dst, word, live, observed⟩ := subgroup_wrapper_values
    res.wrapper res.subgroup res.parser.aligned (parsed.run.append call) entry spec stored res.literals ret
  have trace := (parsed.run.append call).append ret.run
  obtain ⟨routing, effect⟩ := predicate_path pc
    (trace.keeps_code ⟨res.wrapper.code.code, res.wrapper.code.separate⟩ res.wrapper.loaded)
    res.wrapper.code live res.wrapper.reject (read_flag_grant res.wrapper stack)
  rw [pc, stack] at routing
  have slots := subgroup_leave_saved res.wrapper entry parsed.slots ret.frame
  refine ⟨trace.append routing, ?_, ?_, ?_, effect.live, slots.relay ?_, ?_, ?_⟩
  · rw [effect.pc, pc, word]
    cases (decode point).inSubgroup <;> simp [boolWord, BitVec.add_assoc]
  · rw [effect.registers]; exact stack
  · rw [effect.registers, dst]; exact parsed.dst
  · intro p _
    rw [effect.memory]
  · intro p hit
    rw [effect.memory]
    exact (subgroup_leave_output res.wrapper res.output entry ret.frame p hit).trans (parsed.output p hit)
  · rw [effect.memory]
    exact observed

theorem pair_predicate {adx base ra rb a b es x y point}
    (left : Resources adx base ra a) (right : Resources adx base rb b) (same : SamePublic a b)
    (pa : Checked adx base ra a x point es) (pb : Checked adx base rb b y point es)
    (refA : BlsG1Uncompress.reference (callerEncoded a) = some point) (finitePoint : finite point = true) :
    ∃ more u v, PredicateDone adx base ra a u point more ∧ PredicateDone adx base rb b v point more ∧
      more.length = es.length + BlsG1InSubgroup.X86_64.instructionBound adx + 5 := by
  have refB := same.bytes ▸ refA
  have pcA := pa.pc
  have pcB := pb.pc
  simp [finitePoint] at pcA
  simp [finitePoint] at pcB
  obtain ⟨u, callA, ua⟩ := launch_subgroup left.wrapper pa.run pcA pa.live pa.stack
  obtain ⟨v, callB, vb⟩ := launch_subgroup right.wrapper pb.run pcB pb.live pb.stack
  have traceA := pa.run.append callA
  have traceB := pb.run.append callB
  have storedA := point_after_subgroup_entry left.wrapper ua pa.point
  have storedB := point_after_subgroup_entry right.wrapper vb pb.point
  let c := subgroup_caller left.wrapper left.subgroup left.parser.aligned traceA ua refA storedA left.literals
  let d := subgroup_caller right.wrapper right.subgroup right.parser.aligned traceB vb refB storedB right.literals
  have profileA : c.adx = adx := rfl
  have profileB : d.adx = adx := rfl
  have cpuA : c.invocation.cpu = u := rfl
  have cpuB : d.invocation.cpu = v := rfl
  have shared : BlsG1InSubgroup.X86_64.SamePublic c d := by
    constructor
    · exact profileA.trans profileB.symm
    · rw [cpuA, cpuB, ua.stack, vb.stack, same.stack]
    · rw [cpuA, cpuB, ua.point, vb.point]
      simp [pointSlot, same.stack]
    · rw [cpuA, cpuB, ua.flag, vb.flag]
      simp [flagSlot, same.stack]
    · rw [cpuA, cpuB, subgroup_link ua, subgroup_link vb]
  obtain ⟨subEs, ut, vt, ranU, ranV, len⟩ := subgroup_return_pair (base := base) c d shared
  have doneA := finish_predicate (w := ut) (subEs := subEs) left pa ua callA refA storedA ranU
  have doneB := finish_predicate (w := vt) (subEs := subEs) right pb vb callB refB storedB ranV
  rw [← same.stack] at doneB
  refine ⟨_,_,_,doneA,doneB,?_⟩
  simp only [List.length_append, len, profileA]
  change es.length + 3 + BlsG1InSubgroup.X86_64.instructionBound adx + 2 = _
  omega

end Crypto.BlsKeyValidatePoint.X86_64
