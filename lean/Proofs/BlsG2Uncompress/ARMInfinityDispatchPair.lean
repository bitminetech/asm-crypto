import Proofs.BlsG2Uncompress.ARMInfinityPath
import Proofs.BlsG2Uncompress.ARMRejectHeader

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)

private theorem same_wire_tail {a b : State} (same : SamePublic a b) :
    tailValue a.mem (input a).base = 0#64 ↔ tailValue b.mem (input b).base = 0#64 := by
  have bytes : readMemoryBytes a.mem (input a).base = readMemoryBytes b.mem (input b).base := by
    exact same.encoding
  exact (tail_value_eq a.mem (input a).base).trans
    ((congrArg (fun v => EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes v) 1 = true) bytes).to_iff.trans
      (tail_value_eq b.mem (input b).base).symm)

theorem same_valid_infinity {a b : State} (same : SamePublic a b) : validInfinity a ↔ validInfinity b :=
  and_congr (by rw [same_wire_header same]) (same_wire_tail same)

private theorem infinity_entry_length (base : Address) (s : State)
    (compressed : (wireHeader s).getLsbD 7 = true) : (infinityEntryEvents base s).length = 13 := by
  rw [infinityEntryEvents, List.length_append, head_events_length, headerBranchEvents, if_pos compressed]
  rfl

private theorem infinity_route_length (base : Address) (s : State) : (infinityRouteEvents base s).length ≤ 31 := by
  by_cases canonical : wireHeader s = 192#8
  · rw [infinityRouteEvents, if_pos canonical, List.length_append, List.length_append, scan_events_length]
    change 2 + 28 + 1 ≤ 31
    decide +kernel
  · rw [infinityRouteEvents, if_neg canonical]
    change 2 ≤ 31
    decide +kernel

theorem infinity_dispatch_bound (base : Address) (s : State)
    (compressed : (wireHeader s).getLsbD 7 = true) :
    (infinityEntryEvents base s ++ infinityRouteEvents base s).length ≤ 44 := by
  rw [List.length_append, infinity_entry_length _ _ compressed]
  have bound := infinity_route_length base s
  omega

theorem same_infinity_dispatch {base : Address} {a b : State} (same : SamePublic a b) :
    infinityEntryEvents base a ++ infinityRouteEvents base a =
      infinityEntryEvents base b ++ infinityRouteEvents base b := by
  have header := same_wire_header same
  have sp : workingStack a = workingStack b := congrArg (· - 496#64) same.stack
  have tail : (tailValue a.mem (input a).base == 0#64) = (tailValue b.mem (input b).base == 0#64) :=
    Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using same_wire_tail same)
  have front : infinityEntryEvents base a = infinityEntryEvents base b := by
    rw [infinityEntryEvents, infinityEntryEvents, same.stack, same.inputAddress, sp, header]
  have route : infinityRouteEvents base a = infinityRouteEvents base b := by
    unfold infinityRouteEvents
    rw [tail, sp, header, same.inputAddress]
  rw [front, route]

theorem paired_infinity_dispatch {base : Address} (a b : Invocation base)
    (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (infinity : (wireHeader a.cpu).getLsbD 6 = true) :
    ∃ s t trace, trace.length ≤ 44 ∧
      LinkedExecution (imageAt base) a.cpu trace s ∧ LinkedExecution (imageAt base) b.cpu trace t ∧
      InfinityDispatch base a.cpu s ∧ InfinityDispatch base b.cpu t := by
  have header := same_wire_header same
  obtain ⟨s, pathA, factsA⟩ := dispatch_infinity_traced a compressed infinity
  obtain ⟨t, pathB, factsB⟩ := dispatch_infinity_traced b (header ▸ compressed) (header ▸ infinity)
  exact ⟨s, t, _, infinity_dispatch_bound base a.cpu compressed, pathA,
    (same_infinity_dispatch same).symm ▸ pathB, factsA, factsB⟩

theorem paired_rejected_infinity {base : Address} (a b : Invocation base)
    (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (infinity : (wireHeader a.cpu).getLsbD 6 = true)
    (invalid : ¬validInfinity a.cpu) :
    ∃ s t trace, trace.length ≤ 53 ∧
      LinkedExecution (imageAt base) a.cpu trace s ∧ LinkedExecution (imageAt base) b.cpu trace t ∧
      RejectedHeader a s ∧ RejectedHeader b t := by
  obtain ⟨s, t, trace, bound, pathA, pathB, factsA, factsB⟩ := paired_infinity_dispatch a b same compressed infinity
  have pcA : s.pc = base + BitVec.ofNat 64 0x2f0 := by
    simpa only [infinityOffset, if_neg invalid] using factsA.cursor.pc
  have pcB : t.pc = base + BitVec.ofNat 64 0x2f0 := by
    have bad := fun h => invalid ((same_valid_infinity same).mpr h)
    simpa only [infinityOffset, if_neg bad] using factsB.cursor.pc
  obtain ⟨tailA, rejectA⟩ := reject_untouched a s pcA factsA.cursor.stack factsA.cursor.live
    factsA.memory (factsA.context.loaded .wrapper)
  obtain ⟨tailB, rejectB⟩ := reject_untouched b t pcB factsB.cursor.stack factsB.cursor.live
    factsB.memory (factsB.context.loaded .wrapper)
  have sp : s.sp = t.sp := factsA.cursor.stack.trans
    ((congrArg (· - 496#64) same.stack).trans factsB.cursor.stack.symm)
  have finish : returnEvents s.pc s.sp (a.cpu.readReg64 .lr) = returnEvents t.pc t.sp (b.cpu.readReg64 .lr) := by
    rw [pcA, pcB, sp, same.returnAddress]
  refine ⟨_, _, trace ++ _, ?_, pathA.append tailA, pathB.append (finish.symm ▸ tailB), rejectA, rejectB⟩
  rw [List.length_append]
  change trace.length + 9 ≤ 53
  omega

#print axioms same_valid_infinity
#print axioms infinity_dispatch_bound
#print axioms same_infinity_dispatch
#print axioms paired_infinity_dispatch
#print axioms paired_rejected_infinity

end Crypto.BlsG2Uncompress.ARM64
