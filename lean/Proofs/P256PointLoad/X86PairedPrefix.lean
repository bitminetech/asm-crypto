import Proofs.P256PointLoad.X86PrefixTiming

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 20000
set_option maxHeartbeats 11000000

theorem start_pair {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    ∃ trace, LinkedReplay (family base) a.authority a.cpu trace (tagDispatch a.cpu) ∧ LinkedReplay (family base) b.authority b.cpu trace (tagDispatch b.cpu) ∧
      Engine a (tagDispatch a.cpu) ∧ Engine b (tagDispatch b.cpu) ∧
      (tagDispatch a.cpu).rip =
        base + (if a.cpu.mem.read (inputAt a.cpu).base = 4#8 then 45#64 else 494#64) ∧
      (tagDispatch a.cpu).rip = (tagDispatch b.cpu).rip ∧ trace.length = (enter ++ setup ++ testTag).length := by
  obtain ⟨left, engineA, pcA⟩ := started_observed a
  obtain ⟨right, engineB, pcB⟩ := started_observed b
  have site := pcB
  have tags := input_tag_congr same.key
  simp only [byteView_read] at tags
  rw [← tags, ← pcA] at site
  refine ⟨_, left, (start_public same engineA engineB).symm ▸ right, engineA, engineB, pcA, site.symm, ?_⟩
  simp only [startTrace, parent_trace_length]

theorem paired_accepted {base : Val} {a b : Invocation base} (same : SamePublic a b)
    (tag : a.cpu.mem.read (inputAt a.cpu).base = 4#8)
    (xBound : coordinateNumber (byteView a.cpu.mem) (inputAt a.cpu).base false < prime)
    (yBound : coordinateNumber (byteView a.cpu.mem) (inputAt a.cpu).base true < prime) :
    ∃ trace left right,
      LinkedReplay (family base) a.authority a.cpu trace left ∧ LinkedReplay (family base) b.authority b.cpu trace right ∧ Engine a left ∧ Engine b right ∧
      left.rip = base + 216#64 ∧ right.rip = base + 216#64 ∧
      (workAt a.cpu).Holds (byteView left.mem) (parsedSlots a) ∧ (workAt b.cpu).Holds (byteView right.mem) (parsedSlots b) ∧
      trace.length ≤ 300 := by
  obtain ⟨_, initA, initB, engineA, engineB, pcA, pcSame, entryCount⟩ := start_pair same
  rw [if_pos tag] at pcA
  have xBoundB : coordinateNumber (byteView b.cpu.mem) (inputAt b.cpu).base false < prime :=
    input_coordinate_congr same.key false ▸ xBound
  have yBoundB : coordinateNumber (byteView b.cpu.mem) (inputAt b.cpu).base true < prime :=
    input_coordinate_congr same.key true ▸ yBound
  have pcB := pcSame.symm.trans pcA
  obtain ⟨checkA, nextA, siteA, xA, _, _⟩ := take_check_observed initA engineA false pcA
  obtain ⟨checkB, nextB, siteB, xB, _, _⟩ := take_check_observed initB engineB false pcB
  have beforeX := check_public (same.addresses engineA engineB pcSame) false
    engineA.running engineB.running nextA.running nextB.running
  rw [if_pos xBound] at siteA
  rw [if_pos xBoundB] at siteB
  have storedX := store_public (same.addresses nextA nextB (siteA.trans siteB.symm)) false nextA.running nextB.running
  obtain ⟨writeA, storeA, afterA, valsA⟩ :=
    take_store_observed nextA false siteA (initial_holds _ _) xA xBound
  obtain ⟨writeB, storeB, afterB, valsB⟩ :=
    take_store_observed nextB false siteB (initial_holds _ _) xB xBoundB
  have throughA := (initA.append checkA).append writeA
  have throughB := (initB.append (beforeX.symm ▸ checkB)).append (storedX.symm ▸ writeB)
  obtain ⟨lastA, nextYA, siteYA, yA, _, memYA⟩ := take_check_observed throughA storeA true afterA
  obtain ⟨lastB, nextYB, siteYB, yB, _, memYB⟩ := take_check_observed throughB storeB true afterB
  have beforeY := check_public (same.addresses storeA storeB (afterA.trans afterB.symm)) true
    storeA.running storeB.running nextYA.running nextYB.running
  rw [if_pos yBound] at siteYA
  rw [if_pos yBoundB] at siteYB
  have storedY := store_public (same.addresses nextYA nextYB (siteYA.trans siteYB.symm)) true nextYA.running nextYB.running
  rw [← memYA] at valsA
  rw [← memYB] at valsB
  obtain ⟨finalA, finishedA, locA, acceptedA⟩ := take_store_observed nextYA true siteYA valsA yA yBound
  obtain ⟨finalB, finishedB, locB, acceptedB⟩ := take_store_observed nextYB true siteYB valsB yB yBoundB
  refine ⟨_, _, _, (throughA.append lastA).append finalA,
    (throughB.append (beforeY.symm ▸ lastB)).append (storedY.symm ▸ finalB),
    finishedA, finishedB, locA, locB, acceptedA, acceptedB, ?_⟩
  simp only [List.length_append, entryCount, coordinateTrace, storeTrace,
    parent_trace_length]
  decide +revert

end Crypto.P256.PointLoad.X86_64
