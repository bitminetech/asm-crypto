import Proofs.P256PointLoad.RISCVPrefixTiming

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)

set_option maxRecDepth 20000
set_option maxHeartbeats 11000000

theorem start_pair {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    ∃ trace, Native a a.cpu trace (tagDispatch a.cpu) ∧ Native b b.cpu trace (tagDispatch b.cpu) ∧
      Engine a (tagDispatch a.cpu) ∧ Engine b (tagDispatch b.cpu) ∧
      (tagDispatch a.cpu).pc =
        base + (if a.cpu.mem.read8 (inputAt a.cpu).base = 4#8 then 52#64 else 1012#64) ∧
      (tagDispatch a.cpu).pc = (tagDispatch b.cpu).pc ∧ trace.length = (enter ++ setup ++ testTag).length := by
  obtain ⟨left, engineA, pcA⟩ := started_observed a
  obtain ⟨right, engineB, pcB⟩ := started_observed b
  have site := pcB
  rw [← input_tag_congr same.key, ← pcA] at site
  refine ⟨_, left, (start_public same).symm ▸ right, engineA, engineB, pcA, site.symm, ?_⟩
  simp only [startTrace, Crypto.AES128CTR.RISCV64.observations_length, List.length_map]

theorem paired_accepted {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (tag : a.cpu.mem.read8 (inputAt a.cpu).base = 4#8)
    (xBound : coordinateNumber a.cpu.mem (inputAt a.cpu).base false < prime)
    (yBound : coordinateNumber a.cpu.mem (inputAt a.cpu).base true < prime) :
    ∃ trace left right,
      Native a a.cpu trace left ∧ Native b b.cpu trace right ∧ Engine a left ∧ Engine b right ∧
      left.pc = base + 808#64 ∧ right.pc = base + 808#64 ∧
      (workAt a.cpu).Holds left.mem (parsedSlots a) ∧ (workAt b.cpu).Holds right.mem (parsedSlots b) ∧
      trace.length ≤ 300 := by
  obtain ⟨_, initA, initB, engineA, engineB, pcA, pcSame, entryCount⟩ := start_pair same
  rw [if_pos tag] at pcA
  have xBoundB : coordinateNumber b.cpu.mem (inputAt b.cpu).base false < prime :=
    input_coordinate_congr same.key false ▸ xBound
  have yBoundB : coordinateNumber b.cpu.mem (inputAt b.cpu).base true < prime :=
    input_coordinate_congr same.key true ▸ yBound
  have pcB := pcSame.symm.trans pcA
  have beforeX := check_public (same.addresses engineA engineB pcSame) false
  obtain ⟨checkA, nextA, siteA, xA, _, _⟩ := take_check_observed initA engineA false pcA
  obtain ⟨checkB, nextB, siteB, xB, _, _⟩ := take_check_observed initB engineB false pcB
  rw [if_pos xBound] at siteA
  rw [if_pos xBoundB] at siteB
  have storedX := store_public (same.addresses nextA nextB (siteA.trans siteB.symm)) false
  obtain ⟨writeA, storeA, afterA, valsA⟩ :=
    take_store_observed nextA false siteA (initial_holds _ _) xA xBound
  obtain ⟨writeB, storeB, afterB, valsB⟩ :=
    take_store_observed nextB false siteB (initial_holds _ _) xB xBoundB
  have throughA := (initA.append checkA).append writeA
  have throughB := (initB.append (beforeX.symm ▸ checkB)).append (storedX.symm ▸ writeB)
  have beforeY := check_public (same.addresses storeA storeB (afterA.trans afterB.symm)) true
  obtain ⟨lastA, nextYA, siteYA, yA, _, memYA⟩ := take_check_observed throughA storeA true afterA
  obtain ⟨lastB, nextYB, siteYB, yB, _, memYB⟩ := take_check_observed throughB storeB true afterB
  rw [if_pos yBound] at siteYA
  rw [if_pos yBoundB] at siteYB
  have storedY := store_public (same.addresses nextYA nextYB (siteYA.trans siteYB.symm)) true
  rw [← memYA] at valsA
  rw [← memYB] at valsB
  obtain ⟨finalA, finishedA, locA, acceptedA⟩ := take_store_observed nextYA true siteYA valsA yA yBound
  obtain ⟨finalB, finishedB, locB, acceptedB⟩ := take_store_observed nextYB true siteYB valsB yB yBoundB
  refine ⟨_, _, _, (throughA.append lastA).append finalA,
    (throughB.append (beforeY.symm ▸ lastB)).append (storedY.symm ▸ finalB),
    finishedA, finishedB, locA, locB, acceptedA, acceptedB, ?_⟩
  simp only [List.length_append, entryCount, coordinateTrace, storeTrace,
    Crypto.AES128CTR.RISCV64.observations_length, List.length_map]
  decide +revert

end Crypto.P256.PointLoad.RISCV64
