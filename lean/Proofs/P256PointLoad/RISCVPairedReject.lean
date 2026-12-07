import Proofs.P256PointLoad.RISCVPairedPrefix
import Proofs.P256PointLoad.RISCVOrdinary

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr Access)

set_option maxRecDepth 21500
set_option maxHeartbeats 10500000

private theorem reject_pair {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} {trace : List (List Access)}
    (left : Native a a.cpu trace s) (right : Native b b.cpu trace t)
    (engA : Engine a s) (engB : Engine b t) (pcA : s.pc = base + 1012#64) (pcB : t.pc = base + 1012#64)
    (statusA : s.reg 10 = 5#64) (statusB : t.reg 10 = 5#64) (budget : trace.length ≤ 300)
    (modelA : reference (bytesAt a.cpu.mem (inputAt a.cpu).base) = none)
    (modelB : reference (bytesAt b.cpu.mem (inputAt b.cpu).base) = none) :
    ∃ events outA outB, Native a a.cpu events outA ∧ Native b b.cpu events outB ∧
      OrdinaryReturn a outA ∧ OrdinaryReturn b outB ∧ events.length ≤ 2700 := by
  obtain ⟨backA, returnedA⟩ := leave_observed engA pcA
  obtain ⟨backB, returnedB⟩ := leave_observed engB pcB
  have traced := leave_public (same.addresses engA engB (pcA.trans pcB.symm))
  refine ⟨_, _, _, left.append backA, right.append (traced.symm ▸ backB), ⟨⟨_, returnedA⟩, ?_⟩,
    ⟨⟨_, returnedB⟩, ?_⟩, ?_⟩
  · rw [modelA]
    exact returnedA.status.trans statusA
  · rw [modelB]
    exact returnedB.status.trans statusB
  · have limit : leave.length ≤ 40 := by decide +kernel
    simp only [List.length_append, leaveTrace, Crypto.AES128CTR.RISCV64.observations_length, List.length_map]
    omega

theorem paired_bad_tag {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (tag : a.cpu.mem.read8 (inputAt a.cpu).base ≠ 4#8) :
    ∃ events outA outB, Native a a.cpu events outA ∧ Native b b.cpu events outB ∧
      OrdinaryReturn a outA ∧ OrdinaryReturn b outB ∧ events.length ≤ 2700 := by
  obtain ⟨trace, left, right, engA, engB, pcA, site, count⟩ := start_pair same
  rw [if_neg tag] at pcA
  have modelA : reference (bytesAt a.cpu.mem (inputAt a.cpu).base) = none := by
    rw [reference_at_bytes, if_neg (fun success => tag success.1)]
  have modelB : reference (bytesAt b.cpu.mem (inputAt b.cpu).base) = none := same.key ▸ modelA
  have cost : trace.length ≤ 300 := by rw [count]; decide +revert
  exact reject_pair same left right engA engB pcA (site.symm.trans pcA)
    (tag_dispatch_effect a.cpu (tag_nonalias a)).status (tag_dispatch_effect b.cpu (tag_nonalias b)).status cost modelA modelB

theorem paired_bad_range {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (tag : a.cpu.mem.read8 (inputAt a.cpu).base = 4#8)
    (ranges : ¬ (coordinateNumber a.cpu.mem (inputAt a.cpu).base false < prime ∧
      coordinateNumber a.cpu.mem (inputAt a.cpu).base true < prime)) :
    ∃ events outA outB, Native a a.cpu events outA ∧ Native b b.cpu events outB ∧
      OrdinaryReturn a outA ∧ OrdinaryReturn b outB ∧ events.length ≤ 2700 := by
  obtain ⟨trace, initA, initB, engineA, engineB, pcA, pcSame, entryCount⟩ := start_pair same
  rw [if_pos tag] at pcA
  have pcB := pcSame.symm.trans pcA
  have modelA : reference (bytesAt a.cpu.mem (inputAt a.cpu).base) = none := by
    rw [reference_at_bytes, if_neg (fun valid => ranges ⟨valid.2.1, valid.2.2.1⟩)]
  have modelB : reference (bytesAt b.cpu.mem (inputAt b.cpu).base) = none := same.key ▸ modelA
  have xTraces := check_public (same.addresses engineA engineB pcSame) false
  obtain ⟨checkA, nextA, siteA, xA, codeA, _⟩ := take_check_observed initA engineA false pcA
  obtain ⟨checkB, nextB, siteB, xB, codeB, _⟩ := take_check_observed initB engineB false pcB
  have throughXA := initA.append checkA
  have throughXB := initB.append (xTraces.symm ▸ checkB)
  by_cases xBound : coordinateNumber a.cpu.mem (inputAt a.cpu).base false < prime
  · have yOut := fun yBound => ranges ⟨xBound, yBound⟩
    have xBoundB : coordinateNumber b.cpu.mem (inputAt b.cpu).base false < prime :=
      input_coordinate_congr same.key false ▸ xBound
    have yOutB : ¬coordinateNumber b.cpu.mem (inputAt b.cpu).base true < prime :=
      input_coordinate_congr same.key true ▸ yOut
    rw [if_pos xBound] at siteA
    rw [if_pos xBoundB] at siteB
    have xStore := store_public (same.addresses nextA nextB (siteA.trans siteB.symm)) false
    obtain ⟨storeA, engA, afterA, _⟩ := take_store_observed nextA false siteA (initial_holds _ _) xA xBound
    obtain ⟨storeB, engB, afterB, _⟩ := take_store_observed nextB false siteB (initial_holds _ _) xB xBoundB
    have throughA := throughXA.append storeA
    have throughB := throughXB.append (xStore.symm ▸ storeB)
    have yTraces := check_public (same.addresses engA engB (afterA.trans afterB.symm)) true
    obtain ⟨checkedA, bodyA, posA, _, statusA, _⟩ := take_check_observed throughA engA true afterA
    obtain ⟨checkedB, bodyB, posB, _, statusB, _⟩ := take_check_observed throughB engB true afterB
    rw [if_neg yOut] at posA
    rw [if_neg yOutB] at posB
    apply reject_pair same (throughA.append checkedA) (throughB.append (yTraces.symm ▸ checkedB))
      bodyA bodyB posA posB statusA statusB _ modelA modelB
    simp only [List.length_append, entryCount, coordinateTrace, storeTrace,
      Crypto.AES128CTR.RISCV64.observations_length, List.length_map]
    decide +revert
  · have xOutB : ¬coordinateNumber b.cpu.mem (inputAt b.cpu).base false < prime :=
      input_coordinate_congr same.key false ▸ xBound
    rw [if_neg xBound] at siteA
    rw [if_neg xOutB] at siteB
    apply reject_pair same throughXA throughXB nextA nextB siteA siteB codeA codeB _ modelA modelB
    simp only [List.length_append, entryCount, coordinateTrace, Crypto.AES128CTR.RISCV64.observations_length, List.length_map]
    decide +revert

end Crypto.P256.PointLoad.RISCV64
