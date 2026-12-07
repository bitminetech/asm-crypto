import Proofs.P256PointLoad.X86PairedPrefix
import Proofs.P256PointLoad.X86Ordinary

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 21500
set_option maxHeartbeats 10500000

private theorem reject_pair {base : Val} {a b : Invocation base} (same : SamePublic a b)
    {s t : Cpu} {trace : List Event}
    (left : LinkedReplay (family base) a.authority a.cpu trace s) (right : LinkedReplay (family base) b.authority b.cpu trace t)
    (engA : Engine a s) (engB : Engine b t) (pcA : s.rip = base + 494#64) (pcB : t.rip = base + 494#64)
    (statusA : s.regs.get .rax = 5#64) (statusB : t.regs.get .rax = 5#64) (budget : trace.length ≤ 300)
    (modelA : reference (bytesAt (byteView a.cpu.mem) (inputAt a.cpu).base) = none)
    (modelB : reference (bytesAt (byteView b.cpu.mem) (inputAt b.cpu).base) = none) :
    ∃ events outA outB, LinkedReplay (family base) a.authority a.cpu events outA ∧ LinkedReplay (family base) b.authority b.cpu events outB ∧
      OrdinaryReturn a outA ∧ OrdinaryReturn b outB ∧ events.length ≤ 2000 := by
  obtain ⟨backA, returnedA⟩ := leave_observed left engA pcA
  obtain ⟨backB, returnedB⟩ := leave_observed right engB pcB
  have traced := leave_public (same.addresses engA engB (pcA.trans pcB.symm))
    engA.running engB.running returnedA.live returnedB.live
  refine ⟨_, _, _, left.append backA, right.append (traced.symm ▸ backB), ⟨⟨_, returnedA⟩, ?_⟩,
    ⟨⟨_, returnedB⟩, ?_⟩, ?_⟩
  · rw [modelA]
    exact returnedA.status.trans statusA
  · rw [modelB]
    exact returnedB.status.trans statusB
  · have limit : leave.length ≤ 40 := by decide +kernel
    simp only [List.length_append, leaveTrace, parent_trace_length]
    omega

theorem paired_bad_tag {base : Val} {a b : Invocation base} (same : SamePublic a b)
    (tag : a.cpu.mem.read (inputAt a.cpu).base ≠ 4#8) :
    ∃ events outA outB, LinkedReplay (family base) a.authority a.cpu events outA ∧ LinkedReplay (family base) b.authority b.cpu events outB ∧
      OrdinaryReturn a outA ∧ OrdinaryReturn b outB ∧ events.length ≤ 2000 := by
  obtain ⟨trace, left, right, engA, engB, pcA, site, count⟩ := start_pair same
  rw [if_neg tag] at pcA
  have modelA : reference (bytesAt (byteView a.cpu.mem) (inputAt a.cpu).base) = none := by
    rw [reference_at_bytes, byteView_read, if_neg (fun success => tag success.1)]
  have modelB : reference (bytesAt (byteView b.cpu.mem) (inputAt b.cpu).base) = none := same.key ▸ modelA
  have cost : trace.length ≤ 300 := by rw [count]; decide +revert
  have status (c : Invocation base) : (tagDispatch c.cpu).regs.get .rax = 5#64 := by
    have target : canonical (c.cpu.rip + 494#64) = true := by
      rw [c.entry]
      exact ((c.executable .parent).code 494 (by decide +kernel)).1
    exact (tag_dispatch_effect c.cpu c.live (tag_away c) target).status
  exact reject_pair same left right engA engB pcA (site.symm.trans pcA) (status a) (status b) cost modelA modelB

theorem paired_bad_range {base : Val} {a b : Invocation base} (same : SamePublic a b)
    (tag : a.cpu.mem.read (inputAt a.cpu).base = 4#8)
    (ranges : ¬ (coordinateNumber (byteView a.cpu.mem) (inputAt a.cpu).base false < prime ∧
      coordinateNumber (byteView a.cpu.mem) (inputAt a.cpu).base true < prime)) :
    ∃ events outA outB, LinkedReplay (family base) a.authority a.cpu events outA ∧ LinkedReplay (family base) b.authority b.cpu events outB ∧
      OrdinaryReturn a outA ∧ OrdinaryReturn b outB ∧ events.length ≤ 2000 := by
  obtain ⟨trace, initA, initB, engineA, engineB, pcA, pcSame, entryCount⟩ := start_pair same
  rw [if_pos tag] at pcA
  have pcB := pcSame.symm.trans pcA
  have modelA : reference (bytesAt (byteView a.cpu.mem) (inputAt a.cpu).base) = none := by
    rw [reference_at_bytes, byteView_read, if_neg (fun valid => ranges ⟨valid.2.1, valid.2.2.1⟩)]
  have modelB : reference (bytesAt (byteView b.cpu.mem) (inputAt b.cpu).base) = none := same.key ▸ modelA
  obtain ⟨checkA, nextA, siteA, xA, codeA, _⟩ := take_check_observed initA engineA false pcA
  obtain ⟨checkB, nextB, siteB, xB, codeB, _⟩ := take_check_observed initB engineB false pcB
  have xTraces := check_public (same.addresses engineA engineB pcSame) false
    engineA.running engineB.running nextA.running nextB.running
  have throughXA := initA.append checkA
  have throughXB := initB.append (xTraces.symm ▸ checkB)
  by_cases xBound : coordinateNumber (byteView a.cpu.mem) (inputAt a.cpu).base false < prime
  · have yOut := fun yBound => ranges ⟨xBound, yBound⟩
    have xBoundB : coordinateNumber (byteView b.cpu.mem) (inputAt b.cpu).base false < prime :=
      input_coordinate_congr same.key false ▸ xBound
    have yOutB : ¬coordinateNumber (byteView b.cpu.mem) (inputAt b.cpu).base true < prime :=
      input_coordinate_congr same.key true ▸ yOut
    rw [if_pos xBound] at siteA
    rw [if_pos xBoundB] at siteB
    have xStore := store_public (same.addresses nextA nextB (siteA.trans siteB.symm)) false nextA.running nextB.running
    obtain ⟨storeA, engA, afterA, _⟩ := take_store_observed nextA false siteA (initial_holds _ _) xA xBound
    obtain ⟨storeB, engB, afterB, _⟩ := take_store_observed nextB false siteB (initial_holds _ _) xB xBoundB
    have throughA := throughXA.append storeA
    have throughB := throughXB.append (xStore.symm ▸ storeB)
    obtain ⟨checkedA, bodyA, posA, _, statusA, _⟩ := take_check_observed throughA engA true afterA
    obtain ⟨checkedB, bodyB, posB, _, statusB, _⟩ := take_check_observed throughB engB true afterB
    have yTraces := check_public (same.addresses engA engB (afterA.trans afterB.symm)) true
      engA.running engB.running bodyA.running bodyB.running
    rw [if_neg yOut] at posA
    rw [if_neg yOutB] at posB
    apply reject_pair same (throughA.append checkedA) (throughB.append (yTraces.symm ▸ checkedB))
      bodyA bodyB posA posB statusA statusB _ modelA modelB
    simp only [List.length_append, entryCount, coordinateTrace, storeTrace,
      parent_trace_length]
    decide +revert
  · have xOutB : ¬coordinateNumber (byteView b.cpu.mem) (inputAt b.cpu).base false < prime :=
      input_coordinate_congr same.key false ▸ xBound
    rw [if_neg xBound] at siteA
    rw [if_neg xOutB] at siteB
    apply reject_pair same throughXA throughXB nextA nextB siteA siteB codeA codeB _ modelA modelB
    simp only [List.length_append, entryCount, coordinateTrace, parent_trace_length]
    decide +revert

end Crypto.P256.PointLoad.X86_64
