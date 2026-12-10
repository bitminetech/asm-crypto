import Proofs.BlsG1Uncompress.X86StatusReplay
import Proofs.BlsG1Uncompress.X86ReturnReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority replay_observes)

theorem profile_return_checked (fast ok : Bool) :
    checkFragmentIn (profileWrapperBytes fast) (returnOffset ok) (ReturnLane ok) = true := by
  cases fast <;> cases ok <;> decide +kernel

theorem profile_return_paired (fast ok : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 (returnOffset ok))
    (pcB : b.rip = base + BitVec.ofNat 64 (returnOffset ok))
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA)
    (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (targetA : canonical (a.mem.readSize .q (a.regs.get .rsp + 216#64 + 48#64)) = true)
    (targetB : canonical (b.mem.readSize .q (b.regs.get .rsp + 216#64 + 48#64)) = true)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (grantsA : DataGrants rightsA (ReturnLane ok) a) (grantsB : DataGrants rightsB (ReturnLane ok) b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute (ReturnLane ok) a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute (ReturnLane ok) b) ∧ events.length = 9 := by
  obtain ⟨eventsA, runA⟩ := wrapper_replay_image (profile_return_checked fast ok) pcA imageA entryA grantsA
    (return_effect ok a liveA targetA).2.2.2.2
  obtain ⟨eventsB, runB⟩ := wrapper_replay_image (profile_return_checked fast ok) pcB imageB entryB grantsB
    (return_effect ok b liveB targetB).2.2.2.2
  have matched : eventsA = eventsB := by
    rw [replay_observes runA, replay_observes runB, return_events ok a liveA, return_events ok b liveB, pcA, pcB, sameStack]
  exact ⟨eventsA, profile_wrapper_linked runA, profile_wrapper_linked (matched.symm ▸ runB), by rw [replay_observes runA, return_events ok a liveA]; rfl⟩

theorem reject_after_child (fast : Bool) (site : StatusSite) {base : Val}
    {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 site.offset) (pcB : b.rip = base + BitVec.ofNat 64 site.offset)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (codeA : CodeAuthority (profileWrapperBytes fast) base rightsA)
    (codeB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (failedA : a.regs.get .rax ≠ 0#64) (failedB : b.regs.get .rax ≠ 0#64)
    (target : canonical (base + 0x3ea#64) = true)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (retA : canonical (a.mem.readSize .q (a.regs.get .rsp + 216#64 + 48#64)) = true)
    (retB : canonical (b.mem.readSize .q (b.regs.get .rsp + 216#64 + 48#64)) = true)
    (readA : ∀ i ≤ 6, ∀ p, DataByte ⟨false, a.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsA.readable p)
    (readB : ∀ i ≤ 6, ∀ p, DataByte ⟨false, b.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsB.readable p) :
    let x := execute (ReturnLane false) (execute site.path a)
    let y := execute (ReturnLane false) (execute site.path b)
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events x ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events y ∧
      x.regs.get .rax = 10#64 ∧ y.regs.get .rax = 10#64 ∧ x.mem = a.mem ∧ y.mem = b.mem := by
  let midA := execute site.path a
  let midB := execute site.path b
  obtain ⟨front, pathA, pathB, routeA, routeB, _⟩ :=
    status_paired fast site a b pcA pcB liveA liveB imageA imageB codeA codeB target
  have offset : (BitVec.ofNat 64 site.offset) + (9#64 + site.displacement) = BitVec.ofNat 64 (returnOffset false) := by
    cases site <;> decide +kernel
  have nextA : midA.rip = base + BitVec.ofNat 64 (returnOffset false) := by
    rw [routeA.pc, if_neg (show a.regs.get .rax ≠ (0 : Val) from failedA), pcA, BitVec.add_assoc, offset]
  have nextB : midB.rip = base + BitVec.ofNat 64 (returnOffset false) := by
    rw [routeB.pc, if_neg (show b.regs.get .rax ≠ (0 : Val) from failedB), pcB, BitVec.add_assoc, offset]
  have finalCodeA := pathA.keeps_code ⟨codeA.code, codeA.separate⟩ imageA
  have finalCodeB := pathB.keeps_code ⟨codeB.code, codeB.separate⟩ imageB
  have finalRetA : canonical (midA.mem.readSize .q (midA.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [routeA.memory, routeA.registers]; exact retA
  have finalRetB : canonical (midB.mem.readSize .q (midB.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [routeB.memory, routeB.registers]; exact retB
  have finalStack : midA.regs.get .rsp = midB.regs.get .rsp := by
    rw [routeA.registers, routeB.registers, sameStack]
  obtain ⟨back, endA, endB, _⟩ := profile_return_paired fast false midA midB nextA nextB finalCodeA finalCodeB
    codeA codeB routeA.live routeB.live finalRetA finalRetB finalStack
    (return_grants rightsA false midA routeA.live (by rw [show midA.regs = a.regs from routeA.registers]; exact readA))
    (return_grants rightsB false midB routeB.live (by rw [show midB.regs = b.regs from routeB.registers]; exact readB))
  have factsA := return_effect false midA routeA.live finalRetA
  have factsB := return_effect false midB routeB.live finalRetB
  exact ⟨front ++ back, pathA.append endA, pathB.append endB, factsA.1, factsB.1,
    factsA.2.2.2.1.trans routeA.memory, factsB.2.2.2.1.trans routeB.memory⟩

end Crypto.BlsG1Uncompress.X86_64
