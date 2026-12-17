import Proofs.BlsG2Uncompress.X86ScanReplay
import Proofs.BlsG2Uncompress.X86StatusBranch

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_replay_image wrapper_observations_length)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)

def StatusSite.path (site : StatusSite) := [statusTest, site.branch]

private theorem status_grants (site : StatusSite) (rights : Authority) (s : Cpu) :
    DataGrants rights site.path s := by
  cases site <;> simp [StatusSite.path, StatusSite.branch, statusTest, DataGrants,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem status_observations (site : StatusSite) (s : Cpu) (live : s.ms = none) :
    observations site.path s = [(s.rip, statusTest, []), (s.rip + 3#64, site.branch, [])] := by
  cases site <;> simp [StatusSite.path, StatusSite.branch, statusTest, observations,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip]

theorem status_paired (fast : Bool) (site : StatusSite) {base : Val}
    {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 site.offset) (pcB : b.rip = base + BitVec.ofNat 64 site.offset)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (imageA : loaded (instructions fast) base a) (imageB : loaded (instructions fast) base b)
    (codeA : CodeAuthority (instructions fast) base rightsA)
    (codeB : CodeAuthority (instructions fast) base rightsB)
    (target : canonical (base + 0x5c3#64) = true) :
    let x := execute site.path a
    let y := execute site.path b
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events x ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events y ∧ Routed site a x ∧ Routed site b y ∧ events.length = 2 := by
  have addr : BitVec.ofNat 64 site.offset + (9#64 + site.displacement) = 0x5c3#64 := by cases site <;> decide +kernel
  have targetA : canonical (a.rip + 9#64 + site.displacement) = true := by
    rw [pcA, BitVec.add_assoc, BitVec.add_assoc, addr]; exact target
  have targetB : canonical (b.rip + 9#64 + site.displacement) = true := by
    rw [pcB, BitVec.add_assoc, BitVec.add_assoc, addr]; exact target
  have checked : checkFragment fast site.offset site.path = true := status_branch_checked fast site
  have routeA := route_status site a liveA targetA
  have routeB := route_status site b liveB targetB
  obtain ⟨eventsA, runA⟩ := wrapper_replay_image checked pcA imageA codeA
    (status_grants site rightsA a) routeA.live
  obtain ⟨eventsB, runB⟩ := wrapper_replay_image checked pcB imageB codeB
    (status_grants site rightsB b) routeB.live
  have same : eventsA = eventsB := by
    rw [replay_observes runA, replay_observes runB, status_observations site a liveA,
      status_observations site b liveB, pcA, pcB]
  exact ⟨eventsA, profile_wrapper_linked runA, profile_wrapper_linked (same.symm ▸ runB), routeA, routeB, by rw [replay_observes runA, status_observations site a liveA]; rfl⟩

#print axioms status_observations
#print axioms status_paired

end Crypto.BlsG2Uncompress.X86_64
