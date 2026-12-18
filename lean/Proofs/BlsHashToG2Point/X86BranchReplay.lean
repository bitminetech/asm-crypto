import Proofs.BlsHashToG2Point.X86Checked

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)

def statusOffset (second : Bool) : Nat := if second then 181 else 157
def statusDestination (_second : Bool) : Val := 278

theorem status_checked (fast second : Bool) : checkFragment fast (statusOffset second) (rootCheck second) = true := by
  exact Wrapper.branch_checked fast second

private theorem status_grants (second : Bool) (rights : Authority) (s : Cpu) :
    DataGrants rights (rootCheck second) s := by
  cases second <;> simp [rootCheck, statusBranch, statusTest, DataGrants,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem status_observations (second : Bool) (s : Cpu) (live : s.ms = none) :
    observations (rootCheck second) s = [(s.rip, statusTest, []), (s.rip + 3#64, statusBranch second, [])] := by
  cases second <;> simp [rootCheck, statusBranch, statusTest, observations,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip]

theorem status_paired (fast : Bool) (second : Bool) {base : Val}
    {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 (statusOffset second)) (pcB : b.rip = base + BitVec.ofNat 64 (statusOffset second))
    (liveA : a.ms = none) (liveB : b.ms = none)
    (imageA : loaded (instructions fast) base a) (imageB : loaded (instructions fast) base b)
    (codeA : CodeAuthority (instructions fast) base rightsA)
    (codeB : CodeAuthority (instructions fast) base rightsB)
    (target : canonical (base + statusDestination second) = true) :
    let x := execute (rootCheck second) a
    let y := execute (rootCheck second) b
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events x ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events y ∧ Routed second a x ∧ Routed second b y ∧ events.length = 2 := by
  have addr : BitVec.ofNat 64 (statusOffset second) + rootTarget second = statusDestination second := by
    cases second <;> decide +kernel
  have targetA : canonical (a.rip + rootTarget second) = true := by
    rw [pcA, BitVec.add_assoc, addr]; exact target
  have targetB : canonical (b.rip + rootTarget second) = true := by
    rw [pcB, BitVec.add_assoc, addr]; exact target
  have checked := status_checked fast second
  have routeA := route_status second a liveA targetA
  have routeB := route_status second b liveB targetB
  obtain ⟨eventsA, runA⟩ := wrapper_replay_image checked pcA imageA codeA
    (status_grants second rightsA a) routeA.live
  obtain ⟨eventsB, runB⟩ := wrapper_replay_image checked pcB imageB codeB
    (status_grants second rightsB b) routeB.live
  have same : eventsA = eventsB := by
    rw [replay_observes runA, replay_observes runB, status_observations second a liveA,
      status_observations second b liveB, pcA, pcB]
  exact ⟨eventsA, profile_wrapper_linked runA, profile_wrapper_linked (same.symm ▸ runB), routeA, routeB, by rw [replay_observes runA, status_observations second a liveA]; rfl⟩


def destination (second ok : Bool) : Nat :=
  if ok then statusOffset second + 5 else 278

theorem branch_position {base : Val} {s t : Cpu} {second ok : Bool}
    (h : Routed second s t)
    (pc : s.rip = base + BitVec.ofNat 64 (statusOffset second))
    (status : s.regs.get .rax = if ok then 0#64 else 10#64) :
    t.rip = base + BitVec.ofNat 64 (destination second ok) := by
  rw [h.pc, pc, rootAdvance, status, BitVec.add_assoc]
  cases second <;> cases ok <;> rfl

#print axioms status_checked
#print axioms status_observations
#print axioms status_paired
#print axioms branch_position

end Crypto.BlsHashToG2Point.X86_64.Stages
