import Proofs.BlsSimpleSwu.X86ReturnReplay
import Proofs.BlsSimpleSwu.X86StatusBranch

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_replay_image wrapper_observations_length)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)

def statusOffset (second : Bool) : Nat := if second then 726 else 653
def statusDestination (second : Bool) : Val := if second then 1182 else 735

theorem status_checked (fast second : Bool) : checkFragment fast (statusOffset second) (rootCheck second) = true := by
  cases second
  · exact firstTest_checked fast
  · exact secondTest_checked fast

private theorem status_grants (second : Bool) (rights : Authority) (s : Cpu) :
    DataGrants rights (rootCheck second) s := by
  rw [root_shape]
  cases second <;> simp [statusBranch, statusTest, DataGrants,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem status_observations (second : Bool) (s : Cpu) (live : s.ms = none) :
    observations (rootCheck second) s = [(s.rip, statusTest, []), (s.rip + 3#64, statusBranch second, [])] := by
  rw [root_shape]
  cases second <;> simp [statusBranch, statusTest, observations,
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

theorem jump_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 147#64) = true) :
    execute jump s = {s with rip := s.rip + 147#64} := by
  rw [jump_decode]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_jmp_rel _ live (by rw [BitVec.add_assoc]; exact target)]
  simp [BitVec.add_assoc]

theorem jump_replay (fast : Bool) {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 280#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base rights)
    (target : canonical (base + 427#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) rights s
      [(base + 280#64, ⟨.jmp (.rel 142),5⟩, [])] {s with rip := base + 427#64} := by
  have done : execute jump s = {s with rip := base + 427#64} := by
    rw [jump_effect _ live (by rw [pc, BitVec.add_assoc]; exact target), pc, BitVec.add_assoc]
    rfl
  have grants : DataGrants rights jump s := by
    rw [jump_decode]
    exact ⟨⟨[], rfl, by simp⟩, trivial⟩
  obtain ⟨ev,path⟩ := wrapper_replay_image (jump_checked fast) pc image code grants (by rw [done]; exact live)
  have trace : ev = [(base + 280#64, ⟨.jmp (.rel 142),5⟩, [])] := by
    rw [replay_observes path, jump_decode, ← pc]
    rfl
  rw [trace, done] at path
  exact profile_wrapper_linked path

#print axioms status_checked
#print axioms status_observations
#print axioms status_paired
#print axioms jump_effect
#print axioms jump_replay

end Crypto.BlsSimpleSwu.X86_64
