import Proofs.BlsG1Uncompress.X86ProfileTape
import Proofs.BlsG1Uncompress.X86AfterCubeCall
import Proofs.BlsG1Neg.X86CopyTrace

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay Family)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)

def profileWrapperBytes : Bool → List (Array UInt8)
  | false => x86Instructions
  | true => Crypto.BlsG1Uncompress.ADX.x86Instructions

def profileWrapperFamily (fast : Bool) (base : Val) : Family Unit :=
  { wrapperFamily base with bytes := fun _ => profileWrapperBytes fast }

theorem profile_wrapper_linked {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event}
    (path : Replay decodeChunk (profileWrapperBytes fast) base rights s ops events t) :
    LinkedReplay (profileWrapperFamily fast base) rights s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step (family := profileWrapperFamily fast base) (r := ()) live fetched (.localInstruction form) observed grants ih

theorem after_cube_args_checked (fast : Bool) (site : AfterCubeSite) :
    checkFragmentIn (profileWrapperBytes fast) site.argsOffset site.args = true := by
  cases fast <;> cases site <;> decide +kernel

theorem after_cube_args_public (site : AfterCubeSite) {a b : Cpu}
    (aliveA : a.ms = none) (aliveB : b.ms = none) (same : a.rip = b.rip) :
    observations site.args a = observations site.args b := by
  cases site <;>
    simp (config := {decide := true}) [AfterCubeSite.args, standardAddArgs, standardSqrtArgs, standardSignArgs,
      standardFour, observations, leaWord, fromReg, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, step, Cpu.stopped, aliveA, aliveB, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
      Cpu.getReg, Regs.get_set_ne, BitVec.add_assoc, same]

theorem after_cube_args_grants (site : AfterCubeSite) (s : Cpu) (rights : Authority)
    (live : s.ms = none) : DataGrants rights site.args s := by
  cases site <;>
    simp (config := {decide := true}) [AfterCubeSite.args, standardAddArgs, standardSqrtArgs, standardSignArgs,
      standardFour, DataGrants, leaWord, fromReg, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess]

theorem after_cube_args_paired (fast : Bool) (site : AfterCubeSite) {base : Val} {rightsA rightsB : Authority}
    {a b : Cpu} (pcA : a.rip = base + BitVec.ofNat 64 site.argsOffset)
    (pcB : b.rip = base + BitVec.ofNat 64 site.argsOffset)
    (codeA : loaded (profileWrapperBytes fast) base a) (codeB : loaded (profileWrapperBytes fast) base b)
    (grantsA : CodeAuthority (profileWrapperBytes fast) base rightsA)
    (grantsB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (doneA : (execute site.args a).ms = none) (doneB : (execute site.args b).ms = none) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute site.args a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute site.args b) ∧ events.length = site.args.length := by
  obtain ⟨eventsA, runA⟩ := wrapper_replay_image (after_cube_args_checked fast site) pcA codeA grantsA
    (after_cube_args_grants site a rightsA liveA) doneA
  obtain ⟨eventsB, runB⟩ := wrapper_replay_image (after_cube_args_checked fast site) pcB codeB grantsB
    (after_cube_args_grants site b rightsB liveB) doneB
  have same : eventsA = eventsB := by
    rw [replay_observes runA, replay_observes runB, after_cube_args_public site liveA liveB (pcA.trans pcB.symm)]
  exact ⟨eventsA, profile_wrapper_linked runA, profile_wrapper_linked (same.symm ▸ runB), by rw [replay_observes runA, wrapper_observations_length]⟩


open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

theorem after_cube_args_frame (site : AfterCubeSite) {base : Val} (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.argsOffset) (live : s.ms = none) :
    let ready := execute site.args s
    ready.rip = base + BitVec.ofNat 64 site.site.offset ∧ ready.regs.get .rsp = s.regs.get .rsp ∧
      ready.mem = s.mem ∧ ready.ms = none := by
  cases site with
  | add =>
    have facts := add_prepared base s live pc
    exact ⟨facts.2.2.2.2.2.2.1, facts.2.2.2.1, facts.2.2.2.2.1, facts.2.2.2.2.2.1⟩
  | sqrt =>
    have facts := sqrt_prepared s live
    refine ⟨?_, facts.stack, facts.memory, facts.live⟩
    change (execute standardSqrtArgs s).rip = _
    rw [facts.pc, pc, BitVec.add_assoc]; rfl
  | sign =>
    have facts := sign_prepared s live
    refine ⟨?_, facts.stack, facts.memory, facts.live⟩
    change (execute standardSignArgs s).rip = _
    rw [facts.pc, pc, BitVec.add_assoc]; rfl

theorem after_cube_setup_paired (fast : Bool) (site : AfterCubeSite) {base : Val} {rightsA rightsB : Authority}
    {a b : Cpu} (pcA : a.rip = base + BitVec.ofNat 64 site.argsOffset)
    (pcB : b.rip = base + BitVec.ofNat 64 site.argsOffset)
    (codeA : loaded (profileWrapperBytes fast) base a) (codeB : loaded (profileWrapperBytes fast) base b)
    (grantsA : CodeAuthority (profileWrapperBytes fast) base rightsA)
    (grantsB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (callA : PermittedAccesses rightsA (execute site.args a) site.call (callPush (execute site.args a)))
    (callB : PermittedAccesses rightsB (execute site.args b) site.call (callPush (execute site.args b))) :
    ∃ events,
      LinkedReplay (profileWrapperFamily fast base) rightsA a events (step site.call (execute site.args a)) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (step site.call (execute site.args b)) ∧ events.length ≤ 100 := by
  let readyA := execute site.args a
  let readyB := execute site.args b
  obtain ⟨callAtA, stackA, memA, activeA⟩ := after_cube_args_frame site a pcA liveA
  obtain ⟨callAtB, stackB, memB, activeB⟩ := after_cube_args_frame site b pcB liveB
  obtain ⟨events, firstA, firstB, count⟩ := after_cube_args_paired fast site pcA pcB codeA codeB grantsA grantsB
    liveA liveB activeA activeB
  have imageA : loaded (profileWrapperBytes fast) base readyA := by
    intro j inside
    change UInt8.ofBitVec (readyA.mem.read _) = _
    rw [memA]; exact codeA j inside
  have imageB : loaded (profileWrapperBytes fast) base readyB := by
    intro j inside
    change UInt8.ofBitVec (readyB.mem.read _) = _
    rw [memB]; exact codeB j inside
  have edge (s : Cpu) {a : Authority} (hpc : s.rip = base + BitVec.ofNat 64 site.site.offset)
      (image : loaded (profileWrapperBytes fast) base s) (active : s.ms = none)
      (c : PermittedAccesses a s site.call (callPush s)) :
      LinkedReplay (profileWrapperFamily fast base) a s [(s.rip, site.call, callPush s)] (step site.call s) := by
    cases fast with
    | false => exact baseline_after_cube_call s site hpc image active c
    | true => exact adx_after_cube_call s site hpc image active c
  have actualA := edge readyA callAtA imageA activeA callA
  have actualB := edge readyB callAtB imageB activeB callB
  have matchEvents : ([(readyA.rip, site.call, callPush readyA)] : List Event) =
      [(readyB.rip, site.call, callPush readyB)] := by
    change [(readyA.rip, site.call, callPush readyA)] = [(readyB.rip, site.call, callPush readyB)]
    rw [show readyA.rip = _ from callAtA, show readyB.rip = _ from callAtB]
    simp only [callPush, show readyA.regs.get .rsp = _ from stackA,
      show readyB.regs.get .rsp = _ from stackB, sameStack]
  exact ⟨_, firstA.append actualA, firstB.append (matchEvents.symm ▸ actualB), by
    simp only [List.length_append, List.length_singleton, count]
    cases site <;> decide +kernel⟩

end Crypto.BlsG1Uncompress.X86_64
