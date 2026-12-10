import Proofs.BlsG1Uncompress.X86InfinityStores

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)

def infinityJump : Instr := ⟨.jmp (.rel 0x2bc), 5⟩

theorem infinity_jump_checked : checkFragment 0x112 [infinityJump] = true := by decide +kernel

theorem infinity_jump_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + 0x2bc#64) = true) :
    step infinityJump s = {s with rip := s.rip + 5#64 + 0x2bc#64} := by
  have target' : canonical (s.rip + 705#64) = true := by simpa [BitVec.add_assoc] using target
  simp [infinityJump, step, Cpu.stopped, live, Cpu.setRipChecked, Cpu.setRip, target', BitVec.add_assoc]

private theorem jump_grants (rights : Authority) (s : Cpu) : DataGrants rights [infinityJump] s := by
  simp [DataGrants, infinityJump, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem paired_infinity_jump {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x112#64) (pcB : b.rip = base + 0x112#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none) (target : canonical (base + 0x3d3#64) = true) :
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (step infinityJump a) ∧
      LinkedReplay (wrapperFamily base) rightsB b events (step infinityJump b) ∧
      (step infinityJump a).rip = base + 0x3d3#64 ∧ (step infinityJump b).rip = base + 0x3d3#64 := by
  have destA : canonical (a.rip + 5#64 + 0x2bc#64) = true := by
    rw [pcA]; simpa only [BitVec.add_assoc, show 0x112#64 + (5#64 + 0x2bc#64) = 0x3d3#64 from by decide] using target
  have destB : canonical (b.rip + 5#64 + 0x2bc#64) = true := by
    rw [pcB]; simpa only [BitVec.add_assoc, show 0x112#64 + (5#64 + 0x2bc#64) = 0x3d3#64 from by decide] using target
  have effectA := infinity_jump_effect a liveA destA
  have effectB := infinity_jump_effect b liveB destB
  have aliveA : (execute [infinityJump] a).ms = none := by change (step infinityJump a).ms = none; rw [effectA]; exact liveA
  have aliveB : (execute [infinityJump] b).ms = none := by change (step infinityJump b).ms = none; rw [effectB]; exact liveB
  obtain ⟨ea, runA⟩ := wrapper_replay infinity_jump_checked pcA imageA entryA (jump_grants rightsA a) aliveA
  obtain ⟨eb, runB⟩ := wrapper_replay infinity_jump_checked pcB imageB entryB (jump_grants rightsB b) aliveB
  have same : ea = eb := by
    rw [replay_observes runA, replay_observes runB]
    simp [observations, infinityJump, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, pcA, pcB]
  have nextA : (step infinityJump a).rip = base + 0x3d3#64 := by rw [effectA, pcA]; simp [BitVec.add_assoc]
  have nextB : (step infinityJump b).rip = base + 0x3d3#64 := by rw [effectB, pcB]; simp [BitVec.add_assoc]
  exact ⟨ea, replay_linked runA, same ▸ replay_linked runB, nextA, nextB⟩

end Crypto.BlsG1Uncompress.X86_64
