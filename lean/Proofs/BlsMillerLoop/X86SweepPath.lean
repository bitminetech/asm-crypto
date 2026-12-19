import Proofs.BlsMillerLoop.X86Sweep

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

omit [FeatureProfile] in
theorem bump_grants (s : Cpu) (auth : Authority) (live : s.ms = none)
    (read : ∀ j < 8, CanRead auth (s.regs.get .rsp + BitVec.ofNat 64 j))
    (write : ∀ j < 8, CanWrite auth (s.regs.get .rsp + BitVec.ofNat 64 j)) :
    Grants auth bump s := by
  refine ⟨⟨[],rfl,by simp⟩,⟨[⟨false,s.regs.get .rsp,8⟩,⟨true,s.regs.get .rsp,8⟩],?_,?_⟩,trivial⟩
  · rw [step_add_reg_op .q .r15 false (.imm 576#64) live rfl]
    simp (config := {decide := true}) [observed,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,Regs.get_set_ne]
  · intro e h p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · obtain ⟨j,hj,rfl⟩ := hp
      exact read j hj
    · obtain ⟨j,hj,rfl⟩ := hp
      exact write j hj

theorem Sweep.replay (phase : Sweep) {start : Cpu} {auth : Authority} {s : X86.Cpu} (live : s.ms = none)
    (loaded : Placed start s auth) (pc : s.rip = start.rip + BitVec.ofNat 64 phase.bumpAt)
    (read : ∀ j < 8, CanRead auth (s.regs.get .rsp + BitVec.ofNat 64 j))
    (write : ∀ j < 8, CanWrite auth (s.regs.get .rsp + BitVec.ofNat 64 j)) :
    LinkedReplay (wrapper start.rip) auth s (phase.events s) (phase.advance s) := by
  obtain ⟨first,branch,fits,bound⟩ := phase.checks
  let t := execute bump s
  obtain ⟨_,_,_,pos,_,ok,_⟩ := bumped s live
  have next : t.rip = start.rip + BitVec.ofNat 64 phase.branchAt := by
    unfold t
    rw [pos,pc,BitVec.add_assoc,phase.positions.1]
  have front := scalar_observations first pc (bump_grants s auth live read write) ok loaded
  have back := step_at (LinkedReplay.placed front loaded) ok next fits bound branch
    (.branch .ne (-BitVec.ofNat 64 phase.distance) phase.width rfl)
    (show observed t phase.jump = some [] from rfl) (by simp)
  exact front.append back

#print axioms bump_grants
#print axioms Sweep.replay

end Crypto.BlsMillerLoop.X86_64
