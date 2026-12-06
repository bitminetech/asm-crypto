import Proofs.KzgChallenge.RISCVHashSchedule
import Proofs.KzgChallenge.RISCVAfterHash

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

structure FullInvocation.Placement {image : Image} {base : Addr} (c : FullInvocation image base) : Prop where
  ram : ∀ r ∈ sharedRegions image base c.cpu ++ exclusiveRegions c.cpu, RAMWindow r.base r.bytes
  hashExecutable : c.cpu.mem.canExec (hashTarget image base) (codeEnd + 2) = true
  digestExecutable : ∀ i : Crypto.Kzg.FrFromDigest.RISCV64.Image,
    c.cpu.mem.canExec (Crypto.Kzg.FrFromDigest.RISCV64.imageRegion (digestBase image base) i).base
      (Crypto.Kzg.FrFromDigest.RISCV64.imageRegion (digestBase image base) i).bytes = true

theorem sha_placement {image : Image} {base : Addr} {c : FullInvocation image base}
    {w entry out : CPU} {ops : List Crypto.Poly1305.RISCV64.Op} {events sha : List (List Access)}
    (h : HashPath c.toInvocation w ops events sha entry out) (place : c.Placement) :
    CallerPlacement (hashTarget image base) entry 131200 ∧
    (∀ p, (callBorrow (hashTarget image base) entry 131200).protected p →
      (scope image base c.cpu).protected p) := by
  have stack : entryStack entry = (ownedStack c.cpu).base := by
    unfold entryStack ownedStack
    change entry.reg 2#5 - 480#64 = c.cpu.reg 2#5 - 592#64
    rw [h.abi.stack, BitVec.sub_sub]
    rfl
  have workMem : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have stackMem : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have shaMem : callerImage (hashTarget image base) ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have work := place.ram _ (List.mem_append_right _ workMem)
  have onStack := place.ram _ (List.mem_append_right _ stackMem)
  have code := place.ram _ (List.mem_append_left _ shaMem)
  have outAddr : entry.reg 11 = (workRegion c.cpu).base + BitVec.ofNat 64 131200 := h.abi.output
  have inputAddr : entry.reg 10 = (workRegion c.cpu).base := h.abi.input
  have zeroWork : (regionSlice (workRegion c.cpu) 0 131200 : Region) =
      ⟨(workRegion c.cpu).base, 131200⟩ := by unfold regionSlice; simp
  have zeroStack : (regionSlice (ownedStack c.cpu) 0 480 : Region) =
      ⟨(ownedStack c.cpu).base, 480⟩ := by unfold regionSlice; simp
  constructor
  · constructor
    · rw [inputAddr]
      exact work.prefix (by change 131200 ≤ 131232; decide)
    · rw [outAddr]
      exact work.offset (k := 131200) (size := 32) (by change 131200 + 32 ≤ 131232; decide) (by decide)
    · rw [stack]
      exact onStack.prefix (by change 480 ≤ 592; decide)
    · exact code
    · unfold Arm64.Memory.canExec
      rw [allPerm_eq_of_perm (replay_permissions h.wrapper) (·.x) _ _]
      exact place.hashExecutable
  · intro p member
    have workValid := c.valid _ (List.mem_append_right _ workMem)
    have stackValid := c.valid _ (List.mem_append_right _ stackMem)
    rcases member with (input | text) | (stackHit | output)
    · right
      refine ⟨_, workMem, ?_⟩
      apply regionSlice_inside _ 0 131200 workValid (by change _ ≤ 131232; decide) p
      simpa only [callerInput, inputAddr, zeroWork] using input
    · exact .inl ⟨_, shaMem, text⟩
    · right
      refine ⟨_, stackMem, ?_⟩
      apply regionSlice_inside _ 0 480 stackValid (by change _ ≤ 592; decide) p
      simpa only [callerStack, stack, zeroStack] using stackHit
    · exact .inr ⟨_, workMem, regionSlice_inside _ 131200 32 workValid (by change _ ≤ 131232; decide) p
        (by simpa only [callerOutput, outAddr, regionSlice] using output)⟩

end Crypto.Kzg.Challenge.RISCV64
