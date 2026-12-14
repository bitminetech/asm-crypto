import Proofs.KzgChallenge.RISCVHeaderReady

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (Op Replay execute DataGrants)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.RISCV64 (enterCode enteredFrame enteredFrame_pc enteredFrame_reg
  enteredFrame_memory)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)

theorem header_outside {image : Image} {base : Addr} (c : Invocation image base) :
    Qualified.capacityOutside c.cpu := by
  intro i
  have shared : capacityRegion c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have own : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have member := caller_region_contains_offset _ (c.valid _ (List.mem_append_left _ shared)) i.val i.isLt
  have delta := caller_outside_delta _ (c.valid _ (List.mem_append_right _ own)) _
    (fun h => c.borrow _ own _ shared _ ⟨h, member⟩)
  change 592 ≤ (c.cpu.reg 12#5 + BitVec.ofNat 64 i.val - (ownedStack c.cpu).base).toNat at delta
  have rel : c.cpu.reg 2#5 - 112#64 = (ownedStack c.cpu).base + BitVec.ofNat 64 480 := by
    change _ = c.cpu.reg 2#5 - 592#64 + 480#64
    bv_omega
  rw [rel, copy_offset_distance _ _ _ (by omega)]
  omega

theorem capacity_ready {image : Image} {base : Addr} (c : Invocation image base) :
    DataGrants (fragmentOps image .capacity) (framed c.cpu) := by
  have shared : capacityRegion c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have h := caller_region_read c.cpu.mem _ (c.valid _ (List.mem_append_left _ shared))
    (fun p hit => c.readable p (.inl ⟨_, shared, hit⟩)) 0 8 (by change _ ≤ 8; decide)
  have read : (framed c.cpu).mem.canRead (c.cpu.reg 12#5) 8 = true := by
    rw [framed, enteredFrame_memory]
    apply writeWords_canRead
    simpa [capacityRegion] using h
  have ha := c.aligned (workRegion c.cpu) (by simp)
  change (c.cpu.reg 12#5 + 8#64).toNat % 8 = 0 at ha
  rw [BitVec.toNat_add] at ha
  have align : (c.cpu.reg 12#5).toNat % 8 = 0 := by
    change ((c.cpu.reg 12#5).toNat + 8) % 2 ^ 64 % 8 = 0 at ha
    omega
  rw [(Qualified.capacity_ops image).1]
  refine ⟨?_, rfl, rfl, rfl, trivial⟩
  change [Access.read ((framed c.cpu).reg 12#5 + 0#64) .double].all
    (Access.permitted (framed c.cpu).mem) = true
  rw [BitVec.add_zero, framed, enteredFrame_reg _ _ _ (by decide)]
  simp [Access.permitted, Crypto.RISCV64.Width.bytes, align, framed] at read ⊢
  exact read

def entryPrefix (image : Image) : List Op :=
  fragmentOps image .save ++ fragmentOps image .capacity

theorem prefix_replay {image : Image} {base : Addr} (c : Invocation image base) :
    ∃ events, Replay image.chunks base c.cpu (entryPrefix image) events (Qualified.passed (framed c.cpu)) := by
  have ops : fragmentOps image .save = ((enterCode .key).map fun op => Op.core (.core op)) := by
    cases image <;> decide +kernel
  obtain ⟨ev, run⟩ := fetched_fragment image base .save c.cpu
    (by simpa [Fragment.offset] using c.pc) c.wrapper c.wrapper_grants (by rw [ops]; exact prologue_grants c)
  obtain ⟨code, grants⟩ := run.keeps_code c.wrapper c.wrapper_grants
  obtain ⟨eg, branch⟩ := fetched_fragment image base .capacity _ (by
      rw [Qualified.save_execution, enteredFrame_pc, c.pc]; rfl) code grants (by
      rw [Qualified.save_execution]; exact capacity_ready c)
  have both := run.append branch
  rw [show execute (fragmentOps image .capacity) (execute (fragmentOps image .save) c.cpu) =
      Qualified.passed (framed c.cpu) from Qualified.enough_effect image c.cpu (header_outside c) c.enough] at both
  exact ⟨_, both⟩

end Crypto.Kzg.Challenge.RISCV64
