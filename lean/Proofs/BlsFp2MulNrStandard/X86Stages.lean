import Proofs.BlsFp2MulNrStandard.X86ChildResources
import Proofs.BlsG1Add.X86StandardWrapperFrame

namespace Crypto.BlsFp2MulNrStandard.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append loaded Replay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Add.Standard.X86_64 (push_grants)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveRegister)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem frame_write {sha : Bool} {base : Val} (c : Call sha base) {off : Nat} (inside : off < 32) :
    let p := (frame c.cpu).base + BitVec.ofNat 64 off
    canonical p = true ∧ (clipped c).writable p := by
  have held := caller_region_contains_offset _ c.stackExtent off inside
  have grant := c.writeFrame _ held
  exact ⟨grant.1, grant.2, .inl held⟩

theorem enter_grants {sha : Bool} {base : Val} (c : Call sha base) :
    DataGrants (clipped c) enter c.cpu := by
  change DataGrants (clipped c) (_ ++ keepPointers) c.cpu
  rw [data_grants_append]
  refine ⟨push_grants _ _ spills c.live ?_, ?_⟩
  · intro i fits j byte _
    change i < 24 at fits
    have address :
        c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
          (frame c.cpu).base + BitVec.ofNat 64 (24 - i + j) := by
      change _ = c.cpu.regs.get .rsp - 32#64 + _
      have hi : i ≤ 24 := by omega
      have he := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel hi)
      rw [BitVec.ofNat_add] at he
      simp only [BitVec.ofNat_add]
      bv_omega
    rw [address]
    exact frame_write c (by omega)
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩⟩⟩

theorem entry_live (s : Cpu) : (entered s).ms = s.ms := rfl

theorem entry_segment {sha : Bool} {base : Val} (c : Call sha base) :
    ∃ trace, Replay (bytes sha) base (clipped c) c.cpu enter trace (entered c.cpu) ∧
      LinkedReplay (family sha base) (clipped c) c.cpu trace (entered c.cpu) := by
  obtain ⟨trace, proof, replay⟩ := wrapper_segment (fragments sha).1 (by simpa using c.pc)
    c.wrapperLoaded (wrapper_authority c) (enter_grants c)
    (by rw [enter_effect _ c.live, entry_live, c.live])
  rw [enter_effect _ c.live] at proof replay
  exact ⟨trace, proof, replay⟩

theorem branch_grants {sha : Bool} {base : Val} (c : Call sha base) (hi : Bool) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (callOffset hi))
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 24#64) :
    PermittedAccesses (clipped c) s (branch sha hi (callOffset hi)) (callEvent sha hi s).2.2 := by
  refine ⟨?_, ?_⟩
  · rintro p ⟨j, fits, rfl⟩
    change j < 5 at fits
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (wrapper_authority c).code _ (by rw [wrapper_code_size]; cases hi <;> simp [callOffset] <;> omega)
  · intro access hit p inside
    obtain rfl := List.mem_singleton.mp hit
    obtain ⟨j, hj, rfl⟩ := inside
    change j < 8 at hj
    have slot : s.regs.get .rsp - 8#64 = (frame c.cpu).base := by
      rw [sp]; simp [frame, BitVec.sub_sub]
    rw [slot]
    exact frame_write c (by omega)

theorem child_target {sha : Bool} {base : Val} (c : Call sha base) (hi : Bool) :
    canonical (childBase sha base hi) = true := by
  cases hi
  · have hit := caller_region_contains_offset _ (c.scalarExtent false) 0 (by change 0 < 195; decide)
    simp [scalarRegion, Crypto.BlsFpSub.X86_64.Standard.codeRegion] at hit
    exact (c.execScalar false _ hit).1
  · have hit := caller_region_contains_offset _ (c.scalarExtent true) 0 (by change 0 < 185; decide)
    simp [scalarRegion, Crypto.BlsFpAdd.X86_64.Standard.codeRegion] at hit
    exact (c.execScalar true _ hit).1

theorem resume_target {sha : Bool} {base : Val} (c : Call sha base) (hi : Bool) :
    canonical (resume base hi) = true := by
  have hit := caller_region_contains_offset _ c.wrapperExtent (callOffset hi + 5) (by change callOffset hi + 5 < 47; cases hi <;> decide)
  exact (c.execWrapper _ hit).1

end Crypto.BlsFp2MulNrStandard.X86_64
