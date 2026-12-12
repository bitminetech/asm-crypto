import Proofs.BlsFp6AddStandard.X86Resources
import Proofs.BlsFp2AddStandard.X86Stages
import Proofs.BlsG1Add.X86StandardWrapperFrame

namespace Crypto.BlsFp6AddStandard.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append loaded Replay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Add.Standard.X86_64 (push_grants)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Add.X86_64 (args withArguments args_effect remembered keepPointers)
open Crypto.HMACSHA256.X86_64 (saveRegister)
open Crypto.BlsFp2AddStandard.X86_64 (enter entered spills enter_effect entry_pc enter_stack)

set_option maxRecDepth 10000

theorem frame_write {sha : Bool} {base : Val} (c : Call sha base) {off : Nat} (inside : off < 64) :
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
          (frame c.cpu).base + BitVec.ofNat 64 (56 - i + j) := by
      change _ = c.cpu.regs.get .rsp - 64#64 + _
      have hi : i ≤ 56 := by omega
      have he := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel hi)
      rw [BitVec.ofNat_add] at he
      simp only [BitVec.ofNat_add]
      bv_omega
    rw [address]
    exact frame_write c (by omega)
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

theorem entry_live (s : Cpu) : (entered s).ms = s.ms := rfl

theorem entry_segment {sha : Bool} {base : Val} (c : Call sha base) :
    ∃ trace, Replay (bytes sha) base (clipped c) c.cpu enter trace (entered c.cpu) ∧
      LinkedReplay (family sha base) (clipped c) c.cpu trace (entered c.cpu) := by
  obtain ⟨trace, proof, replay⟩ := wrapper_segment (fragments sha).1 (by simpa using c.pc)
    c.wrapperLoaded (wrapper_authority c) (enter_grants c)
    (by rw [enter_effect _ c.live, entry_live, c.live])
  rw [enter_effect _ c.live] at proof replay
  exact ⟨trace, proof, replay⟩


def callOffset (i : Fin 3) : Nat := if i = 0 then 13 else if i = 1 then 31 else 58
def resume (base : Val) (i : Fin 3) : Val := base + BitVec.ofNat 64 (callOffset i + 5)

def invoked (sha : Bool) (base : Val) (i : Fin 3) (s : Cpu) : Cpu :=
  let slot := s.regs.get .rsp - 8#64
  { s with
    regs := s.regs.set .rsp slot
    mem := s.mem.writeSize .q slot (resume base i)
    rip := childBase sha base }

theorem branch_effect (sha : Bool) (base : Val) (i : Fin 3) (s : Cpu)
    (live : s.ms = none) (atBranch : s.rip = base + BitVec.ofNat 64 (callOffset i))
    (target : canonical (childBase sha base) = true) :
    step (branch sha (callOffset i)) s = invoked sha base i s := by
  have dest : s.rip + 5#64 +
      BitVec.ofInt 64 (childDelta sha - (callOffset i : Int) - 5) = childBase sha base := by
    cases sha <;> fin_cases i <;> simp [atBranch, callOffset, childBase, childDelta,
      Image.x86ChildDelta, Image.x86ShaChildDelta, BitVec.add_assoc]
  have returned : s.rip + 5#64 = resume base i := by
    simp [atBranch, resume, BitVec.ofNat_add, BitVec.add_assoc]
  have safe : canonical (s.rip + 5#64 + BitVec.ofInt 64 (childDelta sha - (callOffset i : Int) - 5)) =
      true := dest ▸ target
  rw [branch, step_call_rel _ live safe, invoked, dest, returned]
  rfl

theorem branch_link (sha : Bool) (base : Val) (i : Fin 3) (s : Cpu) :
    (invoked sha base i s).mem.readSize .q ((invoked sha base i s).regs.get .rsp) = resume base i := by
  simp only [invoked, Regs.get_set_same]
  exact readSize_writeSize_q _ _ _

theorem branch_preserves_reg (sha : Bool) (base : Val) (i : Fin 3) (s : Cpu) (r : GPR) (other : r ≠ .rsp) :
    (invoked sha base i s).regs.get r = s.regs.get r := by
  simp [invoked, Regs.get_set_ne, Ne.symm other]

theorem branch_grants {sha : Bool} {base : Val} (c : Call sha base) (i : Fin 3) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (callOffset i))
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 24#64) :
    PermittedAccesses (clipped c) s (branch sha (callOffset i)) (callEvent sha (callOffset i) s).2.2 := by
  refine ⟨?_, ?_⟩
  · rintro p ⟨j, fits, rfl⟩
    change j < 5 at fits
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (wrapper_authority c).code _ (by rw [wrapper_code_size]; fin_cases i <;> simp [callOffset] <;> omega)
  · intro access hit p inside
    obtain rfl := List.mem_singleton.mp hit
    obtain ⟨j, hj, rfl⟩ := inside
    change j < 8 at hj
    have slot : s.regs.get .rsp - 8#64 = (frame c.cpu).base + BitVec.ofNat 64 32 := by
      rw [sp]; simp [frame, BitVec.sub_sub]; bv_omega
    rw [slot, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame_write c (by omega)

theorem child_target {sha : Bool} {base : Val} (c : Call sha base) :
    canonical (childBase sha base) = true := by
  have hit := caller_region_contains_offset _ c.childExtent 0 (by change 0 < 41; decide)
  exact (c.execChild _ (by simpa [childRegion, Crypto.BlsFp2AddStandard.X86_64.wrapperRegion] using hit)).1

theorem resume_target {sha : Bool} {base : Val} (c : Call sha base) (i : Fin 3) :
    canonical (resume base i) = true := by
  have hit := caller_region_contains_offset _ c.wrapperExtent (callOffset i + 5)
    (by change callOffset i + 5 < 68; fin_cases i <;> decide)
  exact (c.execWrapper _ hit).1

end Crypto.BlsFp6AddStandard.X86_64
