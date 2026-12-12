import Proofs.BlsFp2MulFpStandard.X86Middle

namespace Crypto.BlsFp2MulFpStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (DataGrants Replay)
open Crypto.HMACSHA256.X86_64 (restoreSlot pop_step popInstruction)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem pop_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (saved : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (bytes : ∀ i < 8 * (slots.length + 1),
      canonical (s.regs.get .rsp + BitVec.ofNat 64 i) = true ∧ a.readable (s.regs.get .rsp + BitVec.ofNat 64 i)) :
    DataGrants a (slots.map popInstruction ++ [⟨.ret, 1⟩]) s := by
  have grant (a : Authority) (p : Val) (fits : ∀ i < 8, canonical (p + BitVec.ofNat 64 i) = true ∧ a.readable (p + BitVec.ofNat 64 i))
      (ev : DataAccess) (here : ev ∈ [⟨false, p, 8⟩]) (addr : Val) (hit : DataByte ev addr) :
      canonical addr = true ∧ (if ev.write then a.writable addr else a.readable addr) := by
    obtain rfl := List.mem_singleton.mp here
    obtain ⟨i, hi, rfl⟩ := hit
    exact fits i hi
  induction slots generalizing s with
  | nil =>
    exact ⟨⟨_, rfl, grant a (s.regs.get .rsp) (fun i hi => bytes i (by simpa using hi))⟩, True.intro⟩
  | cons slot rest ih =>
    simp only [List.map_cons, List.cons_append, DataGrants]
    refine ⟨⟨_, rfl, grant a (s.regs.get .rsp) (fun i hi => bytes i (by simp; omega))⟩, ?_⟩
    rw [pop_step _ _ live]
    apply ih (restoreSlot s slot) (by exact live) (fun q h => saved q (List.mem_cons_of_mem _ h))
    intro i hi
    have sp : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
      rw [restoreSlot, Regs.get_set_ne _ _ _ _ (saved slot List.mem_cons_self), Regs.get_set_same]
    rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact bytes _ (by simp; omega)

theorem leave_grants {sha : Bool} {base : Val} (c : Call sha base) (s : Cpu)
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 24#64)
    (live : s.ms = none) : DataGrants (clipped c) leave s := by
  change DataGrants (clipped c) (reloads.map popInstruction ++ [⟨.ret, 1⟩]) s
  apply pop_grants _ _ reloads live (by decide +kernel)
  intro i fits
  change i < 32 at fits
  by_cases isFrame : i < 24
  · have hit := caller_region_contains_offset _ c.stackExtent (64 + i) (by change 64+i < 88; omega)
    have address : (frame c.cpu).base + BitVec.ofNat 64 (64 + i) =
        s.regs.get .rsp + BitVec.ofNat 64 i := by
      rw [sp, BitVec.ofNat_add]
      change c.cpu.regs.get .rsp - 88#64 + (64#64 + _) = _
      bv_omega
    rw [← address]
    have grant := c.readFrame _ hit
    exact ⟨grant.1, grant.2, .inr (.inl hit)⟩
  · have hit := caller_region_contains_offset _ c.linkExtent (i - 24) (by change i-24 < 8; omega)
    have address : s.regs.get .rsp + BitVec.ofNat 64 i =
        (outerLink c.cpu).base + BitVec.ofNat 64 (i - 24) := by
      rw [sp]
      have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel (Nat.le_of_not_gt isFrame))
      rw [BitVec.ofNat_add] at eq
      change _ + 24#64 = _ at eq
      change _ = c.cpu.regs.get .rsp + _
      bv_omega
    rw [address]
    have grant := c.readLink _ hit
    exact ⟨grant.1, grant.2, .inl (.inr (.inr (.inr (.inr (.inr hit)))))⟩

theorem return_word {sha : Bool} {base : Val} (c : Call sha base) {s : Cpu} {trace : List Event}
    (prior : LinkedReplay (family sha base) (clipped c) c.cpu trace s)
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 24#64) :
    s.mem.readSize .q (s.regs.get .rsp + 24#64) = c.cpu.mem.readSize .q (outerLink c.cpu).base := by
  have address : s.regs.get .rsp + 24#64 = (outerLink c.cpu).base := by
    rw [sp]
    change c.cpu.regs.get .rsp - 24#64 + 24#64 = c.cpu.regs.get .rsp; bv_omega
  rw [address]
  apply Mem.readN_congr _ _ _ 8
  intro j inside
  have hit := caller_region_contains_offset _ c.linkExtent j inside
  exact prior.keeps_unwritable _ (fun grant => grant.2.elim
    (fun f => c.stackLink _ ⟨f, hit⟩) (fun o => c.outputLink _ ⟨o, hit⟩))

theorem tail_segment {sha : Bool} {base : Val} (c : Call sha base) {s : Cpu} {trace : List Event}
    (prior : LinkedReplay (family sha base) (clipped c) c.cpu trace s)
    (pc : s.rip = resume base true) (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 24#64)
    (live : s.ms = none) :
    ∃ tail, Replay (bytes sha) base (clipped c) s leave tail (returned s) ∧
      LinkedReplay (family sha base) (clipped c) s tail (returned s) := by
  have code := prior.keeps_code (wrapper_loaded_authority c) c.wrapperLoaded
  have ret : canonical (s.mem.readSize .q (s.regs.get .rsp + 24#64)) = true := by
    rw [return_word c prior sp]; exact c.canonicalReturn
  obtain ⟨tail, replay, linked⟩ := wrapper_segment (fragments sha).2.2.1 pc code (wrapper_authority c)
    (leave_grants c s sp live) (by rw [leave_effect _ live ret]; exact live)
  rw [leave_effect _ live ret] at replay linked
  exact ⟨tail, replay, linked⟩

theorem tail_memory (s : Cpu) : (returned s).mem = s.mem := rfl

theorem tail_status (s : Cpu) : (returned s).regs.get .rax = s.regs.get .rax := by
  simp (config := {decide := true}) [returned, beforeReturn, reloads, restoreSlot, Regs.get_set_ne]

theorem tail_return (s : Cpu) : (returned s).rip = s.mem.readSize .q (s.regs.get .rsp + 24#64) := by
  simp (config := {decide := true}) [returned, beforeReturn, reloads, restoreSlot,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

end Crypto.BlsFp2MulFpStandard.X86_64
