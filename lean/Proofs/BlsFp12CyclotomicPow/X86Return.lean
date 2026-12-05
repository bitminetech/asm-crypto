import Proofs.BlsFp12CyclotomicPow.X86Entry

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 3500000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte Event byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction pop_step restoreSlot releaseFrame release_step
  return_run restoredState restored_stack_and_link restored_register restored_live pushedMemory savedBase savedOffset frame_saved_word frame_saved_memory)

theorem return_partition : release = returnCode 8#64 4 := rfl

private theorem pop_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (saved : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (bytes : ∀ i < 8 * (slots.length + 1),
      X86.canonical (s.regs.get .rsp + BitVec.ofNat 64 i) = true ∧ a.readable (s.regs.get .rsp + BitVec.ofNat 64 i)) :
    Grants a (slots.map popInstruction ++ [⟨.ret, 1⟩]) s := by
  have grant (a : Authority) (p : Val) (fits : ∀ i < 8, X86.canonical (p + BitVec.ofNat 64 i) = true ∧ a.readable (p + BitVec.ofNat 64 i))
      (ev : DataAccess) (here : ev ∈ [⟨false, p, 8⟩]) (addr : Val) (hit : DataByte ev addr) :
      X86.canonical addr = true ∧ (if ev.write then a.writable addr else a.readable addr) := by
    obtain rfl := List.mem_singleton.mp here
    obtain ⟨i, hi, rfl⟩ := hit
    exact fits i hi
  induction slots generalizing s with
  | nil =>
    exact ⟨⟨_, rfl, grant a (s.regs.get .rsp) (fun i hi => bytes i (by simpa using hi))⟩, True.intro⟩
  | cons slot rest ih =>
    simp only [List.map_cons, List.cons_append, Grants]
    refine ⟨⟨_, rfl, grant a (s.regs.get .rsp) (fun i hi => bytes i (by simp; omega))⟩, ?_⟩
    rw [pop_step _ _ live]
    apply ih (restoreSlot s slot) (by exact live) (fun q h => saved q (List.mem_cons_of_mem _ h))
    intro i hi
    have sp : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
      rw [restoreSlot, Regs.get_set_ne _ _ _ _ (saved slot List.mem_cons_self), Regs.get_set_same]
    rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact bytes _ (by simp; omega)

theorem leave_grants {base : Val} (c : Invocation base) {q : Cpu} (live : q.ms = none)
    (stack : q.regs.get .rsp = c.cpu.regs.get .rsp - 56#64) :
    Grants c.authority (returnCode 8#64 4) q := by
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ live]
  apply pop_grants c.authority _ returnSlots (by exact live) (by decide +kernel)
  intro i fits
  have limit : i < 56 := fits
  have sp : (releaseFrame q 8#64 4).regs.get .rsp = (X86_64.stack c.cpu).base + 2376#64 := by
    rw [releaseFrame, Regs.get_set_same, stack]
    change c.cpu.regs.get .rsp - 56#64 + 8#64 = c.cpu.regs.get .rsp - 2424#64 + 2376#64
    bv_omega
  rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 2376 = 2376#64 from rfl, ← BitVec.ofNat_add]
  by_cases spill : i < 48
  · exact c.readStack _ (caller_region_contains_offset _ c.stackValid _ (by change 2376 + i < 2424; omega))
  · have link : (X86_64.stack c.cpu).base + BitVec.ofNat 64 (2376 + i) =
        (link c.cpu).base + BitVec.ofNat 64 (i - 48) := by
      apply BitVec.eq_of_toNat_eq
      simp only [X86_64.stack, link, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [link]
    exact c.readLink _ (caller_region_contains_offset _ c.linkValid _ (by change i - 48 < 8; omega))

structure ReturnReady {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64
  live : s.ms = none
  link : s.mem.readSize .q (link c.cpu).base = c.cpu.mem.readSize .q (link c.cpu).base
  preserved : ∀ p, (savedArea c.cpu).Contains p → s.mem.read p = (pushedMemory c.cpu 6).read p

structure Returned (original before out : Cpu) : Prop where
  pc : out.rip = original.mem.readSize .q (link original).base
  sp : out.regs.get .rsp = original.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = original.regs.get (savedReg i)
  live : out.ms = none
  memory : out.mem = before.mem

theorem read64_agree (m n : Mem) (p : Val)
    (bytes : ∀ i : Fin 8, m.read (p + BitVec.ofNat 64 i.val) = n.read (p + BitVec.ofNat 64 i.val)) :
    m.readSize .q p = n.readSize .q p := by
  rw [byteView_read64, byteView_read64]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells _
  intro i
  simp only [byteView, Arm64.Memory.ofFn, bytes]

theorem return_effect {base : Val} (c : Invocation base) {s : Cpu} (ready : ReturnReady c s) :
    Returned c.cpu s (execute release s) := by
  have eq : s.regs.get .rsp + 8#64 + 48#64 = (link c.cpu).base := by
    rw [ready.stack]
    change c.cpu.regs.get .rsp - 56#64 + 8#64 + 48#64 = c.cpu.regs.get .rsp
    bv_omega
  have canonicalReturn : canonical (s.mem.readSize .q (s.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [eq, ready.link]
    exact c.returnCanonical
  rw [return_partition, Crypto.Poly1305.X86_64.caller_leave_execution _ _ _ ready.live canonicalReturn]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link s 8#64 4
  refine ⟨by rw [pc, eq, ready.link], ?_, ?_, (restored_live ..).trans ready.live, memory⟩
  · rw [sp, ready.stack]
    bv_omega
  · intro i
    rw [restored_register]
    have addr : s.regs.get .rsp + 8#64 + BitVec.ofNat 64 (8 * (5 - i.val)) =
        (savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i) := by
      rw [ready.stack, savedArea_base]
      unfold savedBase savedOffset
      bv_omega
    rw [addr]
    have agreement : s.mem.readSize .q ((savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i)) =
        (pushedMemory c.cpu 6).readSize .q ((savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i)) := by
      apply read64_agree
      intro j
      apply ready.preserved
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (savedArea_valid c) _ (by
        change savedOffset i + j.val < 48
        have := i.isLt; have := j.isLt
        unfold savedOffset
        omega)
    rw [agreement, savedArea_base, ← frame_saved_memory .entry]
    exact frame_saved_word .entry c.cpu i

theorem return_run_at {base : Val} (c : Invocation base) {s : Cpu} (ready : ReturnReady c s)
    (placed : Placed c.cpu s c.authority)
    (pc : s.rip = c.cpu.rip + 0x22c#64 ∨ s.rip = c.cpu.rip + 0x669#64) :
    Path c.cpu c.authority s (observations release s) (execute release s) ∧ Returned c.cpu s (execute release s) := by
  have result := return_effect c ready
  have permissions : Grants c.authority release s := by
    rw [return_partition]
    exact leave_grants c ready.live ready.stack
  rcases pc with early | late
  · have run := scalar_observations scalarFragments.2.2.2.2.1 early permissions result.live placed
    exact ⟨by simpa using Path.wrapper run (.nil _), result⟩
  · have run := scalar_observations scalarFragments.2.2.2.2.2 late permissions result.live placed
    exact ⟨by simpa using Path.wrapper run (.nil _), result⟩

end Crypto.BlsFp12CyclotomicPow.X86_64
