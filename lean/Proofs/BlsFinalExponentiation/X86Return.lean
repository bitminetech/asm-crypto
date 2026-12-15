import Proofs.BlsFinalExponentiation.X86Entry

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 2000000

namespace Crypto.BlsFinalExponentiation.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte Event byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction pop_step restoreSlot releaseFrame release_step
  return_run restoredState restored_stack_and_link restored_register restored_live pushedMemory savedBase savedOffset frame_saved_word frame_saved_memory)


open Crypto.BlsFp12CyclotomicPow.X86_64 (read64_agree)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (caller_return_public)

theorem savedArea_base (s : Cpu) : (saves s).base = savedBase s := rfl

theorem savedArea_valid {base : Val} (c : Invocation base) : (saves c.cpu).Valid :=
  Crypto.HMACSHA256.stackRegion_valid _ _ (Nat.le_trans (by decide : 48 ≤ 3624) c.available)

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
  have sp : (releaseFrame q 8#64 4).regs.get .rsp = (X86_64.stack c.cpu).base + 3576#64 := by
    rw [releaseFrame, Regs.get_set_same, stack]
    change c.cpu.regs.get .rsp - 56#64 + 8#64 = c.cpu.regs.get .rsp - 3624#64 + 3576#64
    bv_omega
  rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 3576 = 3576#64 from rfl, ← BitVec.ofNat_add]
  by_cases spill : i < 48
  · exact c.readExclusive _ (.inl (caller_region_contains_offset _ c.stackValid _ (by change 3576 + i < 3624; omega)))
  · have link : (X86_64.stack c.cpu).base + BitVec.ofNat 64 (3576 + i) =
        (returnSlot c.cpu).base + BitVec.ofNat 64 (i - 48) := by
      apply BitVec.eq_of_toNat_eq
      simp only [X86_64.stack, Crypto.HMACSHA256.stackRegion, returnSlot, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [link]
    exact c.readLink _ (caller_region_contains_offset _ c.linkValid _ (by change i - 48 < 8; omega))

structure ReturnReady {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64
  live : s.ms = none
  link : s.mem.readSize .q (returnSlot c.cpu).base = c.cpu.mem.readSize .q (returnSlot c.cpu).base
  preserved : ∀ p, (saves c.cpu).Contains p → s.mem.read p = (pushedMemory c.cpu 6).read p

structure Restored (original before out : Cpu) : Prop where
  pc : out.rip = original.mem.readSize .q (returnSlot original).base
  sp : out.regs.get .rsp = original.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = original.regs.get (savedReg i)
  live : out.ms = none
  memory : out.mem = before.mem
  status : out.regs.get .rax = before.regs.get .rax

theorem tail_effect {base : Val} (c : Invocation base) {s : Cpu} (ready : ReturnReady c s)
    :
    Restored c.cpu s (execute (returnCode 8#64 4) s) := by
  have eq : s.regs.get .rsp + 8#64 + 48#64 = (returnSlot c.cpu).base := by
    rw [ready.stack]
    change c.cpu.regs.get .rsp - 56#64 + 8#64 + 48#64 = c.cpu.regs.get .rsp
    bv_omega
  have canonicalReturn : canonical (s.mem.readSize .q (s.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [eq, ready.link]
    exact c.returnCanonical
  rw [Crypto.Poly1305.X86_64.caller_leave_execution _ _ _ ready.live canonicalReturn]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link s 8#64 4
  refine ⟨by rw [pc, eq, ready.link], ?_, ?_, (restored_live ..).trans ready.live, memory, Crypto.HMACSHA256.X86_64.restored_status ..⟩
  · rw [sp, ready.stack]
    bv_omega
  · intro i
    rw [restored_register]
    have addr : s.regs.get .rsp + 8#64 + BitVec.ofNat 64 (8 * (5 - i.val)) =
        (saves c.cpu).base + BitVec.ofNat 64 (savedOffset i) := by
      rw [ready.stack, savedArea_base]
      unfold savedBase savedOffset
      bv_omega
    rw [addr]
    have agreement : s.mem.readSize .q ((saves c.cpu).base + BitVec.ofNat 64 (savedOffset i)) =
        (pushedMemory c.cpu 6).readSize .q ((saves c.cpu).base + BitVec.ofNat 64 (savedOffset i)) := by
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


def finish (s : Cpu) := execute (returnCode 8#64 4) s

theorem return_run_at {base : Val} (c : Invocation base) {s : Cpu} (ready : ReturnReady c s)
    (pc : s.rip = c.cpu.rip + 463#64) (placed : Placed c.cpu s c.authority) :
    LinkedReplay (wrapperFamily c.cpu.rip) c.authority s (observations (returnCode 8#64 4) s) (finish s) :=
  replay_exact (scalar_ready (off := 463) (fragments hasADX).2.2.2.2 pc
    (leave_grants c ready.live ready.stack) (tail_effect c ready).live) placed

omit [FeatureProfile] in
theorem return_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    observations (returnCode 8#64 4) s = observations (returnCode 8#64 4) t := by
  have scalar := all_scalar (returnCode 8#64 4) (by decide +kernel)
  exact (scalar_bridge _ s scalar).trans ((caller_return_public _ _ pc sp ls lt).trans
    (scalar_bridge _ t scalar).symm)

end Crypto.BlsFinalExponentiation.X86_64
