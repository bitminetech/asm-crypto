import Proofs.BlsFpPow.ARMStandardOne
import Proofs.BlsFpPow.ARMStandardRounds

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_outside)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFpPow.ARM64 (copy48 CopyAccess read_copy fullStack copy_argument_frame)
open Crypto.BlsFpPow (power_zero encoded_one)
open EthLib.Cryptography.Bls (Fp)

def zeroJump : Instr := .b 216#64

theorem zero_copy_bytes : Checked 196 copy48 := by decide +kernel
theorem zero_jump_bytes : Checked 220 [zeroJump] := by decide +kernel

structure ZeroPrefix {base : Word} (c : Invocation base) (s : State) (a : Fp) : Prop where
  work : WorkingMemory c s
  live : s.status = .Running
  pc : s.pc = base + 220#64
  destination : s.readReg64 .x19 = (outputArea c.cpu).base
  address : s.readReg64 .x20 = (exponentArea c.cpu).base
  acc : (readWords s.mem (slot c.cpu 0).base).value = powerValue a 0
  table : ∀ j : Fin 16, 0 < j.val →
    (readWords s.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem zero_copy_prefix {base : Word} (c : Invocation base) {s : State} (a : Fp)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 184#64)
    (destination : s.readReg64 .x19 = (outputArea c.cpu).base)
    (address : s.readReg64 .x20 = (exponentArea c.cpu).base)
    (table : ∀ j : Fin 16, 0 < j.val →
      (readWords s.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ ZeroPrefix c out a := by
  let ready := runDecoded (pointAtOne 184 0) s
  let copied := runDecoded copy48 ready
  let out := copied
  have ptr := one_pointers s base 184 0 pc
  have workReady := work.move ptr.memory ptr.stack
  have apart : (fullStack c.cpu).Disjoint (oneArea base) := fun p h =>
    c.constantsDisjoint p (.inr h.1) (.inl h.2)
  have separate : (slot c.cpu 0).Disjoint (oneArea base) := fun p h =>
    apart p ⟨slot_in_stack c 0 h.1, h.2⟩
  have source : pairSource ready = (oneArea base).base := ptr.source
  have target : pairTarget ready = (slot c.cpu 0).base := by
    rw [ptr.target, slot_base, work.stack]; simp
  have grants : CopyAccess ready (slot c.cpu 0).base (oneArea base).base := by
    refine ⟨slot_valid c 0, c.validOne, .inr separate, ?_, ?_⟩
    · intro k
      exact workReady.readable _ _ (caller_region_read _ _ c.validOne c.oneRead _ _ (by change _ ≤ 48; have := k.isLt; omega))
    · intro k
      exact workReady.stackWrite _ (slot_valid c 0) (fun _ => slot_in_stack c 0) _ (by change _ ≤ 48; have := k.isLt; omega)
  have result := grants.effect target source
  have readyLive : ready.status = .Running := ptr.status.trans live
  have copiedLive : copied.status = .Running := result.live.trans readyLive
  have readyPC : ready.pc = base + 196#64 := by rw [ptr.pc, pc]; bv_omega
  obtain ⟨early, _, setup⟩ := wrapper_fragment one_pointer_bytes pc wrapper readyLive
  obtain ⟨middle, _, cp⟩ := wrapper_fragment zero_copy_bytes readyPC (setup.keeps_code wrapper) copiedLive
  have copiedPC : copied.pc = base + 220#64 := by rw [result.pc, readyPC]; bv_omega
  have outLive : out.status = .Running := copiedLive
  have whole := setup.append cp
  have mem : out.mem = copyWords s.mem (slot c.cpu 0).base (oneArea base).base 6 := by
    change copied.mem = _
    rw [result.memory, target, source, ptr.memory]
  have copiedValid : (copiedRegion (slot c.cpu 0).base 6).Valid := by simpa [copiedRegion] using slot_valid c 0
  have oneSame : readWords s.mem (oneArea base).base = readWords c.cpu.mem (oneArea base).base := by
    apply read_words_of_cells _ _ _ c.validOne (by change 48 ≤ 48; decide)
    intro p here
    exact work.sameOutsideStack p (fun stack => apart p ⟨stack, here⟩)
  have regs := one_pointer_frame s 184 0
  have copyRegs := copy_argument_frame ready
  refine ⟨out, early ++ middle, whole, ⟨?_, outLive, copiedPC, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change copied.sp = _
      rw [result.stack, ptr.stack, work.stack]
    · intro p outside
      rw [mem]
      exact (copied_outside _ _ _ _ copiedValid p (fun h => outside (slot_in_stack c 0 (by simpa [copiedRegion] using h)))).trans (work.sameOutsideStack p outside)
    · intro addr size readable
      exact linked_keeps_read whole addr size (work.readable addr size readable)
    · intro addr size
      exact (linked_keeps_write whole addr size).trans (work.writable addr size)
    · intro p saved
      rw [mem]
      exact (copied_outside _ _ _ _ copiedValid p (fun h => slot_saved c 0 p ⟨by simpa [copiedRegion] using h, saved⟩)).trans (work.saved p saved)
  · change copied.readReg64 .x19 = _
    exact (copyRegs.regs 19#5 (by decide)).trans ((regs.regs 19#5 (by decide)).trans destination)
  · change copied.readReg64 .x20 = _
    exact (copyRegs.regs 20#5 (by decide)).trans ((regs.regs 20#5 (by decide)).trans address)
  · rw [mem, read_copy, oneSame, powerValue, power_zero, encoded_one]
    exact c.oneMatch
  · intro j pos
    have separateSlot : (slot c.cpu 0).Disjoint (slot c.cpu (tableSlot j)) :=
      slot_separated c (by change 0 < j.val + 1; omega)
    have same : readWords out.mem (slot c.cpu (tableSlot j)).base = readWords s.mem (slot c.cpu (tableSlot j)).base := by
      apply read_words_of_cells _ _ _ (slot_valid c (tableSlot j)) (by change 48 ≤ 48; decide)
      intro p here
      rw [mem]
      apply copied_outside _ _ _ _ copiedValid p
      intro dst
      exact separateSlot p ⟨by simpa [copiedRegion] using dst, here⟩
    rw [same]
    exact table j pos


theorem finish_zero {base : Word} (c : Invocation base) {s : State} (a : Fp)
    (z : ZeroPrefix c s a) (wrapper : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ RoundEntry c out a 0 0 := by
  let out := execute zeroJump s
  have active : out.status = .Running := z.live
  have outPC : out.pc = base + 436#64 := by change s.pc + 216#64 = _; rw [z.pc]; bv_omega
  obtain ⟨events, _, path⟩ := wrapper_fragment zero_jump_bytes z.pc wrapper active
  refine ⟨out, events, path, ⟨?_, active, outPC, ?_, z.destination, z.address, z.acc, z.table⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact z.work.stack
    · exact z.work.sameOutsideStack
    · exact z.work.readable
    · exact z.work.writable
    · exact z.work.saved
  · intro impossible; exact False.elim (impossible rfl)

end Crypto.BlsFpPow.ARM64.Standard
