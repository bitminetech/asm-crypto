import Proofs.Ed25519PublicKey.X86SHAFinalBlockGuard

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Ed25519.PublicKey (CallerGeometry)

structure SHAFinalPaddingExit (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded finalImage base s
  code : CodeAuthority finalImage base auth
  pc : s.rip = base + 59#64
  live : s.ms = none
  count : s.mem.readSize .q (s.regs.get .rbx + 64#64) = 32#64
  countReadable : ∀ j < 8, canonical (s.regs.get .rbx + 64#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rbx + 64#64 + BitVec.ofNat 64 j)
  lengthWritable : ∀ j, 112 ≤ j → j < 128 → canonical (s.regs.get .r12 + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .r12 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem seedSHAFinalPaddingExit {base auth s seed} (entry : CallerSHAZeroPad base auth s seed) :
    SHAFinalPaddingExit base auth (finalPadded s) := by
  let marked := finalMarked s
  let before := zeroPrefix marked 95
  let out := finalPadded s
  have zero := entry.zeroes
  have cursor := zeroPrefix_effect marked zero.input 95 (by decide)
  have test := zeroTest_effect before cursor.live (by rw [show before.rip = _ from cursor.pc]; exact zero.input.tail)
  have next := finalZero_fromMemory zero
  have text := finalZero_keepsText zero 95 (by decide)
  have countReg : out.regs.get .rbx = (finalSaved s).regs.get .rdi :=
    (zeroFinished_keepsReg marked zero.input .rbx (by decide)).trans entry.view.ctx
  have bufReg : out.regs.get .r12 = marked.regs.get .r12 :=
    zeroFinished_keepsReg marked zero.input .r12 (by decide)
  refine ⟨fragment_keepsText (next.test 95 (by decide)) zero.code text, zero.code, ?_, test.live,
    finalPadded_count entry, ?_, ?_⟩
  · rw [show out.rip = _ from (zeroFinished_effect marked zero.input).1,
      show marked.rip = _ from zero.pc, BitVec.add_assoc]
    rfl
  · intro j fit
    rw [countReg]
    exact entry.marker.ready.read j fit
  · intro j low high
    rw [bufReg]
    exact zero.write j (by omega) high

set_option maxRecDepth 8192 in
theorem seedSHAFinalGuard_fromMemory {base auth s} (entry : SHAFinalPaddingExit base auth s) :
    FinalAccess base auth s finalOnlyOneBlock := by
  have data : observedDataGrants auth finalOnlyOneBlock s := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [finalOnlyOneBlock, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> rfl
    · intro event present a access p byte
      have listed : a ∈ (blockObservation finalOnlyOneBlock s).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, present, access⟩
      rw [oneBlock_observed s entry.live] at listed
      change a ∈ [⟨false, s.regs.get .rbx + 64#64, 8⟩] at listed
      rw [List.mem_singleton] at listed
      subst a
      obtain ⟨j, fit, addr⟩ := byte
      subst p
      exact entry.countReadable j fit
  have target : canonical (s.rip + 50#64) = true := by
    rw [entry.pc, BitVec.add_assoc]
    exact (entry.code.code 109 (by decide +kernel)).1
  exact fragmentPlacement_fromText (off := 59) (by decide +kernel) entry.pc entry.text entry.code data
    (shaFinalBlockGuard_effect s entry.live entry.count target).live

set_option maxRecDepth 8192 in
theorem seedSHAFinalLength_fromMemory {base auth s} (entry : SHAFinalPaddingExit base auth s) :
    FinalAccess base auth (run finalOnlyOneBlock s) finalLengthCode := by
  let start := run finalOnlyOneBlock s
  have guard := seedSHAFinalGuard_fromMemory entry
  have target : canonical (s.rip + 50#64) = true := by
    rw [entry.pc, BitVec.add_assoc]
    exact (entry.code.code 109 (by decide +kernel)).1
  have view := shaFinalBlockGuard_effect s entry.live entry.count target
  have pc : start.rip = base + 109#64 := by
    rw [show start.rip = _ from view.pc, entry.pc, BitVec.add_assoc]
    rfl
  have ctx : start.regs.get .rbx = s.regs.get .rbx := by
    rw [show start.regs = _ from view.registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbx)]
  have buf : start.regs.get .r12 = s.regs.get .r12 := by
    rw [show start.regs = _ from view.registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r12)]
  have count : start.mem.readSize .q (start.regs.get .rbx + 64#64) = 32#64 := by
    rw [show start.mem = _ from view.memory, ctx]
    exact entry.count
  have data : observedDataGrants auth finalLengthCode start := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [finalLengthCode, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro event present a access p byte
      have listed : a ∈ (blockObservation finalLengthCode start).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, present, access⟩
      rw [length_observed start view.live] at listed
      change a ∈ [⟨false, start.regs.get .rbx + 64#64, 8⟩,
        ⟨true, start.regs.get .r12 + 112#64, 8⟩, ⟨true, start.regs.get .r12 + 120#64, 8⟩] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      obtain ⟨j, fit, addr⟩ := byte
      subst p
      rcases listed with rfl | rfl | rfl
      · rw [ctx]
        exact entry.countReadable j fit
      · rw [buf, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.lengthWritable (112 + j) (by omega) (by change j < 8 at fit; omega)
      · rw [buf, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.lengthWritable (120 + j) (by omega) (by change j < 8 at fit; omega)
  have before := finalLengthRead_effect start view.live count
  have after := finalLengthStore_effect (finalLengthReady start) before.live
  have split : run finalLengthCode start = finalLengthDone start := by
    unfold finalLengthDone finalLengthReady run
    rw [← List.foldl_append]
    rfl
  exact fragmentPlacement_fromText (off := 109) (by decide +kernel) pc
    (fragment_keepsText guard entry.code entry.text) entry.code data
    (by rw [split]; exact after.live)

end Crypto.Ed25519.PublicKey.X86_64
