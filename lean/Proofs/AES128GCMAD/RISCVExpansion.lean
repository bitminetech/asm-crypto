import Proofs.AES128GCMAD.RISCVExpansionGeometry

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.AES128CTR (schedulePlanes)
open Crypto.AES128CTR.RISCV64 (CtrNativeRun CtrRoutine expand_leaf_observed expand_leaf_effect expand_access_of_regions
  expand_permissions_of_regions expandEvents executeExpand expandBudget expandOutputSlot expandStack readPlanesAt
  expandScheduleRegion expandStackRegion observations runDecoded)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperStack)

theorem expand_entry {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (header : Serial base call.cpu prior s) (ready : ReadyForAuth call s) :
    let child := runDecoded expansionArgs s
    Serial base call.cpu (prior ++ observations expansionArgs s) child ∧ PlacedExpansion call child := by
  have args := wrapper_fragment_data expansion_args_bound ready.pc (header.keeps_wrapper call) call.aligned
    (header.keeps_placement call.wrapperPlacement) (call.permissions.preserved header.keeps_permission) call.ram
    (show Crypto.AES128CTR.RISCV64.DataGrants expansionArgs s from ⟨rfl, rfl, rfl, trivial⟩)
  exact ⟨header.append args, expansion_arguments call ready⟩

structure ExpansionResult {base : Addr} (call : Invocation base) (s out : CPU) : Prop where
  returns : out.pc = wrapperPC base 0x6e
  stack : out.reg 2#5 = wrapperStack call.cpu
  work : WorkRegisters call out
  schedule : ∀ i : Fin 11, readPlanesAt out (wrapperStack call.cpu + BitVec.ofNat 64 (64 * i.val)) = schedulePlanes call.key i
  frame : ∀ p, ¬(expandStackRegion s).Contains p → ¬(expandScheduleRegion s).Contains p → out.mem.cells p = s.mem.cells p

attribute [local irreducible] executeExpand expandEvents

set_option maxRecDepth 11000 in
theorem run_expansion {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (incoming : Serial base call.cpu prior s) (placed : PlacedExpansion call s) :
    CtrNativeRun (aesBase base) s (expandEvents s) (executeExpand s) ∧
      (expandEvents s).length ≤ expandBudget ∧ ExpansionResult call s (executeExpand s) := by
  obtain ⟨regions, apart⟩ := expansion_geometry call incoming placed
  have encoded := expansion_key call incoming placed
  have access := expand_access_of_regions (aesBase base) s call.key placed.pc (aes_aligned call)
    regions.layout apart (Serial.keeps_constants call incoming).literalBytes encoded
  have alignedLink : (s.reg 1#5).toNat % 2 = 0 := by
    rw [placed.link, wrapperPC]
    exact aligned_offset _ 0x6e 2 (by decide) call.aligned (by decide)
  have native := expand_leaf_observed (aesBase base) s call.key placed.pc (aes_aligned call) access
    (expand_permissions_of_regions (aesBase base) s regions) encoded (Serial.keeps_cipher call incoming)
    (aes_fetch call (fun r => incoming.keeps_placement (call.cipherPlacement r)))
  obtain ⟨words, ret, sp, saved, frame⟩ := expand_leaf_effect (aesBase base) s call.key placed.pc
    (aes_aligned call) alignedLink access encoded
  refine ⟨native.1, native.2, ⟨ret.trans placed.link, sp.trans placed.stack, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · exact (saved ⟨2, by decide⟩).trans placed.work.arguments.key
  · exact (saved ⟨3, by decide⟩).trans placed.work.arguments.nonce
  · exact (saved ⟨4, by decide⟩).trans placed.work.arguments.sealed
  · exact (saved ⟨5, by decide⟩).trans placed.work.arguments.associated
  · exact (saved ⟨6, by decide⟩).trans placed.work.arguments.output
  · exact (congrArg BitVec.toNat (saved ⟨7, by decide⟩)).trans placed.work.count
  · intro i
    simpa only [expandOutputSlot, placed.schedule] using words i
  · intro p offStack offSchedule
    have outside := caller_outside_delta _ (stackRegion_valid _ _ regions.available) p offStack
    have floor : (expandStackRegion s).base = expandStack s - 320#64 := by
      change s.reg 2#5 - 672#64 = s.reg 2#5 - 352#64 - 320#64
      rw [BitVec.sub_sub]
      rfl
    change 672 ≤ (p - (expandStackRegion s).base).toNat at outside
    rw [floor] at outside
    exact frame p (caller_outside_delta _ regions.scheduleValid p offSchedule) outside

end Crypto.AES128GCMAD.RISCV64
