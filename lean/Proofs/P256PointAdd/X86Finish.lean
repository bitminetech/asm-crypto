import Proofs.P256PointAdd.X86Prepare

namespace Crypto.P256.PointAdd.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets stackRegion)
open Crypto.HMACSHA256.X86_64 (returnSlots savedBase)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_of_events popData readWord)
open Crypto.P256.PointLoad.X86_64 (permits_read permits_write)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

theorem arithmetic_stack {base : Val} {a : Authority} {s t : Cpu}
    (ready : CallerWords base s (loadPoint s))
    (run : CallSequence base a (List.finRange 43) (loadPoint s) t) :
    t.regs.get .rsp = s.regs.get .rsp - 504#64 :=
  (call_registers run).1.trans ready.part

theorem output_source {base : Val} {a : Authority} {s t : Cpu}
    (ready : CallerWords base s (loadPoint s))
    (run : CallSequence base a (List.finRange 43) (loadPoint s) t) :
    RCX.source copyOut t = regionSlice (reserved s) 248 96 := by
  unfold RCX.source copyOut reserved
  rw [arithmetic_stack ready run, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  change Region.mk (s.regs.get .rsp - 504#64 + 192#64) 96 = Region.mk (s.regs.get .rsp - 312#64) 96
  congr 1
  bv_omega

theorem output_destination {base : Val} {a : Authority} {s t : Cpu}
    (ready : CallerWords base s (loadPoint s))
    (run : CallSequence base a (List.finRange 43) (loadPoint s) t) :
    RCX.destination copyOut t = outputBuffer s := by
  unfold RCX.destination copyOut outputBuffer
  rw [(call_registers run).2.trans ready.output]
  simp

structure OutputGeometry (s t : Cpu) : Prop where
  validSource : (RCX.source copyOut t).Valid
  validDest : (RCX.destination copyOut t).Valid
  apart : (RCX.destination copyOut t).Disjoint (RCX.source copyOut t)
  savedSeparate : (RCX.destination copyOut t).Disjoint (savedRegion s)
  savedSlots : ∀ j : Slot, j.val ≠ 14 → (slotRegion (loadPoint s) j).Disjoint (savedRegion s)
  savedScratch : (callScratch (loadPoint s)).Disjoint (savedRegion s)
  savedLink : (callLink (loadPoint s)).Disjoint (savedRegion s)

theorem output_geometry {base : Val} {a : Authority} {s t : Cpu} (c : Invocation base a s)
    (ready : CallerWords base s (loadPoint s))
    (run : CallSequence base a (List.finRange 43) (loadPoint s) t) : OutputGeometry s t := by
  have outBefore := regionSlice_inside (reserved s) 248 96 c.stackRead.valid (by change _ ≤ 560; decide)
  have saveInside := regionSlice_inside (frameSpan s) 512 56 c.frameValid (by change _ ≤ 568; decide)
  have disjoint : (outputBuffer s).Disjoint (frameSpan s) := fun q h => c.frameOutput q ⟨h.2, h.1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [output_source ready run]
    exact regionSlice_valid _ _ _ c.stackRead.valid (by change _ ≤ 560; decide)
  · rw [output_destination ready run]
    exact c.output.valid
  · rw [output_destination ready run, output_source ready run]
    exact disjoint_subsets disjoint (fun _ h => h) (fun q h => stack_in_frame s c.frameValid q (outBefore q h))
  · rw [output_destination ready run, saved_slice]
    exact disjoint_subsets disjoint (fun _ h => h) saveInside
  · intro j h
    rw [local_slot ready j h, saved_slice]
    have sliceEq : regionSlice (reserved s) (56 + 32 * j.val) 32 =
        regionSlice (frameSpan s) (56 + 32 * j.val) 32 := rfl
    rw [sliceEq]
    exact regionSlices_disjoint _ _ _ _ _ c.frameValid ((slot_within j h).trans (by decide))
      (by change _ ≤ 568; decide)
  · rw [scratch_slot ready, saved_slice]
    have sliceEq : regionSlice (reserved s) 0 48 = regionSlice (frameSpan s) 0 48 := rfl
    rw [sliceEq]
    exact regionSlices_disjoint _ _ _ _ _ c.frameValid (by decide) (by change _ ≤ 568; decide)
  · rw [link_slot ready, saved_slice]
    have sliceEq : regionSlice (reserved s) 48 8 = regionSlice (frameSpan s) 48 8 := rfl
    rw [sliceEq]
    exact regionSlices_disjoint _ _ _ _ _ c.frameValid (by decide) (by change _ ≤ 568; decide)

theorem output_grants {base : Val} {a : Authority} {s t : Cpu} (c : Invocation base a s)
    (ready : CallerWords base s (loadPoint s))
    (run : CallSequence base a (List.finRange 43) (loadPoint s) t) (live : t.ms = none) :
    DataGrants a copyOutput t := by
  rw [← output_copy_shape]
  apply RCX.copy_grants _ _ live
  · intro i fit
    rw [output_source ready run]
    change Crypto.Poly1305.X86_64.DataPermitted a
      ⟨false, (reserved s).base + BitVec.ofNat 64 248 + BitVec.ofNat 64 (8 * i), 8⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact permits_read c.stackRead _ _ (by change _ ≤ 560; omega)
  · intro i fit
    rw [output_destination ready run]
    exact permits_write c.output (8 * i) 8 (by change _ ≤ 96; omega)

private theorem return_offsets (s : Cpu) :
    popData returnSlots (s.regs.get .rsp - 504#64 + 456#64) =
      [512, 520, 528, 536, 544, 552].map (fun off : Nat => readWord ((reserved s).base + BitVec.ofNat 64 off)) ++
        [readWord (s.regs.get .rsp)] := by
  simp only [popData, returnSlots, BitVec.add_assoc, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  unfold reserved stackRegion
  have ptr (p : Val) (k : Val) : p - 504#64 + k = p - 560#64 + (k + 56#64) := by bv_omega
  have last (p : Val) : p - 504#64 + (456#64 + (8#64 + (8#64 + (8#64 + (8#64 + (8#64 + 8#64)))))) = p := by
    bv_omega
  rw [last]
  simp only [ptr, BitVec.reduceAdd]

theorem return_grants {base : Val} {a : Authority} {s t : Cpu} (c : Invocation base a s)
    (ready : CallerWords base s (loadPoint s))
    (run : CallSequence base a (List.finRange 43) (loadPoint s) t)
    (store : RCX.Copied copyOut t (storePoint t) 12) :
    DataGrants a leave (storePoint t) := by
  apply data_grants_of_events (close_data _ store.live)
  rw [(store.registers .rsp (by decide)).trans (arithmetic_stack ready run), return_offsets]
  intro access member
  rcases List.mem_append.mp member with spills | caller
  · obtain ⟨off, bounded, rfl⟩ := List.mem_map.mp spills
    have safe : ∀ k ∈ [512, 520, 528, 536, 544, 552], k + 8 ≤ 560 := by decide +kernel
    exact permits_read c.stackRead off 8 (safe off bounded)
  · have eq := List.mem_singleton.mp caller
    rw [eq]
    simpa only [readWord, returnBuffer, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      permits_read c.returnRead 0 8 (by change 8 ≤ 8; decide)

theorem return_link {base : Val} {a : Authority} {s t : Cpu} (c : Invocation base a s)
    (ready : PreparedInvocation base a s)
    (run : CallSequence base a (List.finRange 43) (loadPoint s) t)
    (copy : RCX.Copied copyOut t (storePoint t) 12) :
    (storePoint t).mem.readSize .q ((storePoint t).regs.get .rsp + 456#64 + 48#64) =
      s.mem.readSize .q (s.regs.get .rsp) := by
  have geom := output_geometry c ready.view run
  have stable := saved_words run ready.savedValid ready.copy copy ready.geometry geom.validDest
    ready.inputSeparate ready.secondSeparate geom.savedSeparate geom.savedSlots geom.savedScratch geom.savedLink
  have stack : (storePoint t).regs.get .rsp = s.regs.get .rsp - 504#64 :=
    (copy.registers .rsp (by decide)).trans (arithmetic_stack ready.view run)
  have addr : s.regs.get .rsp - 504#64 + 456#64 + 48#64 = savedBase s + BitVec.ofNat 64 48 := by
    unfold savedBase
    bv_omega
  rw [stack, addr, stable 48 (by decide)]
  exact caller_link c.live

end Crypto.P256.PointAdd.X86_64
