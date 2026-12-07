import Proofs.SHA512Blocks.X86OrdinaryFinalMarker
import Proofs.SHA512Blocks.X86OrdinaryLastDispatch

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.X86_64 (byteView_read)
open Crypto.SHA512Block.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta)
open Crypto.HMACSHA256.X86_64 (store64_outside frame_saved_outside)

private theorem copySource {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (i : Nat) (fit : i < m.bytes.size) :
    (afterBlocks (updateEntry s)).mem.read (s.regs.get .rdi + BitVec.ofNat 64 (m.offset + i)) =
      m.bytes[i]!.toBitVec := by
  let p := s.regs.get .rdi + BitVec.ofNat 64 (m.offset + i)
  let root := callMemory base s extent
  have payload : root.payload m |>.Contains p := by
    unfold p
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact caller_region_contains_offset _ caller.memory.payload_valid i fit
  have inside := caller.memory.payload_inside payload
  have apart : ¬ root.frame.Contains p := fun h => caller.memory.frameInput p ⟨h, inside⟩
  have readOnly : ¬ (logicalAuthority base s m extent).writable p := by
    rintro (digest | frame)
    · exact caller.memory.digestInput p ⟨digest, inside⟩
    · exact apart frame
  have value := caller.input.bytes ⟨i, fit⟩
  rw [byteView_read] at value
  exact (ordinaryAfterBlocksOutside caller p apart readOnly).trans value

theorem copyArgumentsMemory (before : Cpu) (live : before.ms = none) :
    (tailCopyStart before).mem = before.mem := by
  show (run updateCopyArgsCode before).mem = before.mem
  simp (config := {decide := true}) [updateCopyArgsCode, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Cpu.setFlags, Value.writeView, Value.trunc_q, Ea.addr, Ea.offset,
    Regs.get_set_ne, Regs.get_set_same]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ordinaryCopiedSuffix {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (j : Nat) (fits : j < tailLength m) :
    (arbitraryUpdated s (ordinaryLength m)).mem.read (s.regs.get .rsp - 192#64 + BitVec.ofNat 64 j) =
      m.bytes[128 * (m.bytes.size / 128) + j]!.toBitVec := by
  let before := afterBlocks (updateEntry s)
  let start := tailCopyStart before
  let n := tailLength m
  let ptr := s.regs.get .rsp - 192#64 + BitVec.ofNat 64 j
  let updated := tailReturned before n
  have setup := ordinaryTailSetup caller
  have view := tailCopyPrefix_effect start setup.input n (Nat.le_refl _)
  have exit := copyTest_effect (seedCopyPrefix start n) view.live (by rw [view.pc]; exact setup.input.exit)
  have destination : start.regs.get .rdi + BitVec.ofNat 64 j = ptr :=
    congrArg (· + BitVec.ofNat 64 j) setup.destination
  let i := 128 * (m.bytes.size / 128) + j
  have inside : i < m.bytes.size := by
    have := Nat.mod_add_div m.bytes.size 128
    change j < m.bytes.size % 128 at fits
    dsimp only [i]
    omega
  have sourceValue := copySource caller i inside
  have address : start.regs.get .rbp + BitVec.ofNat 64 j = s.regs.get .rdi + BitVec.ofNat 64 (m.offset + i) := by
    rw [show start.regs.get .rbp = _ from setup.source, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [i, Nat.add_assoc]
  have argsMemory := copyArgumentsMemory before (ordinaryTailEntry caller).live
  have eq : arbitraryUpdated s (ordinaryLength m) = updated :=
    congrArg (tailReturned before) (ordinaryTailLength caller)
  have copied := (congrArg (fun p : Val => (seedCopyPrefix start n).mem.read p) destination).symm.trans (view.copied j fits)
  exact (congrArg (fun t : Cpu => t.mem.read ptr) eq).trans
    ((congrArg (fun mem : Mem => mem.read ptr) (ordinaryUpdateReturn caller).memory).trans
      ((congrArg (fun mem : Mem => mem.read ptr) exit.memory).trans (copied.trans
        ((congrArg (fun mem : Mem => mem.read (start.regs.get .rbp + BitVec.ofNat 64 j)) argsMemory).trans
          ((congrArg before.mem.read address).trans sourceValue)))))

private theorem finalBufferOffsets (sp : Val) (j : Fin 128) :
    let p := sp - 192#64 + BitVec.ofNat 64 j.val
    8 ≤ (p - (sp - 272#64)).toNat ∧ 48 ≤ (p - (sp - 320#64)).toNat := by
  have cancel (p a b : Val) : p + a - (p + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      p + a = a + p := by ac_rfl
      _ = (a - b + b) + p := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (p + b) := by ac_rfl
  simp only [BitVec.sub_eq_add_neg sp, BitVec.add_assoc, cancel]
  revert j
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem savedFinalBufferByte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (j : Fin 128) :
    let f := arbitraryFinalEntry s (ordinaryLength m)
    let p := s.regs.get .rsp - 192#64 + BitVec.ofNat 64 j.val
    (finalSaved f).mem.read p = (arbitraryUpdated s (ordinaryLength m)).mem.read p := by
  let len := ordinaryLength m
  let prior := arbitraryUpdated s len
  let site := arbitraryFinalSite s len
  let f := arbitraryFinalEntry s len
  let p := s.regs.get .rsp - 192#64 + BitVec.ofNat 64 j.val
  have placed := ordinaryFinalDispatch caller
  have tailEq : prior = tailReturned (afterBlocks (updateEntry s)) (tailLength m) :=
    congrArg (tailReturned (afterBlocks (updateEntry s))) (ordinaryTailLength caller)
  have live : prior.ms = none := (congrArg Cpu.ms tailEq).trans (ordinaryUpdateReturn caller).live
  have args := finalArgsView prior live
  have call := seedCall_replays Crypto.SHA512CallerRebindImage.X86_64.entry base
    (logicalAuthority base s m extent) site 48 443#64 (by decide) wrapperDispatches.2.2 placed.call
  have wrote : f.mem = site.mem.writeSize .q (site.regs.get .rsp - 8#64) (site.rip + 5#64) :=
    (call_operands site 443#64 placed.call.live placed.call.canonical).2.2.2.2.2
  have slot : site.regs.get .rsp - 8#64 = s.regs.get .rsp - 272#64 := call.stack.symm.trans placed.stack
  have gaps := finalBufferOffsets (s.regs.get .rsp) j
  have keep : (finalSaved f).mem.read p = f.mem.read p :=
    savedRead f placed.live p (by
      rw [Crypto.HMACSHA256.X86_64.savedBase, show f.regs.get .rsp = _ from placed.stack, BitVec.sub_sub]
      exact gaps.2)
  exact keep.trans ((congrArg (fun mem : Mem => mem.read p) wrote).trans
    ((store64_outside _ _ _ p ((congrArg (fun q : Val => 8 ≤ (p - q).toNat) slot).mpr gaps.1)).trans
      (congrArg (fun mem : Mem => mem.read p) args.2.2.1)))

private theorem finalBufferAddress (sp : Val) : sp - 264#64 + 72#64 = sp - 192#64 := by
  rw [BitVec.sub_eq_add_neg sp, BitVec.add_assoc, show -(264#64) + 72#64 = -(192#64) from by decide +kernel]
  exact (BitVec.sub_eq_add_neg sp 192#64).symm

structure SelectedPadding (s : Cpu) (m : ByteList) : Prop where
  data : ∀ j < tailLength m,
    (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).mem.read
      (s.regs.get .rsp - 192#64 + BitVec.ofNat 64 j) = m.bytes[128 * (m.bytes.size / 128) + j]!.toBitVec
  marker : (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).mem.read
      (s.regs.get .rsp - 192#64 + BitVec.ofNat 64 (tailLength m)) = 128#8
  zeros : ∀ j, tailLength m < j → j < 128 →
    (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).mem.read
      (s.regs.get .rsp - 192#64 + BitVec.ofNat 64 j) = 0#8

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3600000 in
theorem ordinarySelectedPadding {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : SelectedPadding s m := by
  let len := ordinaryLength m
  let f := arbitraryFinalEntry s len
  let ready := finalSaved f
  let mark := finalMarked f
  let pivot := tailLength m
  let zeros := paddingCount len
  let loop := zeroPrefix mark zeros
  let pad := padded f len
  let ptr := s.regs.get .rsp - 192#64
  have bound : pivot < 128 := Nat.mod_lt _ (by decide)
  have step := ordinaryFinalMarked caller
  have prep := ordinaryZeroPadMemory caller
  have total : pivot + 1 + zeros = 128 := by
    have n : zeros = 127 - pivot := ordinaryPaddingCount caller
    omega
  have made := Crypto.SHA512OneShot.X86_64.zeroPrefix_effect mark (pivot + 1) prep.input zeros total.le
  have tested := zeroTest_effect loop made.live (by rw [show loop.rip = _ from made.pc]; exact prep.input.tail)
  have buffer : mark.regs.get .r12 = ptr :=
    step.view.buffer.trans ((congrArg (· + 72#64) (step.view.context.symm.trans step.context)).trans
      (finalBufferAddress (s.regs.get .rsp)))
  have write : mark.mem = ready.mem.write (ptr + BitVec.ofNat 64 pivot) 128#8 := by
    have atMark : ready.regs.get .rdi + 72#64 + (len &&& 127#64) = ptr + BitVec.ofNat 64 pivot :=
      (congrArg (· + (len &&& 127#64)) step.view.buffer.symm).trans
        (congrArg₂ (· + ·) buffer (markerIndex m))
    exact step.view.memory.trans (congrArg (fun p => ready.mem.write p 128#8) atMark)
  have selectedByte (p : Val) : (selected f len).mem.read p = loop.mem.read p := by
    have pick := (ordinarySelected caller).placement.choose
    have stays : (selected f len).mem.read p = pad.mem.read p := by
      apply fragmentKeepsByte pick p
      intro a seen written
      rw [selectObserved pad tested.live, List.mem_singleton] at seen
      subst a
      cases written
    exact stays.trans (congrArg (fun mem : Mem => mem.read p) tested.memory)
  have atIndex (j : Nat) (fit : j < 128) : (ptr + BitVec.ofNat 64 j - mark.regs.get .r12).toNat = j := by
    rw [buffer, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · intro j fits
    let p := ptr + BitVec.ofNat 64 j
    have stay : p ≠ ptr + BitVec.ofNat 64 pivot := by
      intro equal
      have delta : (p - mark.regs.get .r12).toNat =
          (ptr + BitVec.ofNat 64 pivot - mark.regs.get .r12).toNat :=
        congrArg (fun q : Val => (q - mark.regs.get .r12).toNat) equal
      have same : j = pivot := (atIndex j (by omega)).symm.trans (delta.trans (atIndex pivot bound))
      omega
    have unpacked : mark.mem.read p = ready.mem.read p :=
      (congrArg (fun mem : Mem => mem.read p) write).trans (Mem.read_write_ne _ _ _ _ stay)
    have small : (p - mark.regs.get .r12).toNat < pivot + 1 := by
      have offset : (p - mark.regs.get .r12).toNat = j := atIndex j (by omega)
      omega
    exact (selectedByte p).trans ((made.preserved p (.inl small)).trans (unpacked.trans
      ((savedFinalBufferByte caller ⟨j, by omega⟩).trans (ordinaryCopiedSuffix caller j fits))))
  · let p := ptr + BitVec.ofNat 64 pivot
    have marked : mark.mem.read p = 128#8 :=
      (congrArg (fun mem : Mem => mem.read p) write).trans (by simp [p])
    have small : (p - mark.regs.get .r12).toNat < pivot + 1 :=
      (congrArg (· < pivot + 1) (atIndex pivot bound)).mpr (by omega)
    exact (selectedByte p).trans ((made.preserved p (.inl small)).trans marked)
  · intro j after fits
    exact (selectedByte (ptr + BitVec.ofNat 64 j)).trans
      ((congrArg (fun p : Val => loop.mem.read (p + BitVec.ofNat 64 j)) buffer).symm.trans
        (made.zero j (by omega) (by omega)))

end Crypto.SHA512Blocks.X86_64.Caller
