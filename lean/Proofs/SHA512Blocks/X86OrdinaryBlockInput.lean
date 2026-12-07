import Proofs.SHA512Blocks.X86OrdinaryBlockImage
import Proofs.SHA512Blocks.X86UpdateReference

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList sha512InitialWord)
open Crypto.Reference.SHA512Block (State initial compress)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (byteView_read byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.SHA512.X86_64 (pool outputWord readIV)

set_option maxRecDepth 8192 in
theorem initializedIV {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (i : Fin 8) :
    (initialized s).mem.readSize .q (s.regs.get .rsp - 264#64 + BitVec.ofNat 64 (8 * i.val)) =
      sha512InitialWord i := by
  let first := initEntry s
  have shape := seedWrapperInit_entryView (callerInitMemory caller)
  have linked := callerInitPlacement caller
  have loc : pool first = base + 2560#64 := by
    rw [pool, show first.rip = _ from shape.pc, BitVec.add_assoc]
    rfl
  rw [byteView_read64, (callerInitialized caller).memory, writeWords_word _ _ _ 9 i.val (by omega) (by decide)]
  simp only [outputWord, if_pos i.isLt, readIV]
  change (Crypto.X86_64.byteView first.mem).read64 (pool first + BitVec.ofNat 64 (8 * i.val)) = _
  rw [loc, ← byteView_read64]
  refine Eq.trans ?_ (caller.image.initial i)
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  let p := base + 2560#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j
  have inside : (callMemory base s extent).image.Contains p := by
    unfold p
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← show BitVec.ofNat 64 2560 = 2560#64 from rfl,
      ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ caller.memory.imageValid _ (by change _ < 2624; omega)
  have away (n width : Nat) (fit : n ≤ 1032) (widthFits : width ≤ n) :
      width ≤ (p - (s.regs.get .rsp - BitVec.ofNat 64 n)).toNat := by
    rw [callerFrameAddress s n fit]
    exact Crypto.SHA512OneShot.frameOffset p _ (1032 - n) 1032 width (by omega) (by omega)
      (caller.memory.frame_outside (.inr (.inr inside)))
  have setup := initSite_view (callerInitMemory caller)
  have link : (initSite s).regs.get .rsp - 8#64 = s.regs.get .rsp - 272#64 := by
    rw [setup.sp, BitVec.sub_sub]
    rfl
  have called := (call_operands _ _ linked.call.live linked.call.canonical).2.2.2.2.2
  have before : (initSite s).mem.read p = s.mem.read p := by
    rw [initSite_memory s caller.running, ← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry s]
    exact Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p (away 48 48 (by decide) (by decide))
  have kept : first.mem.read p = s.mem.read p := (congrArg (fun mem : Mem => mem.read p) called).trans
    ((store64_outside _ _ _ p (by rw [link]; exact away 272 8 (by decide) (by decide))).trans before)
  exact kept

set_option maxRecDepth 8192 in
theorem descriptorKeepsByte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val)
    (awayContextCount : 8 ≤ (p - (s.regs.get .rsp - 264#64 + 64#64)).toNat) :
    (updateDescriptor (updateEntry s)).mem.read p = (updateSaved (updateEntry s)).mem.read p := by
  let saved := ordinaryUpdateSave caller
  apply fragmentKeepsByte (ordinaryUpdateDescriptor caller).admission p
  intro a seen write hit
  rw [updateDescriptor_dataEvents _ saved.live] at seen
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  · cases write
  · cases write
  · cases write
  · obtain ⟨j, fits, whereAt⟩ := hit
    have eq : p = s.regs.get .rsp - 264#64 + 64#64 + BitVec.ofNat 64 j :=
      whereAt.trans (congrArg (fun q => q + 64#64 + BitVec.ofNat 64 j) saved.context)
    rw [eq, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      change j < 8 at fits
      omega)] at awayContextCount
    exact Nat.not_lt_of_ge awayContextCount fits
set_option maxRecDepth 8192 in
theorem compressorKeepsGatedByte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (nonzero : blockCount (updateEntry s) ≠ 0#64)
    (p : Val)
    (awayCall : 8 ≤ (p - (s.regs.get .rsp - 336#64)).toNat)
    (awayArgument : 8 ≤ (p - (s.regs.get .rsp - 328#64)).toNat) :
    (compressorEntry (updateEntry s)).mem.read p = (noBlocks (updateEntry s)).mem.read p := by
  let entry := updateEntry s
  let middle := fullPrepared entry
  let ready := fullCall middle
  let core := compressorEntry entry
  have gate := ordinaryUpdateGate caller
  have site := ordinaryBlockDispatch caller nonzero
  have prep := fullBuffers_effect (noBlocks entry) gate.running
  have stack : middle.regs.get .rsp = s.regs.get .rsp - 328#64 := prep.2.2.1.trans gate.stack
  have call := (call_operands ready _ site.call.live site.call.canonical)
  have slot : ready.regs.get .rsp - 8#64 = s.regs.get .rsp - 336#64 := call.2.2.2.2.1.symm.trans site.stack
  have callKept : core.mem.read p = ready.mem.read p :=
    (congrArg (fun mem : Mem => mem.read p) call.2.2.2.2.2).trans
      (store64_outside _ _ _ p (by rw [slot]; exact awayCall))
  have argumentKept : ready.mem.read p = middle.mem.read p :=
    (congrArg (fun mem : Mem => mem.read p) (countArgs_effect middle prep.2.1).2.2.2).trans
      (store64_outside _ _ _ p (by rw [stack]; exact awayArgument))
  exact callKept.trans (argumentKept.trans (congrArg (fun mem : Mem => mem.read p) prep.2.2.2.2.2.2))

set_option maxRecDepth 8192 in
theorem compressorKeepsSavedByte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (nonzero : blockCount (updateEntry s) ≠ 0#64)
    (p : Val)
    (awayCall : 8 ≤ (p - (s.regs.get .rsp - 336#64)).toNat)
    (awayArgument : 8 ≤ (p - (s.regs.get .rsp - 328#64)).toNat)
    (awayContextCount : 8 ≤ (p - (s.regs.get .rsp - 264#64 + 64#64)).toNat) :
    (compressorEntry (updateEntry s)).mem.read p = (updateSaved (updateEntry s)).mem.read p := by
  exact (compressorKeepsGatedByte caller nonzero p awayCall awayArgument).trans
    ((congrArg (fun mem : Mem => mem.read p) (ordinaryUpdateGate caller).memory).trans
      (descriptorKeepsByte caller p awayContextCount))


private theorem compressorReadInitialized {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (nonzero : blockCount (updateEntry s) ≠ 0#64)
    (p : Val)
    (awayCall : 8 ≤ (p - (s.regs.get .rsp - 336#64)).toNat)
    (awayArgument : 8 ≤ (p - (s.regs.get .rsp - 328#64)).toNat)
    (awaySaves : 48 ≤ (p - (s.regs.get .rsp - 320#64)).toNat)
    (awayLink : 8 ≤ (p - (s.regs.get .rsp - 272#64)).toNat)
    (awayContextCount : 8 ≤ (p - (s.regs.get .rsp - 264#64 + 64#64)).toNat) :
    (compressorEntry (updateEntry s)).mem.read p = (initialized s).mem.read p :=
  (compressorKeepsSavedByte caller nonzero p awayCall awayArgument awayContextCount).trans
    (savedKeepsInitialized caller p awaySaves awayLink)

theorem ivSlotDeltas (sp : Val) (i j : Fin 8) :
    let p := sp - 264#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    8 ≤ (p - (sp - 336#64)).toNat ∧ 8 ≤ (p - (sp - 328#64)).toNat ∧
      48 ≤ (p - (sp - 320#64)).toNat ∧ 8 ≤ (p - (sp - 272#64)).toNat ∧
      8 ≤ (p - (sp - 264#64 + 64#64)).toNat := by
  have cancel (p a b : Val) : p + a - (p + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      p + a = a + p := by ac_rfl
      _ = (a - b + b) + p := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (p + b) := by ac_rfl
  simp only [BitVec.sub_eq_add_neg sp, BitVec.add_assoc, cancel]
  revert i j
  decide +kernel

set_option maxRecDepth 8192 in
theorem ordinaryBlockIVWord {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (nonzero : blockCount (updateEntry s) ≠ 0#64) (i : Fin 8) :
    let core := compressorEntry (updateEntry s)
    core.mem.readSize .q (digestWordAddress core i.val) = sha512InitialWord i := by
  let core := compressorEntry (updateEntry s)
  change core.mem.readSize .q (digestWordAddress core i.val) = _
  have pointer := (ordinaryBlockDispatch caller nonzero).context
  rw [digestWordAddress, hashAddress, show core.regs.get .rdi = _ from pointer]
  refine Eq.trans ?_ (initializedIV caller i)
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  obtain ⟨a, b, c, d, e⟩ := ivSlotDeltas (s.regs.get .rsp) i j
  exact congrArg (fun byte => some (none, byte)) (compressorReadInitialized caller nonzero _ a b c d e)

set_option maxRecDepth 8192 in
theorem ordinaryBlockPrefix {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (nonzero : blockCount (updateEntry s) ≠ 0#64) (i : Fin 8) :
    let core := compressorEntry (updateEntry s)
    let n := blockCount (updateEntry s)
    (returned n.toNat core).mem.readSize .q (hashAddress core + BitVec.ofNat 64 (8 * i.val)) =
      ((messageBlocks m.bytes.data).foldl (fun h block => compress block h) initial).words.get i := by
  let core := compressorEntry (updateEntry s)
  let n := blockCount (updateEntry s)
  have count := logicalCountSize caller
  have payload : ∀ j : Fin (128 * n.toNat), (Crypto.X86_64.byteView core.mem).read8
      ((addresses core).data + BitVec.ofNat 64 j.val) = m.bytes.data[j.val]!.toBitVec := by
    intro j
    have raw : j.val < 128 * (m.bytes.size / 128) :=
      Nat.lt_of_lt_of_eq j.isLt (congrArg (fun k => 128 * k) count)
    have size := Nat.div_mul_le_self m.bytes.size 128
    have limit : 128 * (m.bytes.size / 128) ≤ m.bytes.size := by
      rw [Nat.mul_comm]
      exact size
    have fits : j.val < m.bytes.size := Nat.lt_of_lt_of_le raw limit
    have placed : (addresses core).data = s.regs.get .rdi + BitVec.ofNat 64 m.offset :=
      (ordinaryBlockDispatch caller nonzero).payload
    rw [placed, BitVec.add_assoc, ← BitVec.ofNat_add]
    let p := s.regs.get .rdi + BitVec.ofNat 64 (m.offset + j.val)
    have hit : (callMemory base s extent).payload m |>.Contains p := by
      change ((callMemory base s extent).payload m).Contains
        (s.regs.get .rdi + BitVec.ofNat 64 (m.offset + j.val))
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact caller_region_contains_offset _ caller.memory.payload_valid j.val fits
    have inInput := caller.memory.payload_inside hit
    have unwritable : ¬ (logicalAuthority base s m extent).writable p := by
      rintro (digest | stack)
      · exact caller.memory.digestInput p ⟨digest, inInput⟩
      · exact caller.memory.frameInput p ⟨stack, inInput⟩
    rw [byteView_read]
    refine (ordinaryBlockReadOnly caller nonzero p (caller.memory.frame_outside (.inl inInput)) unwritable).trans
      ((caller.input.bytes ⟨j.val, fits⟩).trans ?_)
    rw [getElem!_pos m.bytes j.val fits, getElem!_pos m.bytes.data j.val fits]
    rfl
  have iv : inputHash core = initial := by
    simp only [inputHash, initial, State.mk.injEq]
    exact ⟨ordinaryBlockIVWord caller nonzero 0, ordinaryBlockIVWord caller nonzero 1,
      ordinaryBlockIVWord caller nonzero 2, ordinaryBlockIVWord caller nonzero 3,
      ordinaryBlockIVWord caller nonzero 4, ordinaryBlockIVWord caller nonzero 5,
      ordinaryBlockIVWord caller nonzero 6, ordinaryBlockIVWord caller nonzero 7⟩
  exact (ordinaryBlockSubcall caller nonzero).messagePrefix m.bytes.data count payload iv i

end Crypto.SHA512Blocks.X86_64.Caller
