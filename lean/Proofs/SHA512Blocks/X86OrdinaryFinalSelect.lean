import Proofs.SHA512Blocks.X86OrdinaryFinalZero

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64 hiding zeroPrefix_effect
open Crypto.SHA512OneShot.X86_64 (zeroPrefix_effect ZeroInput)
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText
  observedDataGrants fragmentDataGrants_fromObservations)

private theorem paddedCountGap (sp : Val) (i : Fin 8) :
    let p := sp - 264#64 + 64#64 + BitVec.ofNat 64 i.val
    128 ≤ (p - (sp - 264#64 + 72#64)).toNat := by
  have cancel (p a b : Val) : p + a - (p + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      p + a = a + p := by ac_rfl
      _ = (a - b + b) + p := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (p + b) := by ac_rfl
  simp only [BitVec.add_assoc, cancel]
  revert i
  decide +kernel

set_option maxRecDepth 8192 in
private theorem zeroReg (start : Cpu) (first : Nat) (input : ZeroInput start first) (r : GPR) (different : r ≠ .rcx)
    (n : Nat) (fit : first + n ≤ 128) : (zeroPrefix start n).regs.get r = start.regs.get r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let current := zeroPrefix start n
    have view := zeroPrefix_effect start first input n (by omega)
    have more : (current.regs.get .rcx).toNat < 128 := by
      rw [show current.regs.get .rcx = _ from view.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : first + n < 2^64)]
      omega
    have one := zeroIteration_keepsReg current view.live more
      (by rw [show current.rip = _ from view.pc]; exact input.head)
      (by rw [show current.rip = _ from view.pc]; exact input.tail) r different
    exact one.trans (ih (by omega))

theorem selectObserved (s : Cpu) (live : s.ms = none) :
    (blockObservation chooseShort s).flatMap (fun e => e.2.2) = [⟨false, s.regs.get .rbx + 64#64, 8⟩] := by
  simp [blockObservation, chooseShort, finalOnlyOneBlock, atBase,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
    Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

structure OrdinaryFinalSelector (base : Val) (rights : Authority) (s : Cpu) (m : ByteList) : Prop where
  placement : FinalPaddingPlacement (base + 496#64) rights (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  text : loaded final (base + 496#64) (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))
  cursor : (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).rip =
    base + 496#64 + (if tailLength m < 112 then 115#64 else 73#64)
  context : (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).regs.get .rbx =
    s.regs.get .rsp - 264#64
  buffer : (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).regs.get .r12 =
    s.regs.get .rsp - 192#64
  output : (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).regs.get .rbp = s.regs.get .rsi
  stack : (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).regs.get .rsp = s.regs.get .rsp - 328#64
  live : (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).ms = none
  count : (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).mem.readSize .q
    (s.regs.get .rsp - 264#64 + 64#64) = ordinaryLength m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4200000 in
theorem ordinarySelected {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    OrdinaryFinalSelector base (logicalAuthority base s m extent) s m := by
  let rights := logicalAuthority base s m extent
  let length := ordinaryLength m
  let f := arbitraryFinalEntry s length
  let marked := finalMarked f
  let first := tailLength m + 1
  let n := paddingCount length
  let middle := zeroPrefix marked n
  let pad := padded f length
  have markedView := ordinaryFinalMarked caller
  have ready := ordinaryZeroPadMemory caller
  have zeros := zeroPadChecked caller
  have rules := codeAuthority caller final 496 (by decide +kernel)
  have complete : first + n = 128 := by
    have rest : tailLength m < 128 := Nat.mod_lt _ (by decide)
    have off : n = 127 - tailLength m := ordinaryPaddingCount caller
    unfold first
    omega
  have effect := zeroPrefix_effect marked first ready.input n complete.le
  have ended := zeroTest_effect middle effect.live (by rw [show middle.rip = _ from effect.pc]; exact ready.input.tail)
  have stop : ¬ (middle.regs.get .rcx).toNat < 128 := by
    rw [show middle.regs.get .rcx = _ from effect.index, complete]
    decide
  have pc : pad.rip = base + 496#64 + 59#64 := by
    rw [show pad.rip = _ from ended.pc, if_neg stop, show middle.rip = _ from effect.pc,
      show marked.rip = _ from markedView.cursor, BitVec.add_assoc]
    rfl
  have ctx : pad.regs.get .rbx = s.regs.get .rsp - 264#64 :=
    (congrArg (·.get .rbx) ended.regs).trans ((zeroReg marked first ready.input .rbx (by decide) n complete.le).trans markedView.context)
  have buf : pad.regs.get .r12 = s.regs.get .rsp - 192#64 := by
    have ptr : marked.regs.get .r12 = s.regs.get .rsp - 264#64 + 72#64 :=
      markedView.view.buffer.trans (congrArg (· + 72#64) (markedView.view.context.symm.trans markedView.context))
    have atPad : pad.regs.get .r12 = _ := (congrArg (·.get .r12) ended.regs).trans (effect.buffer.trans ptr)
    rw [atPad]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have out : pad.regs.get .rbp = s.regs.get .rsi :=
    (congrArg (·.get .rbp) ended.regs).trans ((zeroReg marked first ready.input .rbp (by decide) n complete.le).trans markedView.output)
  have sp : pad.regs.get .rsp = s.regs.get .rsp - 328#64 :=
    (congrArg (·.get .rsp) ended.regs).trans (effect.stack.trans markedView.stack)
  have wc : pad.mem.readSize .q (s.regs.get .rsp - 264#64 + 64#64) = length := by
    have unmarked : (finalSaved f).mem.readSize .q (s.regs.get .rsp - 264#64 + 64#64) = length := by
      rw [← markedView.context, markedView.view.context]
      exact ordinaryFinalCount caller
    refine Eq.trans ?_ unmarked
    apply Mem.readN_congr _ _ _ 8
    intro i fit
    let p := s.regs.get .rsp - 264#64 + 64#64 + BitVec.ofNat 64 i
    have gap := paddedCountGap (s.regs.get .rsp) ⟨i, fit⟩
    have loc : marked.regs.get .r12 = s.regs.get .rsp - 264#64 + 72#64 :=
      markedView.view.buffer.trans (congrArg (· + 72#64) (markedView.view.context.symm.trans markedView.context))
    have separated : 128 ≤ (p - marked.regs.get .r12).toNat := by rw [loc]; exact gap
    have pure : marked.mem.read p = (finalSaved f).mem.read p := by
      rw [show marked.mem = _ from markedView.view.memory]
      apply Mem.read_write_ne
      rw [← markedView.view.buffer]
      intro eq
      have δ := separated
      rw [eq, Crypto.ARM64.Imported.address_delta, markerIndex] at δ
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.mod_lt m.bytes.size (by decide : 0 < 128); unfold tailLength; omega)] at δ
      exact Nat.not_lt_of_ge δ (Nat.mod_lt _ (by decide))
    exact (congrArg (fun mem : Mem => mem.read p) ended.memory).trans
      ((effect.preserved p (.inr (complete ▸ separated))).trans pure)
  have count : pad.mem.readSize .q (pad.regs.get .rbx + 64#64) = length :=
    (congrArg (fun p => pad.mem.readSize .q (p + 64#64)) ctx).trans wc
  have target (_ : (length &&& 127#64).toNat < 112) : canonical (pad.rip + 56#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact (rules.code 115 (by decide +kernel)).1
  have branch := chooseShort_effect pad length ended.live count target
  have savedText := finalZero_keepsText ready n complete.le
  have paddedText := fragment_keepsOtherText (zeros.test n complete.le) rules savedText
  have data : observedDataGrants rights chooseShort pad := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      change i ∈ [_, _, _, _] at member
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> rfl
    · intro event present a used p hit
      have recorded : a ∈ (blockObservation chooseShort pad).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, present, used⟩
      rw [selectObserved pad ended.live, List.mem_singleton] at recorded
      subst a
      obtain ⟨j, fit, addr⟩ := hit
      change j < 8 at fit
      subst p
      rw [ctx, callerFrameAddress s 264 (by decide), BitVec.add_assoc, BitVec.add_assoc,
        ← show BitVec.ofNat 64 768 = 768#64 from rfl, ← show BitVec.ofNat 64 64 = 64#64 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      have held := caller_region_contains_offset _ caller.memory.frameValid (768 + (64 + j))
        (by change 768 + (64 + j) < 1032; omega)
      exact ⟨caller.canonical _ (.inr (.inr held)), .inl (.inr (.inr (.inl held)))⟩
  have choose := fragmentPlacement_fromText (show checkedFragment seedDecode final 59 chooseShort = true by decide +kernel)
    pc paddedText rules data branch.live
  have branchPC : (selected f length).rip = base + 496#64 + (if tailLength m < 112 then 115#64 else 73#64) := by
    rw [show (selected f length).rip = _ from branch.cursor, pc, show length &&& 127#64 = _ from markerIndex m,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.mod_lt m.bytes.size (by decide : 0 < 128); unfold tailLength; omega),
      BitVec.add_assoc]
    split <;> rfl
  refine ⟨⟨markedView.save, markedView.mark, ?_, ?_, choose⟩,
    fragment_keepsOtherText choose rules paddedText, branchPC,
    branch.context.trans ctx, branch.buffer.trans buf, branch.output.trans out, branch.stack.trans sp, branch.live,
    (congrArg (fun mem : Mem => mem.readSize .q (s.regs.get .rsp - 264#64 + 64#64)) branch.memory).trans wc⟩
  · intro k fits
    have le : k ≤ n := fits
    exact zeros.test k (by change first + k ≤ 128; omega)
  · intro k fits
    have lt : k < n := fits
    exact zeros.clear k (by change first + k < 128; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3300000 in
theorem ordinarySelectedKeepsByte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val)
    (awaySaves : 48 ≤ (p - (s.regs.get .rsp - 320#64)).toNat)
    (awayBuffer : 128 ≤ (p - (s.regs.get .rsp - 192#64)).toNat) :
    let f := arbitraryFinalEntry s (ordinaryLength m)
    (selected f (ordinaryLength m)).mem.read p = f.mem.read p := by
  let length := ordinaryLength m
  let f := arbitraryFinalEntry s length
  let saved := finalSaved f
  let marked := finalMarked f
  let n := paddingCount length
  let middle := zeroPrefix marked n
  let pad := padded f length
  have dispatch := ordinaryFinalDispatch caller
  have stage := ordinaryFinalMarked caller
  have ready := ordinaryZeroPadMemory caller
  have select := ordinarySelected caller
  have bound : tailLength m < 128 := Nat.mod_lt _ (by decide)
  have total : (tailLength m + 1) + n = 128 := by
    have width : n = 127 - tailLength m := ordinaryPaddingCount caller
    omega
  have effect := zeroPrefix_effect marked (tailLength m + 1) ready.input n total.le
  have test := zeroTest_effect middle effect.live (by rw [show middle.rip = _ from effect.pc]; exact ready.input.tail)
  have buf : marked.regs.get .r12 = s.regs.get .rsp - 192#64 := by
    rw [show marked.regs.get .r12 = _ from stage.view.buffer, ← stage.view.context, stage.context]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have notMarked : p ≠ saved.regs.get .rdi + 72#64 + (length &&& 127#64) := by
    intro eq
    have same := eq.trans (congrArg (· + (length &&& 127#64)) stage.view.buffer.symm)
    have offset := awayBuffer
    rw [← buf, same, Crypto.ARM64.Imported.address_delta, show length &&& 127#64 = _ from markerIndex m,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tailLength m < 2^64)] at offset
    omega
  have marker : marked.mem.read p = saved.mem.read p := by
    rw [show marked.mem = _ from stage.view.memory]
    exact Mem.read_write_ne _ _ _ _ notMarked
  have save : saved.mem.read p = f.mem.read p :=
    savedRead f dispatch.live p (by
      rw [Crypto.HMACSHA256.X86_64.savedBase, show f.regs.get .rsp = _ from dispatch.stack, BitVec.sub_sub]
      exact awaySaves)
  have zeroed : middle.mem.read p = marked.mem.read p :=
    effect.preserved p (.inr (total ▸ (congrArg (fun q => 128 ≤ (p - q).toNat) buf).mpr awayBuffer))
  have picked : (selected f length).mem.read p = pad.mem.read p := by
    apply fragmentKeepsByte select.placement.choose p
    intro a seen written
    rw [selectObserved pad test.live, List.mem_singleton] at seen
    subst a
    cases written
  exact picked.trans ((congrArg (fun mem : Mem => mem.read p) test.memory).trans (zeroed.trans (marker.trans save)))

end Crypto.SHA512Blocks.X86_64.Caller
