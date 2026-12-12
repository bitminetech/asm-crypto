import Proofs.Ed25519PointDecode.X86Return

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.X25519.Add (Words ofLE_words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.Ed25519.PointAdd.X86_64 (memoryWordsAgrees)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word frame_saved_memory)
open Crypto.Ed25519.Freeze (clearTop)
open EthLib.Base.ByteOrder (ofLE toLE)
open PointEncode (Encoding)

def inputBytes (s : Cpu) : Encoding := fieldAt s (s.regs.get .rdi)
def originalOrdinate (s : Cpu) : Encoding := toLE 32 (canonicalInteger s % 2^255)
def originalSign (s : Cpu) : Nat := canonicalInteger s / 2^255

theorem inputBytes_integer (s : Cpu) : ofLE (inputBytes s) = canonicalInteger s := by
  rw [inputBytes, fieldAt, ofLE_words]
  rfl

theorem originalSign_binary (s : Cpu) : originalSign s ≤ 1 := by
  simp only [originalSign, canonicalInteger, assemble, limbBound]
  have a := (s.mem.readSize .q (s.regs.get .rdi)).isLt
  have b := (s.mem.readSize .q (s.regs.get .rdi + 8#64)).isLt
  have c := (s.mem.readSize .q (s.regs.get .rdi + 16#64)).isLt
  have d := (s.mem.readSize .q (s.regs.get .rdi + 24#64)).isLt
  omega

def readyState (s : Cpu) : Cpu := runRange (preparedInput (savedFrame s))

def Caller.rangeEffect {base : Val} (c : Caller base) :=
  rangeFromEntry_effect c.cpu c.live c.frameValid c.inputValid c.frameInput
    (by rw [c.entry]; exact c.canonicalDecoder 96 (by decide +kernel))
    (by rw [c.entry]; exact c.canonicalDecoder 1031 (by decide +kernel))


set_option maxHeartbeats 3000000 in
theorem rangeRegs (s : Cpu) (live : s.ms = none) (pass : canonical (s.rip + 30#64) = true) :
    (runRange s).regs.get .rbx = s.regs.get .rbx ∧ (runRange s).regs.get .rbp = s.regs.get .rbp := by
  unfold runRange
  simp only
  have branch (a : Cpu) (kind : Cc) (off : Val) (len : Nat) (live' : Live a) :
      (step ⟨.jcc kind off, len⟩ a).regs = a.regs := by
    unfold Live at live'
    simp only [step, Cpu.stopped, live', Option.isSome_none, Bool.false_eq_true, if_false, Op.lockIllegal]
    repeat' first | rfl | unfold Cpu.setRipChecked | unfold Cpu.halt | split
  have w (a : Cpu) (h : a.ms = none) : (run rangeWords a).regs.get .rbx = a.regs.get .rbx ∧
      (run rangeWords a).regs.get .rbp = a.regs.get .rbp := by
    simp only [rangeWords, run, List.foldl_cons, List.foldl_nil]
    rw [branch _ _ _ _ (by simp [step_mov_reg_reg, step_and_reg_reg, step_inc_reg, Live, h])]
    simp (config := {decide := true}) only [step_mov_reg_reg, step_and_reg_reg, step_inc_reg, Live, h,
      Cpu.undefBit, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get_set_ne, and_self]
  have t (a : Cpu) (h : a.ms = none) : (run rangeTop a).regs.get .rbx = a.regs.get .rbx ∧
      (run rangeTop a).regs.get .rbp = a.regs.get .rbp := by
    simp only [rangeTop, run, List.foldl_cons, List.foldl_nil]
    rw [branch _ _ _ _ (by simp [step_add_reg_reg, step_cmp_reg_imm, Live, h])]
    simp (config := {decide := true}) only [step_add_reg_reg, step_cmp_reg_imm, Live, h,
      Cpu.undefBit, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get_set_ne, and_self]
  have l (a : Cpu) (h : a.ms = none) : (run rangeLow a).regs.get .rbx = a.regs.get .rbx ∧
      (run rangeLow a).regs.get .rbp = a.regs.get .rbp := by
    simp only [rangeLow, run, List.foldl_cons, List.foldl_nil]
    rw [branch _ _ _ _ (by simp [step_cmp_reg_imm, Live, h])]
    simp only [step_cmp_reg_imm, Live, h, Cpu.setFlags, Cpu.setRip, and_self]
  have wLive := (rangeWords_effect s live pass).2.2.2.2.1
  split
  · rename_i atW
    have ww := w s live
    have tt := t _ wLive
    have toPass : canonical ((run rangeWords s).rip + 19#64) = true := by
      rw [atW, BitVec.add_assoc]
      exact pass
    have tl := (rangeTop_effect _ wLive toPass).2.2.2.1
    split
    · have ll := l _ tl
      exact ⟨ll.1.trans (tt.1.trans ww.1), ll.2.trans (tt.2.trans ww.2)⟩
    · exact ⟨tt.1.trans ww.1, tt.2.trans ww.2⟩
  · exact w s live

theorem preparedPC {base : Val} (c : Caller base) :
    (preparedInput (savedFrame c.cpu)).rip = base + 66#64 := by
  obtain ⟨savePC, saveLive, _, _⟩ := savedFrame_shape c.cpu c.live
  obtain ⟨readPC, _, _, _, _, _, _, _, readLive⟩ := readInput_effect (savedFrame c.cpu) saveLive
  obtain ⟨signPC, _, _, _, _, _, _, _, _, signLive⟩ := separateSign_effect _ readLive
  obtain ⟨writePC, _, _, _⟩ := writeOrdinate_effect _ signLive
  unfold preparedInput
  rw [writePC, signPC, readPC, savePC, c.entry]
  simp [BitVec.add_assoc]

theorem preparedLive {base : Val} (c : Caller base) :
    (preparedInput (savedFrame c.cpu)).ms = none := by
  have step1 := (savedFrame_shape c.cpu c.live).2.1
  have step2 := (readInput_effect (savedFrame c.cpu) step1).2.2.2.2.2.2.2.2
  have step3 := (separateSign_effect _ step2).2.2.2.2.2.2.2.2.2
  exact (writeOrdinate_effect _ step3).2.2.1

theorem preparedOutput {base : Val} (c : Caller base) :
    (preparedInput (savedFrame c.cpu)).regs.get .rbx = c.cpu.regs.get .rsi := by
  obtain ⟨_, sLive, sRegs, _⟩ := savedFrame_shape c.cpu c.live
  obtain ⟨_, _, output, _, _, _, _, _, live⟩ := readInput_effect (savedFrame c.cpu) sLive
  obtain ⟨_, _, keep, _, _, _, _, _, _, next⟩ := separateSign_effect _ live
  obtain ⟨_, stable, _, _⟩ := writeOrdinate_effect _ next
  unfold preparedInput
  rw [stable, keep, output, sRegs, Regs.get_set_ne _ _ _ _ (by decide)]

theorem readySign {base : Val} (c : Caller base) :
    ((readyState c.cpu).regs.get .rbp).toNat = originalSign c.cpu := by
  have keep := rangeRegs (preparedInput (savedFrame c.cpu)) (preparedLive c)
    (by rw [preparedPC c, BitVec.add_assoc]; exact c.canonicalDecoder 96 (by decide +kernel))
  unfold readyState
  rw [keep.2]
  exact c.rangeEffect.1

theorem readyOutput {base : Val} (c : Caller base) :
    (readyState c.cpu).regs.get .rbx = c.cpu.regs.get .rsi := by
  have keep := rangeRegs (preparedInput (savedFrame c.cpu)) (preparedLive c)
    (by rw [preparedPC c, BitVec.add_assoc]; exact c.canonicalDecoder 96 (by decide +kernel))
  exact keep.1.trans (preparedOutput c)

theorem readyFrame {base : Val} (c : Caller base) : ReturnFrame c (readyState c.cpu) := by
  have prepared := c.rangeEffect.2.2.1
  constructor
  · intro i
    change (readyState c.cpu).mem.readSize .q _ = _
    rw [show (readyState c.cpu).mem = _ from prepared]
    have baseAddress : (frameArea c.cpu).base + BitVec.ofNat 64 (360 + savedOffset i) =
        savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      congr 1
      unfold frameArea Crypto.Poly1305.X86_64.callerStack savedBase
      bv_omega
    rw [← baseAddress, frameWordKept c.cpu c.live _ (by omega) (by
      have bound := i.isLt
      simp [savedOffset]
      omega), baseAddress, (savedFrame_shape c.cpu c.live).2.2.2, ← frame_saved_memory .entry]
    exact frame_saved_word .entry c.cpu i
  · rw [show (readyState c.cpu).mem = _ from prepared]
    have link : (frameArea c.cpu).base + BitVec.ofNat 64 408 = c.cpu.regs.get .rsp := by
      unfold frameArea Crypto.Poly1305.X86_64.callerStack
      bv_omega
    rw [← link, frameWordKept c.cpu c.live 408 (by decide) (by decide), link]
    have fr : (savedArea c.cpu).Valid := by
      rw [savedArea_slice]
      exact slice_valid c.frameValid (by decide : 360 + 48 ≤ 408) (by decide)
    have linkSame := readWord_frame c.linkValid 0 (by decide : 0 + 8 ≤ 8) (fun p seen =>
      savedFrame_frame c.cpu c.live c.frameValid p (fun hit => c.stackSeparate p
        (slice_inside c.storageValid (by decide : 240 + 408 ≤ 648) (by decide) p
          (frameArea_slice c.cpu ▸ slice_inside c.frameValid (by decide : 360 + 48 ≤ 408) (by decide) p
            (savedArea_slice c.cpu ▸ hit))) (.inr (.inr seen))))
    simpa only [callerLink, BitVec.ofNat_eq_ofNat, BitVec.add_zero, SavedLink] using linkSame

theorem readyKeeps {base : Val} (c : Caller base) (p : Val) (outside : ¬(storage c.cpu).Contains p) :
    (readyState c.cpu).mem.read p = c.cpu.mem.read p := by
  have prepared := c.rangeEffect.2.2.1
  rw [show (readyState c.cpu).mem = _ from prepared]
  have ordValid : (ordinateArea c.cpu).Valid := by
    simpa [ordinateArea, slice] using
      slice_valid c.frameValid (by decide : 0 + 32 ≤ 408) (by decide : 0 < 32)
  have frOut : ¬(frameArea c.cpu).Contains p := fun h => outside
    (slice_inside c.storageValid (by decide : 240 + 408 ≤ 648) (by decide) p (frameArea_slice c.cpu ▸ h))
  have yOut : ¬(ordinateArea c.cpu).Contains p := fun hit => frOut
    (slice_inside c.frameValid (by decide : 0 + 32 ≤ 408) (by decide) p (by simpa [ordinateArea, slice] using hit))
  have savedOut : ¬(savedArea c.cpu).Contains p := fun hit => frOut
    (slice_inside c.frameValid (by decide : 360 + 48 ≤ 408) (by decide) p (savedArea_slice c.cpu ▸ hit))
  exact (preparedInput_frame c.cpu c.live p (caller_outside_delta _ ordValid p yOut)).trans
    (savedFrame_frame c.cpu c.live c.frameValid p savedOut)

structure Ready {base : Val} (c : Caller base) (events : List Event) : Prop where
  path : NativePath base c.clipped c.cpu events (readyState c.cpu)
  trace : events = prepareEvents c.cpu ++ rangeEvents (preparedInput (savedFrame c.cpu))
  bound : events.length ≤ 28
  placement : Placement base c (readyState c.cpu)
  frame : ReturnFrame c (readyState c.cpu)
  sign : ((readyState c.cpu).regs.get .rbp).toNat = originalSign c.cpu
  pc : (readyState c.cpu).rip = base +
    (if PointEncode.prime ≤ canonicalInteger c.cpu % 2^255 then 1031#64 else 96#64)
  memory : ∀ p, ¬(storage c.cpu).Contains p → (readyState c.cpu).mem.read p = c.cpu.mem.read p

theorem Caller.ready {base : Val} (c : Caller base) : ∃ events, Ready c events := by
  obtain ⟨pre, front, pCount, pSeen⟩ := prepareReplay c
  obtain ⟨guard, after, gCount, gSeen⟩ := rangeReplay (c := c) (preparedPC c) (preparedLive c) (keepText c.image front)
  have path : NativePath base c.clipped c.cpu (pre ++ guard) (readyState c.cpu) := front.append after
  refine ⟨_, ⟨path, by rw [pSeen, gSeen], by rw [List.length_append, pCount]; omega, ⟨c.rangeEffect.2.2.2.2.trans (frameBase_isFrame c.cpu).symm, readyOutput c,
    c.rangeEffect.2.2.2.1, keepText c.image path⟩, readyFrame c, readySign c, ?_, readyKeeps c⟩⟩
  exact c.rangeEffect.2.1.trans (congrArg (fun pc => pc + _) c.entry)

end Crypto.Ed25519.PointDecode.X86_64
