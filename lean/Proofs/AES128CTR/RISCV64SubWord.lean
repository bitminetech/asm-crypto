import Proofs.AES128CTR.RISCV64SubWordCalls
import Proofs.AES128CTR.ARM64ScheduleLoop

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.ARM64.Imported (region_store_delta)

def subWordForward (s : CPU) : CPU := subWordTranspose s false
def subWordMiddle (s : CPU) : CPU := subWordSubstitute (subWordForward s)
def executeSubWord (s : CPU) : CPU := subWordTranspose (subWordMiddle s) true
def rotateSubWord (s : CPU) : CPU := executeSubWord (subWordPrepare s)

structure SubWordAccess (s : CPU) : Prop where
  forward : BitsliceLeafSeparation (subWordTransposeEntry s false)
  middle : SboxLeafSeparation (subWordSboxEntry (subWordForward s))
  inverse : BitsliceLeafSeparation (subWordTransposeEntry (subWordMiddle s) true)

structure OutsideSubWord (s : CPU) (p : BitVec 64) : Prop where
  buffer : 64 ≤ (p - subWordBuffer s).toNat
  stack : 320 ≤ (p - (s.reg 2#5 - 320#64)).toNat

private theorem outside_transpose_stack (sp p : BitVec 64) (away : 320 ≤ (p - (sp - 320#64)).toNat) :
    16 ≤ (p - (sp - 16#64)).toNat := by
  have location : sp - 16#64 = (sp - 320#64) + BitVec.ofNat 64 304 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [location]
  exact region_store_delta _ _ _ _ _ (by decide) away

private theorem state_buffer {s out : CPU} (sp : out.reg 2#5 = s.reg 2#5) : subWordBuffer out = subWordBuffer s :=
  congrArg (· + 176#64) sp

attribute [local irreducible] subWordTranspose subWordSubstitute subWordPrepare

set_option maxRecDepth 8192 in
theorem subword_execution_effect (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0x6c)
    (aligned : base.toNat % 2 = 0) (access : SubWordAccess s) :
    let out := executeSubWord s
    readPlanesAt out (subWordBuffer s) = unbitslice (substitute (bitslice (readPlanesAt s (subWordBuffer s)))) ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.pc = expandPC base 0x82 ∧
    (∀ r, expansionKeeps r → out.reg r = s.reg r) ∧
    (∀ p, OutsideSubWord s p → out.mem.cells p = s.mem.cells p) := by
  let forward := subWordForward s
  let middle := subWordMiddle s
  let out := executeSubWord s
  have head := subword_transpose_effect base s false pc aligned access.forward
  have sbox := subword_sbox_effect base forward head.cursor aligned access.middle
  have done := subword_transpose_effect base middle true sbox.cursor aligned access.inverse
  have forwardSP : forward.reg 2#5 = s.reg 2#5 := head.sp
  have middleSP : middle.reg 2#5 = s.reg 2#5 := sbox.sp.trans forwardSP
  have forwardBuf : subWordBuffer forward = subWordBuffer s := state_buffer forwardSP
  have middleBuf : subWordBuffer middle = subWordBuffer s := state_buffer middleSP
  have outSP : out.reg 2#5 = s.reg 2#5 := done.sp.trans middleSP
  refine ⟨?_, outSP, done.cursor, fun r keep => (done.keeps r keep).trans ((sbox.keeps r keep).trans (head.keeps r keep)), ?_⟩
  · have planes : readPlanesAt out (subWordBuffer middle) = unbitslice (readPlanesAt middle (subWordBuffer middle)) := done.planes
    have subbed : readPlanesAt middle (subWordBuffer forward) = substitute (readPlanesAt forward (subWordBuffer forward)) := sbox.planes
    rw [middleBuf] at planes
    rw [forwardBuf] at subbed
    rw [planes, subbed]
    exact congrArg (unbitslice ∘ substitute) head.planes
  · intro p away
    have smaller := outside_transpose_stack _ _ away.stack
    have first := head.bytes p away.buffer smaller
    have second := sbox.bytes p (by rw [forwardBuf]; exact away.buffer) (by rw [forwardSP]; exact away.stack)
    have third := done.bytes p (by rw [middleBuf]; exact away.buffer) (by rw [middleSP]; exact smaller)
    exact third.trans (second.trans first)

private theorem subword_low32 (s : CPU) (p : BitVec 64) : (readPlanesAt s p 0).setWidth 32 = s.mem.read32 p := by
  change (s.mem.read64 (p + 0#64)).setWidth 32 = _
  rw [BitVec.add_zero, Crypto.AES128CTR.ARM64.read64_pair, BitVec.setWidth_append_eq_right]

set_option maxRecDepth 8192 in
theorem rotate_subword_effect (base : BitVec 64) (s : CPU) (w : BitVec 32)
    (word : s.reg 21#5 = w.zeroExtend 64) (pc : s.pc = expandPC base 0x48)
    (aligned : base.toNat % 2 = 0) (access : SubWordAccess (subWordPrepare s)) :
    let out := rotateSubWord s
    out.mem.read32 (subWordBuffer s) = subWord32 (w.rotateRight 8) ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.pc = expandPC base 0x82 ∧
    (∀ r, expansionKeeps r → out.reg r = s.reg r) ∧
    (∀ p, OutsideSubWord s p → out.mem.cells p = s.mem.cells p) := by
  let prepared := subWordPrepare s
  let out := rotateSubWord s
  obtain ⟨input, kept, atCall, frame⟩ := subword_prepare_effect base s w word pc
  have sp : prepared.reg 2#5 = s.reg 2#5 := kept _ (by decide) (by decide) (by decide)
  have buffer : subWordBuffer prepared = subWordBuffer s := state_buffer sp
  obtain ⟨planes, returned, cursor, regs, bytes⟩ := subword_execution_effect base prepared atCall aligned access
  have preserves (r : Reg) (h : expansionKeeps r) : prepared.reg r = s.reg r := by
    rcases h with rfl | rfl | rfl | rfl <;> exact kept _ (by decide) (by decide) (by decide)
  refine ⟨?_, returned.trans sp, cursor, fun r h => (regs r h).trans (preserves r h), ?_⟩
  · have value := congrArg (fun words : Words => (words 0).setWidth 32) planes
    change (readPlanesAt out (subWordBuffer prepared) 0).setWidth 32 = _ at value
    dsimp only at value
    rw [firstWord_substitute, subword_low32, subword_low32, buffer, input] at value
    exact value
  · intro p away
    have before : OutsideSubWord prepared p :=
      ⟨by rw [buffer]; exact away.buffer, by rw [sp]; exact away.stack⟩
    exact (bytes p before).trans (frame p away.buffer)

end Crypto.AES128CTR.RISCV64
