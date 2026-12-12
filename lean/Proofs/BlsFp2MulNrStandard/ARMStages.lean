import Proofs.BlsFp2MulNrStandard.ARMMiddle

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

namespace Crypto.BlsFp2MulNrStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256 (regionSlice)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Poly1305.ARM64 (Replay call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)

theorem upper_ready {base : Word} (c : Call base) {s t : State}
    (low : Ready c false s) (lowEffect : ChildEffects c false s t)
    (lowMem : s.mem = savedMemory c.cpu) (lowLive : s.status = .Running)
    (reg19 : t.readReg64 .x19 = c.cpu.readReg64 .x0)
    (reg20 : t.readReg64 .x20 = c.cpu.readReg64 .x0 + 48#64)
    (reg21 : t.readReg64 .x21 = c.cpu.readReg64 .x1)
    (loaded : (scalar base true).CodeLoaded (invoke true base (setUpper t)).mem)
    (perm : ∀ p, (invoke true base (setUpper t)).mem.perm p = c.cpu.mem.perm p) :
    Ready c true (invoke true base (setUpper t)) := by
  have highMem : (invoke true base (setUpper t)).mem = t.mem := rfl
  have regs := upper_regs t
  have bytes : (invoke true base (setUpper t)).mem = writeWords s.mem (lane (dst c.cpu) false).base (answer c.cpu false) :=
    highMem.trans lowEffect.memory
  have loDisjoint {r : Region} (apart : (dst c.cpu).Disjoint r) : (lane (dst c.cpu) false).Disjoint r :=
    fun p both => apart p ⟨lane_member rfl c.dstExtent both.1, both.2⟩
  have pAligned : (invoke true base (setUpper t)).spAligned = true := by
    change t.spAligned = true
    unfold State.spAligned
    rw [lowEffect.stack]
    exact low.stack
  refine ⟨rfl, loaded, lowEffect.live.trans lowLive, ?_, ?_, ?_,
    pAligned, ?_, perm, ?_, ?_, ?_, ?_⟩
  · change (invoke true base (setUpper t)).readReg64 (.gpr 0#5) = _
    rw [invoke_reg _ _ _ _ (by decide), regs.1, reg19]
    simp [lane, offset, regionSlice, left]
  · change (invoke true base (setUpper t)).readReg64 (.gpr 1#5) = _
    rw [invoke_reg _ _ _ _ (by decide), regs.2.1, reg20]
    rfl
  · change (invoke true base (setUpper t)).readReg64 (.gpr 2#5) = _
    rw [invoke_reg _ _ _ _ (by decide), regs.2.2, reg21]
    rfl
  · rw [invoke_link]
    exact branch_align base c.alignedCode true
  · intro p grant
    rw [bytes, writeWords]
    exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ (low.readPerm p grant)
  · rw [bytes, writeWords]
    exact (lane_kept _ (lane (dst c.cpu) false) (left c.cpu) _ 6 (by change 48 ≤ 48; omega)
      (lane_valid rfl c.dstExtent false) c.leftExtent rfl (loDisjoint c.outputLeft) false).trans
      (lowMem.symm ▸ lane_kept c.cpu.mem (frame c.cpu) (left c.cpu) _ 6 (by change 48 ≤ 48; omega)
        c.stackExtent c.leftExtent rfl c.stackLeft false)
  · rw [bytes, writeWords]
    exact (lane_kept _ (lane (dst c.cpu) false) (right c.cpu) _ 6 (by change 48 ≤ 48; omega)
      (lane_valid rfl c.dstExtent false) c.rightExtent rfl (loDisjoint c.outputRight) true).trans
      (lowMem.symm ▸ lane_kept c.cpu.mem (frame c.cpu) (right c.cpu) _ 6 (by change 48 ≤ 48; omega)
        c.stackExtent c.rightExtent rfl c.stackRight true)
  · intro hi
    rw [bytes, writeWords]
    have poolUnchanged := Crypto.BlsFp2Add.read_words_after_disjoint_writes s.mem
      (lane (dst c.cpu) false) (pool base hi) (Crypto.BlsFpNeg.ARM64.nthWord (answer c.cpu false)) 6 (by change 48 ≤ 48; omega) (lane_valid rfl c.dstExtent false)
      (c.poolExtent hi) (loDisjoint (c.outputPool hi)) 0 (by cases hi <;> change 48 ≤ 48 <;> decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at poolUnchanged
    exact poolUnchanged.trans (low.poolMatches hi)

theorem last_ready {base : Word} (c : Call base) (low : Ready c false (startLow base c.cpu))
    {events : List InstructionObservation} (path : Path base c.cpu events (startHigh base c.cpu)) :
    Ready c true (startHigh base c.cpu) := by
  have effect := child_effect low
  have initial := entered_fields c.cpu
  have reg19 := ((effect.saved.regs 19 (by decide)).trans
    (invoke_reg (entered c.cpu) base false 19#5 (by decide))).trans initial.2.2.2.2.2.2.2.1
  have reg20 := ((effect.saved.regs 20 (by decide)).trans
    (invoke_reg (entered c.cpu) base false 20#5 (by decide))).trans initial.2.2.2.2.2.2.2.2.1
  have reg21 := ((effect.saved.regs 21 (by decide)).trans
    (invoke_reg (entered c.cpu) base false 21#5 (by decide))).trans initial.2.2.2.2.2.2.2.2.2
  exact upper_ready c low effect rfl c.live reg19 reg20 reg21
    (path.keeps_code (c.scalarLoaded true)) path.keeps_permissions

end Crypto.BlsFp2MulNrStandard.ARM64
