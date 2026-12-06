import Proofs.Ed25519PublicKey.RISCV64SHAFinalReturnAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Block (seedBlock)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

structure CallerSHADigestFinish (s opened : CPU) where
  digest : DigestPlacement (seedDigestEntry opened)
  status : Part seedFinalizeStatusImage seedFinalizeStatus (seedFinalBody opened)
  leave : Part seedFinalizeReturnImage (callerLeave 0) (execute seedFinalizeStatus (seedFinalBody opened))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem publicKeySHA_digestFinish {s opened : CPU} {seed : Vector UInt8 32}
    (entry : CallerSHACompressorEntry s opened) (ready : CallerSHADigestReset s opened) (caller : PublicKeyEntryMemory s)
    (memory : SHADigestMemory (s.pc - 2560#64) (seedDigestEntry opened))
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (input : SeedFinalizeInput opened seed) :
    CallerSHADigestFinish s opened := by
  let start := seedDigestEntry opened
  let body := seedFinalBody opened
  let exit := execute seedFinalizeStatus body
  let frame := s.reg 2#5 - 1664#64
  let base := s.pc - 2560#64
  obtain ⟨digest, text⟩ := seedSHADigest_fromMemory memory
  have view := emitDigest_effect start memory.index memory.disjoint 8 (by decide)
  have effect := seedFinalizeStatus_effect body
  have bodyPC : body.pc = base + 276#64 := by
    rw [show body.pc = _ from view.pc, if_neg (by decide : ¬ (8 : Nat) < 8), memory.origin, BitVec.add_assoc]
    rfl
  have bodyEven : body.pc.toNat % 2 = 0 := by
    rw [show body.pc = _ from view.pc, if_neg (by decide : ¬ (8 : Nat) < 8)]
    exact forwardEven start.pc 42 memory.even (by decide)
  have split : image.take 90 ++ seedFinalizeStatusImage ++ image.drop 91 = image := by decide +kernel
  have status : Part seedFinalizeStatusImage seedFinalizeStatus body :=
    segmentFromLoadedText base (image.take 90) seedFinalizeStatusImage (image.drop 91) seedFinalizeStatus
      bodyPC bodyEven (by rw [split]; exact text.loaded) 310 text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have exitText := text.segment status (by decide +kernel) rfl
  have exitPC : exit.pc = base + 278#64 := by
    rw [show exit.pc = _ from effect.2.2.2, bodyPC, BitVec.add_assoc]
    rfl
  have exitEven : exit.pc.toNat % 2 = 0 := by
    rw [show exit.pc = _ from effect.2.2.2]
    exact forwardEven body.pc 2 bodyEven (by decide)
  have compressed := runOneBlock_result (seedCompressorEntry opened) (seedBlock seed)
    (seedCompressor_ready opened seed input)
  have reset := digestReset_effect (seedCompressorReturn opened)
  have entrySP : (seedCompressorEntry opened).reg 2#5 = frame + 752#64 := by
    have core : (seedCompressorEntry opened).reg 2#5 - 752#64 = frame := entry.frame
    exact BitVec.sub_eq_iff_eq_add.mp core
  have stack : exit.reg 2#5 = frame + 752#64 :=
    effect.2.1.trans (view.stack.trans (reset.stack.trans (compressed.stack.trans entrySP)))
  have frameAligned : frame.toNat % 8 = 0 := by
    change (s.reg 2#5 - 1664#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change (2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 8 = 0
    have same := caller.stackAligned
    omega
  have readback : SHAFinalReturnMemory base exit := by
    refine ⟨exitText, exitPC, exitEven, ?_, ?_, ?_⟩
    · rw [stack]
      exact aligned_add _ _ frameAligned (by decide)
    · rw [stack]
      exact caller.stackRAM.offset (k := 752) (size := 104) (by decide) (by decide)
    · intro i fit
      rw [show exit.mem = _ from effect.2.2.1, stack, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact digest_keeps_read start 8 _ 1 (ready.readable _ 1 (stackRead _ (by omega)))
  exact ⟨digest, status, seedSHAFinalReturn_fromMemory readback⟩

end Crypto.Ed25519.PublicKey.RISCV64
