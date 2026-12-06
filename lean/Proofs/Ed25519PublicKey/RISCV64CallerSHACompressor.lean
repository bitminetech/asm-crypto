import Proofs.Ed25519PublicKey.RISCV64SHACompressorDispatch
import Proofs.Ed25519PublicKey.RISCV64SHAFinalEntryFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

private abbrev updateImage := Crypto.SHA512SeedImage.RISCV64.update
private abbrev finalImage := Crypto.SHA512SeedImage.RISCV64.final
private abbrev blockImage := Crypto.SHA512SeedImage.RISCV64.blocks

structure CallerSHACompressorEntry (s opened : CPU) where
  call : Part enterSeedCompressorImage enterSeedCompressor (seedFinalPrepared opened)
  pc : (seedCompressorEntry opened).pc = s.pc - 2240#64
  text : CallerText blockImage (seedCompressorEntry opened).pc 1536 (seedCompressorEntry opened)
  finalText : CallerText finalImage (s.pc - 2560#64) 310 (seedCompressorEntry opened)
  frame : localBase (seedCompressorEntry opened) = s.reg 2#5 - 1664#64
  hash : (seedCompressorEntry opened).reg 10#5 = (s.reg 2#5 - 1664#64) + 864#64
  input : (seedCompressorEntry opened).reg 11#5 = (s.reg 2#5 - 1664#64) + 936#64
  permissions : ∀ p, (seedCompressorEntry opened).mem.perm p = s.mem.perm p
  readable : ∀ p n, s.mem.canRead p n = true → (seedCompressorEntry opened).mem.canRead p n = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem publicKeySHA_compressorEntry (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (updateText : CallerText updateImage (s.pc - 2768#64) 208 s)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (finalText : CallerText finalImage (s.pc - 2560#64) 310 s)
    (blocks : CallerText blockImage (s.pc - 2240#64) 1536 s) :
    let opened := seedFinalizeEntered (seedWrapperFinalEntry (expandSeedHashEntry (publicKeyExpandEntry s)))
    CallerSHACompressorEntry s opened := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let opened := seedFinalizeEntered (seedWrapperFinalEntry sha)
  let prepared := seedFinalPrepared opened
  let compressor := seedCompressorEntry opened
  have memory := publicKeySHAInit_memory s seed call geometry rights bytes
  have init := seedWrapperInitialization_fromMemory sha memory
  have update := publicKeySHA_updatePlacement s seed call geometry rights bytes updateText stackRead
  have final := publicKeySHA_finalDispatch s seed call geometry rights bytes updateText stackRead finalText
  have args := seedWrapperUpdateArgs_fromText sha init memory.wrapper (publicKeySHA_pcEven s seed call geometry bytes)
  have arrival : ScopedSeedPhase (publicKeyScope s) sha opened := seedWrapper_finalEnteredPhase init args update final
  have fromRoot (p : Addr) : sha.mem.perm p = s.mem.perm p :=
    (congrArg (fun q : CPU => q.mem.perm p) (hashEntry_eq s)).trans (execute_perm _ _ _)
  obtain ⟨_, entered⟩ := arrival (rights.preserved fromRoot)
  have atOpened := rights.preserved (fun p => (entered.permissions p).trans (fromRoot p))
  have padding := publicKeySHA_paddingPlacement s seed call geometry rights bytes updateText stackRead finalText
  have prep := seedFinalPrepare_borrowed (scope := publicKeyScope s) opened padding
  obtain ⟨_, preparedPath⟩ := prep atOpened
  have finished := publicKeySHA_finalPrefixMemory s seed call geometry rights bytes updateText stackRead finalText
  have input := publicKeySHA_finalSeedData s seed call geometry rights bytes
  have compress := seedCompressorCall_fromText seed finished.text padding finished.pc finished.even input.1 input.2.1 atOpened
  have native := enterSeedCompressor_effect prepared
  have callPC : compressor.pc = s.pc - 2240#64 := by
    have padView := seedFinalPrepared_effect opened seed input.1 input.2.1
    rw [show compressor.pc = _ from native.pc, show prepared.pc = _ from padView.pc, finished.pc]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have source := expandPrefix_keepsText expand (publicKeyExpandPrefix_fromCaller s call.expand)
    (callerText_atExpandEntry call.expand.entry blocks)
  have atPad := (source.borrowed entered).borrowed preparedPath
  have text := atPad.segment compress (by decide +kernel) rfl
  have finalBytes := (finished.text.borrowed preparedPath).segment compress (by decide +kernel) rfl
  have padView := seedFinalPrepared_effect opened seed input.1 input.2.1
  have layout := (publicKeySHA_finalLayout s seed call geometry rights bytes).2
  have stack : compressor.reg 2#5 = opened.reg 2#5 := native.stack.trans padView.stack
  have stackBase : localBase compressor = s.reg 2#5 - 1664#64 := by
    unfold localBase
    rw [reservedStack, stack, ← reservedStack]
    exact layout.before
  have sourceAddr : compressor.reg 11#5 = (s.reg 2#5 - 1664#64) + 936#64 :=
    native.buffer.trans (padView.buffer.trans layout.buffer)
  have hashAddr : compressor.reg 10#5 = (s.reg 2#5 - 1664#64) + 864#64 := by
    have buf : opened.reg 10#5 + 72#64 = (s.reg 2#5 - 1664#64) + 936#64 := layout.buffer
    have sep : opened.reg 10#5 = (s.reg 2#5 - 1664#64) + 864#64 := by
      have eq := congrArg (fun p : Addr => p - 72#64) buf
      dsimp only at eq
      rw [BitVec.add_sub_cancel, BitVec.sub_eq_add_neg, BitVec.add_assoc] at eq
      exact eq
    exact native.context.trans (padView.context.trans sep)
  refine ⟨compress, callPC, callPC.symm ▸ text, finalBytes, stackBase, hashAddr, sourceAddr, ?_, ?_⟩
  · intro p
    exact (congrArg (fun m : Arm64.Memory => m.perm p) native.memory).trans
      ((preparedPath.permissions p).trans ((entered.permissions p).trans (fromRoot p)))
  · intro p n read
    have before : sha.mem.canRead p n = true := by
      rw [show sha.mem = _ from congrArg CPU.mem (hashEntry_eq s)]
      exact (execute_grants _ s p n).2 read
    rw [show compressor.mem = _ from native.memory]
    exact SeedBorrowedTrace.keepsRead preparedPath p n (SeedBorrowedTrace.keepsRead entered p n before)

end Crypto.Ed25519.PublicKey.RISCV64
