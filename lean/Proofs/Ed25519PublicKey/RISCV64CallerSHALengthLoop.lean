import Proofs.Ed25519PublicKey.RISCV64SHALengthLoopAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff caller_read_of_bytes)

private abbrev updateImage := Crypto.SHA512SeedImage.RISCV64.update
private abbrev finalImage := Crypto.SHA512SeedImage.RISCV64.final

private theorem zeroPad_grants (s : CPU) (n : Nat) (addr : Addr) (width : Nat) :
    (runSeedZeroPad s n).mem.canWrite addr width = s.mem.canWrite addr width ∧
      (s.mem.canRead addr width = true → (runSeedZeroPad s n).mem.canRead addr width = true) := by
  induction n with
  | zero => exact ⟨rfl, id⟩
  | succ n ih =>
    have step := execute_grants seedPadCycle (runSeedZeroPad s n) addr width
    exact ⟨step.1.trans ih.1, fun h => step.2 (ih.2 h)⟩

private theorem lengthGate_grants (s : CPU) (addr : Addr) (width : Nat) :
    (seedFinalEndZero s).mem.canWrite addr width = s.mem.canWrite addr width ∧
      (s.mem.canRead addr width = true → (seedFinalEndZero s).mem.canRead addr width = true) := by
  have head := execute_grants seedFinalPrefix s addr width
  have zero := zeroPad_grants (execute seedFinalPrefix s) 95 addr width
  have gate := execute_grants [seedPadGuard] (afterSeedZeroPad s) addr width
  have effect : seedFinalEndZero s = execute [seedPadGuard] (afterSeedZeroPad s) := padGuard_exec _
  rw [effect]
  exact ⟨gate.1.trans (zero.1.trans head.1), fun read => gate.2 (zero.2 (head.2 read))⟩

structure CallerSHALengthPreparation (base : Addr) (s : CPU) where
  prelude : SHALengthPrelude base s
  loop : SHALengthLoopMemory base (seedFinalLengthStart s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem publicKeySHA_lengthPreparation (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (update : CallerText updateImage (s.pc - 2768#64) 208 s)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (finalizer : CallerText finalImage (s.pc - 2560#64) 310 s) :
    let opened := seedFinalizeEntered (seedWrapperFinalEntry (expandSeedHashEntry (publicKeyExpandEntry s)))
    CallerSHALengthPreparation (s.pc - 2560#64) opened := by
  let sha := expandSeedHashEntry (publicKeyExpandEntry s)
  let opened := seedFinalizeEntered (seedWrapperFinalEntry sha)
  let gate := seedFinalEndZero opened
  let chosen := seedFinalChooseLength opened
  let start := seedFinalLengthStart opened
  let frame := s.reg 2#5 - 1664#64
  have prefixMemory := publicKeySHA_finalPrefixMemory s seed call geometry rights bytes update stackRead finalizer
  have padding := publicKeySHA_zeroPadMemory s seed call geometry rights bytes update stackRead finalizer
  have seedData := publicKeySHA_finalSeedData s seed call geometry rights bytes
  have layout := (publicKeySHA_finalLayout s seed call geometry rights bytes).2
  have zero := zeroPad_exact opened seed prefixMemory.count seedData.2.1
  have g : gate = (afterSeedZeroPad opened).advance 16 := seedPadGuard_done _ zero.index zero.limit
  have chosenView := finalChooseView opened seed prefixMemory.count zero
  have ctx : opened.reg 10#5 + 64#64 = frame + BitVec.ofNat 64 928 := by
    have buf : opened.reg 10#5 + 72#64 = frame + 936#64 := layout.buffer
    calc
      opened.reg 10#5 + 64#64 = (opened.reg 10#5 + 72#64) - 8#64 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      _ = _ := by rw [buf, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have countAddr : gate.reg 8#5 + 64#64 = frame + BitVec.ofNat 64 928 := by
    rw [g, Crypto.RISCV64.reg_advance, zero.context, ctx]
  have executed : opened = execute (toFinalEntry ++ callerEnter 0) s := by
    rw [execute_append, ← finalEntry_execute]
    rfl
  have aligned : (frame + BitVec.ofNat 64 928).toNat % 8 = 0 := by
    apply aligned_add
    · change (s.reg 2#5 - 1664#64).toNat % 8 = 0
      rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
      change (2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 8 = 0
      have h := call.expand.entry.stackAligned
      omega
    · decide
  have countRead : (Access.read (gate.reg 8#5 + 64#64) .double).permitted gate.mem = true := by
    rw [countAddr]
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨aligned, (lengthGate_grants opened _ 8).2 ?_⟩
    rw [show opened.mem = _ from congrArg CPU.mem executed]
    apply (execute_grants _ s _ 8).2
    apply caller_read_of_bytes
    intro j fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stackRead _ (by omega)
  have ram : RAMWindow (gate.reg 8#5 + 64#64) 8 :=
    countAddr.symm ▸ call.expand.entry.stackRAM.offset (k := 928) (size := 8) (by decide) (by decide)
  have prior := seedLengthPrelude_fromMemory seed prefixMemory padding seedData.2.1 countRead ram
  have pos : start.reg 28#5 = frame + BitVec.ofNat 64 1048 := by
    rw [show start.reg 28#5 = _ from prior.shape.pointer,
      show chosen.reg 18#5 = gate.reg 18#5 from chosenView.1.2.2.2.2.1, g, Crypto.RISCV64.reg_advance,
      zero.buffer, layout.buffer, BitVec.add_assoc]
    rfl
  have gatePC : gate.pc = opened.pc + 50#64 := by
    rw [g, Crypto.RISCV64.pc_advance, zero.pc, BitVec.add_assoc]
    rfl
  have pc : start.pc = s.pc - 2560#64 + 140#64 := by
    rw [show start.pc = _ from prior.shape.pc, show chosen.pc = gate.pc + 46#64 from chosenView.1.1,
      gatePC, prefixMemory.pc]
    simp only [BitVec.add_assoc]
    rfl
  have even : start.pc.toNat % 2 = 0 := by
    have c : start.pc = opened.pc + 112#64 := by
      rw [show start.pc = _ from prior.shape.pc, show chosen.pc = gate.pc + 46#64 from chosenView.1.1, gatePC]
      simp only [BitVec.add_assoc]
      rfl
    rw [c]
    exact forwardEven opened.pc 112 prefixMemory.even (by decide)
  have same : start.mem = gate.mem := prior.shape.memory.trans chosenView.1.2.1
  refine ⟨prior, ⟨prior.text, pc, even, prior.shape.upper, prior.shape.lower, prior.shape.index,
    pos.symm ▸ call.expand.entry.stackRAM.offset (k := 1048) (size := 16) (by decide) (by decide), ?_, ?_⟩⟩
  · intro j fit
    rw [pos, BitVec.add_assoc, ← BitVec.ofNat_add, same]
    apply (lengthGate_grants opened _ 1).2
    rw [show opened.mem = _ from congrArg CPU.mem executed]
    exact (execute_grants _ s _ 1).2 (stackRead _ (by omega))
  · intro j fit
    rw [pos, BitVec.add_assoc, ← BitVec.ofNat_add, same, (lengthGate_grants opened _ 1).1,
      show opened.mem = _ from congrArg CPU.mem executed, (execute_grants _ s _ 1).1]
    simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, frame] using
      (allPerm_true_iff _ _ _ _).mp call.expand.entry.stackWrite (1048 + j) (by omega)

end Crypto.Ed25519.PublicKey.RISCV64
