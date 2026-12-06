import Proofs.Ed25519PublicKey.RISCV64SHAWrapperReturnAdmission
import Proofs.SHA512Block.RISCV64SeedWrapperResult

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry literalRegion)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (roundConstant hashSeed)

private abbrev updateImage := Crypto.SHA512SeedImage.RISCV64.update
private abbrev finalImage := Crypto.SHA512SeedImage.RISCV64.final
private abbrev blockImage := Crypto.SHA512SeedImage.RISCV64.blocks

structure CallerSHAWrapper (s sha : CPU) (seed : Vector UInt8 32) where
  input : SeedWrapperCallInputs sha seed
  placement : SeedWrapperPlacement sha
  startPermissions : ∀ p, sha.mem.perm p = s.mem.perm p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2700000 in
theorem publicKeySHA_wrapperMemory (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (caller : PublicKeyEntryMemory s) (pcAligned : s.pc.toNat % 8 = 0)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (updateText : CallerText updateImage (s.pc - 2768#64) 208 s)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (finalText : CallerText finalImage (s.pc - 2560#64) 310 s)
    (blocks : CallerText blockImage (s.pc - 2240#64) 1536 s)
    (table : RAMWindow (s.pc - 704#64) 640)
    (tableRead : ∀ i < 80, s.mem.canRead (s.pc - 704#64 + wordOffset i) 8 = true)
    (words : ∀ i : Fin 80, s.mem.read64 ((literalRegion .rvLinux s.pc .roundConstants).base + wordOffset i.val) =
      roundConstant i) :
    CallerSHAWrapper s (expandSeedHashEntry (publicKeyExpandEntry s)) seed := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let final := seedWrapperFinalEntry sha
  let done := seedWrapperFinalReturn sha
  let frame := s.reg 2#5 - 1664#64
  have image := publicKeySHAInit_memory s seed call geometry rights bytes
  have init := seedWrapperInitialization_fromMemory sha image
  have update := publicKeySHA_updatePlacement s seed call geometry rights bytes updateText stackRead
  have updateData := publicKeySHA_updateInputs s seed call geometry rights bytes
  have args := seedWrapperUpdateArgs_fromText sha init image.wrapper (publicKeySHA_pcEven s seed call geometry bytes)
  have dispatch := publicKeySHA_finalDispatch s seed call geometry rights bytes updateText stackRead finalText
  have placed := publicKeySHA_finalizeMemory s seed call caller pcAligned geometry rights bytes updateText stackRead
    finalText blocks table tableRead words
  have inv : SeedWrapperCallInputs sha seed := ⟨init.data, updateData.1, updateData.2, placed.input, placed.saved⟩
  have initText := seedWrapperInit_keepsText init image.wrapper
  have before := (updatePlacement_keepsText update (initText.segment args (by decide +kernel) rfl)).segment
    dispatch.args (by decide +kernel) rfl
  have perm (p : Addr) : final.mem.perm p = s.mem.perm p :=
    (congrArg (fun q : CPU => q.mem.perm p) (finalEntry_execute s)).trans (execute_perm _ _ _)
  obtain ⟨_, traced⟩ := seedFinalizeCall_borrowed (scope := publicKeyScope s) final seed placed.input placed.placement
    (rights.preserved perm)
  have text := before.borrowed traced
  have result := seedFinalizeCall_result final seed placed.input placed.saved
  have view := seedWrapper_finalGeometry sha init.data updateData.1 updateData.2
  have donePC : done.pc = sha.pc + 54#64 := result.returns.trans view.link
  have doneEven : done.pc.toNat % 2 = 0 := result.returns.symm ▸ placed.saved.returnEven
  have expanded := expandHashEntry_effect _ seed (publicKeyExpand_seedInput s seed geometry bytes)
  have shaStack : sha.reg 2#5 = frame + 1184#64 :=
    expanded.stack.trans ((enter_stack expand 64).trans (expandEntry_frame s))
  have stack : done.reg 2#5 + 208#64 = frame + 1072#64 := by
    rw [show done.reg 2#5 = _ from wrapperInner_stack sha seed inv, reservedStack, shaStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have aligned : frame.toNat % 8 = 0 := by
    change (s.reg 2#5 - 1664#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change (2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 8 = 0
    have same := caller.stackAligned
    omega
  have returning : SHAWrapperReturnMemory sha.pc done := by
    refine ⟨text, donePC, doneEven, ?_, ?_, ?_⟩
    · rw [stack]
      exact caller.stackRAM.offset (k := 1072) (size := 104) (by decide) (by decide)
    · rw [stack]
      exact aligned_add _ _ aligned (by decide)
    · intro j fit
      rw [stack, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply SeedBorrowedTrace.keepsRead traced
      rw [show final.mem = _ from congrArg CPU.mem (finalEntry_execute s)]
      exact (execute_grants toFinalEntry s _ 1).2 (stackRead _ (by omega))
  have leave := seedSHAWrapperReturn_fromMemory returning
  refine ⟨inv, ⟨init.leaf, update, placed.placement, init.save, init.args, args, dispatch.args, leave.status, leave.leave⟩, ?_⟩
  intro p
  exact (congrArg (fun q : CPU => q.mem.perm p) (hashEntry_eq s)).trans (execute_perm _ _ _)

theorem CallerSHAWrapper.sail {s sha : CPU} {seed : Vector UInt8 32} (call : CallerSHAWrapper s sha seed) :
    SeedPhase sha (seedWrapperReturned sha) :=
  seedWrapper_sail sha seed call.input call.placement

theorem CallerSHAWrapper.result {s sha : CPU} {seed : Vector UInt8 32} (call : CallerSHAWrapper s sha seed) :
    (∀ j : Fin 64, (seedWrapperReturned sha).mem.read8 (sha.reg 11#5 + BitVec.ofNat 64 j.val) = (hashSeed seed)[j.val].toBitVec) ∧
      (seedWrapperReturned sha).reg 10#5 = 0#64 ∧ (seedWrapperReturned sha).reg 2#5 = sha.reg 2#5 :=
  seedWrapper_digest sha seed call.input

end Crypto.Ed25519.PublicKey.RISCV64
