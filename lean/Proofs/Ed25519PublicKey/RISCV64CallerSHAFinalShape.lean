import Proofs.Ed25519PublicKey.RISCV64CallerSHAUpdateInputs

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (frameSlot)

structure SeedFinalEntryGeometry (s : CPU) : Prop where
  ctx : (seedFinalizeEntered (seedWrapperFinalEntry s)).reg 10#5 = seedWrapperContext s
  dest : (seedFinalizeEntered (seedWrapperFinalEntry s)).reg 11#5 = s.reg 11#5
  pc : (seedFinalizeEntered (seedWrapperFinalEntry s)).pc = s.pc + 412#64
  link : (seedWrapperFinalEntry s).reg 1#5 = s.pc + 54#64
  saved : savedBase (seedWrapperFinalEntry s) = seedWrapperContext s - 112#64
  localStack : localBase (seedFinalizeEntered (seedWrapperFinalEntry s)) = seedWrapperContext s - 864#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedWrapper_finalGeometry (s : CPU) (init : SeedInitInput (seedWrapperInitEntry s))
    (data : SeedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry s)))
    (saved : SeedUpdateSaved (seedWrapperUpdateEntry s)) :
    SeedFinalEntryGeometry s := by
  let done := seedWrapperUpdateReturn s
  let final := seedWrapperFinalEntry s
  let opened := seedFinalizeEntered final
  have returned := seedUpdateCall_result (seedWrapperUpdateEntry s) data saved
  have entryPC : done.pc = s.pc + 46#64 := returned.returns.trans (updateLink s init)
  have call := seedWrapperFinal_effect done
  have initArg := seedWrapperInit_effect (seedWrapperEntered s)
  have initDone := seedInitCall_result (seedWrapperInitEntry s) init
  have updateArg := seedWrapperUpdate_effect (seedWrapperInitReturn s)
  have out : done.reg 9#5 = s.reg 11#5 :=
    (returned.saved ⟨2, by decide⟩).trans (updateArg.2.2.trans
      ((initDone.kept 9#5 (by decide) (by decide)).trans (initArg.2.2.trans (enter_keeps s 208 11#5 (by decide)))))
  obtain ⟨ctx, stack⟩ := finalEntry_context s init data saved
  have finalPC : final.pc = s.pc + 384#64 := by
    rw [show final.pc = _ from call.1.pc, entryPC, BitVec.add_assoc]
    rfl
  have base : savedBase final = seedWrapperContext s - 112#64 := by rw [savedBase, stack]
  refine ⟨ctx, (enter_keeps final 0 11#5 (by decide)).trans (call.2.1.trans out), ?_, ?_, base, ?_⟩
  · have pc : opened.pc = final.pc + 28#64 := (caller_enter_execution final 0).2.1
    rw [pc, finalPC, BitVec.add_assoc]
    rfl
  · rw [show final.reg 1#5 = _ from call.1.ra, entryPC, BitVec.add_assoc]
    rfl
  · have sp : opened.reg 2#5 = savedBase final := enter_stack final 0
    unfold localBase reservedStack
    rw [sp, base, BitVec.sub_sub]
    rfl

end Crypto.Ed25519.PublicKey.RISCV64
