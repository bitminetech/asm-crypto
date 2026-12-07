import Proofs.SHA512Blocks.RISCV64OrdinaryUpdateReturn
import Proofs.SHA512Blocks.RISCV64WrapperPath

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512CallerRebindImage.RISCV64 (entry)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase forwardEven segmentFromLoadedText)
open Crypto.Keccak256 (byteLength)

private theorem wrapperFinalArgs_effect (s : CPU) :
    let out := execute wrapperFinalArgs s
    SeedWrapperCallView s out 418#64 8#64 ∧ out.reg 11#5 = s.reg 9#5 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (config := {decide := true}) [wrapperFinalArgs, seedWrapperFinal, execute, Crypto.SHA512Block.RISCV64.scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem ordinaryUpdateKeepsDestination {base : Addr} (c : Invocation base) :
    (updateEntry c.view).reg 9#5 = c.view.reg 11#5 := by
  let s := c.view
  let back := initialized s
  have result := seedInitCall_result _ (wrapperInitSail_fromCaller c).data
  have init := seedWrapperInit_effect (wrapperEntered s)
  have original : (wrapperEntered s).reg 11#5 = s.reg 11#5 := by
    let entered := execute (callerEnter 208) s
    let adjusted := s.put 2#5 (reservedStack s 208)
    have registers : entered.regs = adjusted.regs := (caller_enter_execution s 208).1
    have transport : entered.reg 11#5 = adjusted.reg 11#5 := by unfold CPU.reg; rw [registers]
    exact transport.trans (by simp [adjusted, Crypto.RISCV64.reg_put])

  exact (seedWrapperUpdate_effect back).2.2.trans ((result.kept 9#5 (by decide) (by decide)).trans
    (init.2.2.trans original))

theorem ordinaryUpdateKeepsDestinationReturned {base : Addr} (c : Invocation base) :
    (copyReturned c).reg 9#5 = c.view.reg 11#5 :=
  ((ordinaryUpdateResult c).saved ⟨2, by decide⟩).trans (ordinaryUpdateKeepsDestination c)

private theorem wrapperFinalSlice :
    entry.take 21 ++ wrapperFinalImage ++ entry.drop 24 = entry := by decide +kernel

structure OrdinaryFinalEntry {base : Addr} (c : Invocation base) where
  args : Part wrapperFinalImage wrapperFinalArgs (arbitraryUpdated c.view c.message.bytes.size)
  pc : (arbitraryFinalEntry c.view c.message.bytes.size).pc = base + 464#64
  link : (arbitraryFinalEntry c.view c.message.bytes.size).reg 1#5 = base + 54#64
  context : (arbitraryFinalEntry c.view c.message.bytes.size).reg 10#5 = c.view.reg 2#5 - 320#64
  stack : (arbitraryFinalEntry c.view c.message.bytes.size).reg 2#5 = c.view.reg 2#5 - 320#64
  digest : (arbitraryFinalEntry c.view c.message.bytes.size).reg 11#5 = c.view.reg 11#5

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
noncomputable def ordinaryFinalEntry {base : Addr} (c : Invocation base) : OrdinaryFinalEntry c := by
  let pre := arbitraryUpdated c.view c.message.bytes.size
  have result := ordinaryUpdateResult c
  have code := c.codeSlice entry 0 (byteLength entry + 2) (by decide +kernel) (by decide +kernel)
    (by omega) (by simpa only [BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl] using c.caller.code.entryCode)
  have text : Nonempty (Crypto.Ed25519.PublicKey.RISCV64.CallerText entry base (byteLength entry + 2) pre) := by
    obtain ⟨_, path⟩ := ordinaryUpdate_borrowed c
    exact ⟨(by
      simpa only [BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl] using code.native path)⟩
  let ready := Classical.choice text
  have loc : pre.pc = base + 46#64 := result.pc
  have baseEven : base.toNat % 2 = 0 := by have := c.caller.imageAligned; omega
  have even : pre.pc.toNat % 2 = 0 := (congrArg (fun p : Addr => p.toNat % 2 = 0) loc).mpr
    (forwardEven _ 46 baseEven (by decide))
  have silent : dataEvents wrapperFinalArgs pre = [] := rfl
  have placed := segmentFromLoadedText base (entry.take 21) wrapperFinalImage (entry.drop 24) wrapperFinalArgs
      loc even (by rw [wrapperFinalSlice]; exact ready.loaded) _ ready.ram ready.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by rw [silent]; simp) (by rw [silent]; simp)
  have effect := wrapperFinalArgs_effect pre
  have saved : pre.reg 9#5 = c.view.reg 11#5 :=
    (result.saved ⟨2, by decide⟩).trans (ordinaryUpdateKeepsDestination c)
  refine ⟨placed, effect.1.pc.trans ?_, effect.1.ra.trans ?_,
    effect.1.ctx.trans result.stack, effect.1.sp.trans result.stack, effect.2.trans saved⟩
  · rw [loc, BitVec.add_assoc]; rfl
  · rw [loc, BitVec.add_assoc]; rfl

set_option maxRecDepth 16384 in
theorem ordinaryFinalEntry_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (arbitraryFinalEntry c.view c.message.bytes.size) := by
  obtain ⟨head, update⟩ := ordinaryUpdate_borrowed c
  have call : ScopedSeedPhase c.memory.scope (arbitraryUpdated c.view c.message.bytes.size)
      (arbitraryFinalEntry c.view c.message.bytes.size) :=
    ScopedSeedPhase.segment (ordinaryFinalEntry c).args finalArgsCheck.1 finalArgsCheck.2 finalArgsBound
  obtain ⟨tail, dispatch⟩ := BorrowedPhase.fromSeed call (c.scoped.preserved update.permissions)
  exact ⟨head ++ tail, update.append dispatch⟩

end Crypto.SHA512Blocks.RISCV64.Caller
