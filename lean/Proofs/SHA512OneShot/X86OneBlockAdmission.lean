import Proofs.SHA512OneShot.X86CallerBlockStart

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.SHA512Block.X86_64 (blockSaved blockPassed frameCount blockGateCode hashAddress)
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution enteredCaller entered_caller_state)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.X86_64 (read64_write64)

structure OneBlockStart (s out : Cpu) : Prop where
  pc : out.rip = s.rip + 34#64
  stack : out.regs.get .rsp = callerStack s 648#64
  context : hashAddress out = hashAddress s
  source : out.regs.get .rsi = s.regs.get .rsi
  count : out.mem.readSize .q (frameCount out) = 1#64
  live : out.ms = none
  outside : ∀ p, 696 ≤ (p - callerStack s 648#64).toNat → out.mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
theorem oneBlockStart (s : Cpu) (alive : s.ms = none) (count : s.regs.get .rdx = 1#64) :
    OneBlockStart s (blockStart 1 s) := by
  let saved := blockSaved s
  let passed := blockPassed s
  let out := blockStart 1 s
  have savedEq : saved = enteredCaller s 648#64 7 := caller_enter_execution s _ _ alive
  have view := entered_caller_state s 648#64 7
  have live : saved.ms = none := by rw [savedEq, view.1]; exact alive
  have savedPC : saved.rip = s.rip + 17#64 := by rw [savedEq, view.2.1]; rfl
  have savedRegs : saved.regs = s.regs.set .rsp (callerStack s 648#64) := by rw [savedEq, view.2.2.1]
  have savedCount : saved.regs.get .rdx = 1#64 := by
    rw [savedRegs, Regs.get_set_ne _ _ _ _ (by decide)]
    exact count
  have nonzero : saved.regs.get .rdx ≠ 0#64 := by rw [savedCount]; decide
  have gate := blockGate_effect saved live (fun z => (nonzero z).elim)
  have passedPC : passed.rip = s.rip + 26#64 := by
    rw [show passed.rip = _ from gate.cursor, if_neg nonzero, savedPC, BitVec.add_assoc]
    rfl
  have regs : passed.regs = s.regs.set .rsp (callerStack s 648#64) := gate.registers.trans savedRegs
  have stack : passed.regs.get .rsp = callerStack s 648#64 := by rw [regs, Regs.get_set_same]
  have spilled : out = { passed with
      mem := passed.mem.writeSize .q (frameCount passed) (passed.regs.get .rdx)
      rip := passed.rip + 8#64 } := by
    unfold out blockStart
    rw [if_neg (by decide : (1 : Nat) ≠ 0)]
    exact spill_effect passed gate.live
  change OneBlockStart s out
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [spilled, passedPC, BitVec.add_assoc]; rfl
  · rw [spilled]; exact stack
  · rw [spilled]; unfold hashAddress; rw [regs, Regs.get_set_ne _ _ _ _ (by decide)]
  · rw [spilled, regs, Regs.get_set_ne _ _ _ _ (by decide)]
  · rw [spilled]
    change (passed.mem.writeSize .q (frameCount passed) (passed.regs.get .rdx)).readSize .q (frameCount passed) = _
    rw [read64_write64, show passed.regs = _ from gate.registers, savedCount]
  · rw [spilled]; exact gate.live
  · intro p away
    have avoidCount : 8 ≤ (p - frameCount passed).toNat := by
      rw [frameCount, stack]
      exact Crypto.SHA512OneShot.frameOffset _ _ 640 696 8 (by decide) (by decide) away
    have avoidSaved : 48 ≤ (p - savedBase s).toNat := by
      rw [callerSavedBase]
      exact Crypto.SHA512OneShot.frameOffset _ _ 648 696 48 (by decide) (by decide) away
    rw [spilled, store64_outside _ _ _ _ avoidCount, show passed.mem = _ from gate.memory, savedEq, view.2.2.2,
      ← frame_saved_memory .entry s]
    exact frame_saved_outside .entry s p avoidSaved

end Crypto.SHA512OneShot.X86_64
