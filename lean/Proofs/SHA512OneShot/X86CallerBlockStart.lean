import Proofs.SHA512OneShot.X86CallerCompressorMemory

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.SHA512Block.X86_64 (blockSaved blockPassed frameCount blockGateCode)
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution enteredCaller entered_caller_state)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.X86_64 (read64_write64)

def callerBlockStart (s : Cpu) (m : ByteList) :=
  blockStart (messageBlocks m.bytes.data).length (enterFullCall (callerBlockFront s))

structure CallerBlockStart {base : Val} (s : Cpu) (m : ByteList) (t : Cpu) : Prop where
  pc : t.rip = base + 706#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 1032#64
  hash : t.regs.get .rdi = s.regs.get .rsp - 264#64
  source : t.regs.get .rsi = s.regs.get .rdi + BitVec.ofNat 64 m.offset
  count : t.mem.readSize .q (frameCount t) = BitVec.ofNat 64 (messageBlocks m.bytes.data).length
  live : t.ms = none
  outside : ∀ p, 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat → t.mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
theorem callerBlockStart_site {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (present : messageBlocks m.bytes.data ≠ []) :
    CallerBlockStart (base := base) s m (callerBlockStart s m) := by
  let entry := enterFullCall (callerBlockFront s)
  let saved := blockSaved entry
  let passed := blockPassed entry
  let opened := callerBlockStart s m
  have native := callerCompressorSite call present
  have above := entered_caller_state entry 648#64 7
  have savedEq : saved = enteredCaller entry 648#64 7 := caller_enter_execution entry _ _ native.live
  have live : saved.ms = none := by rw [savedEq, above.1]; exact native.live
  have savedPC : saved.rip = base + 689#64 := by
    rw [savedEq, above.2.1, show entry.rip = _ from native.pc, BitVec.add_assoc]
    rfl
  have savedRegs : saved.regs = entry.regs.set .rsp (callerStack entry 648#64) := by
    rw [savedEq, above.2.2.1]
  have savedCount : saved.regs.get .rdx = BitVec.ofNat 64 (messageBlocks m.bytes.data).length := by
    rw [savedRegs, Regs.get_set_ne _ _ _ _ (by decide)]
    exact native.count
  have nonzero : (messageBlocks m.bytes.data).length ≠ 0 := fun z => present (List.length_eq_zero_iff.mp z)
  have countFits : (messageBlocks m.bytes.data).length < 2^64 := by
    rw [messageBlocks_length]
    have := call.memory.countFits
    change m.bytes.size / 128 < 2^64
    omega
  have countWord : saved.regs.get .rdx ≠ 0#64 := by
    intro zero
    have v := congrArg BitVec.toNat (savedCount.symm.trans zero)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt countFits] at v
    exact nonzero v
  have gate := blockGate_effect saved live (fun impossible => (countWord impossible).elim)
  have gatePC : passed.rip = base + 698#64 := by
    rw [show passed.rip = _ from gate.cursor, if_neg countWord, savedPC, BitVec.add_assoc]
    rfl
  have atStack : callerStack entry 648#64 = s.regs.get .rsp - 1032#64 := by
    unfold callerStack
    rw [show entry.regs.get .rsp = _ from native.stack, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have regs : passed.regs = entry.regs.set .rsp (callerStack entry 648#64) := gate.registers.trans savedRegs
  have passedStack : passed.regs.get .rsp = s.regs.get .rsp - 1032#64 := by
    rw [regs, Regs.get_set_same, atStack]
  have spilled : opened = {passed with
      mem := passed.mem.writeSize .q (frameCount passed) (passed.regs.get .rdx)
      rip := passed.rip + 8#64} := by
    unfold opened callerBlockStart blockStart
    rw [if_neg nonzero]
    exact spill_effect passed gate.live
  change CallerBlockStart (base := base) s m opened
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [spilled, gatePC, BitVec.add_assoc]
    rfl
  · rw [spilled]
    exact passedStack
  · rw [spilled, regs, Regs.get_set_ne _ _ _ _ (by decide)]
    exact native.hash
  · rw [spilled, regs, Regs.get_set_ne _ _ _ _ (by decide)]
    exact native.source
  · rw [spilled]
    change (passed.mem.writeSize .q (frameCount passed) (passed.regs.get .rdx)).readSize .q (frameCount passed) = _
    rw [read64_write64, show passed.regs = saved.regs from gate.registers, savedCount]
  · rw [spilled]
    exact gate.live
  · intro p outside
    have around : frameCount passed = s.regs.get .rsp - 1032#64 + BitVec.ofNat 64 640 := by
      rw [frameCount, passedStack]
    have spillOutside := Crypto.SHA512OneShot.frameOffset p (s.regs.get .rsp - 1032#64) 640 1032 8
      (by decide) (by decide) outside
    have saveAddr : savedBase entry = s.regs.get .rsp - 1032#64 + BitVec.ofNat 64 648 := by
      rw [callerSavedBase, atStack]
    have saveOutside := Crypto.SHA512OneShot.frameOffset p (s.regs.get .rsp - 1032#64) 648 1032 48
      (by decide) (by decide) outside
    rw [spilled, store64_outside _ _ _ _ (by rw [around]; exact spillOutside),
      show passed.mem = _ from gate.memory, savedEq, above.2.2.2,
      ← frame_saved_memory .entry entry]
    exact (frame_saved_outside .entry entry p (by rwa [saveAddr])).trans (callerCompressor_outside call present p outside)

end Crypto.SHA512OneShot.X86_64
