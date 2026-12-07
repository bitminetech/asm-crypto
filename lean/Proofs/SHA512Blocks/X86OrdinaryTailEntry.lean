import Proofs.SHA512Blocks.X86OrdinaryBlockImage
import Proofs.SHA512Blocks.X86OrdinaryTailPrefix

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.X86_64 (savedReg)
open Crypto.SHA512Block.X86_64

private theorem buffersSurvive (s : Cpu) (live : s.ms = none) :
    let t := run fullBuffers s
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .r12 = s.regs.get .r12 ∧
      t.regs.get .rbp = s.regs.get .rbp + (s.regs.get .rdx <<< 7) := by
  simp (config := {decide := true}) [fullBuffers, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags,
    Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same, Flags.shiftCount, Flags.addResult,
    BitVec.shiftLeft_eq, BitVec.add_comm]

private theorem argsSurvive (s : Cpu) (live : s.ms = none) :
    let t := fullCall s
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .r12 = s.regs.get .r12 ∧
      t.regs.get .rbp = s.regs.get .rbp := by
  simp (config := {decide := true}) [fullCall, fullArgs, storeCount, pointCount, step, Cpu.stopped,
    live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
    Cpu.getReg, Cpu.writeMem, Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same,
    Ea.addr, Ea.offset]

private theorem directSurvive (s : Cpu) (live : s.ms = none)
    (pc : canonical (s.rip + 5#64 + 430#64) = true) :
    let t := step (seedCall 430#64) s
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .r12 = s.regs.get .r12 ∧
      t.regs.get .rbp = s.regs.get .rbp := by
  rw [show step (seedCall 430#64) s = _ from Crypto.HMACSHA256.X86_64.direct_call s _ live pc]
  simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem,
    Regs.get_set_same, Regs.get_set_ne]

private theorem countTimes128 (n : Val) (small : n.toNat < 2^57) :
    n <<< 7 = BitVec.ofNat 64 (128 * n.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  congr 1
  omega

structure OrdinaryTailEntry (base : Val) (s : Cpu) (m : ByteList) : Prop where
  pc : (afterBlocks (updateEntry s)).rip = base + 354#64
  live : (afterBlocks (updateEntry s)).ms = none
  stack : (afterBlocks (updateEntry s)).regs.get .rsp = s.regs.get .rsp - 328#64
  context : (afterBlocks (updateEntry s)).regs.get .rbx = s.regs.get .rsp - 264#64
  length : (afterBlocks (updateEntry s)).regs.get .r12 = BitVec.ofNat 64 m.bytes.size
  tail : (afterBlocks (updateEntry s)).regs.get .rbp =
    s.regs.get .rdi + BitVec.ofNat 64 (m.offset + 128 * (m.bytes.size / 128))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem ordinaryTailEntry {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : OrdinaryTailEntry base s m := by
  let entry := updateEntry s
  let core := compressorEntry entry
  let size := blockCount entry
  let middle := fullPrepared entry
  let ready := fullCall middle
  have gate := ordinaryUpdateGate caller
  have shape := logicalCountSize caller
  by_cases empty : size = 0#64
  · have sized : m.bytes.size / 128 = 0 := shape.symm.trans (congrArg BitVec.toNat empty)
    have skip : afterBlocks entry = noBlocks entry := if_pos empty
    have pc : (noBlocks entry).rip = base + 354#64 := gate.pc.trans (if_pos empty)
    have tail : (noBlocks entry).regs.get .rbp =
        s.regs.get .rdi + BitVec.ofNat 64 (m.offset + 128 * (m.bytes.size / 128)) := by
      rw [sized, Nat.mul_zero, Nat.add_zero]
      exact gate.source
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [show updateEntry s = entry from rfl, skip]
    · exact pc
    · exact gate.running
    · exact gate.stack
    · exact gate.context
    · exact gate.length
    · exact tail
  · have native := ordinaryBlockDispatch caller empty
    have roll := (ordinaryBlockSubcall caller empty).result
    have location : core.mem.readSize .q (core.regs.get .rsp) = base + 354#64 := by
      open Crypto.SHA512CallerRebindImage.X86_64 in
      have jump := seedCall_replays update (base + 176#64) _ ready 173 430#64 (by decide) fullDecode.2.2.2 native.call
      have ret : core.mem.readSize .q (core.regs.get .rsp) = ready.rip + 5#64 := jump.returnWord
      rw [ret, show ready.rip = _ from native.call.site, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have path : afterBlocks entry = returned size.toNat core := if_neg empty
    have prep := buffersSurvive (noBlocks entry) gate.running
    have args := argsSurvive middle (fullBuffers_effect (noBlocks entry) gate.running).2.1
    have link := directSurvive ready native.call.live native.call.canonical
    have pc := roll.cursor.trans location
    have stack : (returned size.toNat core).regs.get .rsp = s.regs.get .rsp - 328#64 := by
      rw [show (returned size.toNat core).regs.get .rsp = _ from roll.stack, show core.regs.get .rsp = _ from native.stack]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have context := (roll.saved 0).trans (link.1.trans (args.1.trans (prep.1.trans gate.context)))
    have len := (roll.saved 2).trans (link.2.1.trans (args.2.1.trans (prep.2.1.trans gate.length)))
    have tail := (roll.saved 1).trans (link.2.2.trans (args.2.2.trans prep.2.2))
    have count : size.toNat = m.bytes.size / 128 := shape
    have small : size.toNat < 2^57 := by
      have := caller.memory.countFits
      change m.bytes.size < 2^64 at this
      omega
    have pointer : (returned size.toNat core).regs.get .rbp =
        s.regs.get .rdi + BitVec.ofNat 64 (m.offset + 128 * (m.bytes.size / 128)) := by
      have t : (returned size.toNat core).regs.get .rbp = (noBlocks entry).regs.get .rbp + (size <<< 7) := tail
      rw [t, show (noBlocks entry).regs.get .rbp = _ from gate.source, countTimes128 _ small, shape,
        BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [show updateEntry s = entry from rfl, path]
    · exact pc
    · exact roll.live
    · exact stack
    · exact context
    · exact len
    · exact pointer

end Crypto.SHA512Blocks.X86_64.Caller
