import Proofs.SHA512OneShot.X86OptionalMemory

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (firstPadBlock tailCount)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ARM64.Imported (address_delta)

def callerPreparedLength (s : Cpu) (m : ByteList) := finalPrepared (callerFinalizeSaved s m) (BitVec.ofNat 64 m.bytes.size)

theorem callerPreparedLength_eq {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    callerPreparedLength s m = readyLength (callerPadded s m) ((BitVec.ofNat 64 m.bytes.size) &&& 127#64).toNat := by
  unfold callerPreparedLength finalPrepared callerPadded
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.memory.countFits]

structure PreparedLengthSite (base : Val) (s t : Cpu) (m : ByteList) : Prop where
  pc : t.rip = base + 509#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 328#64
  context : t.regs.get .rbx = s.regs.get .rsp - 264#64
  buffer : t.regs.get .r12 = s.regs.get .rsp - 264#64 + 72#64
  output : t.regs.get .rbp = s.regs.get .rsi
  count : t.mem.readSize .q (t.regs.get .rbx + 64#64) = BitVec.ofNat 64 m.bytes.size
  live : t.ms = none
  memory : ReadyLengthMemory (callerPadded s m) t (BitVec.ofNat 64 m.bytes.size)
  outside : ∀ p, 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat → t.mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
theorem callerPreparedLength_site {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : PreparedLengthSite base s (callerPreparedLength s m) m := by
  let ready := callerPreparedLength s m
  let count := BitVec.ofNat 64 m.bytes.size
  let pad := callerPadded s m
  have eq := callerPreparedLength_eq call
  have opt := callerOptionalBlock call
  have view : OptionalResult pad ready := by
    rw [show ready = _ from eq]
    exact readyLength_result pad count (firstPadBlock m.bytes.data) opt.operands
  have mem : ReadyLengthMemory pad ready count := by
    rw [show ready = _ from eq]
    exact readyLength_memory pad count (firstPadBlock m.bytes.data) opt.operands
  have final := callerFinalizeSite call
  have padRegs := callerPadRegisters call
  have padPC : pad.rip = base + 459#64 := by
    rw [show pad.rip = _ from (callerPaddedResult call).cursor, final.pc, BitVec.add_assoc]; rfl
  have padSP : pad.regs.get .rsp = s.regs.get .rsp - 328#64 := padRegs.stack.trans final.stack
  have padHash : pad.regs.get .rbx = s.regs.get .rsp - 264#64 := padRegs.context.trans final.context
  have padBuf : pad.regs.get .r12 = s.regs.get .rsp - 264#64 + 72#64 := by rw [padRegs.buffer, final.context]
  have work : pad.regs.get .rsp - 704#64 = s.regs.get .rsp - 1032#64 := by rw [padSP, BitVec.sub_sub]; rfl
  have hashShift : s.regs.get .rsp - 264#64 = s.regs.get .rsp - 1032#64 + 768#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have bufShift : pad.regs.get .r12 = s.regs.get .rsp - 1032#64 + 840#64 := by
    rw [padBuf, hashShift, BitVec.add_assoc]; rfl
  refine ⟨?_, view.stack.trans padSP, view.context.trans padHash, view.buffer.trans padBuf,
    view.output.trans (padRegs.output.trans final.output), ?_, view.live, mem, ?_⟩
  · rw [view.cursor, padPC, BitVec.add_assoc]; rfl
  · change ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = count
    rw [view.context, ← show pad.mem.readSize .q (pad.regs.get .rbx + 64#64) = count from callerPadded_count call,
      byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply congrArg (fun byte => some (none, byte))
    apply mem.outside
    · intro _
      rw [work, padHash, hashShift, BitVec.add_assoc, BitVec.add_assoc, address_delta]
      exact (show ∀ j : Fin 8, 704 ≤ (768#64 + (64#64 + BitVec.ofNat 64 j.val)).toNat by decide +kernel) j
    · rw [BitVec.add_assoc, address_delta]
      exact (show ∀ j : Fin 8, 64 ≤ (64#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) j
    · rw [padBuf, padHash]
      let ctx := s.regs.get .rsp - 264#64
      change 112 ≤ (ctx + 64#64 + BitVec.ofNat 64 j.val - (ctx + 72#64)).toNat
      rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm ctx, BitVec.add_sub_cancel]
      exact (show ∀ j : Fin 8, 112 ≤ (64#64 + BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) j
  · intro p outside
    refine (mem.outside p ?_ ?_ ?_).trans (callerPadded_outside call p outside)
    · intro _
      rw [work]; exact (by decide : 704 ≤ 1032).trans outside
    · rw [padHash, hashShift]
      exact frameOffset p _ 768 1032 64 (by decide) (by decide) outside
    · rw [bufShift]
      exact frameOffset p _ 840 1032 112 (by decide) (by decide) outside

end Crypto.SHA512OneShot.X86_64
