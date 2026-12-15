import Proofs.BlsKeyCacheFill.X86Move

namespace Crypto.BlsKeyCacheFill.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : Cpu} {r : Request} {i : Nat}

structure Registers (r : Request) (i : Nat) (s : Cpu) : Prop where
  keys : s.regs.get .rbx = r.args.keys
  index : s.regs.get .rbp = BitVec.ofNat 64 i
  bound : s.regs.get .r13 = BitVec.ofNat 64 r.stop
  cache : s.regs.get .r12 = r.args.cache

structure InSlot (r : Request) (i : Nat) (s : Cpu) : Prop extends Registers r i s where
  key : s.regs.get .r14 = (r.input i).base
  entry : s.regs.get .r15 = (r.slot i).base

theorem InSlot.keep (a : InSlot r i s) (h : Steady s t) : InSlot r i t :=
  ⟨⟨h.keys.trans a.keys,h.index.trans a.index,h.bound.trans a.bound,h.cache.trans a.cache⟩,
    h.key.trans a.key,h.entry.trans a.entry⟩

theorem Registers.locate (a : Registers r i s) (read : Request.read (byteView s.mem) r.args = r)
    (z : Located s t) : InSlot r i t := by
  have stride : (byteView s.mem).read64 (r.args.cache + 8#64) = BitVec.ofNat 64 r.stride := by
    have e : ((byteView s.mem).read64 (r.args.cache + 8#64)).toNat = r.stride := congrArg Request.stride read
    simp [← e]
  have off : (byteView s.mem).read64 (r.args.cache + 16#64) = BitVec.ofNat 64 r.offset := by
    have e : ((byteView s.mem).read64 (r.args.cache + 16#64)).toNat = r.offset := congrArg Request.offset read
    simp [← e]
  refine ⟨⟨z.keys.trans a.keys,z.index.trans a.index,z.stop.trans a.bound,z.cache.trans a.cache⟩,?_,?_⟩
  · rw [z.input,inputAt,a.keys,a.index,a.cache,r.input_address]
    rw [byteView_read64,stride,BitVec.mul_comm,BitVec.add_comm]
  · rw [z.entry,slotAt,a.index,a.cache,r.slot_address]
    rw [byteView_read64,off,BitVec.mul_comm,BitVec.add_comm,BitVec.add_comm _ (BitVec.ofNat 64 r.offset),← BitVec.add_assoc]

def differenceValue (s : Cpu) := compareAt (byteView s.mem) (s.regs.get .r15) (s.regs.get .r14)

theorem InSlot.hit (a : InSlot r i s) :
    (r.entryAt (byteView s.mem) i).hit (r.keyAt (byteView s.mem) i) ↔ tag s ≠ 0#64 ∧ differenceValue s = 0#64 := by
  rw [Request.hit_iff,tag,differenceValue,a.entry,a.key,byteView_read64]

end Crypto.BlsKeyCacheFill.X86_64
