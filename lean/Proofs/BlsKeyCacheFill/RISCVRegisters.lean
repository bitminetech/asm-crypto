import Proofs.BlsKeyCacheFill.RISCVMove

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

structure Registers (r : Request) (i : Nat) (s : CPU) : Prop where
  keys : s.reg 9#5 = r.args.keys
  index : s.reg 18#5 = BitVec.ofNat 64 i
  bound : s.reg 20#5 = BitVec.ofNat 64 r.stop
  cache : s.reg 19#5 = r.args.cache

structure InSlot (r : Request) (i : Nat) (s : CPU) : Prop extends Registers r i s where
  key : s.reg 25#5 = (r.input i).base
  entry : s.reg 26#5 = (r.slot i).base

theorem InSlot.keep (a : InSlot r i s) (h : Steady s t) : InSlot r i t :=
  ⟨⟨h.keys.trans a.keys,h.index.trans a.index,h.bound.trans a.bound,h.cache.trans a.cache⟩,
    h.key.trans a.key,h.entry.trans a.entry⟩

theorem Registers.locate (a : Registers r i s) (read : Request.read s.mem r.args = r)
    (z : Located s t) : InSlot r i t := by
  have stride : s.mem.read64 (r.args.cache + 8#64) = BitVec.ofNat 64 r.stride := by
    have e : (s.mem.read64 (r.args.cache + 8#64)).toNat = r.stride := congrArg Request.stride read
    simp [← e]
  have off : s.mem.read64 (r.args.cache + 16#64) = BitVec.ofNat 64 r.offset := by
    have e : (s.mem.read64 (r.args.cache + 16#64)).toNat = r.offset := congrArg Request.offset read
    simp [← e]
  refine ⟨⟨z.keys.trans a.keys,z.index.trans a.index,z.stop.trans a.bound,z.cache.trans a.cache⟩,?_,?_⟩
  · rw [z.input,inputAt,a.keys,a.index,a.cache,r.input_address]
    rw [BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.setWidth_eq,stride,BitVec.add_comm]
  · rw [z.entry,slotAt,a.index,a.cache,r.slot_address]
    rw [BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq,off,BitVec.add_comm,BitVec.add_comm _ (BitVec.ofNat 64 r.offset),← BitVec.add_assoc]

def differenceValue (s : CPU) := compareAt s.mem (s.reg 26#5) (s.reg 25#5)

theorem InSlot.hit (a : InSlot r i s) :
    (r.entryAt s.mem i).hit (r.keyAt s.mem i) ↔ tag s ≠ 0#64 ∧ differenceValue s = 0#64 := by
  rw [Request.hit_iff,tag,differenceValue,a.entry,a.key]

end Crypto.BlsKeyCacheFill.RISCV64
