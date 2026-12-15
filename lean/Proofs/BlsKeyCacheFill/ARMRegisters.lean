import Proofs.BlsKeyCacheFill.ARMMove

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : State} {r : Request} {i : Nat}

structure Registers (r : Request) (i : Nat) (s : State) : Prop where
  keys : s.readReg64 .x19 = r.args.keys
  index : s.readReg64 .x20 = BitVec.ofNat 64 i
  bound : s.readReg64 .x21 = BitVec.ofNat 64 r.stop
  cache : s.readReg64 .x22 = r.args.cache

structure InSlot (r : Request) (i : Nat) (s : State) : Prop extends Registers r i s where
  key : s.readReg64 .x23 = (r.input i).base
  entry : s.readReg64 .x24 = (r.slot i).base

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
    rw [stride]
  · rw [z.entry,slotAt,a.index,a.cache,r.slot_address]
    rw [off]

def differenceValue (s : State) := compareAt s.mem (s.readReg64 .x24) (s.readReg64 .x23)

theorem InSlot.hit (a : InSlot r i s) :
    (r.entryAt s.mem i).hit (r.keyAt s.mem i) ↔ tag s ≠ 0#64 ∧ differenceValue s = 0#64 := by
  rw [Request.hit_iff,tag,differenceValue,a.entry,a.key]

end Crypto.BlsKeyCacheFill.ARM64
