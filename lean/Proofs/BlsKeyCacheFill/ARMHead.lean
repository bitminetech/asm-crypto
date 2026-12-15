import Proofs.BlsKeyCacheFill.LoopFacts
import Proofs.BlsKeyCacheFill.ARMCommit

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : State} {r : Request} {i : Nat}

def tested (s : State) := runDecoded checkEnd s

theorem test_effect (a : Registers r i s) (v : r.Valid) (small : i < 2^64) :
    Steady s (tested s) ∧ (tested s).mem = s.mem ∧
      (tested s).pc = s.pc + if i < r.stop then 8#64 else 256#64 := by
  have e : s.readReg64 .x20 < s.readReg64 .x21 ↔ i < r.stop := by
    rw [a.index,a.bound];exact end_test v small
  rw [tested,end_effect]
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
  simp only [State.setPC,e]

theorem Registers.keep (a : Registers r i s) (h : Steady s t) : Registers r i t :=
  ⟨h.keys.trans a.keys,h.index.trans a.index,h.bound.trans a.bound,h.cache.trans a.cache⟩

def next (s : State) := runDecoded iterate s

theorem next_effect (a : Registers r i s) :
    Registers r (i+1) (next s) ∧ (next s).mem = s.mem ∧ (next s).pc = s.pc-248#64 ∧
      (next s).sp = s.sp ∧ (next s).status = s.status := by
  rw [next,iterate_effect s]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  have idx : s.readReg64 .x20 + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [a.index,BitVec.ofNat_add]
  have k := a.keys
  have b := a.bound
  have c := a.cache
  simp (config := {decide := true}) [State.setPC,State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write] at idx k b c
  constructor <;> simp (config := {decide := true}) [State.setPC,State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,k,b,c,idx]

def addressed (s : State) := runDecoded addresses (tested s)

theorem addressed_effect (a : Registers r i s) (v : r.Valid) (small : i < 2^64)
    (test : i < r.stop) (read : Request.read s.mem r.args = r)
    (stride : s.mem.canRead (r.args.cache+8#64) 8 = true)
    (offset : s.mem.canRead (r.args.cache+16#64) 8 = true) :
    InSlot r i (addressed s) ∧ (addressed s).mem = s.mem ∧
      (addressed s).pc = s.pc+32#64 ∧
      (addressed s).sp = s.sp ∧ (addressed s).status = s.status := by
  obtain ⟨h,m,p⟩ := test_effect a v small
  rw [if_pos test] at p
  have z := a.keep h
  have k := address_effect (tested s) (by rw [m,z.cache];exact stride) (by rw [m,z.cache];exact offset)
  refine ⟨z.locate (by rw [m];exact read) k,k.memory.trans m,?_,k.stack.trans h.stack,k.live.trans h.live⟩
  rw [addressed,k.pc,p,BitVec.add_assoc]
  rfl

end Crypto.BlsKeyCacheFill.ARM64
