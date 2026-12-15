import Proofs.BlsKeyCacheFill.LoopFacts
import Proofs.BlsKeyCacheFill.RISCVCommit

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

def tested (s : CPU) := execute checkEnd s

theorem test_effect (a : Registers r i s) (v : r.Valid) (small : i < 2^64) :
    Steady s (tested s) ∧ (tested s).mem = s.mem ∧
      (tested s).pc = s.pc + if i < r.stop then 4#64 else 162#64 := by
  have e : s.reg 18#5 < s.reg 20#5 ↔ i < r.stop := by
    rw [a.index,a.bound];exact end_test v small
  rw [tested,end_effect]
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
  simp only [CPU.advance,e]
  split <;> rfl

theorem Registers.keep (a : Registers r i s) (h : Steady s t) : Registers r i t :=
  ⟨h.keys.trans a.keys,h.index.trans a.index,h.bound.trans a.bound,h.cache.trans a.cache⟩

def next (s : CPU) := execute iterate s

theorem next_effect (a : Registers r i s) :
    Registers r (i+1) (next s) ∧ (next s).mem = s.mem ∧ (next s).pc = s.pc-158#64 ∧
      (next s).reg 2#5 = s.reg 2#5 := by
  rw [next,iterate_effect s]
  refine ⟨?_,rfl,rfl,by simp (config := {decide := true}) [CPU.put,CPU.reg]⟩
  have idx : s.reg 18#5 + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [a.index,BitVec.ofNat_add]
  have k := a.keys
  have b := a.bound
  have c := a.cache
  simp (config := {decide := true}) [CPU.put,CPU.reg] at idx k b c
  constructor <;> simp (config := {decide := true}) [CPU.put,CPU.reg,k,b,c,idx]

def addressed (s : CPU) := execute addresses (tested s)

theorem addressed_effect (a : Registers r i s) (v : r.Valid) (small : i < 2^64)
    (test : i < r.stop) (read : Request.read s.mem r.args = r) :
    InSlot r i (addressed s) ∧ (addressed s).mem = s.mem ∧
      (addressed s).pc = s.pc+30#64 ∧
      (addressed s).reg 2#5 = s.reg 2#5 := by
  obtain ⟨h,m,p⟩ := test_effect a v small
  rw [if_pos test] at p
  have z := a.keep h
  have k := address_effect (tested s)
  refine ⟨z.locate (by rw [m];exact read) k,k.memory.trans m,?_,k.stack.trans h.stack⟩
  rw [addressed,k.pc,p,BitVec.add_assoc]
  rfl

end Crypto.BlsKeyCacheFill.RISCV64
