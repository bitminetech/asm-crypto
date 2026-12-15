import Proofs.BlsKeyCacheFill.LoopFacts
import Proofs.BlsKeyCacheFill.X86Commit

namespace Crypto.BlsKeyCacheFill.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : Cpu} {r : Request} {i : Nat}

def tested (s : Cpu) := execute checkEnd s

theorem test_effect (a : Registers r i s) (v : r.Valid) (small : i < 2^64)
    (live : s.ms = none) (target : canonical (s.rip+433#64) = true) :
    Steady s (tested s) ∧ (tested s).mem = s.mem ∧
      (tested s).rip = s.rip + if i < r.stop then 9#64 else 433#64 := by
  have e : s.regs.get .rbp < s.regs.get .r13 ↔ i < r.stop := by
    rw [a.index,a.bound];exact end_test v small
  obtain ⟨p,z,m,h⟩ := end_effect s live target
  rw [tested]
  refine ⟨?_,m,?_⟩
  · constructor <;> first | exact h.trans live.symm | rw [z]
  · simp only [p,e]

theorem Registers.keep (a : Registers r i s) (h : Steady s t) : Registers r i t :=
  ⟨h.keys.trans a.keys,h.index.trans a.index,h.bound.trans a.bound,h.cache.trans a.cache⟩

def next (s : Cpu) := execute iterate s

theorem next_effect (a : Registers r i s) (live : s.ms = none) (target : canonical (s.rip-425#64) = true) :
    Registers r (i+1) (next s) ∧ (next s).mem = s.mem ∧ (next s).rip = s.rip-425#64 ∧
      (next s).regs.get .rsp = s.regs.get .rsp ∧ (next s).ms = s.ms := by
  rw [next,iterate_effect s live target]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  have idx : s.regs.get .rbp + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [a.index,BitVec.ofNat_add]
  have k := a.keys
  have b := a.bound
  have c := a.cache
  simp (config := {decide := true}) [Regs.get_set_same,Regs.get_set_ne] at idx k b c
  constructor <;> simp (config := {decide := true}) [Regs.get_set_same,Regs.get_set_ne,k,b,c,idx]

def addressed (s : Cpu) := execute addresses (tested s)

theorem addressed_effect (a : Registers r i s) (v : r.Valid) (small : i < 2^64)
    (test : i < r.stop) (read : Request.read (byteView s.mem) r.args = r)
    (live : s.ms = none) (target : canonical (s.rip+433#64) = true) :
    InSlot r i (addressed s) ∧ (addressed s).mem = s.mem ∧
      (addressed s).rip = s.rip+39#64 ∧
      (addressed s).regs.get .rsp = s.regs.get .rsp ∧ (addressed s).ms = s.ms := by
  obtain ⟨h,m,p⟩ := test_effect a v small live target
  rw [if_pos test] at p
  have z := a.keep h
  have k := address_effect (tested s) (h.live.trans live)
  refine ⟨z.locate (by rw [m];exact read) k,k.memory.trans m,?_,k.stack.trans h.stack,k.live.trans live.symm⟩
  rw [addressed,k.pc,p,BitVec.add_assoc]
  rfl

end Crypto.BlsKeyCacheFill.X86_64
