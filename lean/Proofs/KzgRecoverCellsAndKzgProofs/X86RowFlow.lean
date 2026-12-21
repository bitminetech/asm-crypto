import Proofs.KzgRecoverCellsAndKzgProofs.X86RowSlots

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)

open Crypto.X86_64 (byteView)

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {i : Nat}

def tested (s : Cpu) := execute (code .test) s

theorem Row.test (h : Row l v u i s)
    (size : i ≤ v.cells.size) (pos : s.rip = c.base + 182#64) (target : canonical (c.base + 234#64) = true) :
    Row l v u i (tested s) ∧ (tested s).mem = s.mem ∧
    (tested s).regs.get .rax = BitVec.ofNat 64 i ∧
    (tested s).rip = c.base + (if i < v.cells.size then 193#64 else 234#64) := by
  have limit := h.table.room.ready.hi
  have length := h.table.room.ready.lengths
  have bound : i < 2^64 := by omega
  have ix : (index s).toNat = i := by
    rw [h.current,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  rw [tested,branch s h.live (by rw [pos,BitVec.add_assoc]; exact target)]
  refine ⟨⟨h.same ?_ rfl h.live,?_⟩,rfl,?_,?_⟩
  · simp (config := {decide := true}) [bank,Regs.get_set_ne]
  · simp (config := {decide := true}) [index,addr,Regs.get_set_ne] at ⊢; exact h.current
  · simpa using h.current
  · change s.rip + (if (index s).toNat < (count s).toNat then 11#64 else 52#64) = _
    rw [ix,h.size,pos]
    split <;> rw [BitVec.add_assoc] <;> rfl

theorem Row.gate (h : Row l v u i s) : Row l v u i (gated s) ∧ (gated s).mem = s.mem := by
  have eq : (gated s).regs = s.regs ∧ (gated s).mem = s.mem ∧ (gated s).ms = none := by
    simp [gated,lowResult,Cpu.undefBit,Cpu.setRip,Cpu.setFlags,h.live]
  refine ⟨⟨h.same ?_ eq.2.1 eq.2.2,?_⟩,eq.2.1⟩
  · unfold bank; rw [eq.1]
  · rw [index,addr,eq.2.1,eq.1]; exact h.current

theorem gatedPC (pos : s.rip = c.base + 218#64) :
    (gated s).rip = c.base + (if s.regs.get .rax = 0 then 226#64 else 1339#64) := by
  change s.rip + (if s.regs.get .rax = 0 then 8#64 else 1121#64) = _
  rw [pos]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem gatedStatus (s : Cpu) : (gated s).regs.get .rax = s.regs.get .rax := by
  simp [gated,lowResult,Cpu.undefBit,Cpu.setRip,Cpu.setFlags]

#print axioms Row.test
#print axioms Row.gate
#print axioms gatedPC
#print axioms gatedStatus
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
