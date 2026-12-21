import Proofs.KzgRecoverCellsAndKzgProofs.ARMRowState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)


variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {i : Nat}

def tested (s : State) := runDecoded (code .test) s

theorem Row.test (h : Row l v u i s)
    (size : i ≤ v.cells.size) (pos : s.pc = c.base + 184#64) :
    Row l v u i (tested s) ∧ (tested s).mem = s.mem ∧
    (tested s).pc = c.base + (if i < v.cells.size then 192#64 else 220#64) := by
  have limit := h.table.room.ready.hi
  have length := h.table.room.ready.lengths
  have bound : i < 2^64 := by omega
  have ix : (s.readReg64 .x26).toNat = i := by
    rw [h.current,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  rw [tested,branch s]
  refine ⟨⟨h.same ?_ rfl h.live rfl,?_⟩,rfl,?_⟩
  · rfl
  · exact h.current
  · change s.pc + (if (s.readReg64 .x26).toNat < (s.readReg64 .x25).toNat then 8#64 else 36#64) = _
    rw [ix,h.size,pos]
    split <;> rw [BitVec.add_assoc] <;> rfl

theorem Row.gate (h : Row l v u i s) : Row l v u i (gated s) ∧ (gated s).mem = s.mem := by
  exact ⟨⟨h.same rfl rfl h.live rfl,h.current⟩,rfl⟩

theorem gatedPC (pos : s.pc = c.base + 208#64) :
    (gated s).pc = c.base + (if s.readReg64 .x0 = 0 then 212#64 else 1076#64) := by
  change s.pc + (if s.readReg64 .x0 = 0 then 4#64 else 868#64) = _
  rw [pos]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem gatedStatus (s : State) : (gated s).readReg64 .x0 = s.readReg64 .x0 := by
  rfl

#print axioms Row.test
#print axioms Row.gate
#print axioms gatedPC
#print axioms gatedStatus
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
