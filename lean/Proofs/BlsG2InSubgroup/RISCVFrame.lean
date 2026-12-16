import Proofs.BlsG2InSubgroup.RISCVEntry

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

def Saved (entry s : CPU) := ∀ p, (frame entry).Contains p → s.mem.cells p = (spill entry).cells p

theorem spill_outside {entry : CPU} (valid : (frame entry).Valid) (p : Addr)
    (away : ¬(frame entry).Contains p) : (spill entry).cells p = entry.mem.cells p :=
  writeWords_outside _ _ _ _ _ (Nat.le_trans (by decide : 8 * 5 ≤ 48)
    (caller_outside_delta _ valid p away))

theorem Saved.word {entry s : CPU} (h : Saved entry s) (valid : (frame entry).Valid)
    (i : Fin 5) :
    s.mem.read64 ((frame entry).base + BitVec.ofNat 64 (8 * i.val)) = entry.reg (savedReg i.val) := by
  have eq : s.mem.read64 ((frame entry).base + BitVec.ofNat 64 (8 * i.val)) =
      (spill entry).read64 ((frame entry).base + BitVec.ofNat 64 (8 * i.val)) := by
    refine read64_eq_of_cells _ ?_
    intro j
    apply h
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change 8 * i.val + j.val < 48;omega)
  exact eq.trans (writeWords_word _ _ _ 5 _ i.isLt (by decide))


def Untouched (s t : CPU) : Prop :=
  ∀ i : Fin 13, (i.val = 1 ∨ 6 ≤ i.val) →
    t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

theorem Untouched.trans {s t u : CPU} (h : Untouched s t) (g : Untouched t u) : Untouched s u :=
  fun i hi => (g i hi).trans (h i hi)

theorem start_untouched (s : CPU) : Untouched s (execute start s) := by
  intro i hi
  fin_cases i <;> simp (config := {decide := true}) [start,enter,saved,savePointers,block,op,plan,
      setup,arg,addrReg,Slot.offset,jump,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.write,
      CPU.reg,frameSlot,frameSlots] at hi ⊢

theorem block_untouched (s : CPU) (n : Site) : Untouched s (execute (block n) s) := by
  intro i hi
  fin_cases n <;> fin_cases i <;> simp (config := {decide := true}) [start,enter,saved,savePointers,block,op,plan,
      setup,arg,addrReg,Slot.offset,jump,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.write,
      CPU.reg,frameSlot,frameSlots] at hi ⊢

#print axioms block_untouched
end Crypto.BlsG2InSubgroup.RISCV64
