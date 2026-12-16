import Proofs.BlsClearCofactor.RISCVEntry

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

def Saved (entry s : CPU) := ∀ p, (frame entry).Contains p → s.mem.cells p = (spill entry).cells p

theorem spill_outside {entry : CPU} (valid : (frame entry).Valid) (p : Addr)
    (away : ¬(frame entry).Contains p) : (spill entry).cells p = entry.mem.cells p :=
  writeWords_outside _ _ _ _ _ (Nat.le_trans (by decide : 8 * 13 ≤ 112)
    (caller_outside_delta _ valid p away))

theorem Saved.word {entry s : CPU} (h : Saved entry s) (valid : (frame entry).Valid)
    (i : Fin 13) :
    s.mem.read64 ((frame entry).base + BitVec.ofNat 64 (8 * i.val)) = entry.reg (frameSlot i.val).register := by
  have eq : s.mem.read64 ((frame entry).base + BitVec.ofNat 64 (8 * i.val)) =
      (spill entry).read64 ((frame entry).base + BitVec.ofNat 64 (8 * i.val)) := by
    refine read64_eq_of_cells _ ?_
    intro j
    apply h
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change 8 * i.val + j.val < 112;omega)
  exact eq.trans (writeWords_word _ _ _ 13 _ i.isLt (by decide))

private theorem reload (s : CPU) (i : Fin 13) :
    (execute finish s).reg (frameSlot i.val).register =
      s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;>
    simp (config := {decide := true}) [finish,leave,saved,frameSlot,frameSlots,execute,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      CPU.put,CPU.advance,CPU.write,CPU.reg,BitVec.add_assoc] <;> rfl

theorem finish_effect (s : CPU) :
    let t := execute finish s
    t.mem = s.mem ∧ t.reg 10 = 0#64 ∧ t.reg 2 = s.reg 2 + 112#64 ∧ t.pc = t.reg 1 &&& ~~~1#64 := by
  simp (config := {decide := true}) [finish,leave,saved,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.write,CPU.reg,
    BitVec.add_assoc] <;> rfl

structure Returned (s t : CPU) : Prop where
  pc : t.pc = s.reg 1
  sp : t.reg 2 = s.reg 2
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  status : t.reg 10 = 0#64

theorem release {entry s : CPU} (a : Saved entry s) (valid : (frame entry).Valid)
    (sp : s.reg 2 = (frame entry).base) (even : (entry.reg 1).toNat % 2 = 0) :
    Returned entry (execute finish s) := by
  obtain ⟨_,status,stack,pc⟩ := finish_effect s
  have back (i : Fin 13) : (execute finish s).reg (frameSlot i.val).register =
      entry.reg (frameSlot i.val).register := by
    rw [reload,sp]
    exact a.word valid i
  refine ⟨?_,?_,back,status⟩
  · have link : (execute finish s).reg 1 = entry.reg 1 := back 0
    rw [pc,link]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ even
  · rw [stack,sp];exact BitVec.sub_add_cancel _ _

#print axioms release
end Crypto.BlsClearCofactor.RISCV64
