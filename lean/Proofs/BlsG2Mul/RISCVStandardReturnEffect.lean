import Proofs.BlsG2Mul.RISCVStandardReturnShape

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.Poly1305.RISCV64 (callerLeave reloadedFrame savedOffset frameSlotAddress)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private def reloadStep (wide : Bool) (s : CPU) (slot : FrameSlot) : CPU :=
  (s.advance (if wide && 512 ≤ (savedOffset 576 slot).toNat then 4 else 2)).put slot.register
    (s.mem.read64 (frameSlotAddress 576 s slot))

private theorem reload_steps (slots : List FrameSlot) (s : CPU) :
    execute (slots.map (fun slot => scalar (.load .double slot.register 2 (savedOffset 576 slot))
      (if (savedOffset 576 slot).toNat < 512 then 2 else 4))) s =
      slots.foldl (reloadStep true) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    have eq : (if (savedOffset 576 slot).toNat < 512 then 2 else 4) =
        (if true && 512 ≤ (savedOffset 576 slot).toNat then 4 else 2) := by
      by_cases h : (savedOffset 576 slot).toNat < 512 <;> simp [h, Nat.not_le.mpr, Nat.le_of_not_gt]
    simp only [List.map_cons]
    rw [eq]
    change execute _ (reloadStep true s slot) = _
    exact ih _

private theorem reload_rel (slots : List FrameSlot) (s t : CPU) (regs : s.regs = t.regs) (mem : s.mem = t.mem) :
    let a := slots.foldl (reloadStep true) s
    let b := slots.foldl (reloadStep false) t
    a.regs = b.regs ∧ a.mem = b.mem := by
  induction slots generalizing s t with
  | nil => exact ⟨regs,mem⟩
  | cons slot tail ih =>
    apply ih
    · have sp : s.reg 2#5 = t.reg 2#5 := by unfold CPU.reg; rw [regs]
      unfold reloadStep CPU.put frameSlotAddress
      simp [CPU.advance,sp,regs,mem]
    · exact mem

private theorem finish_effect (s : CPU) :
    execute finish s =
      { (s.advance 4).put 2 (s.reg 2+688#64) with pc := s.reg 1 &&& ~~~1#64 } := by
  simp (config := {decide := true}) [finish, execute, scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.reg, CPU.put, Vector.getElem_set]

private theorem execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by simp [execute, List.foldl_append]

theorem release_matches (s : CPU) :
    let actual := execute release s
    let old := Crypto.Poly1305.RISCV64.execute (callerLeave 576) s
    actual.regs = old.regs ∧ actual.mem = old.mem ∧ actual.pc = old.pc := by
  have loaded : execute reload s = frameSlots.foldl (reloadStep true) s := reload_steps _ _
  rw [show release = reload ++ finish from rfl, execute_append, loaded]
  have oldLoad : frameSlots.foldl (reloadStep false) s = reloadedFrame 576 s := rfl
  have together := reload_rel frameSlots s s rfl rfl
  rw [oldLoad] at together
  obtain ⟨eqRegs,eqMem⟩ := together
  rw [Crypto.Poly1305.RISCV64.caller_leave_execution]
  let a := frameSlots.foldl (reloadStep true) s
  let b := reloadedFrame 576 s
  have regs (r : Reg) : a.reg r = b.reg r := by unfold CPU.reg; rw [show a.regs = b.regs from eqRegs]
  rw [finish_effect]
  change ((a.advance 4).put 2 (a.reg 2+688#64)).regs = ((b.advance 2).put 2 (b.reg 2+688#64)).regs ∧
    a.mem = b.mem ∧ a.reg 1 &&& ~~~1#64 = b.reg 1 &&& ~~~1#64
  exact ⟨by unfold CPU.put CPU.advance; simp [regs 2#5,show a.regs = b.regs from eqRegs],eqMem,by rw [regs 1]⟩

#print axioms release_matches
end Crypto.BlsG2Mul.Standard.RISCV64
