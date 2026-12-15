import Proofs.Secp256k1PointMul.RISCVEntryResources

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (callerLeave savedOffset reloadedFrame reloaded_slot reloaded_stack reloaded_memory
  caller_leave_execution frameSlotAddress frame_slot_registers)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot)
open Crypto.X25519.Invert.RISCV64 (DataGrants execute)
open Crypto.X25519.Add.RISCV64 (execute_append)

attribute [local irreducible] execute reloadedFrame

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

private theorem restore_grants_poly (s : CPU) (slots : List FrameSlot)
    (members : ∀ slot ∈ slots, slot ∈ frameSlots)
    (allowed : ∀ slot ∈ slots,
      (Access.read (frameSlotAddress 288 s slot) .double).permitted s.mem = true) :
    Crypto.Poly1305.RISCV64.DataGrants
      ((slots.map fun slot => Crypto.Poly1305.RISCV64.scalar (.load .double slot.register 2#5 (savedOffset 288 slot)) 2) ++
        [Crypto.Poly1305.RISCV64.scalar (.addi 2#5 2#5 400#64) 2,
         Crypto.Poly1305.RISCV64.scalar .ret 2]) s := by
  induction slots generalizing s with
  | nil => exact ⟨rfl, rfl, trivial⟩
  | cons slot slots ih =>
    let first := Crypto.Poly1305.RISCV64.scalar (.load .double slot.register 2#5 (savedOffset 288 slot)) 2
    let u := first.step s
    have noStack : slot.register ≠ 2#5 := (frame_slot_registers slot (members slot List.mem_cons_self)).2
    have sp : u.reg 2#5 = s.reg 2#5 := by
      change ((s.advance 2).put slot.register (s.mem.read64 (frameSlotAddress 288 s slot))).reg 2#5 = _
      simp [Crypto.RISCV64.reg_put, Ne.symm noStack]
    have mem : u.mem = s.mem := rfl
    refine ⟨?_, ?_⟩
    · change ((Access.read (frameSlotAddress 288 s slot) .double).permitted s.mem && true) = true
      rw [allowed slot List.mem_cons_self]
      rfl
    · refine ih u (fun other hit => members other (List.mem_cons_of_mem _ hit)) ?_
      intro other hit
      unfold frameSlotAddress
      rw [sp, mem]
      exact allowed other (List.mem_cons_of_mem _ hit)

theorem restore_grants (s : CPU)
    (allowed : ∀ slot ∈ frameSlots,
      (Access.read (frameSlotAddress 288 s slot) .double).permitted s.mem = true) :
    DataGrants restoreCode s :=
  grants_liftPoly _ _ (restore_grants_poly s frameSlots (fun _ h => h) allowed)

structure Restored (origin before after : CPU) : Prop where
  stack : after.reg 2#5 = origin.reg 2#5
  returns : after.pc = origin.reg 1#5
  saved : ∀ i : Fin 13, after.reg (frameSlot i.val).register = origin.reg (frameSlot i.val).register
  memory : after.mem = before.mem

theorem restore_effect (s t : CPU) (sp : t.reg 2#5 = s.reg 2#5 - 400#64)
    (returnAligned : s.reg 1#5 &&& ~~~(1#64) = s.reg 1#5)
    (known : ∀ i : Fin 13,
      t.mem.read64 ((saved s).base + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register) :
    Restored s t (execute restoreCode t) := by
  let u := reloadedFrame 288 t
  have effect : execute restoreCode t =
      {(u.advance 2).put 2#5 (u.reg 2#5 + 400#64) with pc := u.reg 1#5 &&& ~~~(1#64)} := by
    rw [restoreCode, execute_liftPoly, caller_leave_execution]
  have stack : u.reg 2#5 = t.reg 2#5 := reloaded_stack _ _
  have mem : u.mem = t.mem := reloaded_memory _ _
  have word (i : Fin 13) : u.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register := by
    have inside : ∀ j : Fin 13, frameSlot j.val ∈ frameSlots := by decide +kernel
    have read := reloaded_slot 288 t (frameSlot i.val) (inside i)
    rw [read, frameSlotAddress, savedOffset, Crypto.HMACSHA256.RISCV64.frameSlot_index i]
    have address : t.reg 2#5 + BitVec.ofNat 64 (288 + 8 * i.val) =
        (saved s).base + BitVec.ofNat 64 (8 * i.val) := by
      rw [sp, BitVec.ofNat_add]
      change s.reg 2#5 - 400#64 + (288#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i.val)
      bv_omega
    rw [address]
    exact known i
  have link : u.reg 1#5 = s.reg 1#5 := word 0
  have registers := congrArg CPU.regs effect
  have restoredMem : (execute restoreCode t).mem = t.mem := by
    rw [effect]
    exact mem
  have pc : (execute restoreCode t).pc = (u.reg 1#5 &&& ~~~(1#64)) := congrArg CPU.pc effect
  have now (r : Reg) : (execute restoreCode t).reg r =
      ((u.advance 2).put 2#5 (u.reg 2#5 + 400#64)).reg r := by
    exact congrArg (fun rs : Vector Addr 32 => if r = 0 then 0 else rs[r.toNat]) registers
  have stackRestored : (execute restoreCode t).reg 2#5 = s.reg 2#5 := by
    rw [now, Crypto.RISCV64.reg_put]
    simp only [if_neg (by decide : (2#5 : Reg) ≠ 0), if_true, stack, sp, BitVec.sub_add_cancel]
  have savedRegs (i : Fin 13) : (execute restoreCode t).reg (frameSlot i.val).register =
      s.reg (frameSlot i.val).register := by
    have inside : ∀ j : Fin 13, frameSlot j.val ∈ frameSlots := by decide +kernel
    have valid := frame_slot_registers (frameSlot i.val) (inside i)
    rw [now, Crypto.RISCV64.reg_put, if_neg valid.1, if_neg valid.2, Crypto.RISCV64.reg_advance]
    exact word i
  exact ⟨stackRestored, pc.trans (by rw [link, returnAligned]), savedRegs, restoredMem⟩

end Crypto.Secp256k1.PointMul.RISCV64
