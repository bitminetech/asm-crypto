import Proofs.Ed25519Hash.RISCV64PrefixReplay
import Proofs.Poly1305.RISCV64MacStart

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width reg_put)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_execution execute reservedStack dataEvents
  caller_enter_data savedOffset scalar Op aligned_add)
open Crypto.HMACSHA256.RISCV64 (frameSlots ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode)
open Crypto.ARM64.Imported (allPerm_true_iff)

def frameBase (s : CPU) : Addr := reservedStack s 304
def entered (s : CPU) : CPU := execute (callerEnter 304) s
def opened (s : CPU) : CPU := execute wrapperHeader (entered s)

theorem entered_stack (s : CPU) : (entered s).reg 2#5 = frameBase s := by
  unfold entered CPU.reg
  rw [(caller_enter_execution s 304).1]
  change (s.put 2#5 (reservedStack s 304)).reg 2#5 = frameBase s
  simp [frameBase]

theorem entered_reg (s : CPU) (r : Crypto.RISCV64.Reg) (other : r ≠ 2#5) :
    (entered s).reg r = s.reg r := by
  unfold entered CPU.reg
  rw [(caller_enter_execution s 304).1]
  change (s.put 2#5 (frameBase s)).reg r = s.reg r
  have registers := reg_put s 2#5 r (frameBase s)
  by_cases zero : r = (0 : Crypto.RISCV64.Reg)
  · rw [zero]; exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact registers.trans (by rw [if_neg zero, if_neg other])

theorem frameAligned (s : CPU) (aligned : (s.reg 2#5).toNat % 16 = 0) :
    (frameBase s).toNat % 16 = 0 := by
  rw [frameBase, reservedStack, BitVec.toNat_sub]
  change (2 ^ 64 - 416 + (s.reg 2#5).toNat) % 2 ^ 64 % 16 = 0
  omega

structure FrameMemory (s : CPU) : Prop where
  aligned : (s.reg 2#5).toNat % 16 = 0
  ram : RAMWindow (frameBase s) 416
  write : s.mem.canWrite (frameBase s) 416 = true

private theorem saveGrants {s : CPU} (g : FrameMemory s) (a : Access)
    (present : a ∈ dataEvents (callerEnter 304) s) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [caller_enter_data] at present
  obtain ⟨slot, member, rfl⟩ := List.mem_map.mp present
  have bounds : frameSlots.all (fun slot => decide (slot.index < 13)) = true := by decide +kernel
  have index : slot.index < 13 := of_decide_eq_true (List.all_eq_true.mp bounds slot member)
  have offset : (savedOffset 304 slot).toNat % 8 = 0 := by
    rw [savedOffset, BitVec.toNat_ofNat]
    omega
  have aligned : (frameBase s).toNat % 8 = 0 := by have := frameAligned s g.aligned; omega
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨aligned_add _ _ aligned offset, ?_⟩,
    g.ram.offset (k := 304 + 8 * slot.index) (size := 8) (by omega) (by decide)⟩
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j hj
  rw [savedOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ _ _ _).mp g.write _ (by omega)

theorem frameEnter {base : Addr} {s : CPU} {scope : BorrowScope}
    (text : WrapperText base s) (entry : s.pc = base)
    (rights : ScopedPermissions scope s.mem) (g : FrameMemory s) :
    BorrowedSailTrace scope.protected s (observePolyCode (callerEnter 304) s) (entered s) :=
  wrapperPhase .enter text (by simpa [WrapperPhase.offset] using entry) rights
    (fun a h => (saveGrants g a h).1) (fun a h => (saveGrants g a h).2)

set_option maxRecDepth 8192 in
theorem headerData (s : CPU) : dataEvents wrapperHeader s =
    [.read (s.reg 11#5) .double, .write (s.reg 2#5 + 208#64) .double,
      .write (s.reg 2#5 + 216#64) .double, .write (s.reg 2#5 + 224#64) .double] := by
  simp (config := {decide := true}) [dataEvents, wrapperHeader, scalar,
    Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, CPU.write]

end Crypto.Ed25519.Hash.RISCV64
