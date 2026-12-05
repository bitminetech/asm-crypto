import Proofs.KzgDomain.RISCVSecondRun
import Proofs.KzgBitReversal.RISCV64Equal

set_option autoImplicit false

namespace Crypto.Kzg.Domain.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (canExec_cells_eq caller_region_contains_offset read8_of_cell)
open Crypto.KzgBitReversal (arena)
open Crypto.Kzg.Domain.ARM64 (borrowedMemory borrowed_permissions borrowed_cells read_byte_of_cell write_byte_of_cell)
open Crypto.Keccak256 (byteLength)

abbrev reverseScope (base : Addr) (s : CPU) := Crypto.KzgBitReversal.RISCV64.scope (reversalBase base) (table s)

theorem reversal_region_eq (base : Addr) :
    reversalRegion base = Crypto.KzgBitReversal.RISCV64.codeRegion (reversalBase base) := by
  simp [reversalRegion, Crypto.KzgBitReversal.RISCV64.codeRegion, Crypto.KzgBitReversal.RISCV64.image_bytes]

theorem reverse_protected (base : Addr) (s : CPU) (p : Addr) :
    (reverseScope base s).protected p → (scope base s).protected p := by
  rintro (code | dest)
  · exact .inl (.inr (.inl (reversal_region_eq base ▸ code)))
  · exact .inr (.inr dest)

section
variable {base : Addr} {s start mid entry : CPU} {c : Invocation base s} {env : Environment base s}
  {before roots secondEvents : List (List Access)} {m rootMachine actual : Machine}
  (first : FirstCall c env before m start) (root : RootsRun c env before m start roots rootMachine mid)
  (second : SecondCall (mid := mid) c env (before.length + roots.length) rootMachine secondEvents actual entry)

include second in
theorem SecondCall.register_eq (r : Crypto.RISCV64.Reg) :
    entry.reg r = (reversalEntry mid).reg r := by
  unfold CPU.reg
  rw [second.agree.registers]

include root second in
theorem SecondCall.cell_eq (p : Addr) (held : (scope base s).protected p) :
    entry.mem.cells p = mid.mem.cells p := by
  have same := second.agree.memory p held
  rw [(reversal_entry_edge root.middle_arguments.1).2.2] at same
  exact same.symm

include first root second in
theorem SecondCall.code_cell (p : Addr) (inside : (reversalRegion base).Contains p) :
    entry.mem.cells p = s.mem.cells p := by
  have fixed : fixedRegion base p := .inr (.inl inside)
  exact (second.cell_eq root p (.inl fixed)).trans (first.fixed_after_roots root p fixed)

noncomputable def reverseView (base : Addr) (s entry : CPU) : CPU :=
  entry.write (borrowedMemory (reverseScope base s) entry.mem)

include first root second in
theorem SecondCall.view_agrees :
    BorrowAgreement (reverseScope base s).protected (reverseView base s entry) entry := by
  refine ⟨rfl, rfl, borrowed_cells _ (fun p held outside => ?_)⟩
  rcases held with code | dest
  · have inside : (reversalRegion base).Contains p := reversal_region_eq base ▸ code
    change (((entry.mem.perm p).w && !(entry.mem.perm p).x) = false)
    simp only [Arm64.Memory.perm, second.code_cell first root p inside]
    exact c.fixed_readonly (.inr (.inl inside))
  · exact (outside dest).elim

include first root second in
theorem SecondCall.table_read (p : Addr) (inside : (table s).Contains p) :
    (reverseView base s entry).mem.canRead p 1 = true := by
  have withinParent : (Access.read p .byte).Within (scope base s).protected := by
    intro j fit
    change j < 1 at fit
    obtain rfl : j = 0 := by omega
    simpa using (show (scope base s).protected p from .inr (.inr inside))
  have withinRoot : (Access.read p .byte).Within (rootScope base s).protected := by
    intro j fit
    change j < 1 at fit
    obtain rfl : j = 0 := by omega
    simpa using (show (rootScope base s).protected p from .inr (.inr (root_table s ▸ inside)))
  have ready : (Access.read p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using c.tableRead p inside
  have midReady : mid.mem.canRead p 1 = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using
      root.permission _ withinRoot (first.permission _ withinParent ready)
  exact (read_byte_of_cell ((second.view_agrees first root).memory p (.inr inside))).trans
    ((read_byte_of_cell (second.cell_eq root p (.inr (.inr inside)))).trans midReady)

include first root second in
theorem SecondCall.table_write (p : Addr) (inside : (table s).Contains p) :
    (reverseView base s entry).mem.canWrite p 1 = true := by
  have withinParent : (Access.write p .byte).Within (scope base s).protected := by
    intro j fit
    change j < 1 at fit
    obtain rfl : j = 0 := by omega
    simpa using (show (scope base s).protected p from .inr (.inr inside))
  have withinRoot : (Access.write p .byte).Within (rootScope base s).protected := by
    intro j fit
    change j < 1 at fit
    obtain rfl : j = 0 := by omega
    simpa using (show (rootScope base s).protected p from .inr (.inr (root_table s ▸ inside)))
  have ready : (Access.write p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using c.tableWrite p inside
  have midReady : mid.mem.canWrite p 1 = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using
      root.permission _ withinRoot (first.permission _ withinParent ready)
  exact (write_byte_of_cell ((second.view_agrees first root).memory p (.inr inside))).trans
    ((write_byte_of_cell (second.cell_eq root p (.inr (.inr inside)))).trans midReady)

include root second in
theorem SecondCall.reverse_dest :
    (reverseView base s entry).reg 10#5 = s.reg 10#5 :=
  (second.register_eq 10#5).trans ((reversal_entry_arguments mid).2.1.trans root.middle_arguments.2.2)

include first root second in
set_option maxHeartbeats 3500000 in
noncomputable def SecondCall.native_reversal :
    Crypto.KzgBitReversal.RISCV64.Invocation (reversalBase base) := by
  let cpu := reverseView base s entry
  have hCode (j : Nat) (fit : j < byteLength Crypto.KzgBitReversal.riscvInstructions + 2) :
      cpu.mem.cells (reversalBase base + BitVec.ofNat 64 j) = s.mem.cells (reversalBase base + BitVec.ofNat 64 j) := by
    have inside := caller_region_contains_offset _ c.reversalValid j fit
    have held : (Crypto.KzgBitReversal.RISCV64.codeRegion (reversalBase base)).Contains _ := reversal_region_eq base ▸ inside
    exact ((second.view_agrees first root).memory _ (.inl held)).trans
      (second.code_cell first root _ inside)
  have arr : arena (cpu.reg 10#5) 12 32 = table s := by
    change arena ((reverseView base s entry).reg 10#5) 12 32 = _
    rw [second.reverse_dest root]
    rfl
  have rights := borrowed_permissions (reverseScope base s) entry.mem
  refine {
    cpu := cpu
    pc := second.agree.pc.symm.trans (reversal_entry_edge root.middle_arguments.1).1
    codeValid := reversal_region_eq base ▸ c.reversalValid
    image := fun j fit => (congrArg UInt8.ofBitVec (read8_of_cell _ (hCode j (by omega)))).trans (c.reversalBytes j fit)
    executable := ⟨?_, ?_⟩
    stackAligned := ?_
    link := ?_
    bits := 12
    bitsPositive := by decide
    bitsFit := by decide
    stride := 32
    multiple := by decide
    lengthArg := second.register_eq 11#5 |>.trans (reversal_entry_arguments mid).2.2.1
    sizeArg := second.register_eq 12#5 |>.trans (reversal_entry_arguments mid).2.2.2
    arrayAligned := fun _ => by change ((reverseView base s entry).reg 10#5).toNat % 8 = 0; rw [second.reverse_dest root]; exact c.tableAlign
    extent := arr ▸ c.tableValid
    readable := fun p hit => second.table_read first root p (arr ▸ hit)
    writable := fun p hit => second.table_write first root p (arr ▸ hit)
    rights := by rw [arr]; exact ⟨rights.read, rights.execute, rights.write⟩
  }
  · rw [reversalBase, BitVec.toNat_add]
    have := c.wrapperAlign
    change (base.toNat + 18446744073709548128) % 2 ^ 64 % 2 = 0
    omega
  · have exec := c.reversalExec
    rw [Arm64.Memory.canExec] at exec ⊢
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j fit
    simp only [Arm64.Memory.perm, hCode j (by omega)]
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp exec j (by change j < byteLength _ + 2; omega)
  · change (entry.reg 2#5).toNat % 16 = 0
    rw [second.register_eq, (reversal_entry_arguments mid).1, root.middle_arguments.2.1,
      BitVec.toNat_sub_of_le (by change 112 ≤ (s.reg 2#5).toNat; have := c.enoughStack; omega)]
    change ((s.reg 2#5).toNat - 112) % 16 = 0
    have := c.stackAlign
    omega
  · change (entry.reg 1#5).toNat % 2 = 0
    rw [second.register_eq, (reversal_entry_edge root.middle_arguments.1).2.1, BitVec.toNat_add]
    have := c.wrapperAlign
    change (base.toNat + 48) % 2 ^ 64 % 2 = 0
    omega

end
end Crypto.Kzg.Domain.RISCV64
