import Proofs.KzgDomain.Qualified.RISCVSecondRun
import Proofs.KzgBitReversal.RISCV64Equal

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement reg_put)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (canExec_cells_eq caller_region_contains_offset read8_of_cell)
open Crypto.KzgBitReversal (arena)
open Crypto.Kzg.Domain.Qualified.Borrowing (read_byte_of_cell write_byte_of_cell)
open Crypto.KzgBitReversal.RISCV64 (inputRegion)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256 (byteLength)

def reverseReference (base : Addr) (s : CPU) : CPU :=
  (s.put 11#5 (inputAddress base riscvReversalOrderDelta)).put 12#5 (inputAddress base riscvReversalStrideDelta)

abbrev reverseScope (base : Addr) (s : CPU) :=
  Crypto.KzgBitReversal.RISCV64.scope (reversalBase base) (table s) (reverseReference base s)

theorem reversal_region_eq (base : Addr) :
    reversalRegion base = Crypto.KzgBitReversal.RISCV64.codeRegion (reversalBase base) := by
  simp [reversalRegion, Crypto.KzgBitReversal.RISCV64.codeRegion, Crypto.KzgBitReversal.RISCV64.image_bytes]

private theorem order_listed (base : Addr) (s : CPU) : inputRegion (inputAddress base riscvReversalOrderDelta) ∈ constants base s :=
  List.mem_cons_self

private theorem stride_listed (base : Addr) (s : CPU) : inputRegion (inputAddress base riscvReversalStrideDelta) ∈ constants base s :=
  List.mem_cons_of_mem _ List.mem_cons_self

private theorem reference_order (base : Addr) (s : CPU) :
    (reverseReference base s).reg 11#5 = inputAddress base riscvReversalOrderDelta := by
  simp (config := {decide := true}) [reverseReference, reg_put]

private theorem reference_stride (base : Addr) (s : CPU) :
    (reverseReference base s).reg 12#5 = inputAddress base riscvReversalStrideDelta := by
  simp (config := {decide := true}) [reverseReference, reg_put]

theorem reverse_protected (base : Addr) (s : CPU) (p : Addr) :
    (reverseScope base s).protected p → (scope base s).protected p := by
  rintro ((code | order | stride) | dest)
  · exact .inl (.inr (.inl (reversal_region_eq base ▸ code)))
  · rw [reference_order] at order
    exact .inl (.inr (.inr (.inr ⟨_, order_listed base s, order⟩)))
  · rw [reference_stride] at stride
    exact .inl (.inr (.inr (.inr ⟨_, stride_listed base s, stride⟩)))
  · exact .inr (.inr dest)

section
variable {base : Addr} {s start mid entry : CPU} {c : Invocation base s} {env : Environment base s}
  {before roots secondEvents : List (List Access)} {m rootMachine actual : Machine}
  (first : FirstCall c env before m start) (root : RootsRun c env before m start roots rootMachine mid)
  (second : SecondCall (mid := mid) c env (before.length + roots.length) rootMachine secondEvents actual entry)

include second in
theorem SecondCall.register_eq (r : Crypto.RISCV64.Reg) :
    entry.reg r = (reversalEntry base mid).reg r := by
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
  have fixed : fixedRegion base s p := .inr (.inl inside)
  exact (second.cell_eq root p (.inl fixed)).trans (first.fixed_after_roots root p fixed)

include first root second in
theorem SecondCall.table_read (p : Addr) (inside : (table s).Contains p) :
    entry.mem.canRead p 1 = true := by
  have withinParent : (Access.read p .byte).Within (scope base s).protected := by
    intro j fit
    change j < 1 at fit
    obtain rfl : j = 0 := by omega
    simpa using (show (scope base s).protected p from .inr (.inr inside))
  have withinRoot : (Access.read p .byte).Within (rootScope base s).protected := by
    intro j fit
    change j < 1 at fit
    obtain rfl : j = 0 := by omega
    simpa using (show (rootScope base s).protected p from .inr (.inr (root_table base s ▸ inside)))
  have ready : (Access.read p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using c.tableRead p inside
  have midReady : mid.mem.canRead p 1 = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using
      root.permission _ withinRoot (first.permission _ withinParent ready)
  exact (read_byte_of_cell (second.cell_eq root p (.inr (.inr inside)))).trans midReady

include first root second in
theorem SecondCall.table_write (p : Addr) (inside : (table s).Contains p) :
    entry.mem.canWrite p 1 = true := by
  have withinParent : (Access.write p .byte).Within (scope base s).protected := by
    intro j fit
    change j < 1 at fit
    obtain rfl : j = 0 := by omega
    simpa using (show (scope base s).protected p from .inr (.inr inside))
  have withinRoot : (Access.write p .byte).Within (rootScope base s).protected := by
    intro j fit
    change j < 1 at fit
    obtain rfl : j = 0 := by omega
    simpa using (show (rootScope base s).protected p from .inr (.inr (root_table base s ▸ inside)))
  have ready : (Access.write p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using c.tableWrite p inside
  have midReady : mid.mem.canWrite p 1 = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using
      root.permission _ withinRoot (first.permission _ withinParent ready)
  exact (write_byte_of_cell (second.cell_eq root p (.inr (.inr inside)))).trans midReady

include root second in
theorem SecondCall.reverse_dest :
    entry.reg 10#5 = s.reg 10#5 :=
  (second.register_eq 10#5).trans ((reversal_entry_arguments base mid).2.1.trans root.middle_arguments.2.2)

include root second in
theorem SecondCall.order_ptr : entry.reg 11#5 = inputAddress base riscvReversalOrderDelta :=
  (second.register_eq _).trans (reversal_entry_arguments base mid).2.2.1

include root second in
theorem SecondCall.stride_ptr : entry.reg 12#5 = inputAddress base riscvReversalStrideDelta :=
  (second.register_eq _).trans (reversal_entry_arguments base mid).2.2.2

include first root second in
set_option maxHeartbeats 3500000 in
noncomputable def SecondCall.native_reversal :
    Crypto.KzgBitReversal.RISCV64.Invocation (reversalBase base) := by
  let cpu := entry
  have hCode (j : Nat) (fit : j < byteLength Crypto.KzgBitReversal.riscvInstructions + 2) :
      cpu.mem.cells (reversalBase base + BitVec.ofNat 64 j) = s.mem.cells (reversalBase base + BitVec.ofNat 64 j) := by
    have inside := caller_region_contains_offset _ c.reversalValid j fit
    exact second.code_cell first root _ inside
  have arr : arena (cpu.reg 10#5) 12 32 = table s := by
    change arena (entry.reg 10#5) 12 32 = _
    rw [second.reverse_dest root]
    rfl
  have pool (p : Addr) (r : Region) (listed : r ∈ constants base s) (inside : r.Contains p) :
      entry.mem.cells p = s.mem.cells p := by
    have fixed : fixedRegion base s p := .inr (.inr (.inr ⟨r, listed, inside⟩))
    exact (second.cell_eq root p (.inl fixed)).trans (first.fixed_after_roots root p fixed)
  have poolWord (r : Region) (listed : r ∈ constants base s) (width : r.bytes = 8) :
      entry.mem.read64 r.base = s.mem.read64 r.base := by
    apply read64_eq_of_cells
    intro j
    exact pool _ r listed (caller_region_contains_offset _ (c.poolValid _ listed) _ (by rw [width]; exact j.isLt))
  have order := second.order_ptr (root := root)
  have stride := second.stride_ptr (root := root)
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
    lengthArg := by change entry.mem.read64 (entry.reg 11#5) = _; rw [order]; exact (poolWord _ (order_listed base s) rfl).trans c.reverseOrder
    sizeArg := by change entry.mem.read64 (entry.reg 12#5) = _; rw [stride]; exact (poolWord _ (stride_listed base s) rfl).trans c.reverseStride
    arrayAligned := fun _ => by change (entry.reg 10#5).toNat % 8 = 0; rw [second.reverse_dest root]; exact c.tableAlign
    extent := arr ▸ c.tableValid
    readable := fun p hit => second.table_read first root p (arr ▸ hit)
    writable := fun p hit => second.table_write first root p (arr ▸ hit)
    arrayCode := fun p ⟨array, code⟩ => c.tableFixed p (arr ▸ array) (.inr (.inl (reversal_region_eq base ▸ code)))
    inputValid := ?_
    inputAlign := ?_
    inputRead := ?_
    arrayInput := ?_
  }
  · rw [reversalBase, inputAddress, BitVec.toNat_add]
    have := c.wrapperAlign
    have even : (BitVec.ofInt 64 riscvReversalDelta).toNat % 2 = 0 := by decide +kernel
    omega
  · have exec := c.reversalExec
    rw [Arm64.Memory.canExec] at exec ⊢
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j fit
    simp only [Arm64.Memory.perm, hCode j (by omega)]
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp exec j (by change j < byteLength _ + 2; omega)
  · change (entry.reg 2#5).toNat % 16 = 0
    rw [second.register_eq, (reversal_entry_arguments base mid).1, root.middle_arguments.2.1,
      BitVec.toNat_sub_of_le (by change 112 ≤ (s.reg 2#5).toNat; have := c.enoughStack; omega)]
    change ((s.reg 2#5).toNat - 112) % 16 = 0
    have := c.stackAlign
    omega
  · change (entry.reg 1#5).toNat % 2 = 0
    rw [second.register_eq, (reversal_entry_edge root.middle_arguments.1).2.1, BitVec.toNat_add]
    have := c.wrapperAlign
    change (base.toNat + 66) % 2 ^ 64 % 2 = 0
    omega

  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · change (inputRegion (entry.reg 11#5)).Valid
      rw [order]
      exact c.poolValid _ (order_listed base s)
    · change (inputRegion (entry.reg 12#5)).Valid
      rw [stride]
      exact c.poolValid _ (stride_listed base s)
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact order.symm ▸ c.orderAlign
    · exact stride.symm ▸ c.strideAlign
  · intro r h p belongs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · change (inputRegion (entry.reg 11#5)).Contains p at belongs
      rw [order] at belongs
      exact (read_byte_of_cell (pool _ _ (order_listed base s) belongs)).trans (c.poolRead _ (order_listed base s) _ belongs)
    · change (inputRegion (entry.reg 12#5)).Contains p at belongs
      rw [stride] at belongs
      exact (read_byte_of_cell (pool _ _ (stride_listed base s) belongs)).trans (c.poolRead _ (stride_listed base s) _ belongs)
  · intro r h p ⟨array, belongs⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · change (inputRegion (entry.reg 11#5)).Contains p at belongs
      rw [order] at belongs
      exact c.tableFixed p (arr ▸ array) (.inr (.inr (.inr ⟨_, order_listed base s, belongs⟩)))
    · change (inputRegion (entry.reg 12#5)).Contains p at belongs
      rw [stride] at belongs
      exact c.tableFixed p (arr ▸ array) (.inr (.inr (.inr ⟨_, stride_listed base s, belongs⟩)))

include first root second in
theorem SecondCall.reversal_scope :
    Crypto.KzgBitReversal.RISCV64.scope (reversalBase base)
      (second.native_reversal first root).array entry = reverseScope base s := by
  have arr : arena (entry.reg 10#5) 12 32 = table s := by rw [second.reverse_dest root]; rfl
  have length : entry.reg 11#5 = (reverseReference base s).reg 11#5 :=
    (second.order_ptr (root := root)).trans (reference_order base s).symm
  have width : entry.reg 12#5 = (reverseReference base s).reg 12#5 :=
    (second.stride_ptr (root := root)).trans (reference_stride base s).symm
  change Crypto.KzgBitReversal.RISCV64.scope (reversalBase base) (arena (entry.reg 10#5) 12 32) entry = _
  simp only [Crypto.KzgBitReversal.RISCV64.scope, arr, length, width]

end
end Crypto.Kzg.Domain.Qualified.RISCV64
