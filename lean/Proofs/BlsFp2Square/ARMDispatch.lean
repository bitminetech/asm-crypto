import Proofs.BlsFp2Square.ARMWindows
import Proofs.HMACSHA256.RISCV64ShaEntry

namespace Crypto.BlsFp2Square.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp2Mul (fieldRegion fieldValue)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

structure CallState (base : Word) (start state : Arm64.State) (site : Site) : Prop where
  pc : state.pc = base + BitVec.ofInt 64 site.op.armDelta
  output : state.readReg64 .x0 = (Destination site).base (layout start)
  left : state.readReg64 .x1 = (Left site).base (layout start)
  right : state.readReg64 .x2 = (Right site).base (layout start)
  stack : state.sp = (layout start).scratch

structure Context (base : Word) (initial current : Arm64.State) : Prop where
  permissions : ∀ p, current.mem.perm p = initial.mem.perm p
  readable : ∀ p n, initial.mem.canRead p n = true → current.mem.canRead p n = true
  modulus : readWords current.mem (constants base).base = modulusWords
  inverse : current.mem.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem initial_context {base : Word} (c : LocalInvocation base) : Context base c.cpu c.cpu :=
  ⟨fun _ => rfl, fun _ _ h => h, c.modulus, c.inverse⟩

private theorem write_at {m n : Arm64.Memory} (perms : ∀ p, m.perm p = n.perm p) (p : Word) (size : Nat)
    (allowed : n.canWrite p size = true) : m.canWrite p size = true := by
  unfold Arm64.Memory.canWrite at *
  rw [allPerm_eq_of_perm perms]
  exact allowed

structure Rights {base : Word} (c : LocalInvocation base) (entry : Arm64.State) (site : Site) : Prop where
  left : Reads entry.mem (entry.readReg64 .x1)
  right : Reads entry.mem (entry.readReg64 .x2)
  written : Writes entry.mem (entry.readReg64 .x0)
  outputValid : (fieldRegion (entry.readReg64 .x0)).Valid
  table : Reads entry.mem (constants base).base
  leftValid : (fieldRegion (entry.readReg64 .x1)).Valid
  rightValid : (fieldRegion (entry.readReg64 .x2)).Valid

theorem rights {base : Word} (c : LocalInvocation base) {entry : Arm64.State} {site : Site}
    (call : CallState base c.cpu entry site) (context : Context base c.cpu entry) : Rights c entry site := by
  have lv := field_valid c (Left site)
  have rv := field_valid c (Right site)
  have dv := field_valid c (Destination site)
  refine ⟨?_, ?_, ?_, call.output.symm ▸ dv, ?_, call.left.symm ▸ lv, call.right.symm ▸ rv⟩
  · intro i
    rw [call.left]
    apply context.readable
    exact caller_region_read _ _ lv (read_left c site) _ _ (by change _ ≤ 48; have := i.isLt; omega)
  · intro i
    rw [call.right]
    apply context.readable
    exact caller_region_read _ _ rv (read_right c site) _ _ (by change _ ≤ 48; have := i.isLt; omega)
  · intro i
    rw [call.output]
    apply write_at context.permissions
    exact caller_region_write _ _ dv (write_destination c site) _ _ (by change _ ≤ 48; have := i.isLt; omega)
  · intro i
    apply context.readable
    exact caller_region_read _ _ c.poolValid c.readPool _ _ (by change _ ≤ 56; have := i.isLt; omega)

private theorem table_reads (m : Arm64.Memory) (p : Word) (h : Reads m p) : TableReads m p := by
  have zero : m.canRead (p + 0#64) 8 = true := h 0
  rw [BitVec.add_zero] at zero
  exact ⟨zero, h 1, h 2, h 3, h 4, h 5⟩

private theorem frame_at {base : Word} (c : LocalInvocation base) {s : Arm64.State} {site : Site}
    (call : CallState base c.cpu s site) : Crypto.BlsFpMul.ARM64.frameAddress s = (layout c.cpu).leafSpill.base := by
  rw [Crypto.BlsFpMul.ARM64.frameAddress, call.stack]
  change c.cpu.sp - 288#64 - 32#64 = c.cpu.sp - 320#64
  bv_omega

private theorem frame_preserved {base : Word} (c : LocalInvocation base) {s : Arm64.State} {site : Site}
    (call : CallState base c.cpu s site) (op : site.op = .multiply) (p : Word)
    (outside : ¬(layout c.cpu).leafSpill.Contains p) :
    (backing site.op s).cells p = s.mem.cells p := by
  rw [op, backing, Crypto.BlsFpMul.ARM64.frameMemory]
  have safe := caller_outside_delta _ (spill_valid c) p outside
  rw [← frame_at c call] at safe
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ safe

private theorem mul_operands {base : Word} (c : LocalInvocation base) {s : Arm64.State} {site : Site}
    (call : CallState base c.cpu s site) (op : site.op = .multiply) (context : Context base c.cpu s)
    (rightBound : fieldValue s.mem (s.readReg64 .x2) < modulus) :
    Crypto.BlsFpMul.ARM64.Operands s := by
  have allowed := rights c call context
  have addr : Crypto.BlsFpMul.ARM64.tableAddress s = (constants base).base := by
    rw [Crypto.BlsFpMul.ARM64.tableAddress, call.pc, op]
    rfl
  have frame := frame_at c call
  refine ⟨table_reads _ _ allowed.left, ?_, rightBound, ?_, ?_, ?_, ?_, allowed.written,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off member
    simp only [Crypto.BlsFpMul.ARM64.offsets, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain rfl | rfl | rfl | rfl | rfl | rfl := member
    exacts [allowed.right 0, allowed.right 1, allowed.right 2, allowed.right 3, allowed.right 4, allowed.right 5]
  · rw [addr]
    exact table_reads _ _ allowed.table
  · rw [addr]
    apply context.readable
    exact caller_region_read _ _ c.poolValid c.readPool 48 8 (by change 48 + 8 ≤ 56; decide)
  · rw [addr]; exact context.inverse
  · rw [addr]; exact context.modulus
  · rw [frame]; exact c.leafAligned
  · intro i
    rw [frame]
    apply context.readable
    exact caller_region_read _ _ (spill_valid c) (fun p hit => c.readStack p (spill_inside c p hit)) _ _
      (by change _ ≤ 32; have := i.isLt; omega)
  · intro i
    rw [frame]
    apply write_at context.permissions
    exact caller_region_write _ _ (spill_valid c) (fun p hit => c.writeStack p (spill_inside c p hit)) _ _
      (by change _ ≤ 32; have := i.isLt; omega)
  · rw [frame, call.left]
    exact local_apart _ _ (spill_valid c) (field_valid c (Left site)) (spill_disjoint c (Left site))
  · rw [frame, call.right]
    exact local_apart _ _ (spill_valid c) (field_valid c (Right site)) (spill_disjoint c (Right site))
  · rw [frame, addr]
    exact local_apart _ _ (spill_valid c) c.poolValid (fun p h => c.stackPool p ⟨spill_inside c p h.1, h.2⟩)
  · rw [frame, call.output]
    exact local_apart _ _ (field_valid c (Destination site)) (spill_valid c)
      (fun p h => spill_disjoint c (Destination site) p h.symm)

set_option maxRecDepth 15000 in
theorem scalar_dispatch {base : Word} (c : LocalInvocation base) {entry : Arm64.State} {site : Site}
    (whereAt : CallState base c.cpu entry site) (context : Context base c.cpu entry)
    (leftBound : fieldValue entry.mem (entry.readReg64 .x1) < modulus)
    (rightBound : fieldValue entry.mem (entry.readReg64 .x2) < modulus) :
    let next := runDecoded (leafCode site.op) entry
    ∃ effect : NativeScalar site.op entry next,
      ∀ p, ¬(layout c.cpu).leafSpill.Contains p → (backing site.op entry).cells p = entry.mem.cells p := by
  have allowed := rights c whereAt context
  cases op : site.op
  · have addr : Crypto.BlsFpAdd.ARM64.constantAddr entry = (constants base).base := by
      unfold Crypto.BlsFpAdd.ARM64.constantAddr constants Crypto.BlsFpMul.ARM64.modulusRegion
      rw [whereAt.pc, op, BitVec.add_assoc, BitVec.add_assoc]
      have eq : BitVec.ofInt 64 arm64AddDelta + BitVec.ofNat 64 Crypto.BlsFpAdd.arm64ModulusOffset =
          BitVec.ofInt 64 arm64MulDelta + BitVec.ofNat 64 Crypto.BlsFpMul.arm64ModulusOffset := by decide +kernel
      exact congrArg (base + ·) eq
    obtain ⟨native⟩ := add_native entry ⟨allowed.left, allowed.right, addr.symm ▸ allowed.table,
      addr.symm ▸ context.modulus, allowed.written, leftBound, rightBound⟩ allowed.outputValid
    exact ⟨native, fun _ _ => rfl⟩
  · have addr : Crypto.BlsFpSub.ARM64.constantAddr entry = (constants base).base := by
      unfold Crypto.BlsFpSub.ARM64.constantAddr constants Crypto.BlsFpMul.ARM64.modulusRegion
      rw [whereAt.pc, op, BitVec.add_assoc, BitVec.add_assoc]
      have eq : BitVec.ofInt 64 arm64SubDelta + BitVec.ofNat 64 Crypto.BlsFpSub.arm64ModulusOffset =
          BitVec.ofInt 64 arm64MulDelta + BitVec.ofNat 64 Crypto.BlsFpMul.arm64ModulusOffset := by decide +kernel
      exact congrArg (base + ·) eq
    obtain ⟨native⟩ := sub_native entry ⟨allowed.left, allowed.right, addr.symm ▸ allowed.table,
      addr.symm ▸ context.modulus, allowed.written⟩ leftBound rightBound allowed.outputValid
    exact ⟨native, fun _ _ => rfl⟩
  · obtain ⟨native⟩ := mul_native entry (mul_operands c whereAt op context rightBound) allowed.outputValid
    refine ⟨native, ?_⟩
    intro p outside
    simpa only [op] using frame_preserved c whereAt op p outside

end Crypto.BlsFp2Square.ARM64
