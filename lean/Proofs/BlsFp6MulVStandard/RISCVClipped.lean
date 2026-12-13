import Proofs.BlsFp6MulVStandard.RISCVTrace
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsFp6MulVStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr MemorySchedule)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees RAMWindow)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp6Neg (fullRegion)
open Crypto.BlsFp2MulNrStandard.RISCV64 (constants)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul.RISCV64
  (view view_mem restricted_read8 restricted_read64 restricted_exec restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (readFp6_view restrict_byte_read restrict_byte_write)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def codeRegion (s : CPU) (image : Image) : Region :=
  ⟨image.addr s, byteLength image.bytes + 2⟩

def scope (s : CPU) : BorrowScope where
  shared q := (∃ image, (codeRegion s image).Contains q) ∨
    (∃ hi, (constants (child s) hi).Contains q) ∨ (fullRegion (input s)).Contains q
  exclusive q := (fullRegion (output s)).Contains q ∨ (stack s).Contains q

structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  boundary : Boundary cpu
  inputs : Inputs cpu
  placed : Placed cpu cpu
  codeExtent : ∀ id, (codeRegion cpu id).Valid
  stackCode : ∀ id, (stack cpu).Disjoint (codeRegion cpu id)
  outCode : ∀ id, (fullRegion (output cpu)).Disjoint (codeRegion cpu id)
  outPool : ∀ hi, (fullRegion (output cpu)).Disjoint (constants (child cpu) hi)
  outAligned : (output cpu).toNat % 8 = 0
  outWrite : ∀ q, (fullRegion (output cpu)).Contains q → cpu.mem.canWrite q 1 = true
  machine : Machine
  board : ScalarBoard machine
  agreement : StateAgrees machine cpu
  codeRAM : ∀ id : Image, RAMWindow (id.addr cpu) (byteLength id.bytes + 2)
  dataRAM : ∀ q, (scope cpu).protected q → RAMWindow q 1

structure Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (scope c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scope c.cpu) (event tick s)

theorem held {base : Addr} (c : Call base) : HoldsImage c.cpu (scope c.cpu) :=
  ⟨fun image n inBounds => .inl (.inl ⟨image,
    caller_region_contains_offset _ (c.codeExtent image) n inBounds⟩)⟩

theorem sail_placement {base : Addr} (c : Call base) : SailPlacement c.cpu (scope c.cpu) :=
  ⟨held c, c.codeRAM, c.dataRAM⟩

noncomputable def limited (s : CPU) : CPU := view (scope s) s

private theorem child_view_pc (s : CPU) : (child (limited s)).pc = (child s).pc := by
  rw [child_pc _ (entered_effect _), child_pc _ (entered_effect _)]
  rfl

private theorem image_view_addr (s : CPU) (id : Image) : id.addr (limited s) = id.addr s := by
  cases id with
  | wrapper => rfl
  | child nested => cases nested <;> simp only [Image.addr, Crypto.BlsFp2MulNrStandard.RISCV64.ImageId.addr, child_view_pc]

private theorem code_view (s : CPU) (id : Crypto.BlsFp2MulNrStandard.RISCV64.ImageId) :
    nestedCode (limited s) id = nestedCode s id := by
  unfold nestedCode Crypto.BlsFp2MulNrStandard.RISCV64.codeRegion
  rw [← show (Image.child id).addr (limited s) = id.addr (child (limited s)) from rfl,
    image_view_addr]; rfl

private theorem table_view (s : CPU) (hi : Bool) : constants (child (limited s)) hi = constants (child s) hi := by
  unfold constants
  rw [child_view_pc]

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

theorem limited_boundary (s : CPU) (b : Boundary s) : Boundary (limited s) :=
  ⟨b.sourceValid, b.resultValid, b.stackValid, b.separate, b.stackResult, b.stackSource, b.evenReturn⟩

attribute [local irreducible] child constants nestedCode

def limited_inputs (s : CPU) (i : Inputs s) : Inputs (limited s) := by
  have table := table_view s
  have code := code_view s
  refine {
    stackExtent := i.stackExtent, stackNoWrap := i.stackNoWrap, spAligned := i.spAligned,
    pcAligned := i.pcAligned, inputAligned := i.inputAligned, inputExtent := i.inputExtent,
    codeExtent := fun id => by rw [code id]; exact i.codeExtent id,
    tableExtent := fun hi => by rw [table hi]; exact i.tableExtent hi,
    tableAligned := fun hi => by rw [table hi]; exact i.tableAligned hi,
    stackInput := i.stackInput, stackCode := fun id => by rw [code id]; exact i.stackCode id,
    stackTable := fun hi => by rw [table hi]; exact i.stackTable hi,
    readInput := fun q h => restrict_byte_read (.inl (.inr (.inr h))) (i.readInput q h),
    readStack := fun q h => restrict_byte_read (.inr (.inr h)) (i.readStack q h),
    writeStack := fun q h => restrict_byte_write (.inr h) (i.writeStack q h),
    readTable := ?_, tableWords := ?_, canonical := ?_ }
  · simpa only [limited, view_mem, readFp6_view] using i.canonical
  · intro hi q h
    rw [table hi] at h
    exact restrict_byte_read (.inl (.inr (.inl ⟨hi,h⟩))) (i.readTable hi q h)
  · intro hi
    rw [table hi, limited, view_mem]
    simpa only [readLimbs, restricted_read64] using i.tableWords hi

theorem limited_placed {base : Addr} (c : Call base) : Placed (limited c.cpu) (limited c.cpu) := by
  have h := held c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id n fit
    change UInt8.ofBitVec ((limited c.cpu).mem.read8 (id.addr (limited c.cpu) + BitVec.ofNat 64 n)) = _
    rw [image_view_addr, limited, view_mem, restricted_read8]
    exact c.placed.image id n fit
  · intro id
    rw [image_view_addr, limited, view_mem, restricted_exec (fun n fit => h.held id n fit)]
    exact c.placed.exec id
  · intro n fit
    change (view (scope c.cpu) c.cpu).mem.read8 (c.cpu.pc + _) = _
    rw [view_mem, restricted_read8]
    exact c.placed.wrapperFetchSuffix n fit
  · intro id
    rw [image_view_addr]
    exact c.placed.even id

theorem limited_permissions (s : CPU) : ScopedPermissions (scope s) (limited s).mem :=
  restricted_scope _ _

theorem limited_public (s : CPU) : SamePublic (limited s) s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem permissions (s : CPU) (b : Boundary s) (i : Inputs s)
    (align : (output s).toNat % 8 = 0)
    (write : ∀ q, (fullRegion (output s)).Contains q → s.mem.canWrite q 1 = true) : Permissions s s := by
  have stackAligned : (stack s).base.toNat % 8 = 0 := by
    change (s.reg 2#5 - 240#64).toNat % 8 = 0
    have fits : 240#64 ≤ s.reg 2#5 := BitVec.le_def.mpr i.stackNoWrap
    rw [BitVec.toNat_sub_of_le fits]
    have := i.spAligned
    have := i.stackNoWrap
    change ((s.reg 2#5).toNat - 240) % 8 = 0
    omega
  exact ⟨Crypto.BlsFp2MulNrStandard.RISCV64.read_grant ⟨b.sourceValid, i.readInput⟩ i.inputAligned,
    Crypto.BlsFp2MulNrStandard.RISCV64.write_grant b.resultValid write align,
    fun hi => Crypto.BlsFp2MulNrStandard.RISCV64.read_grant ⟨i.tableExtent hi, i.readTable hi⟩ (i.tableAligned hi),
    Crypto.BlsFp2MulNrStandard.RISCV64.read_grant ⟨b.stackValid, i.readStack⟩ stackAligned,
    Crypto.BlsFp2MulNrStandard.RISCV64.write_grant b.stackValid i.writeStack stackAligned⟩

theorem limited_writable {base : Addr} (c : Call base) (q : Addr)
    (h : (fullRegion (output (limited c.cpu))).Contains q) : (limited c.cpu).mem.canWrite q 1 = true :=
  restrict_byte_write (.inl h) (c.outWrite q h)

end Crypto.BlsFp6MulVStandard.RISCV64
