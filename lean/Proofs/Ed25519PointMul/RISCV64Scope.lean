import Proofs.Ed25519PointMul.RISCV64Code
import Proofs.Ed25519PointMul.Reference
import Proofs.Ed25519PointAdd.RISCV64Ambient
import Proofs.Ed25519PointDouble.RISCV64Ambient
import Proofs.Ed25519PublicKey.RISCV64SegmentFromText

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea restore_trace)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Crypto.BlsFpSqrt.ARM64.Restricted
  (view restricted_scope restricted_read8 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_pc view_register)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

abbrev doubleBase (base : Addr) := base + BitVec.ofNat 64 doubleOffset
abbrev addBase (base : Addr) := base + BitVec.ofNat 64 addOffset

def instructionRegion (base : Addr) : Region := ⟨base, 384⟩
def stackRegion (s : CPU) : Region := ⟨s.reg 2#5 - 1248#64, 1248⟩
def scalarRegion (s : CPU) : Region := ⟨s.reg 10#5, 32⟩
def inputRegion (s : CPU) : Region := ⟨s.reg 11#5, 128⟩
def outputRegion (s : CPU) : Region := ⟨s.reg 12#5, 128⟩
def coefficientRegion (base : Addr) := PointAdd.RISCV64.coefficientRegion (addBase base)

def scalarAt (s : CPU) (p : Addr) : Vector UInt8 32 :=
  Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read8 (p + BitVec.ofNat 64 i.val))

def linkedText (base p : Addr) : Prop :=
  (instructionRegion base).Contains p ∨
  (PointAdd.RISCV64.instructionRegion (addBase base)).Contains p ∨
  (PointDouble.RISCV64.instructionRegion (doubleBase base)).Contains p ∨
  (∃ op, (PointAdd.RISCV64.childRegion (addBase base) op).Contains p) ∨
  (∃ op, (PointDouble.RISCV64.childRegion (doubleBase base) op).Contains p)

def shared (base : Addr) (s : CPU) (p : Addr) : Prop :=
  linkedText base p ∨ (coefficientRegion base).Contains p ∨
    (scalarRegion s).Contains p ∨ (inputRegion s).Contains p

def borrow (base : Addr) (s : CPU) : BorrowScope where
  shared := shared base s
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

structure Call (base : Addr) where
  cpu : CPU
  entry : cpu.pc = base
  aligned : base.toNat % 8 = 0
  text : CallerText instructions base 384 cpu
  add : CallerText PointAdd.RISCV64.instructions (addBase base) 502 cpu
  double : CallerText PointDouble.RISCV64.instructions (doubleBase base) 304 cpu
  addField : ∀ op, CallerText (PointAdd.RISCV64.childInstructions op)
    (PointAdd.RISCV64.childBase (addBase base) op) (PointAdd.RISCV64.childRegion (addBase base) op).bytes cpu
  doubleField : ∀ op, CallerText (PointDouble.RISCV64.childInstructions op)
    (PointDouble.RISCV64.childBase (doubleBase base) op) (PointDouble.RISCV64.childRegion (doubleBase base) op).bytes cpu
  stack : ByteArea cpu (stackRegion cpu).base 1248
  stackFits : 1248 ≤ (cpu.reg 2#5).toNat
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  scalarRAM : RAMWindow (scalarRegion cpu).base 32
  scalarRead : ∀ p, (scalarRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  inputRAM : RAMWindow (inputRegion cpu).base 128
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  inputRead : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  coefficientRAM : RAMWindow (coefficientRegion base).base 32
  coefficientRead : ∀ p, (coefficientRegion base).Contains p → cpu.mem.canRead p 1 = true
  coefficientLoaded : ∀ i : Fin 32,
    UInt8.ofBitVec (cpu.mem.read8 ((coefficientRegion base).base + BitVec.ofNat 64 i.val)) =
      PointAdd.RISCV64.coefficientBytes[i.val]!
  outputRAM : RAMWindow (outputRegion cpu).base 128
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  outputWrite : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  returnEven : (cpu.reg 1#5).toNat % 2 = 0
  stackShared : ∀ p, (stackRegion cpu).Contains p → ¬shared base cpu p
  outputShared : ∀ p, (outputRegion cpu).Contains p → ¬shared base cpu p
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  inputValid : WellFormed (pointAt cpu (inputRegion cpu).base)

noncomputable def Call.start {base : Addr} (c : Call base) := view (borrow base c.cpu) c.cpu

theorem Call.startReg {base : Addr} (c : Call base) (r : Reg) : c.start.reg r = c.cpu.reg r := rfl

theorem Call.permissions {base : Addr} (c : Call base) :
    ScopedPermissions (borrow base c.cpu) c.start.mem :=
  restricted_scope (borrow base c.cpu) c.cpu.mem

theorem pointAt_congr {s t : CPU} {r : Region} (valid : r.Valid) (size : r.bytes = 128)
    (kept : ∀ p, r.Contains p → s.mem.read8 p = t.mem.read8 p) :
    pointAt s r.base = pointAt t r.base := by
  apply Vector.ext
  intro i hi
  simp only [pointAt, Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (kept _ (caller_region_contains_offset _ valid i (by omega)))

theorem pointAt_view (sc : BorrowScope) (s : CPU) (p : Addr) :
    pointAt (view sc s) p = pointAt s p := by
  unfold pointAt
  congr 1
  funext i
  simp only [view_mem, restricted_read8]

theorem clip_text {sc : BorrowScope} {s : CPU} {addr : Addr} {n : Nat}
    {image : List (Array UInt8)} (text : CallerText image addr n s)
    (held : ∀ i < n, sc.protected (addr + BitVec.ofNat 64 i)) :
    CallerText image addr n (view sc s) := by
  refine ⟨?_, text.ram, (restricted_exec held).trans text.exec, text.length⟩
  intro i hi
  simpa only [view_mem, restricted_read8] using text.loaded i hi

theorem oneByte {P : Addr → Prop} {p : Addr} (held : P p) :
    ∀ i < 1, P (p + BitVec.ofNat 64 i) := by
  intro i hi
  have zero : i = 0 := by omega
  subst i
  simpa only [BitVec.add_zero] using held

theorem Call.wrapper {base : Addr} (c : Call base) : CallerText instructions base 384 c.start :=
  clip_text c.text (fun j h => .inl (.inl (.inl (caller_region_contains_offset (instructionRegion base) c.text.ram.noWrap j h))))

theorem Call.startStack {base : Addr} (c : Call base) : ByteArea c.start (stackRegion c.cpu).base 1248 := by
  refine ⟨c.stack.ram, c.stack.aligned, ?_, ?_⟩
  · intro i hi
    exact (restricted_read (oneByte (P := (borrow base c.cpu).protected)
      (.inr (.inl (caller_region_contains_offset _ c.stack.ram.noWrap i hi))))).trans (c.stack.read i hi)
  · intro i hi
    exact (restricted_write (oneByte (P := (borrow base c.cpu).exclusive)
      (.inl (caller_region_contains_offset _ c.stack.ram.noWrap i hi)))).trans (c.stack.write i hi)

abbrev Trace (base : Addr) (s : CPU) :=
  BorrowedSailTrace (borrow base s).protected

theorem Call.restore {base : Addr} (c : Call base) {events : List (List Access)} {out : CPU}
    (path : Trace base c.cpu c.start events out) :
    ∃ final, Trace base c.cpu c.cpu events final ∧ out = view (borrow base c.cpu) final ∧
      ∀ p, ¬(borrow base c.cpu).exclusive p → final.mem.cells p = c.cpu.mem.cells p :=
  restore_trace (scope := borrow base c.cpu) path c.cpu rfl

end Crypto.Ed25519.PointMul.RISCV64
