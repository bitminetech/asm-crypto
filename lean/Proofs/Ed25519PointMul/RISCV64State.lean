import Proofs.Ed25519PointMul.RISCV64Segments

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace BorrowedInstruction)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff read8_of_cell)
open Crypto.BlsFpSqrt.ARM64.Restricted (restricted_read restricted_write restricted_read8)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_inside slice_valid)
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

theorem widen {P Q : Addr → Prop} {s out : CPU} {events : List (List Access)}
    (path : BorrowedSailTrace P s events out) (inside : ∀ p, P p → Q p) :
    BorrowedSailTrace Q s events out := by
  induction path with
  | nil => exact .nil _
  | step one _ ih =>
    refine .step ⟨fun j hi => inside _ (one.code j hi), one.fetch, one.decoded, one.permitted, ?_, one.valid⟩ ih
    intro a member p hit
    exact inside _ (one.within a member p hit)

theorem Call.immutable {base : Addr} (c : Call base) {p : Addr} (held : shared base c.cpu p) :
    ((c.start.mem.perm p).w && !(c.start.mem.perm p).x) = false := by
  cases state : ((c.start.mem.perm p).w && !(c.start.mem.perm p).x) with
  | false => rfl
  | true =>
    have access := c.permissions.write p state
    exact False.elim (access.elim (fun h => c.stackShared p h held) (fun h => c.outputShared p h held))

theorem Call.sharedCells {base : Addr} (c : Call base) {s : CPU} {events : List (List Access)}
    (path : Trace base c.cpu c.start events s) (p : Addr) (held : shared base c.cpu p) :
    s.mem.cells p = c.start.mem.cells p :=
  path.keepsUnwritable p (c.immutable held)

theorem Call.currentStack {base : Addr} (c : Call base) {s : CPU} {events : List (List Access)}
    (path : Trace base c.cpu c.start events s) : ByteArea s (stackRegion c.cpu).base 1248 := by
  have a := c.startStack
  refine ⟨a.ram, a.aligned, ?_, ?_⟩
  · intro i hi
    exact path.keepsRead _ _ (a.read i hi)
  · intro i hi
    unfold Arm64.Memory.canWrite
    rw [allPerm_eq_of_perm path.permissions]
    exact a.write i hi

def frameRegion (s : CPU) := slice (stackRegion s) 752 496
def accumulatorRegion (s : CPU) := slice (stackRegion s) 752 128
def doubledRegion (s : CPU) := slice (stackRegion s) 880 128
def snapshotRegion (s : CPU) := slice (stackRegion s) 1008 128
def doubleStack (s : CPU) := slice (stackRegion s) 192 560
def addStack (s : CPU) := slice (stackRegion s) 0 752
def roundScratch (s : CPU) := slice (stackRegion s) 0 1008
def savedRegion (s : CPU) := slice (stackRegion s) 1136 104

theorem Call.sliceContained {base : Addr} (c : Call base) {off len : Nat} (inside : off + len ≤ 1248)
    (positive : 0 < len) {p : Addr} (h : (slice (stackRegion c.cpu) off len).Contains p) :
    (stackRegion c.cpu).Contains p :=
  slice_inside c.stack.ram.noWrap inside positive p h

theorem Call.separated {base : Addr} (c : Call base) {a b m n : Nat}
    (fitA : a + m ≤ 1248) (fitB : b + n ≤ 1248) (posA : 0 < m) (posB : 0 < n)
    (apart : a + m ≤ b ∨ b + n ≤ a) :
    (slice (stackRegion c.cpu) a m).Disjoint (slice (stackRegion c.cpu) b n) := by
  rcases apart with first | last
  · exact Crypto.Ed25519.PointEncode.ARM64.disjointSlices c.stack.ram.noWrap fitA fitB posA posB first
  · exact fun p h => Crypto.Ed25519.PointEncode.ARM64.disjointSlices c.stack.ram.noWrap fitB fitA posB posA last p ⟨h.2, h.1⟩

theorem Call.addText {base : Addr} (c : Call base) : CallerText PointAdd.RISCV64.instructions (addBase base) 502 c.start :=
  clip_text c.add (fun j h => .inl (.inl (.inr (.inl (caller_region_contains_offset
    (PointAdd.RISCV64.instructionRegion (addBase base)) c.add.ram.noWrap j h)))))

theorem Call.doubleText {base : Addr} (c : Call base) :
    CallerText PointDouble.RISCV64.instructions (doubleBase base) 304 c.start :=
  clip_text c.double (fun j h => .inl (.inl (.inr (.inr (.inl (caller_region_contains_offset
    (PointDouble.RISCV64.instructionRegion (doubleBase base)) c.double.ram.noWrap j h))))))

theorem Call.addFieldText {base : Addr} (c : Call base) (op : PointAdd.Operation) :
    CallerText (PointAdd.RISCV64.childInstructions op) (PointAdd.RISCV64.childBase (addBase base) op)
      (PointAdd.RISCV64.childRegion (addBase base) op).bytes c.start := by
  apply clip_text (c.addField op)
  intro j h
  have location : (PointAdd.RISCV64.childRegion (addBase base) op).base =
      PointAdd.RISCV64.childBase (addBase base) op := by cases op <;> rfl
  have valid : (PointAdd.RISCV64.childRegion (addBase base) op).Valid := by
    unfold Region.Valid
    rw [location]
    exact (c.addField op).ram.noWrap
  refine .inl (.inl (.inr (.inr (.inr (.inl ⟨op, ?_⟩)))))
  rw [← location]
  exact caller_region_contains_offset _ valid j h

theorem Call.doubleFieldText {base : Addr} (c : Call base) (op : PointDouble.Operation) :
    CallerText (PointDouble.RISCV64.childInstructions op) (PointDouble.RISCV64.childBase (doubleBase base) op)
      (PointDouble.RISCV64.childRegion (doubleBase base) op).bytes c.start := by
  apply clip_text (c.doubleField op)
  intro j h
  have location : (PointDouble.RISCV64.childRegion (doubleBase base) op).base =
      PointDouble.RISCV64.childBase (doubleBase base) op := by cases op <;> rfl
  have valid : (PointDouble.RISCV64.childRegion (doubleBase base) op).Valid := by
    unfold Region.Valid
    rw [location]
    exact (c.doubleField op).ram.noWrap
  refine .inl (.inl (.inr (.inr (.inr (.inr ⟨op, ?_⟩)))))
  rw [← location]
  exact caller_region_contains_offset _ valid j h

theorem Call.coefficientReadable {base : Addr} (c : Call base) {s : CPU} {events : List (List Access)}
    (path : Trace base c.cpu c.start events s) :
    ∀ p, (coefficientRegion base).Contains p → s.mem.canRead p 1 = true := by
  intro p held
  apply path.keepsRead
  exact (restricted_read (oneByte (P := (borrow base c.cpu).protected) (.inl (.inr (.inl held))))).trans
    (c.coefficientRead p held)

theorem Call.coefficientAt {base : Addr} (c : Call base) {s : CPU} {events : List (List Access)}
    (path : Trace base c.cpu c.start events s) (j : Fin 32) :
    UInt8.ofBitVec (s.mem.read8 ((coefficientRegion base).base + BitVec.ofNat 64 j.val)) =
      PointAdd.RISCV64.coefficientBytes[j.val]! := by
  let p := (coefficientRegion base).base + BitVec.ofNat 64 j.val
  have h := caller_region_contains_offset (coefficientRegion base) c.coefficientRAM.noWrap j.val j.isLt
  have same := read8_of_cell p (c.sharedCells path p (.inr (.inl h)))
  rw [same]
  simpa only [Call.start, view_mem, restricted_read8, p] using c.coefficientLoaded j

end Crypto.Ed25519.PointMul.RISCV64
