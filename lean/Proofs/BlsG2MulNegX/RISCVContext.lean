import Proofs.BlsG2MulNegX.RISCVOriginal

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2MulNegX.RISCV64
open Crypto.BlsG2Mul.Standard.RISCV64 (InfinityModelLoaded addAnchor doubleAnchor double_location)
open Crypto.BlsG2Mul (Holds)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open EthLib.Cryptography.Bls (blsX)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.BlsG2Add.RISCV64 (ReadWindow WriteWindow)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (byteLength)

variable {base : Addr} {s t : CPU} {events : Trace}

structure Current (c : Invocation base) (s : CPU) : Prop where
  placed : Placed c.cpu s
  grants : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true
  outside : ∀ p, ¬(scopeAt c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p

theorem current (c : Invocation base) : Current c c.cpu :=
  ⟨c.placed,fun _ h => h,fun _ _ => rfl⟩

variable {c : Invocation base}

theorem Current.advance (h : Current c s) (run : Replay (linkedAt c.cpu) s events t)
    (frame : ∀ p, ¬(scopeAt c.cpu).exclusive p → t.mem.cells p = s.mem.cells p) : Current c t := by
  refine ⟨⟨run.keeps_code h.placed.loaded,?_,h.placed.even⟩,
    fun a ha => run.keeps_access a (h.grants a ha),fun p hp => (frame p hp).trans (h.outside p hp)⟩
  intro r
  simp only [Arm64.Memory.canExec,allPerm_eq_of_perm run.keeps_permissions (·.x)]
  exact h.placed.exec r

theorem Current.preserved (h : Current c s) (i : Input) (p : Addr) (hit : (source c.cpu i).Contains p) :
    s.mem.cells p = c.cpu.mem.cells p :=
  h.outside p (by rintro ⟨j,a⟩;exact c.immutable j i p ⟨a,hit⟩)

theorem Current.input (h : Current c s) : Holds s.mem (point c.cpu) (inputPoint c.cpu) :=
  c.canonical.holds.preserve (c.sourceValid .point) (h.preserved .point)

theorem Current.pool (ctx : Current c s) : BlsG2Add.RISCV64.Pool (addAnchor (mulAnchor c.cpu)) s := by
  have saved := ctx.outside
  have cells (p : Addr) (here : (poolRegion c.cpu).Contains p) : s.mem.cells p = c.cpu.mem.cells p := by
    apply saved
    rintro ⟨j,a⟩;exact c.immutable j .pool p ⟨a,here⟩
  constructor
  · change readWords s.mem (poolRegion c.cpu).base = _
    rw [← c.modulusMatches]
    have valid : (fieldRegion (poolRegion c.cpu).base).Valid := by
      have h := (c.sourceValid .pool)
      change (poolRegion c.cpu).base.toNat+56 ≤ 2^64 at h
      change (poolRegion c.cpu).base.toNat+48 ≤ 2^64
      omega
    apply read_field_agree _ valid
    intro p inside
    apply cells
    change (poolRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (poolRegion c.cpu).base.toNat+48 at inside
    exact ⟨inside.1,by change p.toNat < (poolRegion c.cpu).base.toNat+56; omega⟩
  · intro op
    change readWords s.mem (arithmeticPool c.cpu op).base = _
    rw [← c.arithmeticModulus op]
    have width : 48 ≤ (arithmeticPool c.cpu op).bytes := by
      cases op
      · change 48 ≤ 48; decide
      · change 48 ≤ 48; decide
      · change 48 ≤ 56; decide
    have valid := c.sourceValid (.arithmetic op)
    apply read_field_agree _ (by
      change (arithmeticPool c.cpu op).base.toNat + 48 ≤ 2^64
      exact Nat.le_trans (Nat.add_le_add_left width _) valid)
    intro p inside
    apply saved
    have h : (arithmeticPool c.cpu op).Contains p := ⟨inside.1, by
      have hit : p.toNat < (arithmeticPool c.cpu op).base.toNat + 48 := inside.2
      change p.toNat < (arithmeticPool c.cpu op).base.toNat + (arithmeticPool c.cpu op).bytes
      omega⟩
    rintro ⟨j,a⟩;exact c.immutable j (.arithmetic op) p ⟨a,h⟩
  · change s.mem.read64 ((poolRegion c.cpu).base + 48#64) = _
    rw [← c.inverseMatches]
    apply read64_eq_of_cells
    intro (i : Fin 8)
    apply cells
    rw [show 48#64 = BitVec.ofNat 64 48 by rfl,BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.sourceValid .pool) _ (by change (48 : Nat) + i.val < 56; have := i.isLt; omega)


theorem Current.one (ctx : Current c s) :
    (readWords s.mem (oneRegion c.cpu).base).value = 2^384 % BlsFpNeg.modulus := by
  rw [← c.oneMatches]
  apply congrArg BlsFpNeg.Words.value
  apply read_field_agree _ (show (fieldRegion (oneRegion c.cpu).base).Valid from c.sourceValid .one)
  intro p hit
  exact ctx.preserved .one p hit

theorem Current.literal (ctx : Current c s) : InfinityModelLoaded s.mem (infinityRegion c.cpu).base := by
  intro i
  refine (read8_of_cell _ (ctx.outside _ ?_)).trans (c.literal i)
  have hit := caller_region_contains_offset _ (c.sourceValid .infinity) _ i.isLt
  rintro ⟨j,a⟩;exact c.immutable j .infinity _ ⟨a,hit⟩

theorem Current.padding (ctx : Current c s) : Padding c.cpu s := by
  have keep (r : FullImage) (i : Nat) (hi : i < 2) :
      s.mem.read8 ((extent c.cpu r).base + BitVec.ofNat 64 (byteLength ((linkedAt c.cpu).bytes r) + i)) =
      c.cpu.mem.read8 ((extent c.cpu r).base + BitVec.ofNat 64 (byteLength ((linkedAt c.cpu).bytes r) + i)) := by
    apply read8_of_cell
    apply ctx.outside
    have hit := caller_region_contains_offset _ (c.codeValid r) _ (Nat.add_lt_add_left hi (byteLength ((linkedAt c.cpu).bytes r)))
    rintro ⟨j,a⟩;exact c.separate j r _ ⟨a,hit⟩
  refine ⟨fun i hi => (keep .main i hi).trans (c.padding.main i hi),
    fun i hi => (keep (.mul .main) i hi).trans (c.padding.mul.main i hi),
    fun i hi => (keep (.mul (.add .wrapper)) i hi).trans (c.padding.mul.addition i hi),?_⟩
  intro i hi
  have eq := keep (.mul (.add (.child .wrapper))) i hi
  change s.mem.read8 ((doubleAnchor (mulAnchor c.cpu)).pc + _) = c.cpu.mem.read8 ((doubleAnchor (mulAnchor c.cpu)).pc + _) at eq
  rw [double_location] at eq
  exact eq.trans (c.padding.mul.doubling i hi)

theorem Current.neg_modulus (h : Current c s) :
    BlsFpNeg.RISCV64.Standard.memoryWords s (negPool c.cpu).base = BlsFpNeg.modulusWords := by
  rw [← c.negModulus]
  exact read_field_agree _ (show (fieldRegion (negPool c.cpu).base).Valid from c.sourceValid .negModulus)
    (h.preserved .negModulus)

theorem Current.scalar (h : Current c s) :
    (Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (parameter c.cpu)).value = blsX := by
  rw [← c.parameterMatches]
  have word (k : Nat) (hk : k + 8 ≤ 32) :
      s.mem.read64 (parameter c.cpu + BitVec.ofNat 64 k) =
      c.cpu.mem.read64 (parameter c.cpu + BitVec.ofNat 64 k) := by
    apply read64_eq_of_cells
    intro j
    apply h.preserved .scalar
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.sourceValid .scalar) _ (by change k + j.val < 32; omega)
  have a := word 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at a
  have b : s.mem.read64 (parameter c.cpu+8#64) = _ := word 8 (by decide)
  have d : s.mem.read64 (parameter c.cpu+16#64) = _ := word 16 (by decide)
  have e : s.mem.read64 (parameter c.cpu+24#64) = _ := word 24 (by decide)
  unfold Crypto.P256.ModAdd.RISCV64.readLimbs
  rw [a,b,d,e]

theorem Invocation.source_align (d : Invocation base) (i : Input) :
    (source d.cpu i).base.toNat % 8 = 0 := by
  cases i
  case point => exact d.sourceAligned
  case scalar => exact d.parameterAligned
  case infinity => exact d.infinityAligned
  case one => exact d.oneAligned
  case negModulus => exact d.negPoolAligned
  case pool => exact d.poolAligned
  case arithmetic op => exact d.arithmeticAligned op

theorem Invocation.dest_align (d : Invocation base) (i : Output) :
    (destination d.cpu i).base.toNat % 8 = 0 := by
  cases i with
  | pos => exact d.posAligned
  | neg => exact d.negAligned
  | stack =>
    have stack := d.stackAligned
    change (d.cpu.reg 2 - 3424#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    change ((2^64 - 3424 + (d.cpu.reg 2).toNat) % 2^64) % 8 = 0
    omega

open Crypto.RISCV64 (InRegion)
theorem Current.read (h : Current c s) (i : Input) : ReadWindow (source c.cpu i) s.mem := by
  intro off aligned fit
  let r := source c.cpu i
  have within : InRegion r.base r.bytes (r.base + BitVec.ofNat 64 off) .double := ⟨off,fit,aligned,rfl⟩
  apply h.grants
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  exact ⟨within.aligned (c.source_align i),caller_region_read _ _ (c.sourceValid i) (c.reads i) off 8 fit⟩

theorem Current.read_dest (h : Current c s) (i : Output) : ReadWindow (destination c.cpu i) s.mem := by
  intro off aligned fit
  let r := destination c.cpu i
  have within : InRegion r.base r.bytes (r.base + BitVec.ofNat 64 off) .double := ⟨off,fit,aligned,rfl⟩
  apply h.grants
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  exact ⟨within.aligned (c.dest_align i),caller_region_read _ _ (c.destValid i) (c.readDest i) off 8 fit⟩

theorem Current.write (h : Current c s) (i : Output) : WriteWindow (destination c.cpu i) s.mem := by
  intro off aligned fit
  let r := destination c.cpu i
  have within : InRegion r.base r.bytes (r.base + BitVec.ofNat 64 off) .double := ⟨off,fit,aligned,rfl⟩
  apply h.grants
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  exact ⟨within.aligned (c.dest_align i),caller_region_write _ _ (c.destValid i) (c.writes i) off 8 fit⟩

theorem Current.byteRead (h : Current c s) (p : Addr) (grant : c.cpu.mem.canRead p 1 = true) :
    s.mem.canRead p 1 = true := by
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.grants (.read p .byte)
    (by simp [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,grant])
theorem Current.byteWrite (h : Current c s) (p : Addr) (grant : c.cpu.mem.canWrite p 1 = true) :
    s.mem.canWrite p 1 = true := by
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.grants (.write p .byte)
    (by simp [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,grant])

#print axioms Current.pool
#print axioms Current.scalar
end Crypto.BlsG2MulNegX.RISCV64
