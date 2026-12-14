import Proofs.BlsFp12CyclotomicPow.RISCVFull
set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64.Ambient

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp12Mul (whole)

structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address cpu) cpu.mem
  stackAvailable : 3728 ≤ (cpu.reg 2#5).toNat
  stackRAM : RAMWindow (stack cpu).base 3728
  resultRAM : RAMWindow (resultRegion cpu).base 576
  baseRAM : RAMWindow (baseRegion cpu).base 576
  exponentRAM : RAMWindow (exponentRegion cpu).base 8
  constantsRAM : ∀ i, RAMWindow (constantRegion cpu i).base (constantRegion cpu i).bytes
  constantsAligned : ∀ i, (constantRegion cpu i).base.toNat % 8 = 0
  codeValid : ∀ i, (text cpu i).Valid
  constantsValid : ∀ i, (constantRegion cpu i).Valid
  stackValid : (stack cpu).Valid
  resultValid : (resultRegion cpu).Valid
  baseValid : (baseRegion cpu).Valid
  exponentValid : (exponentRegion cpu).Valid
  stackCode : ∀ i, (stack cpu).Disjoint (text cpu i)
  stackConstants : ∀ i, (stack cpu).Disjoint (constantRegion cpu i)
  stackResult : (stack cpu).Disjoint (resultRegion cpu)
  stackBase : (stack cpu).Disjoint (baseRegion cpu)
  stackExponent : (stack cpu).Disjoint (exponentRegion cpu)
  resultCode : ∀ i, (resultRegion cpu).Disjoint (text cpu i)
  resultConstants : ∀ i, (resultRegion cpu).Disjoint (constantRegion cpu i)
  resultExponent : (resultRegion cpu).Disjoint (exponentRegion cpu)
  exponentAligned : (exponentRegion cpu).base.toNat % 8 = 0
  resultBase : (resultRegion cpu).Disjoint (baseRegion cpu)
  readBase : ReadWindow (baseRegion cpu) cpu.mem
  readResult : ReadWindow (resultRegion cpu) cpu.mem
  readExponent : (Access.read (exponentRegion cpu).base .double).permitted cpu.mem = true
  readStack : ReadWindow (stack cpu) cpu.mem
  readConstants : ∀ i, ReadWindow (constantRegion cpu i) cpu.mem
  writeStack : WriteWindow (stack cpu) cpu.mem
  writeResult : WriteWindow (resultRegion cpu) cpu.mem
  alignedStack : (cpu.reg 2#5).toNat % 16 = 0
  alignedReturn : (cpu.reg 1#5).toNat % 2 = 0
  alignedBase : (baseRegion cpu).base.toNat % 8 = 0
  alignedResult : (resultRegion cpu).base.toNat % 8 = 0
  baseCanonical : BlsFp12Mul.isCanonical cpu.mem (baseRegion cpu).base
  subgroup : BlsFp12CyclotomicSquare.InSubgroup (BlsFp12Mul.toFp12 (BlsFp12Mul.element cpu.mem (baseRegion cpu).base))
  identity : (BlsFpNeg.ARM64.readWords cpu.mem (constantRegion cpu .one).base).value =
    2 ^ 384 % BlsFpNeg.modulus
  modulus : ∀ square : Bool, ∀ op, BlsFpMul.RISCV64.readLimbs cpu.mem
    (constantRegion cpu (if square then .squarePool op else .multiplyPool op)).base = BlsFpNeg.modulusWords
  localMatch : ∀ op, BlsFpMul.RISCV64.readLimbs cpu.mem (constantRegion cpu (.localPool op)).base = BlsFpNeg.modulusWords
  localAligned : ∀ op, (constantRegion cpu (.localPool op)).base.toNat % 8 = 0
  inverse : ∀ square : Bool,
    cpu.mem.read64 ((constantRegion cpu (if square then .squarePool .multiply else .multiplyPool .multiply)).base + 48#64) =
      BitVec.ofNat 64 BlsFpMul.negInverse


open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read8 restricted_read64 restricted_exec
  restricted_read restricted_write restricted_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem addr_view (sc : BorrowScope) (s : CPU) (i : Image) : i.address (view sc s) = i.address s := by
  cases i with
  | wrapper => rfl
  | square i => exact square_image s _ rfl i
  | multiply i => exact multiply_image s _ rfl i

theorem constant_view (sc : BorrowScope) (s : CPU) (i : Constant) :
    constantRegion (view sc s) i = constantRegion s i := by
  cases i with
  | one => rfl
  | squarePool op => cases op <;> rfl
  | multiplyPool op => cases op <;> rfl
  | localPool op => cases op <;> rfl

theorem text_view (sc : BorrowScope) (s : CPU) (i : Image) : text (view sc s) i = text s i := by
  rw [text,text,addr_view]

theorem parameters_view (sc : BorrowScope) (s : CPU) : parameters (view sc s) = parameters s := by
  simp only [parameters, text_view, constant_view]
  rfl

private theorem read_window {s : CPU} (sc : BorrowScope) {r : Region} (v : r.Valid) (allow : ReadWindow r s.mem)
    (held : ∀ p, r.Contains p → sc.protected p) : ReadWindow r (view sc s).mem := by
  intro off a b
  have cover : ∀ j < 8, sc.protected (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact held _ (caller_region_contains_offset _ v _ (by omega))
  simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, view_mem, restricted_read cover] using allow off a b

private theorem write_window {s : CPU} (sc : BorrowScope) {r : Region} (v : r.Valid) (allow : WriteWindow r s.mem)
    (held : ∀ p, r.Contains p → sc.exclusive p) : WriteWindow r (view sc s).mem := by
  intro off a b
  have cover : ∀ j < 8, sc.exclusive (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact held _ (caller_region_contains_offset _ v _ (by omega))
  simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, view_mem, restricted_write cover] using allow off a b

theorem element_view (sc : BorrowScope) (s : CPU) (p : Addr) :
    BlsFp12Mul.element (view sc s).mem p = BlsFp12Mul.element s.mem p := by
  simp only [BlsFp12Mul.element,BlsFp6Neg.readFp6,BlsFp6Neg.readFp2,readWords,view_mem,restricted_read64]

theorem exponent_view (sc : BorrowScope) (s : CPU) : exponent (view sc s) = exponent s :=
  restricted_read64 _ _ _

noncomputable def clipped {base : Addr} (c : Call base) : Invocation base := by
  let sc := parameters c.cpu
  have cover (i : Image) (j : Nat) (h : j < byteLength i.bytes + 2) :
      sc.protected (i.address c.cpu + BitVec.ofNat 64 j) :=
    .inl (.inl ⟨i,caller_region_contains_offset _ (c.codeValid i) j h⟩)
  have images : Placed (view sc c.cpu) (view sc c.cpu) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i j h
      change UInt8.ofBitVec ((view sc c.cpu).mem.read8 (i.address (view sc c.cpu) + BitVec.ofNat 64 j)) = _
      rw [addr_view,view_mem,restricted_read8]
      exact c.placed.image i j h
    · intro i
      rw [addr_view,view_mem,restricted_exec (cover i)]
      exact c.placed.execute i
    · intro r j hj
      rw [view_mem,restricted_read8,multiply_image c.cpu (multiplyAnchor (view sc c.cpu)) rfl]
      exact c.placed.suffix r j hj
    · intro i; rw [addr_view]; exact c.placed.even i
  have place (i : Image) : ChunkCodePlacement i.bytes (i.address (view sc c.cpu)) (view sc c.cpu).mem := by
    rw [addr_view]
    exact ⟨(c.placement i).window,(restricted_exec (m := c.cpu.mem) (cover i)).trans (c.placement i).executable,
      (c.placement i).packed⟩
  have exp : ReadWindow (exponentRegion c.cpu) c.cpu.mem := by
    intro off h fit
    change off + 8 ≤ 8 at fit
    rw [show off = 0 by omega]
    simpa using c.readExponent
  have exp' := read_window (s := c.cpu) sc c.exponentValid exp (fun _ h => .inl (.inr (.inr (.inr h)))) 0
    (by decide) (by change 0 + 8 ≤ 8; decide)
  refine {
    cpu := view sc c.cpu
    pc := c.pc
    placed := images
    placement := place
    stackAvailable := c.stackAvailable
    stackRAM := c.stackRAM
    resultRAM := c.resultRAM
    baseRAM := c.baseRAM
    exponentRAM := c.exponentRAM
    constantsRAM := by intro i; rw [constant_view]; exact c.constantsRAM i
    constantsAligned := by intro i; rw [constant_view]; exact c.constantsAligned i
    permissions := by rw [parameters_view]; exact restricted_scope _ _
    codeValid := by intro i; rw [text_view]; exact c.codeValid i
    constantsValid := by intro i; rw [constant_view]; exact c.constantsValid i
    stackValid := c.stackValid
    resultValid := c.resultValid
    baseValid := c.baseValid
    exponentValid := c.exponentValid
    stackCode := by intro i; rw [text_view]; exact c.stackCode i
    stackConstants := by intro i; rw [constant_view]; exact c.stackConstants i
    stackResult := c.stackResult
    stackBase := c.stackBase
    stackExponent := c.stackExponent
    resultCode := by intro i; rw [text_view]; exact c.resultCode i
    resultConstants := by intro i; rw [constant_view]; exact c.resultConstants i
    resultExponent := c.resultExponent
    exponentAligned := c.exponentAligned
    resultBase := c.resultBase
    readBase := read_window (s := c.cpu) sc (c.baseValid) (c.readBase) (fun p h => .inl (.inr (.inr (.inl h))))
    readResult := read_window (s := c.cpu) sc (c.resultValid) (c.readResult) (fun p h => .inr (.inl h))
    readExponent := by simpa using exp'
    readStack := read_window (s := c.cpu) sc (c.stackValid) (c.readStack) (fun p h => .inr (.inr h))
    readConstants := by intro i; rw [constant_view]; exact read_window (s := c.cpu) sc (c.constantsValid i) (c.readConstants i) (fun p h => .inl (.inr (.inl ⟨i,h⟩)))
    writeStack := write_window (s := c.cpu) sc (c.stackValid) (c.writeStack) (fun p h => .inr h)
    writeResult := write_window (s := c.cpu) sc (c.resultValid) (c.writeResult) (fun p h => .inl h)
    alignedStack := c.alignedStack
    alignedReturn := c.alignedReturn
    alignedBase := c.alignedBase
    alignedResult := c.alignedResult
    baseCanonical := by
      intro i
      simpa only [BlsFp6Neg.readFp6,BlsFp6Neg.readFp2,readWords,view_mem,restricted_read64] using c.baseCanonical i
    subgroup := by rw [element_view]; exact c.subgroup
    identity := by simpa only [constant_view,view_mem,BlsFpMul.RISCV64.readLimbs,readWords,restricted_read64] using c.identity
    modulus := by simpa only [constant_view,view_mem,BlsFpMul.RISCV64.readLimbs,readWords,restricted_read64] using c.modulus
    localMatch := by simpa only [constant_view,view_mem,BlsFpMul.RISCV64.readLimbs,readWords,restricted_read64] using c.localMatch
    localAligned := by intro i; rw [constant_view]; exact c.localAligned i
    inverse := by simpa only [constant_view,view_mem,BlsFpMul.RISCV64.readLimbs,readWords,restricted_read64] using c.inverse
  }
end Crypto.BlsFp12CyclotomicPow.RISCV64.Ambient
