import Proofs.BlsG1Uncompress.RISCVCallerMemory

set_option maxRecDepth 20000
namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline (Region BorrowScope)
open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_read restricted_write)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Uncompress.ARM64 (Literal imageLiteralWords)

inductive Image
  | wrapper | parser | multiply | add | sqrt | pow | sign | canonical | negate

abbrev powTarget (base : Addr) : Addr :=
  Crypto.BlsFpSqrt.RISCV64.Standard.calleeBase (sqrtStandardTarget base) 0

def Image.address (base : Addr) : Image → Addr
  | .wrapper => base
  | .parser => parserTarget base
  | .multiply => squareStandardTarget base
  | .add => addStandardTarget base
  | .sqrt => sqrtStandardTarget base
  | .pow => powTarget base
  | .sign => signStandardTarget base
  | .canonical => canonicalTarget base
  | .negate => negStandardTarget base

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .parser => Crypto.BlsFpFromBytes.Standard.riscvInstructions
  | .multiply => Crypto.BlsFpMul.Standard.riscvInstructions
  | .add => Crypto.BlsFpAdd.StandardImage.riscvInstructions
  | .sqrt => Crypto.BlsFpSqrt.Standard.riscvInstructions
  | .pow => Crypto.BlsFpPow.Standard.riscvInstructions
  | .sign => Crypto.BlsFpSignBit.Standard.riscvInstructions
  | .canonical => Crypto.BlsFpCanonical.Standard.riscvInstructions
  | .negate => Crypto.BlsFpNeg.StandardImage.riscvInstructions

def Image.area (base : Addr) (i : Image) : Region :=
  ⟨i.address base, byteLength i.bytes + 2⟩

def linkedLiteral (base : Addr) : Literal → Region
  | .one => ⟨base + BitVec.ofNat 64 riscvOneDelta, 48⟩
  | .four => ⟨base + BitVec.ofNat 64 riscvFourDelta, 48⟩
  | .parserRadix => Crypto.BlsFpFromBytes.StandardRISCV64.radixRegion (parserTarget base)
  | .parserModulus => Crypto.BlsFpFromBytes.StandardRISCV64.constantRegion (parserTarget base)
  | .parserCompare => Crypto.BlsFpFromBytes.StandardRISCV64.parserRegion (parserTarget base)
  | .multiplyModulus =>
    ⟨squareStandardTarget base + BitVec.ofNat 64 Crypto.BlsFpMul.Standard.riscvModulusOffset, 56⟩
  | .addModulus => Crypto.BlsFpAdd.RISCV64.Standard.modulusRegion (addStandardTarget base)
  | .rootExponent => Crypto.BlsFpSqrt.RISCV64.Standard.exponentArea (sqrtStandardTarget base)
  | .rootOne => Crypto.BlsFpSqrt.RISCV64.Standard.oneArea (sqrtStandardTarget base)
  | .rootModulus => Crypto.BlsFpSqrt.RISCV64.Standard.poolArea (sqrtStandardTarget base)
  | .signModulus => Crypto.BlsFpSignBit.RISCV64.StandardCall.constantsRegion (signStandardTarget base)
  | .signChildModulus => Crypto.BlsFpSignBit.RISCV64.StandardCall.childConstantsRegion (signStandardTarget base)
  | .negModulus => ⟨negPool base, 48⟩

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (callerInput s).Contains p ∨ (∃ i : Image, (i.area base).Contains p) ∨
    ∃ kind : Literal, (linkedLiteral base kind).Contains p
  exclusive p := (callerStack s).Contains p ∨ (callerOutput s).Contains p

structure CallerImage (base : Addr) (s : CPU) : Prop where
  loaded : ∀ i : Image, Crypto.Poly1305.RISCV64.loaded i.bytes (i.address base) s
  placed : ∀ i : Image, ChunkCodePlacement i.bytes (i.address base) s.mem
  aligned : ∀ i : Image, (i.address base).toNat % 2 = 0
  validLiteral : ∀ k, (linkedLiteral base k).Valid
  alignedLiteral : ∀ k, (linkedLiteral base k).base.toNat % 8 = 0
  readLiteral : ∀ k p, (linkedLiteral base k).Contains p → s.mem.canRead p 1 = true
  words : ∀ k, readWords s.mem (linkedLiteral base k).base = imageLiteralWords k
  inverse : ∀ k ∈ [Literal.parserModulus, .multiplyModulus, .rootModulus, .signModulus, .signChildModulus],
    s.mem.read64 ((linkedLiteral base k).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  separated : ∀ p, (scope base s).exclusive p → (scope base s).shared p → False

theorem sqrt_multiply_target (base : Addr) :
    Crypto.BlsFpSqrt.RISCV64.Standard.calleeBase (sqrtStandardTarget base) 1 = squareStandardTarget base := by
  simp only [Crypto.BlsFpSqrt.RISCV64.Standard.calleeBase, Crypto.BlsFpSqrt.RISCV64.Standard.targetDelta,
    show (1 : Fin 2) ≠ 0 by decide, if_false, sqrtStandardTarget, squareStandardTarget,
    Crypto.BlsFpSqrt.Standard.riscvMulDelta, riscvSqrtDelta, riscvMulDelta]
  bv_omega

theorem pow_multiply_target (base : Addr) :
    Crypto.BlsFpPow.RISCV64.Standard.calleeBase (powTarget base) = squareStandardTarget base := by
  change base + BitVec.ofInt 64 (-4928) + BitVec.ofInt 64 49696 + BitVec.ofInt 64 (-4208) = base + BitVec.ofInt 64 40560
  rw [BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem caller_code {base : Addr} {s : CPU} (h : CallerImage base s) (i : Image) :
    CodeImage (scope base s) i.bytes (i.address base) s := by
  refine ⟨h.loaded i, h.placed i, ?_⟩
  intro j within
  exact .inl (.inr (.inl ⟨i, caller_region_contains_offset (i.area base) (h.placed i).window.noWrap j within⟩))

theorem caller_images {base : Addr} {s : CPU} (h : CallerImage base s) :
    Images (scope base s) base (linkedPolyChildren base) (linkedScalarChildren base) s := by
  refine ⟨caller_code h .wrapper, ?_, ?_⟩
  · intro bytes addr member
    simp only [linkedPolyChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with e | e | e | e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact caller_code h .parser
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact caller_code h .multiply
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact caller_code h .sign
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact caller_code h .canonical
  · intro bytes addr member
    simp only [linkedScalarChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with e | e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact caller_code h .add
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact caller_code h .negate

theorem caller_sail_placement {base : Addr} {s : CPU} (h : CallerImage base s)
    (ram : ∀ p, (scope base s).protected p → RAMWindow p 1) :
    SailPlacement (scope base s) base (linkedPolyChildren base) (linkedScalarChildren base) := by
  apply linked_placement _ ram
  refine ⟨?_, ⟨(caller_code h .pow).held, ?_⟩, ram⟩
  · intro i
    cases i with
    | sqrt => exact (caller_code h .sqrt).held
    | multiply =>
      simp only [Crypto.BlsFpSqrt.RISCV64.Standard.Image.address, sqrt_multiply_target]
      exact (caller_code h .multiply).held
  · simp only [pow_multiply_target]
    exact (caller_code h .multiply).held

private theorem view_read_byte {sc : BorrowScope} {m : Memory} {p : Addr} (held : sc.protected p)
    (ok : m.canRead p 1 = true) : (restrictMem sc m).canRead p 1 = true := by
  rw [restricted_read (fun j hj => by
    have z : j = 0 := by omega
    subst j
    simpa only [BitVec.add_zero] using held)]
  exact ok

private theorem view_write_byte {sc : BorrowScope} {m : Memory} {p : Addr} (held : sc.exclusive p)
    (ok : m.canWrite p 1 = true) : (restrictMem sc m).canWrite p 1 = true := by
  rw [restricted_write (fun j hj => by
    have z : j = 0 := by omega
    subst j
    simpa only [BitVec.add_zero] using held)]
  exact ok

theorem caller_memory_view (base : Addr) {s : CPU} (h : CallerMemory s) :
    CallerMemory (view (scope base s) s) :=
  ⟨h.room, h.stackAlign, h.inputAlign, h.outputAlign, h.inputValid, h.outputValid,
    h.stackInput, h.stackOutput, h.outputInput,
    fun p hit => view_read_byte (.inl (.inl hit)) (h.readInput p hit),
    fun p hit => view_read_byte (.inr (.inl hit)) (h.readStack p hit),
    fun p hit => view_write_byte (.inl hit) (h.writeStack p hit)⟩

theorem caller_output_view (base : Addr) {s : CPU} (h : OutputWritable s) :
    OutputWritable (view (scope base s) s) :=
  fun p hit => view_write_byte (.inr hit) (h p hit)

noncomputable abbrev proofView (base : Addr) (s : CPU) : CPU := view (scope base s) s

theorem caller_image_view {base : Addr} {s : CPU} (h : CallerImage base s) :
    CallerImage base (proofView base s) := by
  refine ⟨?_, ?_, h.aligned, h.validLiteral, h.alignedLiteral, ?_, ?_, ?_, h.separated⟩
  · intro i j inside
    simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read8] using h.loaded i j inside
  · intro i
    have place := h.placed i
    exact ⟨place.window, (Crypto.BlsFp6Mul.RISCV64.restricted_exec (caller_code h i).held).trans place.executable, place.packed⟩
  · intro k p inside
    exact view_read_byte (.inl (.inr (.inr ⟨k, inside⟩))) (h.readLiteral k p inside)
  · intro k
    rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsG1Uncompress.ARM64.readWords_view]
    exact h.words k
  · intro k hit
    simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.inverse k hit

theorem caller_wrapper_loaded {base : Addr} {s : CPU} (h : CallerImage base s) :
    CodeLoadedAt base s := by
  refine ⟨h.loaded .wrapper, ?_⟩
  intro i fits
  have exec := (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mp (h.placed .wrapper).executable
    i (show i < byteLength riscvInstructions + 2 by omega)
  change (s.mem.perm (base + BitVec.ofNat 64 i)).x = true at exec
  simp only [exec, Bool.not_true, Bool.and_false]

theorem caller_wrapper_grants {base : Addr} {s : CPU} (h : CallerImage base s) :
    Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions base s := by
  refine ⟨h.aligned .wrapper, ?_⟩
  apply (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mpr
  intro i fits
  exact (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mp (h.placed .wrapper).executable
    i (show i < byteLength riscvInstructions + 2 by omega)

theorem caller_literal_readonly {base : Addr} {s : CPU} (h : CallerImage base s) (k : Literal) :
    ∀ i < (linkedLiteral base k).bytes,
      let perm := (proofView base s).mem.perm ((linkedLiteral base k).base + BitVec.ofNat 64 i)
      (perm.w && !perm.x) = false := by
  intro i hi
  let p := (linkedLiteral base k).base + BitVec.ofNat 64 i
  have hit := caller_region_contains_offset (linkedLiteral base k) (h.validLiteral k) i hi
  change (((restrictMem (scope base s) s.mem).perm p).w && !((restrictMem (scope base s) s.mem).perm p).x) = false
  apply Bool.eq_false_of_not_eq_true
  intro granted
  exact h.separated p ((Crypto.BlsFp6Mul.RISCV64.restricted_scope _ _).write p granted) (.inr (.inr ⟨k, hit⟩))

end Crypto.BlsG1Uncompress.RISCV64
