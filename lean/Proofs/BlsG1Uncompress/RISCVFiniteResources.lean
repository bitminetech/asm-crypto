import Proofs.BlsG1Uncompress.RISCVFiniteStage
import Proofs.BlsG1Uncompress.RISCVParserSqrtReject

set_option maxRecDepth 20000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view_mem view_register restricted_read8 restricted_read64 restricted_exec restricted_scope)
open Crypto.RISCV64.SailPort (ChunkCodePlacement RAMWindow)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsG1Uncompress.ARM64 (Literal imageLiteralWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure FiniteContext (base : Addr) (s : CPU) : Prop where
  memory : CallerMemory s
  image : CallerImage base s
  front : ∃ events, Replay base (proofView base s) events (finiteReady base s)

theorem FiniteContext.loaded {base : Addr} {s : CPU} (h : FiniteContext base s) (i : Image) :
    Crypto.Poly1305.RISCV64.loaded i.bytes (i.address base) (finiteView base s) := by
  obtain ⟨_, front⟩ := h.front
  have image := caller_image_view h.image
  have kept := (front.keeps_executable_image (image.loaded i) (image.placed i).executable).1
  intro j hit
  simpa only [view_mem, restricted_read8] using kept j hit

theorem FiniteContext.placed {base : Addr} {s : CPU} (h : FiniteContext base s) (i : Image) :
    ChunkCodePlacement i.bytes (i.address base) (finiteView base s).mem := by
  obtain ⟨_, front⟩ := h.front
  have place := (caller_image_view h.image).placed i
  have held := fun j limit => (finite_scope_protected h.memory _).mpr ((caller_code h.image i).held j limit)
  exact ⟨place.window, (restricted_exec held).trans (front.keeps_exec _ _ place.executable), place.packed⟩

theorem FiniteContext.literal_read {base : Addr} {s : CPU} (h : FiniteContext base s) (k : Literal)
    (p : Addr) (inside : (linkedLiteral base k).Contains p) :
    (finiteView base s).mem.canRead p 1 = true := by
  obtain ⟨_, front⟩ := h.front
  apply view_read_byte (sc := finiteScope base s)
  · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨k, inside⟩)))
  · exact front.keeps_read p 1 ((caller_image_view h.image).readLiteral k p inside)

theorem FiniteContext.literal_readonly {base : Addr} {s : CPU} (h : FiniteContext base s) (k : Literal)
    (i : Nat) (hi : i < (linkedLiteral base k).bytes) :
    let p := (finiteView base s).mem.perm ((linkedLiteral base k).base + BitVec.ofNat 64 i)
    (p.w && !p.x) = false := by
  let p := (linkedLiteral base k).base + BitVec.ofNat 64 i
  have literal := caller_region_contains_offset _ (h.image.validLiteral k) i hi
  apply Bool.eq_false_of_not_eq_true
  intro grant
  exact h.image.separated p (finite_scope_exclusive ((restricted_scope (finiteScope base s) (finiteReady base s).mem).write p grant))
    (Or.inr (Or.inr ⟨k, literal⟩))

theorem FiniteContext.words {base : Addr} {s : CPU} (h : FiniteContext base s) (k : Literal)
    (room : 48 ≤ (linkedLiteral base k).bytes) :
    readWords (finiteView base s).mem (linkedLiteral base k).base = imageLiteralWords k := by
  obtain ⟨_, front⟩ := h.front
  have kept := front.readonly_limbs (linkedLiteral base k).base
    (fun i hi => caller_literal_readonly h.image k i (by omega))
  rw [view_mem, Crypto.BlsG1Uncompress.ARM64.readWords_view]
  exact kept.trans ((caller_image_view h.image).words k)

theorem FiniteContext.inverse {base : Addr} {s : CPU} (h : FiniteContext base s) (k : Literal)
    (member : k ∈ [Literal.parserModulus, .multiplyModulus, .rootModulus, .signModulus, .signChildModulus])
    (room : 56 ≤ (linkedLiteral base k).bytes) :
    (finiteView base s).mem.read64 ((linkedLiteral base k).base + 48#64) =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse := by
  obtain ⟨_, front⟩ := h.front
  have kept := front.readonly_word ((linkedLiteral base k).base + 48#64) (by
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_literal_readonly h.image k (48 + j.val) (by have := j.isLt; omega))
  rw [view_mem, restricted_read64]
  exact kept.trans ((caller_image_view h.image).inverse k member)

theorem FiniteContext.stack_value {base : Addr} {s : CPU} (h : FiniteContext base s) :
    ((finiteView base s).reg 2#5).toNat = (s.reg 2#5).toNat - 320 :=
  (congrArg BitVec.toNat (view_register (finiteScope base s) (finiteReady base s) 2#5)).trans
    (finite_entry_stack_base (caller_memory_view base h.memory))

theorem FiniteContext.room {base : Addr} {s : CPU} (h : FiniteContext base s) :
    1216 ≤ ((finiteView base s).reg 2#5).toNat := by
  rw [h.stack_value]
  have := h.memory.room
  omega

theorem FiniteContext.upper {base : Addr} {s : CPU} (h : FiniteContext base s) :
    ((finiteView base s).reg 2#5).toNat + 320 ≤ 2^64 := by
  rw [h.stack_value]
  have := (s.reg 2#5).isLt
  omega

theorem FiniteContext.align {base : Addr} {s : CPU} (h : FiniteContext base s) :
    ((finiteView base s).reg 2#5).toNat % 16 = 0 := by
  rw [h.stack_value]
  have room := h.memory.room
  have align := h.memory.stackAlign
  omega

theorem FiniteContext.working_in_stack {base : Addr} {s : CPU} (h : FiniteContext base s) (below above : Nat)
    (down : below ≤ 1216) (up : above ≤ 320) (p : Addr)
    (inside : (Region.mk ((finiteView base s).reg 2#5 - BitVec.ofNat 64 below) (below + above)).Contains p) :
    (callerStack s).Contains p := by
  have room := h.room
  have low := Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub below (show below ≤ ((finiteView base s).reg 2#5).toNat by omega)
  rw [h.stack_value] at low
  simp only [Region.Contains, low, caller_stack_base h.memory] at inside ⊢
  change _ ∧ _ < (s.reg 2#5).toNat - 1536 + 1536
  have bound := h.memory.room
  omega

theorem FiniteContext.working_read {base : Addr} {s : CPU} (h : FiniteContext base s) (below above : Nat)
    (down : below ≤ 1216) (up : above ≤ 320) (p : Addr)
    (inside : (Region.mk ((finiteView base s).reg 2#5 - BitVec.ofNat 64 below) (below + above)).Contains p) :
    (finiteView base s).mem.canRead p 1 = true := by
  obtain ⟨_, front⟩ := h.front
  have stack := h.working_in_stack below above down up p inside
  exact view_read_byte (sc := finiteScope base s) ((finite_scope_protected h.memory p).mpr (Or.inr (Or.inl stack)))
    (front.keeps_read p 1 ((caller_memory_view base h.memory).readStack p stack))

theorem FiniteContext.working_write {base : Addr} {s : CPU} (h : FiniteContext base s) (below above : Nat)
    (down : below ≤ 1216) (up : above ≤ 208) (p : Addr)
    (inside : (Region.mk ((finiteView base s).reg 2#5 - BitVec.ofNat 64 below) (below + above)).Contains p) :
    (finiteView base s).mem.canWrite p 1 = true := by
  obtain ⟨_, front⟩ := h.front
  have stack := h.working_in_stack below above down (by omega) p inside
  have sp := (view_register (finiteScope base s) (finiteReady base s) 2#5).trans
    (finite_entry_state (proofView base s)).1
  have outside := finite_work_below_saved h.memory sp below above down up p inside
  exact view_write_byte (sc := finiteScope base s) (Or.inl ⟨stack, outside⟩)
    (front.keeps_write p 1 ((caller_memory_view base h.memory).writeStack p stack))

theorem FiniteContext.code_apart {base : Addr} {s : CPU} (h : FiniteContext base s)
    (i : Image) {p : Addr} (code : (i.area base).Contains p) (stack : (callerStack s).Contains p) : False :=
  h.image.separated p (.inl stack) (.inr (.inl ⟨i, code⟩))

theorem FiniteContext.literal_apart {base : Addr} {s : CPU} (h : FiniteContext base s)
    (k : Literal) {p : Addr} (literal : (linkedLiteral base k).Contains p) (stack : (callerStack s).Contains p) : False :=
  h.image.separated p (.inl stack) (.inr (.inr ⟨k, literal⟩))

theorem FiniteContext.return_align {base : Addr} {s : CPU} (h : FiniteContext base s) (offset : Nat)
    (aligned : offset % 2 = 0) : (base + BitVec.ofNat 64 offset).toNat % 2 = 0 := by
  have baseEven : base.toNat % 2 = 0 := h.image.aligned .wrapper
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem FiniteContext.modulus {base : Addr} {s : CPU} (h : FiniteContext base s) (k : Literal)
    (room : 48 ≤ (linkedLiteral base k).bytes)
    (words : imageLiteralWords k = Crypto.BlsFpNeg.modulusWords) :
    Crypto.BlsFpMul.RISCV64.readLimbs (finiteView base s).mem (linkedLiteral base k).base = Crypto.BlsFpNeg.modulusWords :=
  (h.words k room).trans words

open Crypto.BlsFpFromBytes.StandardRISCV64 in
theorem FiniteContext.parser {base : Addr} {s : CPU} (h : FiniteContext base s) :
    FiniteParserPlacement base (finiteView base s) := by
  have room := h.room
  have up := h.upper
  refine {
    room := by omega
    upper := by omega
    stackAlign := h.align
    workingRead := h.working_read 240 192 (by decide) (by decide)
    workingWrite := h.working_write 240 192 (by decide) (by decide)
    imageValid := ?_
    image := ?_
    executable := ?_
    codeAlign := h.image.aligned .parser
    multiplyAlign := ?_
    returnAlign := h.return_align 0x104 (by decide)
    radixAlign := h.image.alignedLiteral .parserRadix
    parserAlign := h.image.alignedLiteral .parserCompare
    constantAlign := h.image.alignedLiteral .parserModulus
    radixValid := h.image.validLiteral .parserRadix
    parserValid := h.image.validLiteral .parserCompare
    constantValid := h.image.validLiteral .parserModulus
    imageApart := ?_
    radixApart := ?_
    parserApart := ?_
    constantApart := ?_
    radixRead := h.literal_read .parserRadix
    parserRead := h.literal_read .parserCompare
    constantRead := h.literal_read .parserModulus
    radixReadonly := h.literal_readonly .parserRadix
    parserReadonly := h.literal_readonly .parserCompare
    constantReadonly := h.literal_readonly .parserModulus
    radix := ?_
    parser := h.modulus .parserCompare (by change 48 ≤ 48; decide) rfl
    constants := h.modulus .parserModulus (by change 48 ≤ 56; decide) rfl
    inverse := h.inverse .parserModulus List.mem_cons_self (by change 56 ≤ 56; decide)
  }
  · intro i
    cases i with
    | parser => exact (h.placed .parser).window.noWrap
    | multiply =>
      simp only [imageRegion, Crypto.BlsFpFromBytes.StandardRISCV64.Image.address, parser_multiply_target]
      exact (h.placed .multiply).window.noWrap
  · intro i
    cases i with
    | parser => exact h.loaded .parser
    | multiply =>
      simp only [Crypto.BlsFpFromBytes.StandardRISCV64.Image.address, parser_multiply_target]
      exact h.loaded .multiply
  · intro i
    cases i with
    | parser => exact (h.placed .parser).executable
    | multiply =>
      simp only [Crypto.BlsFpFromBytes.StandardRISCV64.Image.address, parser_multiply_target]
      exact (h.placed .multiply).executable
  · rw [parser_multiply_target]
    exact h.image.aligned .multiply
  · intro i p code stack
    have within := h.working_in_stack 240 192 (by decide) (by decide) p stack
    cases i with
    | parser => exact h.code_apart .parser code within
    | multiply =>
      apply h.code_apart .multiply _ within
      simpa only [imageRegion, Crypto.BlsFpFromBytes.StandardRISCV64.Image.address, parser_multiply_target] using code
  · intro p a b
    exact h.literal_apart .parserRadix a (h.working_in_stack 240 192 (by decide) (by decide) p b)
  · intro p a b
    exact h.literal_apart .parserCompare a (h.working_in_stack 240 192 (by decide) (by decide) p b)
  · intro p a b
    exact h.literal_apart .parserModulus a (h.working_in_stack 240 192 (by decide) (by decide) p b)
  · change (readWords (finiteView base s).mem (linkedLiteral base .parserRadix).base).value = _
    rw [h.words .parserRadix (by change 48 ≤ 48; decide)]
    decide +kernel

open Crypto.BlsFpMul.RISCV64.StandardCall in
theorem FiniteContext.square {base : Addr} {s : CPU} (h : FiniteContext base s) :
    SquareStandardResources base (finiteView base s) := by
  have room := h.room
  have upper := h.upper
  refine {
    room := by omega
    upper := by omega
    stackAlign := h.align
    workingRead := h.working_read 80 192 (by decide) (by decide)
    workingWrite := h.working_write 80 192 (by decide) (by decide)
    image := h.loaded .multiply
    codeValid := (h.placed .multiply).window.noWrap
    codeAlign := h.image.aligned .multiply
    executable := (h.placed .multiply).executable
    returnAlign := h.return_align 0x110 (by decide)
    constantsValid := h.image.validLiteral .multiplyModulus
    constantsAlign := h.image.alignedLiteral .multiplyModulus
    codeApart := ?_
    constantsApart := ?_
    constantsRead := h.literal_read .multiplyModulus
    constants := h.modulus .multiplyModulus (by change 48 ≤ 56; decide) rfl
    inverse := h.inverse .multiplyModulus (List.mem_cons_of_mem _ List.mem_cons_self) (by change 56 ≤ 56; decide)
    constantsReadonly := h.literal_readonly .multiplyModulus
  }
  · intro p hit work
    exact h.code_apart .multiply hit (h.working_in_stack 80 192 (by decide) (by decide) p work)
  · intro p hit work
    exact h.literal_apart .multiplyModulus hit (h.working_in_stack 80 192 (by decide) (by decide) p work)

open Crypto.BlsFpMul.RISCV64.StandardCall in
theorem FiniteContext.cube {base : Addr} {s : CPU} (h : FiniteContext base s) :
    CubeStandardResources base (finiteView base s) := by
  have a := h.square
  have poolEq : poolAddress (cubeStandardEntered base (finiteView base s)) =
      poolAddress (squareStandardEntered base (finiteView base s)) := by
    unfold poolAddress
    rw [(cube_standard_entered base _).1, (square_standard_entered base _).1, cube_multiply_target]
  have regionEq : constantRegion (cubeStandardEntered base (finiteView base s)) =
      constantRegion (squareStandardEntered base (finiteView base s)) :=
    congrArg (fun p => (⟨p, 56⟩ : Region)) poolEq
  refine {
    room := a.room
    upper := a.upper
    stackAlign := a.stackAlign
    workingRead := a.workingRead
    workingWrite := a.workingWrite
    image := a.image
    codeValid := a.codeValid
    codeAlign := a.codeAlign
    executable := a.executable
    returnAlign := h.return_align 0x11a (by decide)
    constantsValid := regionEq.symm ▸ a.constantsValid
    constantsAlign := regionEq.symm ▸ a.constantsAlign
    codeApart := a.codeApart
    constantsApart := regionEq.symm ▸ a.constantsApart
    constantsRead := regionEq.symm ▸ a.constantsRead
    constants := poolEq.symm ▸ a.constants
    inverse := poolEq.symm ▸ a.inverse
    constantsReadonly := regionEq.symm ▸ a.constantsReadonly
  }

theorem FiniteContext.addition {base : Addr} {s : CPU} (h : FiniteContext base s) :
    AddStandardResources base (finiteView base s) := by
  have a := h.cube
  have four : (readWords (finiteView base s).mem (linkedLiteral base .four).base).value =
      4 * 2 ^ 384 % Crypto.BlsFpNeg.modulus := by
    rw [h.words .four (by change 48 ≤ 48; decide)]
    decide +kernel
  refine ⟨a.room, a.upper, a.stackAlign, a.workingRead, a.workingWrite, h.loaded .add,
    h.image.aligned .add, (h.placed .add).executable,
    ⟨h.image.validLiteral .four, h.literal_read .four⟩, four, h.image.alignedLiteral .four,
    h.literal_readonly .four, ?_, ⟨h.image.validLiteral .addModulus, h.literal_read .addModulus⟩,
    h.image.alignedLiteral .addModulus, h.literal_readonly .addModulus,
    h.modulus .addModulus (by change 48 ≤ 48; decide) rfl⟩
  change (readWords (finiteView base s).mem (linkedLiteral base .four).base).value < _
  rw [four]
  decide +kernel

theorem FiniteContext.negate {base : Addr} {s : CPU} (h : FiniteContext base s) :
    NegStandardResources base (finiteView base s) := by
  have up := h.upper
  have left := finite_view_region (base := base) h.memory 48 48 (by decide)
  have within (off : Nat) (p : Addr) (fits : off + 48 ≤ 192)
      (hit : (Region.mk ((finiteView base s).reg 2#5 + BitVec.ofNat 64 off) 48).Contains p) :
      (Region.mk ((finiteView base s).reg 2#5 - BitVec.ofNat 64 0) (0 + 192)).Contains p := by
    have top := h.upper
    have addr : ((finiteView base s).reg 2#5 + BitVec.ofNat 64 off).toNat =
        ((finiteView base s).reg 2#5).toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
        Nat.mod_eq_of_lt (by omega)]
    simp only [Region.Contains, addr] at hit
    simp only [Region.Contains, BitVec.sub_zero, Nat.zero_add]
    omega
  refine ⟨by omega, h.align, ?_, ?_, ?_, ?_, h.loaded .negate, h.image.aligned .negate,
    (h.placed .negate).executable, ⟨h.image.validLiteral .negModulus, h.literal_read .negModulus⟩,
    h.image.alignedLiteral .negModulus, h.modulus .negModulus (by change 48 ≤ 48; decide) rfl,
    h.literal_readonly .negModulus, ?_⟩
  · intro p hit
    exact h.working_read 0 192 (by decide) (by decide) p (within 48 p (by decide) hit)
  · intro p hit
    exact h.working_write 0 192 (by decide) (by decide) p (within 144 p (by decide) hit)
  · intro p hit
    exact h.working_read 0 192 (by decide) (by decide) p (within 144 p (by decide) hit)
  · intro p hit
    exact h.working_write 0 192 (by decide) (by decide) p (within 48 p (by decide) hit)
  · intro p hit
    exact h.literal_apart .negModulus hit.2 (left.2 p hit.1)

open Crypto.BlsFpSignBit.RISCV64.StandardCall in
theorem FiniteContext.sign {base : Addr} {s : CPU} (h : FiniteContext base s) :
    SignStandardResources base (finiteView base s) := by
  have lo := h.room
  have hi := h.upper
  let codeMap (i : Crypto.BlsFpSignBit.RISCV64.StandardCall.Image) : Image :=
    match i with
    | .wrapper => .sign
    | .child .canonical => .canonical
    | .child .multiply => .multiply
  have address (i : Crypto.BlsFpSignBit.RISCV64.StandardCall.Image) :
      i.address (signStandardTarget base) = (codeMap i).address base := by
    cases i with
    | wrapper => rfl
    | child i =>
      cases i with
      | canonical => rfl
      | multiply => exact canonical_multiply_target base
  have bytes (i : Crypto.BlsFpSignBit.RISCV64.StandardCall.Image) : i.bytes = (codeMap i).bytes := by
    cases i with
    | wrapper => rfl
    | child i => cases i <;> rfl
  refine {
    room := by omega
    upper := by omega
    stackAlign := h.align
    workingRead := h.working_read 400 200 (by decide) (by decide)
    workingWrite := h.working_write 400 200 (by decide) (by decide)
    returnAlign := h.return_align 0x13c (by decide)
    image := fun i => by rw [address i, bytes i]; exact h.loaded (codeMap i)
    imageValid := fun i => by rw [imageRegion, address i, bytes i]; exact (h.placed (codeMap i)).window.noWrap
    executable := fun i => by rw [address i, bytes i]; exact (h.placed (codeMap i)).executable
    imageAlign := fun i => by rw [address i]; exact h.image.aligned (codeMap i)
    constantsAlign := h.image.alignedLiteral .signModulus
    childConstantsAlign := h.image.alignedLiteral .signChildModulus
    constantsValid := h.image.validLiteral .signModulus
    childConstantsValid := h.image.validLiteral .signChildModulus
    sharedApart := ?_
    readConstants := h.literal_read .signModulus
    readChildConstants := h.literal_read .signChildModulus
    constants := h.modulus .signModulus (by change 48 ≤ 56; decide) rfl
    inverse := h.inverse .signModulus (by simp) (by change 56 ≤ 56; decide)
    childConstants := h.modulus .signChildModulus (by change 48 ≤ 56; decide) rfl
    childInverse := h.inverse .signChildModulus (by simp) (by change 56 ≤ 56; decide)
    constantsReadonly := h.literal_readonly .signModulus
    childConstantsReadonly := h.literal_readonly .signChildModulus
  }
  intro p shared working
  have stack := h.working_in_stack 400 200 (by decide) (by decide) p working
  rcases shared with ⟨i, code⟩ | pool | child
  · apply h.code_apart (codeMap i) _ stack
    simpa only [imageRegion, address i, bytes i] using code
  · exact h.literal_apart .signModulus pool stack
  · exact h.literal_apart .signChildModulus child stack

theorem region_ram (r : Region) (valid : r.Valid) (ne : 0 < r.bytes)
    (held : ∀ p, r.Contains p → RAMWindow p 1) : RAMWindow r.base r.bytes := by
  have first := held _ (caller_region_contains_offset r valid 0 ne)
  simp only [BitVec.add_zero] at first
  have last := (held _ (caller_region_contains_offset r valid (r.bytes - 1) (by omega))).2
  have fits : r.base.toNat + r.bytes ≤ 2^64 := valid
  have bound : r.bytes - 1 < 2^64 := by omega
  have top : r.base.toNat + (r.bytes - 1) < 2^64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt top] at last
  exact ⟨first.1, by omega⟩

theorem linked_literal_positive (base : Addr) (k : Literal) : 0 < (linkedLiteral base k).bytes := by
  cases k <;> first | (change 0 < 48; decide) | (change 0 < 56; decide)

theorem FiniteContext.literal_window {base : Addr} {s : CPU} (h : FiniteContext base s)
    (ram : ∀ p, (scope base s).protected p → RAMWindow p 1) (k : Literal) :
    Crypto.BlsFpPow.RISCV64.Standard.Window (linkedLiteral base k) := by
  refine ⟨h.image.validLiteral k, h.image.alignedLiteral k,
    region_ram _ (h.image.validLiteral k) (linked_literal_positive base k) ?_⟩
  intro p hit
  exact ram p (.inl (.inr (.inr ⟨k, hit⟩)))

open Crypto.BlsFpSqrt.RISCV64.Standard in
theorem FiniteContext.sqrt {base : Addr} {s : CPU} (h : FiniteContext base s)
    (ram : ∀ p, (scope base s).protected p → RAMWindow p 1) :
    SqrtStandardResources base (finiteView base s) := by
  have upper := h.upper
  let codeMap : Crypto.BlsFpSqrt.RISCV64.Standard.Image → Image
    | .sqrt => .sqrt
    | .multiply => .multiply
  have address (i : Crypto.BlsFpSqrt.RISCV64.Standard.Image) :
      i.address (sqrtStandardTarget base) = (codeMap i).address base := by
    cases i with
    | sqrt => rfl
    | multiply => exact sqrt_multiply_target base
  have bytes (i : Crypto.BlsFpSqrt.RISCV64.Standard.Image) : i.bytes = (codeMap i).bytes := by
    cases i <;> rfl
  have regs := sqrt_standard_entered base (finiteView base s)
  have localWindow (off : Nat) (bound : off + 48 ≤ 320) :
      RAMWindow ((finiteView base s).reg 2#5 + BitVec.ofNat 64 off) 48 := by
    have geom := finite_view_region (base := base) h.memory off 48 bound
    exact region_ram _ geom.1 (by change 0 < 48; decide)
      (fun p hit => ram p (.inr (.inl (geom.2 p hit))))
  refine {
    room := h.room
    upper := by omega
    stackAlign := h.align
    workingRead := h.working_read 1216 192 (by decide) (by decide)
    workingWrite := h.working_write 1216 192 (by decide) (by decide)
    stackRAM := ?_
    inputRAM := ?_
    outputRAM := ?_
    codeAligned := h.image.aligned .sqrt
    returnAligned := h.return_align 0x132 (by decide)
    image := fun i => by rw [address i, bytes i]; exact h.loaded (codeMap i)
    imagePlacement := fun i => by rw [address i, bytes i]; exact h.placed (codeMap i)
    powerImage := h.loaded .pow
    powerPlacement := h.placed .pow
    literal := h.literal_window ram .rootExponent
    pool := h.literal_window ram .rootModulus
    one := h.literal_window ram .rootOne
    sharedApart := ?_
    exponentRead := h.literal_read .rootExponent
    oneRead := h.literal_read .rootOne
    poolRead := h.literal_read .rootModulus
    exponentMatch := ?_
    oneMatch := ?_
    poolMatch := h.modulus .rootModulus (by change 48 ≤ 56; decide) rfl
    inverseMatch := h.inverse .rootModulus (by simp) (by change 56 ≤ 56; decide)
    exponentReadonly := h.literal_readonly .rootExponent
    oneReadonly := h.literal_readonly .rootOne
    poolReadonly := h.literal_readonly .rootModulus
  }
  · change RAMWindow ((sqrtStandardEntered base (finiteView base s)).reg 2#5 - 1216#64) 1216
    rw [regs.2.2.1]
    have full : RAMWindow (callerStack s).base 1536 :=
      region_ram (callerStack s) (caller_stack_valid h.memory) (by change 0 < 1536; decide)
        (fun p hit => ram p (.inr (.inl hit)))
    have ptr : (finiteView base s).reg 2#5 - 1216#64 = (callerStack s).base := by
      rw [view_register, (finite_entry_state (proofView base s)).1]
      change s.reg 2#5 - 320#64 - 1216#64 = s.reg 2#5 - 1536#64
      bv_omega
    rw [ptr]
    exact full.prefix (by decide)
  · change RAMWindow ((sqrtStandardEntered base (finiteView base s)).reg 10#5) 48
    rw [regs.2.2.2.1]
    exact localWindow 144 (by decide)
  · change RAMWindow ((sqrtStandardEntered base (finiteView base s)).reg 11#5) 48
    rw [regs.2.2.2.2.1]
    exact localWindow 48 (by decide)
  · intro p shared working
    have stack := h.working_in_stack 1216 192 (by decide) (by decide) p working
    rcases shared with ⟨i, hit⟩ | hit | hit | hit | hit
    · apply h.code_apart (codeMap i) _ stack
      simpa only [imageArea, address i, bytes i] using hit
    · exact h.code_apart .pow hit stack
    · exact h.literal_apart .rootExponent hit stack
    · exact h.literal_apart .rootModulus hit stack
    · exact h.literal_apart .rootOne hit stack
  · change (readWords (finiteView base s).mem (linkedLiteral base .rootExponent).base).value = _
    rw [h.words .rootExponent (by change 48 ≤ 48; decide)]
    decide +kernel
  · change (readWords (finiteView base s).mem (linkedLiteral base .rootOne).base).value = _
    rw [h.words .rootOne (by change 48 ≤ 48; decide)]
    decide +kernel

end Crypto.BlsG1Uncompress.RISCV64
