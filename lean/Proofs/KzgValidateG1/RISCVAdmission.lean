import Proofs.KzgValidateG1.RISCVGeometry
import Proofs.BlsKeyValidate.RISCVAdmission

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine RAMWindow ChunkCodePlacement)
open Crypto.BlsKeyValidatePoint.RISCV64 (ParserStaticImage SubgroupStaticImage CallerMemory
  callerInput callerOutput parserStatic subgroupStatic subgroup_static_independent code_across_cells)
open Crypto.BlsKeyValidate.RISCV64 (parser_static subgroup_static)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (CodeLoaded byteLength)
open Crypto.KzgValidateG1.Image (riscvInstructions riscvFetchSuffix)

def fullStack (s : CPU) : Region := ⟨s.reg 2#5 - 2880#64, 2880⟩
def output (s : CPU) : Region := callerOutput s
def wrapperArea (base : Addr) : Region := ⟨base, byteLength riscvInstructions + 2⟩
def saved (s : CPU) : Region := slice (fullStack s) 2768 104
def pointPlacement (s : CPU) : CPU := s.put 2#5 (s.reg 2#5 - 112#64)

def literalArea (base : Addr) : Region := ⟨oneBase base, 48⟩

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := ((wrapperArea base).Contains p ∨ (literalArea base).Contains p) ∨
    (BlsKeyValidatePoint.RISCV64.wrapperArea (pointBase base)).Contains p ∨
    parserStatic (pointBase base) p ∨ subgroupStatic (pointBase base) s p ∨ (callerInput s).Contains p
  exclusive p := (fullStack s).Contains p ∨ (output s).Contains p

structure Resources (base : Addr) (s : CPU) : Prop where
  room : 2880 ≤ (s.reg 2#5).toNat
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  inputAlign : (callerInput s).base.toNat % 8 = 0
  outputAlign : (output s).base.toNat % 8 = 0
  inputValid : (callerInput s).Valid
  outputValid : (output s).Valid
  stackOutput : (fullStack s).Disjoint (output s)
  literalValid : (literalArea base).Valid
  literal : (readWords s.mem (oneBase base)).bytes = nativeOne
  readLiteral : ∀ p, (literalArea base).Contains p → s.mem.canRead p 1 = true
  readInput : ∀ p, (callerInput s).Contains p → s.mem.canRead p 1 = true
  readStack : ∀ p, (fullStack s).Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (fullStack s).Contains p → s.mem.canWrite p 1 = true
  writeOutput : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  wrapper : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base riscvInstructions
  wrapperSuffix : ∀ j (inside : j < riscvFetchSuffix.size),
    UInt8.ofBitVec (s.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + j))) = riscvFetchSuffix[j]
  placement : ChunkCodePlacement riscvInstructions base s.mem
  aligned : base.toNat % 8 = 0
  point : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) (pointBase base) BlsKeyValidatePoint.Image.riscvInstructions
  pointSuffix : ∀ j (inside : j < BlsKeyValidatePoint.Image.riscvFetchSuffix.size),
    UInt8.ofBitVec (s.mem.read8 (pointBase base + BitVec.ofNat 64
      (byteLength BlsKeyValidatePoint.Image.riscvInstructions + j))) = BlsKeyValidatePoint.Image.riscvFetchSuffix[j]
  pointPlace : ChunkCodePlacement BlsKeyValidatePoint.Image.riscvInstructions (pointBase base) s.mem
  parser : ParserStaticImage (pointBase base) s
  subgroup : SubgroupStaticImage (pointBase base) (pointPlacement s)
  separated : ∀ p, (scopeAt base s).exclusive p → (scopeAt base s).shared p → False
  ram : ∀ p, (scopeAt base s).protected p → RAMWindow p 1
  link : (s.reg 1#5).toNat % 2 = 0

theorem stack_valid {base : Addr} {s : CPU} (r : Resources base s) : (fullStack s).Valid := by
  unfold fullStack Region.Valid
  rw [BlsFpFromBytes.StandardRISCV64.stack_sub _ r.room]
  change (s.reg 2#5).toNat - 2880 + 2880 ≤ 2^64
  have := (s.reg 2#5).isLt
  omega

theorem saved_base (s : CPU) : (saved s).base = savedBase s := by
  unfold saved fullStack slice savedBase
  dsimp only
  bv_omega

theorem saved_valid {base : Addr} {s : CPU} (r : Resources base s) : (saved s).Valid :=
  slice_valid _ 2768 104 (stack_valid r) (by decide : 2768 + 104 ≤ 2880) (by decide)

theorem saved_inside {base : Addr} {s : CPU} (r : Resources base s) {p : Addr} (h : (saved s).Contains p) :
    (fullStack s).Contains p :=
  slice_inside _ 2768 104 (stack_valid r) (by decide : 2768 + 104 ≤ 2880) (by decide) p h

structure Arrival (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = pointBase base
  link : t.reg 1#5 = base + 236#64
  stack : t.reg 2#5 = s.reg 2#5 - 112#64
  input : t.reg 10#5 = s.reg 10#5
  target : t.reg 11#5 = s.reg 11#5
  destination : t.reg 18#5 = s.reg 11#5

theorem child_regions {base : Addr} {s t : CPU} (entered : Arrival base s t) :
    BlsKeyValidatePoint.RISCV64.fullStack t = slice (fullStack s) 0 2768 ∧
    callerInput t = callerInput s ∧ callerOutput t = output s := by
  refine ⟨?_, by simp only [callerInput, entered.input], ?_⟩
  · simp only [BlsKeyValidatePoint.RISCV64.fullStack, fullStack, slice, entered.stack]
    congr 1
    bv_omega
  · exact congrArg (fun a => Region.mk a 144) entered.target

theorem child_exclusive {base : Addr} {s t : CPU} (r : Resources base s) (entered : Arrival base s t)
    (p : Addr) (hit : (BlsKeyValidatePoint.RISCV64.scopeAt (pointBase base) t).exclusive p) :
    (scopeAt base s).exclusive p := by
  obtain ⟨stack, _, out⟩ := child_regions entered
  rcases hit with stk | dst
  · exact .inl (slice_inside _ 0 2768 (stack_valid r) (by decide : 0 + 2768 ≤ 2880)
      (by decide) p (stack ▸ stk))
  · exact .inr (out ▸ dst)

theorem child_shared {base : Addr} {s t : CPU} (entered : Arrival base s t)
    (p : Addr) (hit : (BlsKeyValidatePoint.RISCV64.scopeAt (pointBase base) t).shared p) :
    (scopeAt base s).shared p := by
  rcases hit with wrapper | parser | group | input
  · exact .inr (.inl wrapper)
  · exact .inr (.inr (.inl parser))
  · exact .inr (.inr (.inr (.inl ((subgroup_static_independent (pointBase base) t s p).mp group))))
  · exact .inr (.inr (.inr (.inr ((child_regions entered).2.1 ▸ input))))

theorem child_protected {base : Addr} {s t : CPU} (r : Resources base s) (entry : Arrival base s t)
    (p : Addr) (hit : (BlsKeyValidatePoint.RISCV64.scopeAt (pointBase base) t).protected p) :
    (scopeAt base s).protected p :=
  hit.elim (fun h => .inl (child_shared entry p h)) (fun h => .inr (child_exclusive r entry p h))

theorem child_input {base : Addr} {s t : CPU} (r : Resources base s) (entry : Arrival base s t)
    (keep : ∀ p, (scopeAt base s).shared p → t.mem.cells p = s.mem.cells p) :
    callerBytes t = callerBytes s := by
  apply Vector.ext
  intro j bound
  have held := caller_region_contains_offset (callerInput s) r.inputValid j bound
  have byte := read8_of_cell _ (keep _ (.inr (.inr (.inr (.inr held)))))
  simp only [callerBytes, Crypto.BlsG1Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn, entry.input]
  exact congrArg UInt8.ofBitVec byte

theorem admit {base : Addr} {s t : CPU}
    (r : Resources base s) (entry : Arrival base s t)
    (all : ∀ p, (scopeAt base s).shared p → t.mem.cells p = s.mem.cells p)
    (grants : ∀ p, (scopeAt base s).protected p →
      t.mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → t.mem.canRead p 1 = true)) :
    BlsKeyValidatePoint.RISCV64.Resources (pointBase base) t := by
  obtain ⟨stack, input, dst⟩ := child_regions entry
  have stk p (h : (BlsKeyValidatePoint.RISCV64.fullStack t).Contains p) : (fullStack s).Contains p :=
    slice_inside _ 0 2768 (stack_valid r) (by decide : 0 + 2768 ≤ 2880)
      (by decide) p (stack ▸ h)
  have out p (h : (callerOutput t).Contains p) : (output s).Contains p := dst ▸ h
  have nsp : (t.reg 2#5).toNat = (s.reg 2#5).toNat - 112 := by
    rw [entry.stack]
    exact BlsFpFromBytes.StandardRISCV64.stack_sub _ (by have := r.room; omega)
  have room := r.room
  have align := r.stackAlign
  have pointCells j (inside : j < byteLength BlsKeyValidatePoint.Image.riscvInstructions + 2) :
      t.mem.cells (pointBase base + BitVec.ofNat 64 j) = s.mem.cells (pointBase base + BitVec.ofNat 64 j) :=
    all _ (.inr (.inl (caller_region_contains_offset
      (BlsKeyValidatePoint.RISCV64.wrapperArea (pointBase base)) r.pointPlace.window.noWrap j inside)))
  let fixed : MemorySchedule (fun _ => True) := ⟨fun _ c => c.mem, fun _ _ _ _ => rfl⟩
  have image := code_across_cells (env := fixed) r.point r.pointPlace (fun _ _ => trivial) pointCells
  have geom : t.reg 2#5 = (pointPlacement s).reg 2#5 := by
    rw [entry.stack]
    simp [pointPlacement, Crypto.RISCV64.reg_put]
  have mem : CallerMemory t := by
    refine ⟨by omega, by omega, ?_, ?_, input.symm ▸ r.inputValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [entry.input]
      exact r.inputAlign
    · rw [entry.target]
      exact r.outputAlign
    · rw [dst]
      exact r.outputValid
    · intro p h
      exact r.separated p (.inl (stk p h.1)) (.inr (.inr (.inr (.inr (input ▸ h.2)))))
    · intro p h
      exact r.stackOutput p ⟨stk p h.1, out p h.2⟩
    · intro p h
      exact r.separated p (.inr (out p h.1)) (.inr (.inr (.inr (.inr (input ▸ h.2)))))
    · intro p h
      have hit : (scopeAt base s).shared p := .inr (.inr (.inr (.inr (input ▸ h))))
      exact (grants p (.inl hit)).2 (r.readInput p (input ▸ h))
    · intro p h
      exact (grants p (.inr (.inl (stk p h)))).2 (r.readStack p (stk p h))
    · intro p h
      exact (grants p (.inr (.inl (stk p h)))).1.trans (r.writeStack p (stk p h))
    · intro p h
      exact (grants p (.inr (.inr (out p h)))).1.trans (r.writeOutput p (out p h))
  refine ⟨mem, image.image, ?_, image.place, ?_,
    parser_static r.parser (fun p h => all p (.inr (.inr (.inl h)))),
    subgroup_static r.subgroup geom (fun p h =>
      all p (.inr (.inr (.inr (.inl ((subgroup_static_independent _ _ _ p).mp h)))))),
    fun p e sh => r.separated p (child_exclusive r entry p e) (child_shared entry p sh),
    fun p h => r.ram p (child_protected r entry p h), ?_⟩
  · intro j h
    have bound : j < 2 := h
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (pointCells _ (by omega)))).trans (r.pointSuffix j h)
  · have := r.aligned
    change (base + BitVec.ofInt 64 (-14400)).toNat % 8 = 0
    bv_omega
  · rw [entry.link]
    have := r.aligned
    bv_omega


#print axioms admit

end Crypto.KzgValidateG1.RISCV64
