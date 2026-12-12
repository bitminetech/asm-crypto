import Proofs.BlsKeyValidatePoint.RISCVParserMemory

set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr BorrowAgreement)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside words_agree)
open Crypto.ARM64.Imported (CellsOnRange canRead_cells_eq canWrite_cells_eq
  canExec_cells_eq readSized_cells_eq read8_of_cell caller_region_contains_offset)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.Poly1305.RISCV64 (savedBase)

abbrev ParserImage := BlsG1Uncompress.RISCV64.Image
abbrev ParserLiteral := BlsG1Uncompress.ARM64.Literal

def parserStatic (base : Addr) (p : Addr) : Prop :=
  (∃ i : ParserImage, (i.area (parserBase base)).Contains p) ∨
    ∃ k : ParserLiteral, (BlsG1Uncompress.RISCV64.linkedLiteral (parserBase base) k).Contains p

theorem saved_address (s : CPU) : (savedSlot s).base = savedBase s := by
  unfold savedSlot savedBase slice fullStack
  dsimp only
  bv_omega

theorem saved_valid {s : CPU} (h : CallerMemory s) : (savedSlot s).Valid :=
  slice_valid _ 2656 104 (full_stack_valid h) (by change 2656 + 104 ≤ 2768; decide) (by decide)

theorem saved_inside {s : CPU} (h : CallerMemory s) {p : Addr} (hit : (savedSlot s).Contains p) :
    (fullStack s).Contains p :=
  slice_inside _ 2656 104 (full_stack_valid h) (by change 2656 + 104 ≤ 2768; decide) (by decide) p hit

theorem capture_outside {base : Addr} {s t : CPU} (h : CallerMemory s)
    (launch : ParserEntered base s t) (p : Addr) (outside : ¬(savedSlot s).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  rw [launch.memory]
  apply writeWords_outside
  have valid := saved_valid h
  by_contra! close
  have hit := caller_region_contains_offset (savedSlot s) valid (p - savedBase s).toNat
    (show (p - savedBase s).toNat < (savedSlot s).bytes from close)
  rw [saved_address, Crypto.ARM64.Imported.address_reconstruct] at hit
  exact outside hit

theorem granted_one {s t : CPU} {p : Addr} (cell : s.mem.cells p = t.mem.cells p) :
    s.mem.canRead p 1 = t.mem.canRead p 1 ∧ s.mem.canWrite p 1 = t.mem.canWrite p 1 := by
  have window : CellsOnRange s.mem t.mem p 1 := by
    intro i hi
    have zero : i = 0 := by omega
    simpa [zero] using cell
  exact ⟨canRead_cells_eq _ _ _ _ window, canWrite_cells_eq _ _ _ _ window⟩

theorem parser_launch_memory {base : Addr} {s t u : CPU} {P : Addr → Prop}
    (h : CallerMemory s) (launch : ParserEntered base s t) (actual : BorrowAgreement P t u)
    (held : ∀ p, (callerInput s).Contains p ∨ (fullStack s).Contains p → P p) :
    BlsG1Uncompress.RISCV64.CallerMemory u ∧ BlsG1Uncompress.RISCV64.OutputWritable u := by
  apply parser_memory h launch
  · funext r
    simp only [Crypto.RISCV64.CPU.reg, actual.registers]
  · intro p hit read
    have compare := (granted_one (actual.memory p (held p hit))).1
    rw [← compare, launch.memory]
    exact writeWords_canRead _ _ _ _ _ _ read
  · intro p hit
    have compare := (granted_one (actual.memory p (held p (.inr hit)))).2
    rw [← compare, launch.memory, writeWords_canWrite]

theorem parser_bytes_after_launch {base : Addr} {s t u : CPU} {P : Addr → Prop}
    (h : CallerMemory s) (launch : ParserEntered base s t) (actual : BorrowAgreement P t u)
    (held : ∀ p, (callerInput s).Contains p → P p) :
    BlsG1Uncompress.RISCV64.callerBytes u = BlsG1Uncompress.RISCV64.callerBytes s := by
  apply Vector.ext
  intro i hi
  have reg : u.reg 10#5 = s.reg 10#5 := by
    rw [← launch.input]
    simp only [Crypto.RISCV64.CPU.reg, actual.registers]
  let p := s.reg 10#5 + BitVec.ofNat 64 i
  have hit : (callerInput s).Contains p := caller_region_contains_offset _ h.inputValid i hi
  have keep := capture_outside h launch p (fun saved => h.stackInput p ⟨saved_inside h saved, hit⟩)
  simp only [BlsG1Uncompress.RISCV64.callerBytes, BlsG1Uncompress.ARM64.readMemoryBytes,
    Vector.getElem_ofFn, reg]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ ((actual.memory p (held p hit)).symm.trans keep))

theorem literal_word_fits (base : Addr) (k : ParserLiteral) :
    48 ≤ (BlsG1Uncompress.RISCV64.linkedLiteral base k).bytes := by
  cases k <;> first | exact (show 48 ≤ 48 by decide) | exact (show 48 ≤ 56 by decide)

theorem literal_inverse_fits (base : Addr) (k : ParserLiteral)
    (member : k ∈ [BlsG1Uncompress.ARM64.Literal.parserModulus, .multiplyModulus, .rootModulus, .signModulus, .signChildModulus]) :
    56 ≤ (BlsG1Uncompress.RISCV64.linkedLiteral base k).bytes := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> exact (show 56 ≤ 56 by decide)

structure ParserStaticImage (base : Addr) (s : CPU) : Prop where
  loaded : ∀ i : ParserImage, Crypto.Poly1305.RISCV64.loaded i.bytes (i.address (parserBase base)) s
  placed : ∀ i : ParserImage, ChunkCodePlacement i.bytes (i.address (parserBase base)) s.mem
  aligned : ∀ i : ParserImage, (i.address (parserBase base)).toNat % 2 = 0
  validLiteral : ∀ k : ParserLiteral, (BlsG1Uncompress.RISCV64.linkedLiteral (parserBase base) k).Valid
  alignedLiteral : ∀ k : ParserLiteral, (BlsG1Uncompress.RISCV64.linkedLiteral (parserBase base) k).base.toNat % 8 = 0
  readLiteral : ∀ k p, (BlsG1Uncompress.RISCV64.linkedLiteral (parserBase base) k).Contains p →
    s.mem.canRead p 1 = true
  words : ∀ k, BlsFpNeg.ARM64.readWords s.mem (BlsG1Uncompress.RISCV64.linkedLiteral (parserBase base) k).base =
    BlsG1Uncompress.ARM64.imageLiteralWords k
  inverse : ∀ k ∈ [BlsG1Uncompress.ARM64.Literal.parserModulus, .multiplyModulus, .rootModulus, .signModulus, .signChildModulus],
    s.mem.read64 ((BlsG1Uncompress.RISCV64.linkedLiteral (parserBase base) k).base + 48#64) =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem parser_launch_image {base : Addr} {s u : CPU}
    (image : ParserStaticImage base s)
    (cells : ∀ p, parserStatic base p → u.mem.cells p = s.mem.cells p)
    (separated : ∀ p, (BlsG1Uncompress.RISCV64.scope (parserBase base) u).exclusive p →
      (BlsG1Uncompress.RISCV64.scope (parserBase base) u).shared p → False) :
    BlsG1Uncompress.RISCV64.CallerImage (parserBase base) u := by
  have codeCells (i : ParserImage) : CellsOnRange u.mem s.mem (i.address (parserBase base))
      (Crypto.Keccak256.byteLength i.bytes + 2) := by
    intro j hj
    exact cells _ (.inl ⟨i, caller_region_contains_offset (i.area (parserBase base)) (image.placed i).window.noWrap j hj⟩)
  refine ⟨?_, ?_, image.aligned, image.validLiteral, image.alignedLiteral, ?_, ?_, ?_, separated⟩
  · intro i j hj
    have byte := read8_of_cell _ (codeCells i j (by omega))
    exact (congrArg UInt8.ofBitVec byte).trans (image.loaded i j hj)
  · intro i
    have place := image.placed i
    exact ⟨place.window, (canExec_cells_eq _ _ _ _ (codeCells i)).trans place.executable, place.packed⟩
  · intro k p hp
    exact ((granted_one (cells p (.inr ⟨k,hp⟩))).1).trans (image.readLiteral k p hp)
  · intro k
    let r := BlsG1Uncompress.RISCV64.linkedLiteral (parserBase base) k
    have v : (⟨r.base, 48⟩ : Region).Valid := by
      have a : r.base.toNat + r.bytes ≤ 2^64 := image.validLiteral k
      have b : 48 ≤ r.bytes := literal_word_fits _ k
      change r.base.toNat + 48 ≤ 2^64
      omega
    apply Eq.trans (words_agree u.mem s.mem v ?_) (image.words k)
    intro p hit
    apply cells p (.inr ⟨k, ?_⟩)
    have b : 48 ≤ r.bytes := literal_word_fits _ k
    change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + 48 at hit
    change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.bytes
    omega
  · intro k member
    let r := BlsG1Uncompress.RISCV64.linkedLiteral (parserBase base) k
    have cmp : CellsOnRange u.mem s.mem (r.base + 48#64) 8 := by
      intro i hi
      have b : 56 ≤ r.bytes := literal_inverse_fits _ k member
      have address : r.base + 48#64 + BitVec.ofNat 64 i = r.base + BitVec.ofNat 64 (48 + i) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [address]
      exact cells _ (.inr ⟨k, caller_region_contains_offset r (image.validLiteral k) _ (by omega)⟩)
    exact (readSized_cells_eq _ _ _ .X64 true cmp).trans (image.inverse k member)

end Crypto.BlsKeyValidatePoint.RISCV64
