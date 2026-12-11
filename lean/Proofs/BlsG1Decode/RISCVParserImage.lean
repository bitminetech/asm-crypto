import Proofs.BlsG1Decode.RISCVParserMemory

set_option maxRecDepth 22000

namespace Crypto.BlsG1Decode.RISCV64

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

end Crypto.BlsG1Decode.RISCV64
