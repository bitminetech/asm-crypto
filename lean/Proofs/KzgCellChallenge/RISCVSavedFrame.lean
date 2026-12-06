import Proofs.KzgCellChallenge.RISCVPreparedWords

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

theorem seeded_outside_work {image : Image} {base : Addr} (c : Invocation image base) (p : Addr)
    (away : ¬(c.args.work (c.cpu.reg 12#5)).Contains p) :
    (seeded c.cpu).mem.cells p = (framed c.cpu).mem.cells p := by
  let work := c.args.work (c.cpu.reg 12#5)
  have wm : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by simp [work, exclusive]
  have valid := c.geometry.valid _ (List.mem_append_right _ wm)
  have extent : 72 ≤ work.bytes := by change _ ≤ workExtent _ _; unfold workExtent inputExtent; omega
  have far (off width : Nat) (fits : off + width ≤ 72) :
      width ≤ (p - (work.base + BitVec.ofNat 64 off)).toNat := by
    have inside : off + width ≤ work.bytes := by omega
    exact caller_outside_delta _ (regionSlice_valid _ _ _ valid inside) p
      (fun hit => away (regionSlice_inside _ _ _ valid inside p hit))
  have small (s : CPU) : (execute seedCode s).mem = s.mem := by rw [seed_effect]; rfl
  have z : (seeded c.cpu).mem = (doneDomain c.cpu).mem := small _
  have len (s : CPU) : (execute lengths s).mem = s.mem := by rw [lengths_effect]; rfl
  have arg (s : CPU) : (execute arguments s).mem = s.mem := by rw [arguments_effect]; rfl
  have preserved : (sized c.cpu).mem = (framed c.cpu).mem := (len _).trans (arg _)
  rw [z, done_prefix_words, writeWords_outside _ _ _ _ _ (far 24 48 (by decide)), metadata_memory c]
  have off : 8 ≤ (p - (c.cpu.reg 12#5 + 8#64)).toNat := far 8 8 (by decide)
  have size : 8 ≤ (p - (c.cpu.reg 12#5 + 16#64)).toNat := far 16 8 (by decide)
  rw [write64_cells_outside _ _ _ _ off]
  have first : 8 ≤ (p - c.cpu.reg 12#5).toNat := by
    have h : 8 ≤ (p - (c.cpu.reg 12#5 + 0#64)).toNat := far 0 8 (by decide)
    simpa only [BitVec.add_zero] using h
  rw [write64_cells_outside _ _ _ _ first, write64_cells_outside _ _ _ _ size, preserved]

end Crypto.Kzg.CellChallenge.RISCV64
