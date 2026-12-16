import Proofs.KzgComputeCells.Storage
import Proofs.KzgComputeCells.X86Launch
import Proofs.KzgComputeCells.X86Semantic
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.Fft (Canonical)
open Crypto.Kzg.ExtendedCells (readCells)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)

variable {profile : Profile} {base : Val} {s u v w z : Cpu} {size : Nat}
    {c : Invocation profile base s size}

theorem Intact.blob (h : Intact c u) (args : ParseArgs base s u size) :
    inputBlob u = inputBlob s := by
  have ptr : u.regs.get .rdi = s.regs.get .rdi := args.input
  unfold inputBlob Crypto.Kzg.BlobToPoly.X86_64.inputVector
  rw [ptr]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have same := h.shared _ (.inl (caller_region_contains_offset _ c.mapping.input i hi))
  exact congrArg UInt8.ofBitVec same

theorem Preserved.polynomial (h : Preserved c u v) (fit : required ≤ size) :
    let r := (buffers s size).poly
    words r (Crypto.X86_64.byteView v.mem) 0 4096 = words r (Crypto.X86_64.byteView u.mem) 0 4096 ∧
      (Canonical r (Crypto.X86_64.byteView u.mem) 4096 → Canonical r (Crypto.X86_64.byteView v.mem) 4096) :=
  move_poly (c.parent fit).ready (fun p hit => same_cell_of_read (h.scratch p hit))

theorem Preserved.cells (h : Preserved c u v) :
    readCells (buffers s size).output (Crypto.X86_64.byteView v.mem) = readCells (buffers s size).output (Crypto.X86_64.byteView u.mem) :=
  move_output c.mapping.output (fun p hit => same_cell_of_read (h.output p hit))

theorem ParseArgs.data (args : ParseArgs base s u size) :
    BlobToPoly.valuesArea (u.regs.get .rdx) 4096 = (buffers s size).poly := by
  rw [args.poly]
  rfl

theorem parsed_data {h : AtCall c u} {args : ParseArgs base s u size}
    (run : Crypto.Kzg.BlobToPoly.X86_64.Result (parser h args) v)
    (ok : v.regs.get .rax = 0) (kept : Preserved c v w) (next : CoeffArgs base s w size) :
    Canonical (Crypto.Kzg.EvalToCoeff.X86_64.poly w) (Crypto.X86_64.byteView w.mem) 4096 := by
  rw [next.poly_area]
  apply (kept.polynomial h.fit).2
  rw [← args.data]
  exact (read_polynomial (c := parser h args) rfl run ok).1

theorem transformed_data (h : AtCall c u) (args : CoeffArgs base s u size)
    (run : Crypto.Kzg.EvalToCoeff.X86_64.Result profile.coeff (coeffBase base) u v)
    (kept : Preserved c v w) (next : ExtendArgs base s w size) :
    Canonical (Crypto.Kzg.ExtendedCells.X86_64.coeff w) (Crypto.X86_64.byteView w.mem) 4096 := by
  rw [next.coeff_area]
  apply (kept.polynomial h.fit).2
  rw [← args.poly_area]
  exact extend_input run

theorem assembly_value {i j : Cpu} {h : AtCall c u} {args : ParseArgs base s u size}
    (initial : Intact c u) (parse : Crypto.Kzg.BlobToPoly.X86_64.Result (parser h args) v)
    (ok : v.regs.get .rax = 0) (kept : Preserved c v w) (next : CoeffArgs base s w size)
    (transform : Crypto.Kzg.EvalToCoeff.X86_64.Result profile.coeff (coeffBase base) w z)
    (middle : Preserved c z i) (last : ExtendArgs base s i size)
    (encode : Crypto.Kzg.ExtendedCells.X86_64.Result profile.extend (extendBase base) i j) :
    reference size (inputBlob s) =
      (j.regs.get .rax, some (readCells (buffers s size).output (Crypto.X86_64.byteView j.mem))) := by
  rw [← initial.blob args,← last.output_area]
  refine compose (c := parser h args) h.fit rfl parse ok transform encode ?_ ?_
  · change words (Crypto.Kzg.EvalToCoeff.X86_64.poly w) (Crypto.X86_64.byteView w.mem) 0 4096 =
      words (BlobToPoly.valuesArea (u.regs.get .rdx) 4096) (Crypto.X86_64.byteView v.mem) 0 4096
    rw [next.poly_area,args.data]
    exact (kept.polynomial h.fit).1
  · rw [last.coeff_area,next.poly_area]
    exact (middle.polynomial h.fit).1

#print axioms assembly_value

end Crypto.Kzg.ComputeCells.X86_64
