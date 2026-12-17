import Proofs.KzgComputeCellsAndKzgProofs.Storage
import Proofs.KzgComputeCellsAndKzgProofs.X86Launch
import Proofs.KzgComputeCells.X86Semantic
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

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
    {c : Invocation rom profile base s size}

open Crypto.Kzg.ComputeCells.X86_64 (read_polynomial extend_input)
open EthLib.Cryptography.Kzg (Blob TrustedSetup)

def blob (s : Cpu) : Blob :=
  Crypto.Kzg.BlobToPoly.X86_64.inputVector (n := 4096) s.mem (s.regs.get .rsi)

theorem Intact.blob (h : Intact c u) (args : ParseArgs base s u size) :
    Crypto.Kzg.ComputeCells.X86_64.inputBlob u = blob s := by
  have ptr : u.regs.get .rdi = s.regs.get .rsi := args.input
  unfold Crypto.Kzg.ComputeCells.X86_64.inputBlob Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64.blob Crypto.Kzg.BlobToPoly.X86_64.inputVector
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
  Fk20.move_output (b := (buffers s size).fk) c.mapping.output
    (fun p hit => same_cell_of_read (h.output p (.inl hit)))

theorem Preserved.proofs (h : Preserved c u v) (fit : required ≤ size) :
    Fk20.readProofs (buffers s size).fk.out (Crypto.X86_64.byteView v.mem) = Fk20.readProofs (buffers s size).fk.out (Crypto.X86_64.byteView u.mem) :=
  move_proofs (c.parent fit).ready.child_valid (fun p hit => same_cell_of_read (h.output p (.inr hit)))

theorem Intact.setup (h : Intact c u) (fit : required ≤ size) {st : TrustedSetup}
    (hs : (buffers s size).fk.Setup st (Crypto.X86_64.byteView s.mem)) : (buffers s size).fk.Setup st (Crypto.X86_64.byteView u.mem) :=
  hs.keep (c.parent fit).ready.child_valid (fun p hit => same_cell_of_read (h.shared p (.inr (.inl hit))))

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
    (kept : Preserved c v w) :
    Canonical (buffers s size).poly (Crypto.X86_64.byteView w.mem) 4096 := by
  apply (kept.polynomial h.fit).2
  rw [← args.poly_area]
  exact extend_input run

theorem assembly_value {i j : Cpu} {h : AtCall c u} {args : ParseArgs base s u size}
    (initial : Intact c u) (parse : Crypto.Kzg.BlobToPoly.X86_64.Result (parser h args) v)
    (ok : v.regs.get .rax = 0) (kept : Preserved c v w) (next : CoeffArgs base s w size)
    (transform : Crypto.Kzg.EvalToCoeff.X86_64.Result profile.coeff (coeffBase base) w z)
    (middle : Preserved c z i) {st : TrustedSetup}
    (encode : (buffers s size).fk.Result st (Crypto.X86_64.byteView i.mem) (Crypto.X86_64.byteView j.mem)) :
    reference size st (blob s) =
      (0, some (readCells (buffers s size).fk.output (Crypto.X86_64.byteView j.mem), Fk20.readProofs (buffers s size).fk.out (Crypto.X86_64.byteView j.mem))) := by
  rw [← initial.blob args]
  refine finished h.fit (read_polynomial (c := parser h args) rfl parse ok).2 ?_ encode
  change words (buffers s size).poly (Crypto.X86_64.byteView i.mem) 0 4096 = _
  rw [(middle.polynomial h.fit).1, ← next.poly_area, transform.value.coefficients,
      next.poly_area, (kept.polynomial h.fit).1, ← args.data]
  rfl

#print axioms assembly_value

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
