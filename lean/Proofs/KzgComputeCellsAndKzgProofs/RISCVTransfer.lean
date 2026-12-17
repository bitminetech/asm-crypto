import Proofs.KzgComputeCellsAndKzgProofs.Storage
import Proofs.KzgComputeCellsAndKzgProofs.RISCVLaunch
import Proofs.KzgComputeCells.RISCVSemantic
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.Fft (Canonical)
open Crypto.Kzg.ExtendedCells (readCells)

variable {base : Addr} {s u v w z : CPU} {size : Nat}
    {c : Invocation rom base s size}

open Crypto.Kzg.ComputeCells.RISCV64 (read_polynomial extend_input)
open EthLib.Cryptography.Kzg (Blob TrustedSetup)

def blob (s : CPU) : Blob :=
  Crypto.Kzg.BlobToPoly.RISCV64.inputVector (n := 4096) s.mem (s.reg 11#5)

theorem Intact.blob (h : Intact c u) (args : ParseArgs base s u size) :
    Crypto.Kzg.ComputeCells.RISCV64.inputBlob u = blob s := by
  have ptr : u.reg 10#5 = s.reg 11#5 := args.input
  unfold Crypto.Kzg.ComputeCells.RISCV64.inputBlob Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64.blob Crypto.Kzg.BlobToPoly.RISCV64.inputVector
  rw [ptr]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have same := h.shared _ (.inl (caller_region_contains_offset _ c.mapping.input i hi))
  exact congrArg UInt8.ofBitVec (read8_of_cell _ same)

theorem Preserved.polynomial (h : Preserved c u v) (fit : required ≤ size) :
    let r := (buffers s size).poly
    words r v.mem 0 4096 = words r u.mem 0 4096 ∧
      (Canonical r u.mem 4096 → Canonical r v.mem 4096) :=
  move_poly (c.parent fit).ready h.scratch

theorem Preserved.cells (h : Preserved c u v) :
    readCells (buffers s size).output v.mem = readCells (buffers s size).output u.mem :=
  Fk20.move_output (b := (buffers s size).fk) c.mapping.output
    (fun p hit => h.output p (.inl hit))

theorem Preserved.proofs (h : Preserved c u v) (fit : required ≤ size) :
    Fk20.readProofs (buffers s size).fk.out v.mem = Fk20.readProofs (buffers s size).fk.out u.mem :=
  move_proofs (c.parent fit).ready.child_valid (fun p hit => h.output p (.inr hit))

theorem Intact.setup (h : Intact c u) (fit : required ≤ size) {st : TrustedSetup}
    (hs : (buffers s size).fk.Setup st s.mem) : (buffers s size).fk.Setup st u.mem :=
  hs.keep (c.parent fit).ready.child_valid (fun p hit => h.shared p (.inr (.inl hit)))

theorem ParseArgs.data (args : ParseArgs base s u size) :
    BlobToPoly.valuesArea (u.reg 12#5) 4096 = (buffers s size).poly := by
  rw [args.poly]
  rfl

theorem parsed_data {h : AtCall c u} {args : ParseArgs base s u size}
    (run : Crypto.Kzg.BlobToPoly.RISCV64.Result (parser h args) v)
    (ok : v.reg 10#5 = 0) (kept : Preserved c v w) (next : CoeffArgs base s w size) :
    Canonical (Crypto.Kzg.EvalToCoeff.RISCV64.poly w) w.mem 4096 := by
  rw [next.poly_area]
  apply (kept.polynomial h.fit).2
  rw [← args.data]
  exact (read_polynomial (c := parser h args) rfl run ok).1

theorem transformed_data (h : AtCall c u) (args : CoeffArgs base s u size)
    (run : Crypto.Kzg.EvalToCoeff.RISCV64.Result (coeffBase base) u v)
    (kept : Preserved c v w) :
    Canonical (buffers s size).poly w.mem 4096 := by
  apply (kept.polynomial h.fit).2
  rw [← args.poly_area]
  exact extend_input run

theorem assembly_value {i j : CPU} {h : AtCall c u} {args : ParseArgs base s u size}
    (initial : Intact c u) (parse : Crypto.Kzg.BlobToPoly.RISCV64.Result (parser h args) v)
    (ok : v.reg 10#5 = 0) (kept : Preserved c v w) (next : CoeffArgs base s w size)
    (transform : Crypto.Kzg.EvalToCoeff.RISCV64.Result (coeffBase base) w z)
    (middle : Preserved c z i) {st : TrustedSetup}
    (encode : (buffers s size).fk.Result st i.mem j.mem) :
    reference size st (blob s) =
      (0, some (readCells (buffers s size).fk.output j.mem, Fk20.readProofs (buffers s size).fk.out j.mem)) := by
  rw [← initial.blob args]
  refine finished h.fit (read_polynomial (c := parser h args) rfl parse ok).2 ?_ encode
  change words (buffers s size).poly i.mem 0 4096 = _
  rw [(middle.polynomial h.fit).1, ← next.poly_area, transform.value.coefficients,
      next.poly_area, (kept.polynomial h.fit).1, ← args.data]
  rfl

#print axioms assembly_value

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
