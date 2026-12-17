import Proofs.KzgComputeKzgProof.RISCVOpeningImage
import Proofs.KzgComputeBlobKzgProof.RISCVOpeningMap

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort

variable {rom : Region → Prop} {base : Addr} {s u v : CPU} {size : Nat} {c : Invocation rom base s size}

def OpeningLoaded (c : Invocation rom base s size) : Prop :=
  ∀ u, SameImage rom base s u → OpeningArgs base s u size →
    Crypto.Kzg.ProofImpl.RISCV64.PointImage rom (openingContext c u) (openingROM c u) ∧
    Crypto.RISCV64.Linked.Loaded (Crypto.Kzg.ProofImpl.RISCV64.images u.pc) u.mem ∧
    ∀ r : Crypto.Kzg.ProofImpl.RISCV64.Piece, ChunkCodePlacement ((Crypto.Kzg.ProofImpl.RISCV64.images u.pc).bytes r)
      ((Crypto.Kzg.ProofImpl.RISCV64.images u.pc).address r) u.mem

variable (h : AtCall c u) (a : OpeningArgs base s u size)

include h a in
theorem opening_apart (p : Address) :
    (openingScope c u).exclusive p → ¬(openingScope c u).shared p := by
  intro own shared
  rcases shared with data | ext
  · have l := opening_layout h a
    exact own.elim (l.apart p (.inl data)) (l.valid.fixed p data)
  · exact ext.2 own

include h a in
theorem opening_ready (l : Crypto.Kzg.ProofImpl.RISCV64.PointImage rom (openingContext c u) (openingROM c u)) :
    Crypto.Kzg.ProofImpl.RISCV64.Ready (openingContext c u) (openingContext c u).entry := by
  have route := opening_route h a
  refine {
    layout := opening_layout (u := u) h a
    tables := l.tables
    apart := l.apart
    code := l.code
    exec := l.exec
    invExec := l.invExec
    read := ?_
    write := ?_
    suffix := l.suffix
    size := l.size
    countValue := l.countValue
    subtraction := l.subtraction
    countRead := l.countRead
    subExec := l.subExec
    subSuffix := l.subSuffix
    batchExec := l.batchExec
  }
  · intro p hit
    have held : (openingScope c u).protected p := by
      rcases hit with (data | work) | stk
      · exact .inl (.inl data)
      · exact .inr (.inr work)
      · exact .inr (.inl stk)
    exact Crypto.BlsFp12Mul.ARM64.restrict_byte_read held (h.read p (route.protects p held))
  · intro p hit
    exact Crypto.BlsFp12Mul.ARM64.restrict_byte_write hit (h.write p (route.exclusive p hit))

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
