import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashData
import Proofs.KzgCellChallenge.RISCVEqual

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.CellChallenge (Geometry scratchBytes)
open Crypto.Kzg.CellChallenge.RISCV64
open Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)

structure HashEntry (b : Buffers) (q : Request) (es : Array CellChallenge.Entry)
    (base : Address) (s : Crypto.RISCV64.CPU) : Prop where
  data : Transcript.Loaded b q es s.mem (s.reg 10#5) (s.reg 11#5) (s.reg 12#5)
  pc : s.pc = base
  align : base.toNat % 8 = 0
  room : 592 ≤ (s.reg 2#5).toNat
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  link : (s.reg 1#5).toNat % 2 = 0
  code : loaded prefixBytes base s
  placement : ChunkCodePlacement prefixBytes base s.mem
  reads : Loads s

namespace HashEntry
variable {b : Buffers} {q : Request} {es : Array CellChallenge.Entry}
    {base : Address} {s : Crypto.RISCV64.CPU}
    (a : HashEntry b q es base s)

def entry : Crypto.Kzg.CellChallenge.RISCV64.Qualified.Entry base where
  cpu := s
  args := ⟨q.commitments,es⟩
  request := b.layout q.m es.size
  requestAddress := a.data.requestPtr
  encoded := a.data.encoded
  bounded := a.data.bounded
  extent := scratchBytes q.m es.size
  accessible := a.data.fit.1
  header := a.data.fit.2
  headerValue := a.data.count
  pc := a.pc
  stackAligned := a.stackAligned
  baseAligned := a.align
  returnAligned := a.link
  placement := a.placement
  reads := a.reads
  code := a.code

theorem sufficient : a.entry.need ≤ a.entry.extent := Nat.le_refl _

theorem same {u : Crypto.RISCV64.CPU}
    (d : HashEntry b q es base u)
    (sp : s.reg 2#5 = u.reg 2#5) (link : s.reg 1#5 = u.reg 1#5) :
    Crypto.Kzg.CellChallenge.RISCV64.Qualified.Public a.entry d.entry :=
  ⟨a.data.resultPtr.trans d.data.resultPtr.symm,rfl,
    a.data.scratchPtr.trans d.data.scratchPtr.symm,rfl,sp,link,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {stack : Region} {fixed : Region → Prop} {image : Image}
    (child : Nested b q stack fixed (frame s) (codeRegions image (base + 64#64) (work s)))

include child

theorem geometry (space : Allocation b q stack fixed) :
    Geometry a.entry.args a.entry.request (codeRegions image (base + 64#64) (work s)) (s.reg 12#5) (s.reg 11#5 + 8#64) (frame s) :=
  a.data.geometry space child

theorem grants : Delegated (ownership b stack fixed) (invocationScope image base (a.entry)) :=
  a.data.grants child

#print axioms entry
#print axioms sufficient
#print axioms same
#print axioms geometry
#print axioms grants
end HashEntry
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
