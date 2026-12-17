import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashData
import Proofs.KzgCellChallenge.ARMEqual

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.CellChallenge (Geometry scratchBytes)
open Crypto.Kzg.CellChallenge.ARM64
open Crypto.Kzg.CellChallenge.ARM64.Qualified

structure HashEntry (b : Buffers) (q : Request) (es : Array CellChallenge.Entry)
    (base : Address) (s : Arm64.State) : Prop where
  data : Transcript.Loaded b q es s.mem (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)
  pc : s.pc = base
  align : base.toNat % 16 = 0
  room : 512 ≤ (s.sp).toNat
  stackAligned : (s.sp).toNat % 16 = 0
  link : (s.readReg64 .lr).toNat % 4 = 0
  live : s.status = .Running

namespace HashEntry
variable {b : Buffers} {q : Request} {es : Array CellChallenge.Entry}
    {base : Address} {s : Arm64.State}
    (a : HashEntry b q es base s)

def entry : Crypto.Kzg.CellChallenge.ARM64.Qualified.Entry base where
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
  running := a.live
  available := Nat.le_trans (by decide : 96 ≤ 512) a.room

theorem sufficient : a.entry.need ≤ a.entry.extent := Nat.le_refl _

theorem same {u : Arm64.State}
    (d : HashEntry b q es base u)
    (sp : s.sp = u.sp) (link : s.readReg64 .lr = u.readReg64 .lr) :
    Crypto.Kzg.CellChallenge.ARM64.Qualified.Public a.entry d.entry :=
  ⟨a.data.resultPtr.trans d.data.resultPtr.symm,rfl,
    a.data.scratchPtr.trans d.data.scratchPtr.symm,rfl,sp,link,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {stack : Region} {fixed : Region → Prop} {image : Image}
    (child : Nested b q stack fixed (frame s) (regions image base s))

include child

theorem geometry (space : Allocation b q stack fixed) :
    Geometry a.entry.args a.entry.request (regions image base s) (s.readReg64 .x2) (s.readReg64 .x1 + 8#64) (frame s) :=
  a.data.geometry space child

theorem grants : Delegated (ownership b stack fixed) (entryScope image (a.entry)) :=
  a.data.grants child

#print axioms entry
#print axioms sufficient
#print axioms same
#print axioms geometry
#print axioms grants
end HashEntry
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
