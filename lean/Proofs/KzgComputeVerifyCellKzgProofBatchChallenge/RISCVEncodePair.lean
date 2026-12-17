import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVEncodeEntry
import Proofs.KzgExtendedCells.RISCVEncodeRun
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashData

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.EncodeEntry

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.FrToBytes.RISCV64
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

variable {b : Buffers} {q : Request} {stk : Region} {fixed : Region → Prop}
    {base : Address} {s u : Crypto.RISCV64.CPU}
    (h : EncodeEntry b q stk fixed base s)
    (g : EncodeEntry b q stk fixed base u)
    (space : Allocation b q stk fixed)

theorem output {es : Array CellChallenge.Entry} (tr : Transcript b q es)
    (digest : toLE 32 (readLimbs s.mem b.field.base).value =
      CellChallenge.referenceBytes q.commitments es)
    {last : Crypto.RISCV64.CPU} (r : Result (h.encoder space) last) :
    reference b.scratch.bytes q = (last.reg 10#5,some (toLE 32 (readLimbs last.mem b.challenge).value)) := by
  have bytes : toLE 32 (readLimbs last.mem (outputRegion s).base).value =
      FrToBytes.referenceBytes (toLE 32 (readLimbs s.mem (inputRegion s).base).value) := r.bytes
  rw [h.dest_area,h.input_area,digest] at bytes
  rw [tr.result,r.returnStatus]
  exact congrArg (fun v => (0,some v)) bytes.symm


theorem code (env : Crypto.RISCV64.MemorySchedule (ownership b stk fixed).protected)
    (r : Image) (h : EncodeEntry b q stk fixed base s) (space : Allocation b q stk fixed) :
    ScheduledCode env r.bytes (r.address base) s := by
  have held (j : Nat) (hj : j < byteLength r.bytes + 2) :
      (ownership b stk fixed).protected (r.address base + BitVec.ofNat 64 j) :=
    .inl (.inr ⟨_,h.image r,caller_region_contains_offset _ (space.constantsValid _ (h.image r)) j hj⟩)
  refine ⟨h.loaded.images r,h.loaded.placement r,fun j hj => held j (by omega),?_⟩
  intro n t ok
  exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _
    (fun j hj => (env.preserves n t _ (held j hj)).symm)).trans ok

theorem paired (left right : Crypto.RISCV64.MemorySchedule (ownership b stk fixed).protected) (i j : Nat)
    (sp : s.reg 2#5 = u.reg 2#5) (link : s.reg 1#5 = u.reg 1#5)
    (ram : ∀ p, (ownership b stk fixed).protected p → RAMWindow p 1)
    {m n : Machine} (bm : ScalarBoard m) (bn : ScalarBoard n)
    (am : StateAgrees m s) (an : StateAgrees n u)
    : ∃ es f k v w,
      Crypto.Kzg.FrToBytes.RISCV64.Nested.Run (parent := ownership b stk fixed) (h.encoder space) left i m es f v ∧
      Crypto.Kzg.FrToBytes.RISCV64.Nested.Run (parent := ownership b stk fixed) (g.encoder space) right j n es k w := by
  have eq : SamePublic (h.encoder space) (g.encoder space) :=
    ⟨sp,h.input.trans g.input.symm,h.dest.trans g.dest.symm,link⟩
  obtain ⟨es,f,v,a⟩ := Crypto.Kzg.FrToBytes.RISCV64.Nested.run (parent := ownership b stk fixed)
    (h.encoder space) left i m h.delegate.protects h.delegate.exclusive ram bm am (fun r => code left r h space)
  obtain ⟨fs,k,w,d⟩ := Crypto.Kzg.FrToBytes.RISCV64.Nested.run (parent := ownership b stk fixed)
    (g.encoder space) right j n g.delegate.protects g.delegate.exclusive ram bn an (fun r => code right r g space)
  have same := Crypto.Kzg.FrToBytes.RISCV64.Nested.public_events eq a.fixed d.fixed
  subst fs
  exact ⟨es,f,k,v,w,a,d⟩

#print axioms output
#print axioms paired
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.EncodeEntry
