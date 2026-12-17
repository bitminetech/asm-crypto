import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMEncodeEntry
import Proofs.KzgExtendedCells.ARMEncodeRun
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashData

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.EncodeEntry

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.FrToBytes.ARM64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

variable {b : Buffers} {q : Request} {stk : Region} {fixed : Region → Prop}
    {base : Address} {s u : Arm64.State}
    (h : EncodeEntry b q stk fixed base s)
    (g : EncodeEntry b q stk fixed base u)
    (space : Allocation b q stk fixed)

theorem output {es : Array CellChallenge.Entry} (tr : Transcript b q es)
    (digest : toLE 32 (readLimbs s.mem b.field.base).value =
      CellChallenge.referenceBytes q.commitments es)
    {last : Arm64.State} (r : Result (h.encoder space) last) :
    reference b.scratch.bytes q = (last.readReg64 .x0,some (toLE 32 (readLimbs last.mem b.challenge).value)) := by
  have bytes : toLE 32 (readLimbs last.mem (outputRegion s).base).value =
      FrToBytes.referenceBytes (toLE 32 (readLimbs s.mem (inputRegion s).base).value) := r.bytes
  rw [h.dest_area,h.input_area,digest] at bytes
  rw [tr.result,r.returnStatus]
  exact congrArg (fun v => (0,some v)) bytes.symm

theorem paired (left right : Crypto.ARM64.Imported.BorrowEnvironment (ownership b stk fixed) (fun _ => True)) (i j : Nat)
    (sp : s.sp = u.sp) (link : s.readReg64 .lr = u.readReg64 .lr)
    (fp fq : BitVec 32)
    : ∃ es v w,
      Crypto.Kzg.FrToBytes.ARM64.Nested.Run (parent := ownership b stk fixed) (h.encoder space) left i fp es v ∧
      Crypto.Kzg.FrToBytes.ARM64.Nested.Run (parent := ownership b stk fixed) (g.encoder space) right j fq es w := by
  have eq : SamePublic (h.encoder space) (g.encoder space) :=
    ⟨sp,h.input.trans g.input.symm,h.dest.trans g.dest.symm,link⟩
  obtain ⟨es,v,a⟩ := Crypto.Kzg.FrToBytes.ARM64.Nested.run (parent := ownership b stk fixed)
    (h.encoder space) left i fp h.delegate.protects h.delegate.exclusive
  obtain ⟨fs,w,d⟩ := Crypto.Kzg.FrToBytes.ARM64.Nested.run (parent := ownership b stk fixed)
    (g.encoder space) right j fq g.delegate.protects g.delegate.exclusive
  have same := Crypto.Kzg.FrToBytes.ARM64.Nested.public_events eq a.fixed d.fixed
  subst fs
  exact ⟨es,v,w,a,d⟩

#print axioms output
#print axioms paired
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.EncodeEntry
