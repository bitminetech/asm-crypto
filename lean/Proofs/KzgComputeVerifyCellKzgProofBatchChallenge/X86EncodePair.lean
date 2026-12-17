import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86EncodeEntry
import Proofs.KzgExtendedCells.X86EncodeRun
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashData

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.EncodeEntry

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.FrToBytes.X86_64
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

variable {b : Buffers} {q : Request} {stk : Region} {fixed : Region → Prop}
    {base : Address} {auth other : Authority} {s u : X86.Cpu}
    (h : EncodeEntry b q stk fixed base auth s)
    (g : EncodeEntry b q stk fixed base other u)
    (space : Allocation b q stk fixed)

theorem output {es : Array CellChallenge.Entry} (tr : Transcript b q es)
    (digest : toLE 32 (readLimbs s.mem b.field.base).value =
      CellChallenge.referenceBytes q.commitments es)
    {last : X86.Cpu} (r : Result (h.encoder space) last) :
    reference b.scratch.bytes q = (last.regs.get .rax,some (toLE 32 (readLimbs last.mem b.challenge).value)) := by
  have bytes : toLE 32 (readLimbs last.mem (outputRegion s).base).value =
      FrToBytes.referenceBytes (toLE 32 (readLimbs s.mem (inputRegion s).base).value) := r.bytes
  rw [h.dest_area,h.input_area,digest] at bytes
  rw [tr.result,r.returnStatus]
  exact congrArg (fun v => (0,some v)) bytes.symm

theorem paired (left right : Crypto.X86_64.Environment (ownership b stk fixed)) (i j : Nat)
    (sp : s.regs.get .rsp = u.regs.get .rsp) (link : s.mem.readSize .q (s.regs.get .rsp) = u.mem.readSize .q (u.regs.get .rsp))
    : ∃ es v w,
      Crypto.Kzg.FrToBytes.X86_64.Nested.Run (parent := ownership b stk fixed) (h.encoder space) left i es v ∧
      Crypto.Kzg.FrToBytes.X86_64.Nested.Run (parent := ownership b stk fixed) (g.encoder space) right j es w := by
  have eq : SamePublic (h.encoder space) (g.encoder space) :=
    ⟨sp,h.input.trans g.input.symm,h.dest.trans g.dest.symm,link⟩
  obtain ⟨es,v,a⟩ := Crypto.Kzg.FrToBytes.X86_64.Nested.run (parent := ownership b stk fixed)
    (h.encoder space) left i h.delegate.protects h.delegate.exclusive
  obtain ⟨fs,w,d⟩ := Crypto.Kzg.FrToBytes.X86_64.Nested.run (parent := ownership b stk fixed)
    (g.encoder space) right j g.delegate.protects g.delegate.exclusive
  have same := Crypto.Kzg.FrToBytes.X86_64.Nested.public_events eq a.fixed d.fixed
  subst fs
  exact ⟨es,v,w,a,d⟩

#print axioms output
#print axioms paired
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.EncodeEntry
