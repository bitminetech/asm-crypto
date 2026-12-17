import Proofs.KzgProofImpl.ARMBridge

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Kzg.Evaluate.ARM64 (masked BatchRun isolated_pair)
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {z y' : Fr} {ps qs ws : List Fr} {m n : Arm64.Memory} {es : List (InstructionObservation)}

def batchCost (c : Context) := 6 + BatchInverse.ARM64.instructionBound (c.req.batch c.count)

theorem batch_trace (h : AtIndex c s 4096 (startPC .batch)) (g : AtIndex d t 4096 (startPC .batch))
    (same : Public c d) :
    callEvents .batch s = callEvents .batch t ∧
      (callEvents .batch s).length ≤ 6 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have sp : s.sp = t.sp :=
    h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
  obtain ⟨e,k⟩ := call_public .batch pc sp
  exact ⟨e,Nat.le_trans k (by decide)⟩

theorem invert_pair (h : AtIndex c s 4096 (startPC .batch)) (g : AtIndex d t 4096 (startPC .batch))
    (same : Public c d) (length : ws.length = 4096) (size : ps.length = 4096) (sizeQ : qs.length = 4096)
    (l : Filled c.req z y m (view s) 0 ps ws) (r : Filled d.req z y' n (view t) 0 qs ws) :
    ∃ u v es, BatchDone c s u z y ps ws m es ∧ BatchDone d t v z y' qs ws n es ∧ es.length ≤ batchCost c := by
  have a := h.running.launch h.pc
  have b := g.running.launch g.pc
  have j := a.batch h.pc
  have k := b.batch g.pc
  have p := a.keep_factors l length size
  have q := b.keep_factors r length sizeQ
  have args := j.agree k same
  obtain ⟨u,v,e,left,right,len⟩ := isolated_pair args
    (a.batch_resource j p length) (b.batch_resource k q length) (a.ret.trans (by
      rw [same.base];exact b.ret.symm)) (by
      rw [j.request,k.request]
      exact (p.inputs length _).trans (q.inputs length _).symm)
  obtain ⟨trace,bound⟩ := batch_trace h g same
  refine ⟨u,v,_,a.inverted j p left,?_,?_⟩
  · rw [trace]
    exact b.inverted k q right
  · rw [j.request] at len
    rw [List.length_append]
    exact Nat.add_le_add bound len

end Crypto.Kzg.ProofImpl.ARM64
