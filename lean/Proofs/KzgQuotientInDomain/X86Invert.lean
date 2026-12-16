import Proofs.KzgQuotientInDomain.X86Bridge

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {z : Fr} {ws : List Fr} {m n : Arm64.Memory} {es : List (Event)}

def batchCost (c : Context) := 7 + BatchInverse.X86_64.instructionBound (QuotientInDomain.batchCall c.req c.count)

theorem batch_trace (h : AtIndex c s 4096 (startPC .batch)) (g : AtIndex d t 4096 (startPC .batch))
    (same : Public c d) :
    callEvents c.adx .batch s = callEvents d.adx .batch t ∧
      (callEvents c.adx .batch s).length ≤ 7 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp :=
    h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
  rw [same.adx]
  exact call_public _ _ pc sp h.running.live g.running.live

theorem invert_pair (h : AtIndex c s 4096 (startPC .batch)) (g : AtIndex d t 4096 (startPC .batch))
    (same : Public c d) (length : ws.length = 4096)
    (l : Filled c.req z m (view s) 0 ws) (r : Filled d.req z n (view t) 0 ws) :
    ∃ u v es, Inverted c s u z ws m es ∧ Inverted d t v z ws n es ∧ es.length ≤ batchCost c := by
  have a := h.running.launch h.pc
  have b := g.running.launch g.pc
  have j := a.batch h.pc
  have k := b.batch g.pc
  have p := a.keep_factors l length
  have q := b.keep_factors r length
  have args := j.agree k same
  obtain ⟨u,v,e,left,right,len⟩ := isolated_pair args
    (a.batch_resource j p length) (b.batch_resource k q length) (by
      rw [j.request,k.request]
      exact (p.inputs length _).trans (q.inputs length _).symm)
  obtain ⟨trace,bound⟩ := batch_trace h g same
  refine ⟨u,v,_,a.inverted j p left,?_,?_⟩
  · rw [trace]
    exact b.inverted k q right
  · rw [j.request] at len
    rw [List.length_append]
    exact Nat.add_le_add bound len

end Crypto.Kzg.QuotientInDomain.X86_64
