import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowReturn
import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchInitial

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Crypto.RISCV64 (CPU)
open Block (out cursor row slot)

def passed (s : CPU) := (Rows.gated .commitments s)

def accepted (keys : Array KZGCommitment) (key : KZGCommitment) (s : CPU) :=
  done keys key (passed s)

structure Accepted (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : CPU) : Prop where
  gate : Rows.Return c .commitments true s
  search : Initial c keys key (passed s)

variable {c : Context} {s t : CPU} {keys : Array KZGCommitment} {key : KZGCommitment}

theorem Accepted.effect (h : Accepted c keys key s) :
    let u := accepted keys key s
    u.pc = c.base + BitVec.ofNat 64 (Rows.site .commitments).increment ∧ Arrays.Keep s u ∧
    u.mem = changes s.mem (reset (passed s)) keys key ∧
    second u = second s := by
  obtain ⟨pc,keep,mem,q⟩ := h.search.run.effect
  obtain ⟨k,m,r⟩ := Rows.gate_frame .commitments s
  have memory : (passed s).mem = s.mem := m
  exact ⟨pc,k.trans keep,mem.trans (by rw [memory]),q.trans r.2.2⟩

theorem Accepted.paired (h : Accepted c keys key s) (g : Accepted c keys key t)
    (_stack : s.reg 2 = t.reg 2)
    (pub : Public keys (reset (passed s)) (reset (passed t))) :
    ∃ log, Path c s log (accepted keys key s) ∧
      Path c t log (accepted keys key t) ∧ log.length = 2 + cost keys key := by
  obtain ⟨log,l,r,n⟩ := h.gate.paired g.gate
  obtain ⟨tail,u,v,m⟩ := h.search.run.paired g.search.run pub
  exact ⟨_,l.append u,r.append v,by rw [List.length_append,n,m]; omega⟩

#print axioms Accepted.effect
#print axioms Accepted.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search
