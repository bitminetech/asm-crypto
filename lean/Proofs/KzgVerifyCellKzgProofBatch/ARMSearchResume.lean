import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchRow

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

open Rows (Counter)

def increment := Counter.increment .commitments

def resumed (keys : Array KZGCommitment) (key : KZGCommitment) (s : State) :=
  increment.out (accepted keys key s)

structure Resume (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : State) : Prop where
  acceptedRow : Accepted c keys key s

variable {c : Context} {s t : State} {keys : Array KZGCommitment} {key : KZGCommitment}

theorem Resume.counter (h : Resume c keys key s) :
    Counter.At c increment (accepted keys key s) := by
  have a := h.acceptedRow
  have pub : Public keys (reset (passed s)) (reset (passed s)) :=
    ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun i lt => a.search.data.outside i lt.le,rfl,rfl⟩
  obtain ⟨log,l,_,_⟩ := a.paired a rfl pub
  obtain ⟨pc,k,_⟩ := a.effect
  have image : Installed c (accepted keys key s) :=
    Blocks.keep l a.gate.image
  exact ⟨pc,image,k.2.2.2.2.2.2.2.2.2.trans a.gate.live⟩

theorem Resume.effect (h : Resume c keys key s) :
    let u := resumed keys key s
    u.pc = c.base + BitVec.ofNat 64 (Rows.site .commitments).start ∧ Arrays.Keep s u ∧
    u.mem = changes s.mem (reset (passed s)) keys key ∧
    row u = row s + 1 := by
  obtain ⟨_,k,m,_⟩ := h.acceptedRow.effect
  obtain ⟨pc,keep,mem,val⟩ := h.counter.effect
  have r := h.acceptedRow.row_eq
  exact ⟨pc,k.trans keep,mem.trans m,val.trans (congrArg (· + 1) r)⟩

theorem Resume.paired (h : Resume c keys key s) (g : Resume c keys key t)
    (stack : s.sp = t.sp)
    (pub : Public keys (reset (passed s)) (reset (passed t))) :
    ∃ log, Path c s log (resumed keys key s) ∧
      Path c t log (resumed keys key t) ∧ log.length = 4 + cost keys key := by
  obtain ⟨log,l,r,n⟩ := h.acceptedRow.paired g.acceptedRow stack pub
  have sp := h.acceptedRow.effect.2.1.1.trans (stack.trans g.acceptedRow.effect.2.1.1.symm)
  obtain ⟨tail,u,v,m⟩ := h.counter.paired g.counter sp
  have len : tail.length = 2 := m
  exact ⟨_,l.append u,r.append v,by rw [List.length_append,n,len]; omega⟩

#print axioms Resume.counter
#print axioms Resume.effect
#print axioms Resume.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
