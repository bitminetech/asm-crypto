import Proofs.KzgVerifyCellKzgProofBatch.X86SearchRow

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context Installed)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Block (out cursor row slot)

open Crypto.X86_64 (byteView_write64)

open Rows (Counter)

def increment := Counter.increment .commitments

def resumed (keys : Array KZGCommitment) (key : KZGCommitment) (s : Cpu) :=
  increment.out (accepted keys key s)

structure Resume (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : Cpu) : Prop where
  acceptedRow : Accepted c keys key s
  separated : SearchSlots.Separate (s.regs.get .rsp) (Block.destination (reset (passed s)))
  back : canonical (c.base + BitVec.ofNat 64 (Rows.site .commitments).start) = true
  rights : Native.Rights c.auth (accepted keys key s) increment.ops

variable {c : Context} {s t : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment}

theorem Resume.counter (h : Resume c keys key s) :
    Counter.At c increment (accepted keys key s) := by
  have a := h.acceptedRow
  have pub : Public keys (reset (passed s)) (reset (passed s)) :=
    ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun i lt => a.search.data.outside i lt.le,rfl,rfl⟩
  obtain ⟨log,l,_,_⟩ := a.paired a rfl pub
  obtain ⟨pc,k,_⟩ := a.effect
  have image : Installed c (accepted keys key s) :=
    l.keeps_code c.text a.gate.image
  exact ⟨pc,image,k.2.2.2.2.2.2.2.trans a.gate.live,h.back,h.rights⟩

theorem Resume.effect (h : Resume c keys key s) :
    let u := resumed keys key s
    u.rip = c.base + BitVec.ofNat 64 (Rows.site .commitments).start ∧ Arrays.Keep s u ∧
    (byteView u.mem) = (changes (byteView s.mem) (reset (passed s)) keys key).write64 (s.regs.get .rsp + 104#64) (row s + 1) ∧
    row u = row s + 1 := by
  obtain ⟨_,k,m,_⟩ := h.acceptedRow.effect
  obtain ⟨pc,keep,mem,val⟩ := h.counter.effect
  have r := h.acceptedRow.row_eq h.separated
  have plus : increment.value (accepted keys key s) = row s + 1 := congrArg (· + 1) r
  refine ⟨pc,k.trans keep,?_,val.trans plus⟩
  rw [resumed,mem,byteView_write64,m,plus,Rows.addr,k.1]
  rfl

theorem Resume.paired (h : Resume c keys key s) (g : Resume c keys key t)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (pub : Public keys (reset (passed s)) (reset (passed t))) :
    ∃ log, Spill.Path c s log (resumed keys key s) ∧
      Spill.Path c t log (resumed keys key t) ∧ log.length = 7 + cost keys key := by
  obtain ⟨log,l,r,n⟩ := h.acceptedRow.paired g.acceptedRow stack pub
  have sp := h.acceptedRow.effect.2.1.1.trans (stack.trans g.acceptedRow.effect.2.1.1.symm)
  obtain ⟨tail,u,v,m⟩ := h.counter.paired g.counter sp
  have len : tail.length = 2 := m
  exact ⟨_,l.append (Spill.lift u),r.append (Spill.lift v),by rw [List.length_append,n,len]; omega⟩

#print axioms Resume.counter
#print axioms Resume.effect
#print axioms Resume.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
