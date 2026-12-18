import Proofs.BlsHashToG2.X86Cursor

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}

open EthLib.Cryptography.Bls (G2)
variable {q : G2}

structure ReadZ (l : Layout) (base : Val) (auth : Authority) : Prop where
  status : canonical (base+268#64) = true
  zero : canonical (base+286#64) = true
  reads : ScanRead auth (l.work.base+1608#64)

theorem choice_pair (p : Entry l msg dst base fast ra a) (d : Entry l msg dst base fast rb b)
    (x : Resumed l base a s) (y : Resumed l base b t)
    (ok : BlsHashToG2Point.reference l.msg l.dst = .ok q) (r : ReadZ l base ra) (w : ReadZ l base rb) :
    ∃ u v e, List.length e = 30 ∧ LinkedReplay (profileWrapperFamily fast base) ra s e u ∧ LinkedReplay (profileWrapperFamily fast base) rb t e v ∧
      Cursor l base a q (choice q) u ∧ Cursor l base b q (choice q) v := by
  obtain ⟨vs,cs⟩ := x.ok ok
  obtain ⟨vt,ct⟩ := y.ok ok

  obtain ⟨e,i,j,i₁,j₁,n⟩ := status_paired fast false s t x.pc y.pc
    x.exit.live y.exit.live (p.image _ x.view) (d.image _ y.view) p.code d.code r.status
  have a₁ := cs.success i₁ vs
  have b₁ := ct.success j₁ vt
  obtain ⟨f,c,k,m⟩ := scan_paired (base := base) a₁.pc b₁.pc a₁.exit.live b₁.exit.live
    (p.image _ a₁.view) (d.image _ b₁.view) p.code d.code (a₁.slot.trans b₁.slot.symm)
    (by rw [a₁.slot];exact r.reads) (by rw [b₁.slot];exact w.reads)
  obtain ⟨a₂,z⟩ := a₁.scanned (scan_effect _ a₁.exit.live)
  obtain ⟨b₂,z'⟩ := b₁.scanned (scan_effect _ b₁.exit.live)
  obtain ⟨g,l₁,l₂,l₃,l₄,o⟩ := status_paired fast true _ _ a₂.pc b₂.pc
    a₂.exit.live b₂.exit.live (p.image _ a₂.view) (d.image _ b₂.view) p.code d.code r.zero
  exact ⟨_,_,e++f++g,by rw [List.length_append,List.length_append,n,m,o],
    (i.append c).append l₁,(j.append k).append l₂,a₂.branch z l₃,b₂.branch z' l₄⟩

#print axioms choice_pair

end Crypto.BlsHashToG2.X86_64.Stages
