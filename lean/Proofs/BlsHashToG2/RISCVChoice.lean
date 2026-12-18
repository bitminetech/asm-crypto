import Proofs.BlsHashToG2.RISCVCursor

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : CPU} {fast : Bool}


open EthLib.Cryptography.Bls (G2)
variable {q : G2}

def ReadZ (l : Layout) (a : CPU) :=
  ∀ i < 12, (Access.read (l.work.base + 1608#64 + BitVec.ofNat 64 (8 * i)) .double).permitted a.mem = true

theorem Cursor.reads (h : Cursor l base a q 78 s) (r : ReadZ l a) :
    ∀ i < 12, (Access.read (s.reg 21#5 + 1608#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true := by
  rw [h.slot]
  exact fun i fit => retained_access h.effect.access _ (r i fit)

theorem choice_pair (p : Entry l msg dst base a) (d : Entry l msg dst base b)
    (x : Resumed l base a s) (y : Resumed l base b t)
    (ok : BlsHashToG2Point.reference l.msg l.dst = .ok q) (r : ReadZ l a) (w : ReadZ l b) :
    ∃ u v e, List.length e = 65 ∧ Replay base s e u ∧ Replay base t e v ∧
      Cursor l base a q (choice q) u ∧ Cursor l base b q (choice q) v := by
  obtain ⟨vs,cs⟩ := x.ok ok
  obtain ⟨vt,ct⟩ := y.ok ok

  have i := status_replay (base := base) false s x.pc (p.image _ x.view) (p.code _ x.view)
  have j := status_replay (base := base) false t y.pc (d.image _ y.view) (d.code _ y.view)
  have a₁ := cs.success (route_status false s) vs
  have b₁ := ct.success (route_status false t) vt
  obtain ⟨c,n⟩ := scan_replay (base := base) _ a₁.pc (p.image _ a₁.view) (p.code _ a₁.view) (a₁.reads r)
  obtain ⟨k,_⟩ := scan_replay (base := base) _ b₁.pc (d.image _ b₁.view) (d.code _ b₁.view) (b₁.reads w)
  rw [← trace_same (a₁.pc.trans b₁.pc.symm) (a₁.slot.trans b₁.slot.symm)] at k
  obtain ⟨a₂,z⟩ := a₁.scanned (scan_effect _)
  obtain ⟨b₂,z'⟩ := b₁.scanned (scan_effect _)
  have l₁ := status_replay (base := base) true _ a₂.pc (p.image _ a₂.view) (p.code _ a₂.view)
  have l₂ := status_replay (base := base) true _ b₂.pc (d.image _ b₂.view) (d.code _ b₂.view)
  refine ⟨_,_,_,?_,(i.append c).append l₁,(j.append k).append l₂,
    a₂.branch z (route_status true _),b₂.branch z' (route_status true _)⟩
  rw [List.length_append,List.length_append,n]
  rfl

#print axioms Cursor.reads
#print axioms choice_pair

end Crypto.BlsHashToG2.RISCV64.Stages
