import Proofs.BlsHashToG2.ARMCursor

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open EthLib.Cryptography.Bls (G2)
variable {q : G2}

open Crypto.HMACSHA256.ARM64 (decodedEvents)

def ReadZ (l : Layout) (a : State) :=
  ∀ i : Fin 12, a.mem.canRead (l.work.base + 1608#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem Cursor.reads (h : Cursor l base fast a q 104 s) (r : ReadZ l a) :
    ∀ i : Fin 12, s.mem.canRead (s.readReg64 .x23 + 1608#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [h.slot]
  exact fun i => h.effect.access.reads _ _ (r i)

theorem Cursor.scan_run (h : Cursor l base fast a q 104 s) (p : Entry l msg dst base a)
    (r : ReadZ l a) :
    LinkedExecution (imageAt base) s (decodedEvents scan s ++ zEvents (base+184#64) s.sp q.isInfinity)
      (zNext (Crypto.BlsHashToG2.ARM64.scanned s)) ∧ Cursor l base fast a q (choice q) (zNext (Crypto.BlsHashToG2.ARM64.scanned s)) := by
  have e := (scan_effect s (h.reads r)).1
  obtain ⟨u,zero⟩ := h.scanned e
  have run := (scan_replay (base := base) s h.pc (p.image _ h.view) h.exit.live (h.reads r)).1
  have z := z_replay (base := base) (Crypto.BlsHashToG2.ARM64.scanned s) u.pc (p.image _ u.view) u.exit.live
  have flag : ((Crypto.BlsHashToG2.ARM64.scanned s).readReg64 .x9 == 0#64) = q.isInfinity := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq];exact zero
  rw [u.pc,e.stack,flag] at z
  exact ⟨run.append z,u.branch zero⟩

theorem choice_pair (p : Entry l msg dst base a) (d : Entry l msg dst base b)
    (x : Resumed l base fast a s) (y : Resumed l base fast b t)
    (ok : BlsHashToG2Point.reference l.msg l.dst = .ok q) (r : ReadZ l a) (w : ReadZ l b)
    (stack : a.sp = b.sp) :
    ∃ u v e, List.length e = 23 ∧ LinkedExecution (imageAt base) s e u ∧ LinkedExecution (imageAt base) t e v ∧
      Cursor l base fast a q (choice q) u ∧ Cursor l base fast b q (choice q) v := by
  obtain ⟨vs,cs⟩ := x.ok ok
  obtain ⟨vt,ct⟩ := y.ok ok

  have i := status_replay (base := base) true s x.pc vs (p.image _ x.view) x.exit.live
  have j := status_replay (base := base) true t y.pc vt (d.image _ y.view) y.exit.live
  have a₁ := cs.reposition 104
  have b₁ := ct.reposition 104
  obtain ⟨u,hu⟩ := a₁.scan_run p r
  obtain ⟨v,hv⟩ := b₁.scan_run d w
  have z := (scan_effect _ (a₁.reads r)).2
  have z' := (scan_effect _ (b₁.reads w)).2
  rw [z,a₁.pc,a₁.exit.stack,a₁.slot,stack] at u
  rw [z',b₁.pc,b₁.exit.stack,b₁.slot] at v
  rw [x.exit.stack,stack] at i
  rw [y.exit.stack] at j
  exact ⟨_,_,_,rfl,i.append u,j.append v,hu,hv⟩

#print axioms Cursor.reads
#print axioms Cursor.scan_run
#print axioms choice_pair

end Crypto.BlsHashToG2.ARM64.Stages
