import Proofs.BlsFastAggregateVerifyCached.X86Moved

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

variable (h : ShiftAccess l msg dst base fast auth a) (v : Space l (stack a) msg dst)
  (z : Added l msg base a n i j keys c point q t)

def ShiftPath (fast : Bool) (base : Address) (auth : Authority) (s : Cpu) (e : List Event) (u : Cpu) :=
  ∃ x y t, e = x ++ y ∧ LinkedReplay (profileWrapperFamily fast base) auth s x t ∧
    LinkedReplay (repFamily fast base) auth t y u

def shiftTrace (t : Cpu) := record t.rip copyStart [[],[],[]] ++ moveTrace (moving t)

include h v z in
theorem Added.move_path : ShiftPath fast base auth t (shiftTrace t) (moved (moving t)) := by
  obtain ⟨src,dest,_,_,site,_⟩ := vector_start t z.resident.live
  have code := h.entry.code
  have start := start_path t z.resident.live z.pc (h.entry.image t z.data.effect) code
  have image := start.keeps_code ⟨code.code,code.separate⟩ (h.entry.image t z.data.effect)
  exact ⟨_,_,_,rfl,start,Shift.move_path (moving t) image code
    (by rw [site,z.pc,BitVec.add_assoc];rfl) (by rw [src,dest,z.resident.sp];exact h.sumRights) (z.copying v)⟩

theorem shift_public (t y : Cpu) (ok : t.ms = none) (ok' : y.ms = none)
    (pc : t.rip = y.rip) (sp : t.regs.get .rsp = y.regs.get .rsp) :
    shiftTrace t = shiftTrace y ∧ (shiftTrace t).length = 22 := by
  obtain ⟨src,dest,_,_,site,_⟩ := vector_start t ok
  obtain ⟨src',dest',_,_,site',_⟩ := vector_start y ok'
  have atRep : (moving t).rip = (moving y).rip := by rw [site,site',pc]
  obtain ⟨eq,len⟩ := trace_public _ _ atRep (by rw [src,src',sp]) (by rw [dest,dest',sp]) 18
  unfold shiftTrace moveTrace
  constructor
  · rw [pc,eq,atRep]
  · rw [List.length_append,List.length_append,len];rfl

include h v z in
theorem Added.move_pair {y : Cpu} (rightSide : ShiftAccess l msg dst base fast right b) (w : Space l (stack b) msg dst)
    (other : Added l msg base b n i j keys d point q y) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e = 22 ∧ ShiftPath fast base auth t e (Shift.moved (Shift.moving t)) ∧
      ShiftPath fast base right y e (Shift.moved (Shift.moving y)) ∧
      Moved l msg base a (n+1) j keys (updated keys c i) (G1.add point q) (Shift.moved (Shift.moving t)) ∧
      Moved l msg base b (n+1) j keys (updated keys d i) (G1.add point q) (Shift.moved (Shift.moving y)) := by
  have sp : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
  have eq := z.resident.sp.trans (sp.trans other.resident.sp.symm)
  obtain ⟨events,len⟩ := shift_public t y z.resident.live other.resident.live
    (z.pc.trans other.pc.symm) eq
  refine ⟨_,len,z.move_path h v,?_,z.shift v,other.shift w⟩
  rw [events]
  exact other.move_path rightSide w

#print axioms Added.move_path
#print axioms shift_public
#print axioms Added.move_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
