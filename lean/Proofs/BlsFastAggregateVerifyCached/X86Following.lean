import Proofs.BlsFastAggregateVerifyCached.X86Count
import Proofs.BlsFastAggregateVerifyCached.LatchTarget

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

inductive Finished (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a : Cpu) (keys : KeyTable) :
    Option (G1 Fp) → Cache → Cpu → Prop where
  | reject {n j c p} {t : Cpu} (pc : t.rip = base+1006#64)
      (current : Resident l msg a n j t)
      (data : SumState l (stack a) (memory a) keys c p (memory t)) : Finished l msg base a keys none c t
  | sum {n c p} {t : Cpu} (pc : t.rip = base+916#64)
      (current : Resident l msg a n 0 t)
      (data : SumState l (stack a) (memory a) keys c p (memory t)) : Finished l msg base a keys (some p) c t

def Following (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a : Cpu) (keys : KeyTable) (n : Nat) (tail : List Nat)
    (p : G1 Fp) (c : Cache) (t : Cpu) : Prop :=
  match tail with
  | [] => Finished l msg base a keys (some p) c t
  | i :: rest => LoopTop l msg base a keys n (i::rest) p c t

structure RoundAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Val) (fast : Bool) (auth : Authority) (a : Cpu) : Prop
    extends ShiftAccess l msg dst base fast auth a where
  countWrite : Granted auth (BlsXmd.X86_64.wr (word a 312))

variable (h : RoundAccess l msg dst base fast auth a)
  (z : Moved l msg base a n (tail.length+1) keys c point t)
  (progress : l.table.indices.drop n = tail)
  (length : n + tail.length = l.table.indices.length)

include z h length in
theorem Moved.branch : (latched t).rip =
    if tail = [] then base+916#64 else base+277#64 := by
  change t.rip + (if Shift.remaining t = 0#64 then 15#64 else -624#64) = _
  rw [z.resident.remaining,z.pc]
  exact latch_target h.entry.inputs.valid.table length _ _ _ _ _ _ rfl rfl

include z h length progress in
theorem Moved.follow : Following l msg base a keys n tail point c (latched t) := by
  have pc := z.branch h length
  have res := z.resident.latch h.toLaunch
  have data := z.resident.lower_sum h.toLaunch z.data
  cases tail with
  | nil => exact Finished.sum (by simpa using pc) res data
  | cons i rest =>
    exact (show LoopTop l msg base a keys n (i::rest) point c (latched t) from
      ⟨progress,length,by simpa using pc,res,data⟩)

#print axioms Moved.branch
#print axioms Moved.follow

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
