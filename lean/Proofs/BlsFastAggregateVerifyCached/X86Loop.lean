import Proofs.BlsFastAggregateVerifyCached.X86Spills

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


open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Bls (G1 Fp)

structure Resident (l : Layout) (msg : Input l.hash l.msg) (a : Cpu)
    (n left : Nat) (s : Cpu) : Prop where
  regs : LoopRegs l msg n left s
  sp : s.regs.get .rsp = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stackRegion (a.regs.get .rsp) 48)

  live : s.ms = none
  spills : Spills l msg a left (memory s)
  direction : s.flags.df = false

structure LoopTop (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : Cpu) (keys : KeyTable) (n : Nat) (rest : List Nat)
    (p : G1 Fp) (c : Cache) (s : Cpu) : Prop where
  progress : l.table.indices.drop n = rest
  length : n + rest.length = l.table.indices.length
  pc : s.rip = base + 277#64
  current : Resident l msg a n rest.length s
  data : SumState l (stack a) (memory a) keys c p (memory s)

variable (h : Launch l msg dst base fast auth a) (fit : l.fits) (more : l.table.indices ≠ [])
include h fit more

theorem Launch.direction (df : a.flags.df = false) : (seeded a).flags.df = false := by
  obtain ⟨_,_,left,_⟩ := h.paired h rfl fit more
  exact (congrArg (fun r => r.2.2.2.2.2) left.keeps_platform).trans df

theorem Launch.resident (df : a.flags.df = false) :
    Resident l msg a 0 l.table.indices.length (seeded a) := by
  refine ⟨h.loop_regs fit more,h.seed_stack fit more,h.seed_saved fit more,?_,h.seed_spills fit more,
    h.direction fit more df⟩
  exact (prepare_effect (initial a) base (h.position fit more) h.live h.room auth h.grants.2).2.2.2.1

theorem Launch.top {keys : KeyTable} {c : Cache} (df : a.flags.df = false)
    (e : l.table.Encoding keys c (memory a)) :
    LoopTop l msg base a keys 0 l.table.indices G1.zero c (seeded a) :=
  ⟨rfl,Nat.zero_add _,h.seed_position fit more,h.resident fit more df,h.begin_sum fit more e⟩

#print axioms Launch.direction
#print axioms Launch.resident
#print axioms Launch.top

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
