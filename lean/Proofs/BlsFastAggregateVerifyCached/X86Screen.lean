import Proofs.BlsFastAggregateVerifyCached.X86Visit
import Proofs.BlsFastAggregateVerifyCached.X86Test
import Proofs.BlsFastAggregateVerifyCached.X86TestReplay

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

structure Screened (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a : Cpu) (keys : KeyTable)
    (n : Nat) (c : Cache) (p : G1 Fp) (t : Cpu) : Prop where
  pc : t.rip = if p.isInfinity then base+1006#64 else base+970#64
  resident : Resident l msg a n 0 t
  data : SumState l (stack a) (memory a) keys c p (memory t)

theorem screen (pc : s.rip = base+916#64)
    (r : Resident l msg a n 0 s) (data : SumState l (stack a) (memory a) keys c point (memory s))
    (z : Scan.Result s t) : Screened l msg base a keys n c point t := by
  have mem : memory t = memory s := by rw [memory,memory,z.mem]
  have site := z.pc
  rw [pc,r.sp] at site
  have inf := data.infinity
  unfold memory at inf
  rw [inf] at site
  have branch : t.rip = if point.isInfinity then base+1006#64 else base+970#64 := by
    rw [site,BitVec.add_assoc]
    split <;> rfl
  refine ⟨branch,⟨?_,(z.kept .rsp (by decide) (by decide)).trans r.sp,?_,z.live,?_,
    z.dir.trans r.direction⟩,?_⟩
  · exact ⟨(z.kept .rbx (by decide) (by decide)).trans r.regs.key,
      (z.kept .rbp (by decide) (by decide)).trans r.regs.cursor,
      (z.kept .r12 (by decide) (by decide)).trans r.regs.cache,
      (z.kept .r13 (by decide) (by decide)).trans r.regs.work⟩
  · rw [mem]; exact r.saved
  · rw [mem]; exact r.spills
  · rw [mem]; exact data

#print axioms screen

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
