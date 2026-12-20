import Proofs.BlsG1Uncompress.X86CallerReturn
import Proofs.BlsFastAggregateVerifyCached.X86Miss
import Proofs.BlsFastAggregateVerifyCached.Upper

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

open Crypto.BlsG1Uncompress.X86_64 (CallerABI)
open Crypto.X86_64 (platformState)

variable {site : CallSite} {u : Cpu}

theorem entered_link (e : Entered site base fast s t) :
    t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (site.offset + 5) := by
  rw [e.stack,e.memory,Crypto.X86_64.read64_write64]

theorem Resident.child (v : Space l (stack a) msg dst)
    (r : Resident l msg a n j s) (e : Entered site base fast s t)
    (back : CallerABI t u) (fixed : platformState u = platformState t)
    (saved : Unchanged (memory s) (memory t) (stack a).localFrame)
    (c : Child (stack a) (memory t) (memory u)) : Resident l msg a n j u := by
  have keep := c.saved v saved (off := 328) (len := 48) (by decide) rfl
  have spills := c.upper v saved (off := 288) (len := 32) (by decide) (by change 320 ≤ 376;decide)
  have z := r.regs
  refine ⟨?_,?_,fun p h => (keep p h).trans (r.saved p h),back.live,
    r.spills.kept spills v,(congrArg (fun x => x.2.2.2.2.2) fixed).trans (e.df.trans r.direction)⟩
  · exact ⟨(back.saved 0).trans (e.rbx.trans z.key),(back.saved 1).trans (e.rbp.trans z.cursor),
      (back.saved 2).trans (e.r12.trans z.cache),(back.saved 3).trans (e.r13.trans z.work)⟩
  · rw [back.stack,e.stack,BitVec.sub_add_cancel,r.sp]

#print axioms entered_link
#print axioms Resident.child

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
