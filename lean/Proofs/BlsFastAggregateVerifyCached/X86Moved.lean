import Proofs.BlsFastAggregateVerifyCached.X86ShiftReplay
import Proofs.BlsFastAggregateVerifyCached.X86PublishPair
import Proofs.BlsFastAggregateVerifyCached.InstallSum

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
structure Moved (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : Cpu) (n left : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (t : Cpu) : Prop where
  pc : t.rip = base+901#64
  resident : Resident l msg a n left t
  data : SumState l (stack a) (memory a) keys c p (memory t)

structure ShiftAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop
    extends WriteAccess l msg dst base fast auth a where
  sumRights : Rights auth (temporary (stack a)).base (stack a).body

variable (h : ShiftAccess l msg dst base fast auth a) (v : Space l (stack a) msg dst)
  (z : Added l msg base a n i j keys c point q t)

include v z in
theorem Added.copying : ∀ r ≤ 18, Copied (moving t) (copied (moving t) r) r := by
  obtain ⟨src,dst,num,_,_,ok,df,_⟩ := vector_start t z.resident.live
  have dest := dst.trans z.resident.sp
  have source : (moving t).regs.get .rsi = (temporary (stack a)).base :=
    src.trans (congrArg (·+144#64) z.resident.sp)
  exact copy_prefix _ num (df.trans z.resident.direction) ok (by rw [dest];exact v.acc)
    (by rw [source];exact v.temp.1) (by rw [dest,source];exact v.acc_temp)

include v z in
theorem Added.shift : Moved l msg base a (n+1) j keys (updated keys c i) (G1.add point q) (Shift.moved (Shift.moving t)) := by
  have r := z.resident
  obtain ⟨src,dest,_,mem,site,_,_,sp,key,cursor,cache,work⟩ := vector_start t r.live
  have last := z.copying v 18 le_rfl
  have back := rep_empty _ last.live last.count
  have write : memory (moved (moving t)) = installSum (stack a) (memory t) := by
    unfold moved
    rw [back]
    change byteView (copied (moving t) 18).mem = _
    rw [last.memory,src,dest,mem,r.sp]
    rfl
  have saved := v.sum_saved (memory t) (off := 328) (len := 48) (by decide) rfl
  have spills := (v.sum_local (memory t)).saved v (start := 288) (size := 32)
    (by change 320 ≤ 376;decide) (by decide)
  rw [← write] at saved spills
  refine ⟨?_,⟨?_,?_,fun p hit => (saved p hit).trans (r.saved p hit),?_,r.spills.kept spills v,?_⟩,?_⟩
  · rw [moved,back]
    change (copied _ _).rip + 3#64 = _
    rw [last.pc,site,z.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · rw [moved,back]
    exact ⟨(last.keep .rbx (by decide) (by decide) (by decide)).trans (key.trans r.regs.key),
      (last.keep .rbp (by decide) (by decide) (by decide)).trans (cursor.trans r.regs.cursor),
      (last.keep .r12 (by decide) (by decide) (by decide)).trans (cache.trans r.regs.cache),
      (last.keep .r13 (by decide) (by decide) (by decide)).trans (work.trans r.regs.work)⟩
  · rw [moved,back]
    exact (last.keep .rsp (by decide) (by decide) (by decide)).trans (sp.trans r.sp)
  · rw [moved,back];exact last.live
  · rw [moved,back];exact last.dir
  · rw [write]
    exact z.data.install v z.result

#print axioms Added.copying
#print axioms Added.shift

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
