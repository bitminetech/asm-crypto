import Proofs.BlsFastAggregateVerifyCached.RISCVShiftReplay
import Proofs.BlsFastAggregateVerifyCached.RISCVPublishPair
import Proofs.BlsFastAggregateVerifyCached.InstallSum

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}
structure Moved (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : CPU) (n left : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (t : CPU) : Prop where
  pc : t.pc = base+380#64
  resident : Resident l msg a n left t
  data : SumState l (stack a) (memory a) keys c p (memory t)

structure ShiftAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : CPU) : Prop
    extends WriteAccess l msg dst base a where
  sumRead : Publish.Read a (temporary (stack a)).base 18
  sumWrite : Publish.Write a (stack a).body 18

variable (h : ShiftAccess l msg dst base a) (v : Space l (stack a) msg dst)
  (z : Added l msg base a n i j keys c point q t)

open Crypto.BlsAggregateKeys.RISCV64 (copied Copied copy_prefix )

include v z in
theorem Added.copying : ∀ r ≤ 18, Copied (moving t) (copied (moving t) r) r := by
  obtain ⟨src,dst,stop,_⟩ := vector_start t
  have dest : (moving t).reg 13 = (stack a).body := dst.trans z.resident.sp
  have source : (moving t).reg 12 = (temporary (stack a)).base := src.trans (congrArg (·+144#64) z.resident.sp)
  exact copy_prefix _ (by unfold moving;rw [stop,dst]) (by rw [dest];exact v.acc)
    (by rw [source];exact v.temp.1) (by rw [dest,source];exact v.acc_temp)

include v z in
theorem Added.shift : Moved l msg base a (n+1) j keys (updated keys c i) (G1.add point q) (Shift.moved t) := by
  obtain ⟨src,dest,_,sp,_,_,_,mem,site⟩ := vector_start t
  have proof := z.copying v
  have last := proof 18 le_rfl
  have write : memory (moved t) = installSum (stack a) (memory t) := by
    change (moved t).mem = _
    rw [moved,last.memory,moving,src,dest,mem,show t.reg 2 = _ from z.resident.sp]
    rfl
  have saved := v.sum_saved (memory t) (off := 288) (len := 112) (by decide) rfl
  rw [← write] at saved
  obtain ⟨skey,scursor,scache,smessage,ssignature,swork,soutput,sremaining,sgp,stp⟩ := copy_stable t 18 le_rfl
  have r := z.resident
  refine ⟨?_,⟨?_,last.stack.trans (sp.trans r.sp),fun p hit => (saved p hit).trans (r.saved p hit),
    r.fixed.trans ?_⟩,?_⟩
  · rw [moved,last.pc,if_pos rfl,moving,site,z.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · exact ⟨skey.trans r.regs.key,
      scursor.trans r.regs.cursor,
      scache.trans r.regs.cache,
      smessage.trans r.regs.message,
      ssignature.trans r.regs.signature,
      swork.trans r.regs.work,
      soutput.trans r.regs.output,
      sremaining.trans r.regs.remaining⟩
  · exact ⟨sgp,stp⟩
  · rw [write]
    exact z.data.install v z.result

#print axioms Added.copying
#print axioms Added.shift

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
