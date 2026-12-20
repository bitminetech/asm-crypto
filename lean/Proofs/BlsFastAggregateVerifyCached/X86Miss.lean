import Proofs.BlsG1Uncompress.X86CallerReject
import Proofs.BlsG1Uncompress.ARMBytes
import Proofs.BlsFastAggregateVerifyCached.X86Push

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
open Crypto.BlsG1Uncompress.X86_64 (callerEncoded)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes)

structure Validating (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : Cpu) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (s t : Cpu) : Prop where
  entry : Entered .validate base fast s t
  resident : Resident l msg a (n+1) left s
  cache : s.regs.get .r15 = (l.table.slot i).base
  key : s.regs.get .r14 = (l.table.input i).base
  childStack : t.regs.get .rsp = (stack a).child
  input : t.regs.get .rdi = (l.table.input i).base
  output : t.regs.get .rsi = (temporary (stack a)).base
  bytes : callerEncoded t = keys i
  data : SumState l (stack a) (memory a) keys c p (memory t)
  saved : Unchanged (memory s) (memory t) (stack a).localFrame

variable (h : CallAccess l msg dst base fast auth a) (g : LoopTop l msg base a keys n (i::tail) point c s) (ok : i < l.table.count)
  (z : AtProbe l msg base a n i (i::tail).length keys c s t) (cold : ¬(c i).hit (keys i))

include z cold in
theorem AtProbe.miss_site : t.rip = base+BitVec.ofNat 64 CallSite.validate.start := by
  rw [z.pos,if_neg cold]
  rfl

include z h g ok cold in
theorem AtProbe.validating :
    Validating l msg base fast a n i (i::tail).length keys c point t (calling fast base .validate t) := by
  have e : Entered .validate base fast t (calling fast base .validate t) :=
    h.called (z.miss_site cold) z.resident.live
  have d := g.data
  rw [← z.mem] at d
  have v := h.entry.inputs
  have frame := call_frame v e z.resident.sp
  have keep := frame.preserve v d
  have key : (calling fast base .validate t).regs.get .rdi = (l.table.input i).base := e.first.trans z.input
  refine ⟨e,z.resident,z.entry,z.input,call_stack e z.resident.sp,key,?_,?_,keep,frame.localFrame v.room⟩
  · rw [e.second,CallSite.second,z.resident.sp]
    rfl
  · rw [callerEncoded,key,← read_word_bytes]
    exact keep.table.key i ⟨Table.member_of_drop g.progress,ok⟩

include z h g ok cold in
theorem AtProbe.miss_pair {x y : Cpu} (q : CallAccess l msg dst base fast right b)
    (u : LoopTop l msg base b keys n (i::tail) point d x) (other : AtProbe l msg base b n i (i::tail).length keys d x y)
    (miss : ¬(d i).hit (keys i)) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e = 3 ∧
      Traverse fast base auth t e (calling fast base .validate t) ∧ Traverse fast base right y e (calling fast base .validate y) ∧
      Validating l msg base fast a n i (i::tail).length keys c point t (calling fast base .validate t) ∧
      Validating l msg base fast b n i (i::tail).length keys d point y (calling fast base .validate y) := by
  have p := g.data.effect
  have r := u.data.effect
  rw [← z.mem] at p
  rw [← other.mem] at r
  obtain ⟨e,len,v,w⟩ := h.pair q .validate p r (z.miss_site cold) (other.miss_site miss)
    z.resident.live other.resident.live z.resident.sp other.resident.sp same
  exact ⟨e,len,v,w,z.validating h g ok cold,other.validating q u ok miss⟩

#print axioms AtProbe.miss_site
#print axioms AtProbe.validating
#print axioms AtProbe.miss_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
