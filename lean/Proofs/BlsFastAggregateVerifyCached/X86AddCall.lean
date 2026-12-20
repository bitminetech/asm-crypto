import Proofs.BlsFastAggregateVerifyCached.X86Push
import Proofs.BlsFastAggregateVerifyCached.X86HitPair
import Proofs.BlsFastAggregateVerifyCached.Operand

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

open Crypto.BlsG1Uncompress (encodePoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (pointValue coordinates)

structure Adding (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : Cpu) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p q : G1 Fp) (s t : Cpu) : Prop where
  entry : Entered .add base fast s t
  resident : Resident l msg a (n+1) left s
  childStack : t.regs.get .rsp = (stack a).child
  first : t.regs.get .rdi = (stack a).body
  second : t.regs.get .rsi = (l.table.slot i).base + 56#64
  output : t.regs.get .rdx = (temporary (stack a)).base
  acc : pointValue (memory t) (t.regs.get .rdi) = coordinates p
  xbytes : (readWords (memory t) (t.regs.get .rsi)).bytes = (encodePoint q).x
  ybytes : (readWords (memory t) (t.regs.get .rsi + 48#64)).bytes = (encodePoint q).y
  data : SumState l (stack a) (memory a) keys (updated keys c i) p (memory t)
  saved : Unchanged (memory s) (memory t) (stack a).localFrame

variable (h : CallAccess l msg dst base fast auth a) (ok : i < l.table.count) {q : G1 Fp}
  (z : Resolved l msg base a n i (i::tail).length keys c point t)
  (accepted : G1.keyValidatePoint (keys i) = .ok q) (valid : ValidCache l.table.count c)

include z accepted in
theorem Resolved.add_site : t.rip = base+BitVec.ofNat 64 CallSite.add.start := by
  rw [z.pos,keyRejected,accepted]
  rfl

include z h ok accepted valid in
theorem Resolved.adding :
    Adding l msg base fast a n i (i::tail).length keys c point q t (calling fast base .add t) := by
  have e : Entered .add base fast t (calling fast base .add t) :=
    h.called (z.add_site accepted) z.resident.live
  have v := h.entry.inputs
  have frame := call_frame v e z.resident.sp
  have keep := frame.preserve v z.data
  have acc : (calling fast base .add t).regs.get .rdi = (stack a).body := e.first.trans z.resident.sp
  have aff : (calling fast base .add t).regs.get .rsi = (l.table.slot i).base + 56#64 := by
    rw [e.second,CallSite.second,z.entry]
  have bytes := keep.table.affine valid ok accepted
  refine ⟨e,z.resident,call_stack e z.resident.sp,acc,aff,?_,?_,?_,?_,keep,frame.localFrame v.room⟩
  · rw [e.third,CallSite.third,z.resident.sp]
    rfl
  · rw [acc]
    exact keep.acc
  · rw [aff]
    exact bytes.1
  · rw [aff,BitVec.add_assoc]
    exact bytes.2

include z h ok accepted valid in
theorem Resolved.add_pair {y : Cpu} (r : CallAccess l msg dst base fast right b)
    (other : Resolved l msg base b n i (i::tail).length keys d point y)
    (good : ValidCache l.table.count d) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e = 4 ∧
      Traverse fast base auth t e (calling fast base .add t) ∧ Traverse fast base right y e (calling fast base .add y) ∧
      Adding l msg base fast a n i (i::tail).length keys c point q t (calling fast base .add t) ∧
      Adding l msg base fast b n i (i::tail).length keys d point q y (calling fast base .add y) := by
  obtain ⟨e,len,v,w⟩ := h.pair r .add z.data.effect other.data.effect
    (z.add_site accepted) (other.add_site accepted)
    z.resident.live other.resident.live z.resident.sp other.resident.sp same
  exact ⟨e,len,v,w,z.adding h ok accepted valid,other.adding r ok accepted good⟩

#print axioms Resolved.add_site
#print axioms Resolved.adding
#print axioms Resolved.add_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
