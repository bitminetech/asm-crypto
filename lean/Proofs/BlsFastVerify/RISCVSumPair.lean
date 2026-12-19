import Proofs.BlsFastVerify.RISCVSumRun

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside key_retained key_resumed
  Allowed Log Scheduled Realized)
open Crypto.BlsKeyValidatePoint.RISCV64 (native_agree_reg)

variable {sc : BorrowScope} {ctx other : Ambient sc} {tick : Nat} {m n m' n' : Machine}
  {x y z x' y' : CPU} {e : Trace} {log : Log}

structure Segment (ctx : Ambient sc) (tick : Nat) (m : Machine) (x : CPU)
    (log : Log) (n : Machine) (s y : CPU) : Prop where
  run : Scheduled ctx tick m x log n y
  live : Live sc n s y
  system : SystemRegistersAgree m n
  rights : Allowed sc log

theorem Segment.follow {extra : Log} {last : Machine}
    (h : Segment ctx tick m x log n s y)
    (g : Segment ctx (tick + log.length) n y extra last t z) :
    Segment ctx tick m x (log ++ extra) last t z :=
  ⟨.append h.run g.run,g.live,h.system.trans g.system,
    fun row hr => (List.mem_append.mp hr).elim (h.rights row) (g.rights row)⟩

theorem Segment.advance {extra : Log} (h : Segment ctx tick m x log n s y)
    (g : Realized ctx s extra t) :
    ∃ last z, Segment ctx tick m x (log ++ extra) last t z := by
  obtain ⟨last,z,r,l,sy,acc⟩ := g.run (tick + log.length) h.live
  exact ⟨last,z,h.follow ⟨r,l,sy,acc⟩⟩

structure SumSite (sc : BorrowScope) (s : CPU) : Prop where
  resources : ∀ {x}, BorrowAgreement sc.protected s x → BlsAggregateKeys.RISCV64.Resources x.pc x
  image : ∀ {x}, BorrowAgreement sc.protected s x → BlsAggregateKeys.RISCV64.AdditionImage x
  inside : ∀ {x}, BorrowAgreement sc.protected s x → Included (BlsAggregateKeys.RISCV64.sc x) sc

def SumSite.session (p : SumSite sc s) (ctx : Ambient sc) (tick : Nat) (h : Live sc m s x) :
    BlsAggregateKeys.RISCV64.Session :=
  ⟨x,p.resources h.agree,(nested ctx (p.inside h.agree) tick).schedule,m,h.board,h.state⟩

def SumSite.loop (p : SumSite sc s) (ctx : Ambient sc) (tick : Nat) (h : Live sc m s x) :
    BlsAggregateKeys.RISCV64.LoopResources (p.session ctx tick h) :=
  let inner := nested ctx (p.inside h.agree) tick
  ⟨p.image h.agree,inner.event,inner.permitted⟩

theorem SumSite.resume (p : SumSite sc (launch base a))
    (q : Entry l msg dst base a) (prot : Protection l (stack a) msg dst sc)
    (h : Live sc m (launch base a) x) {v : BlsAggregateKeys.RISCV64.Position}
    (run : BlsAggregateKeys.RISCV64.Route (p.session ctx tick h) (p.session ctx tick h).first e v)
    (r : BlsAggregateKeys.RISCV64.Result x v.cpu) :
    Segment ctx tick m x (nativeEvents e) v.machine (sumAfter (launch base a) x v.cpu) v.cpu ∧
    SumDone l msg base a (sumAfter (launch base a) x v.cpu) ∧
    BlsXmd.RISCV64.Plain (launch base a) (sumAfter (launch base a) x v.cpu) := by
  have inc := p.inside h.agree
  obtain ⟨walk,live,access⟩ := key_resumed (ctx := ctx) (tick := tick) inc h run.path
  have restored := key_retained (ctx := ctx) (tick := tick) inc h.agree run.path.run
  have ent := q.first.landed.sum_entry (q.first.data q)
  have result := ent.physical_result q.inputs prot.keyHeld h.agree inc r
  exact ⟨⟨walk,live,run.path.system,access⟩,q.first.sum_done q result restored (sum_frame h.agree),
    ⟨run.gp.trans (native_agree_reg h.agree _),run.tp.trans (native_agree_reg h.agree _)⟩⟩

theorem SumSite.paired (p : SumSite sc (launch base a)) (q : SumSite sc (launch base b))
    (pa : Entry l msg dst base a) (pb : Entry l msg dst base b)
    (ia : Protection l (stack a) msg dst sc) (ib : Protection l (stack b) msg dst sc)
    (sp : stack a = stack b) (keys : l.keys.keys (memory a) = l.keys.keys (memory b))
    (ctx other : Ambient sc) (tick : Nat)
    (h : Live sc m (launch base a) x) (g : Live sc m' (launch base b) x') :
    ∃ e n n' s t y y', List.length e ≤ BlsAggregateKeys.RISCV64.instructionBound (launch base a) ∧
      Segment ctx tick m x e n s y ∧ Segment other tick m' x' e n' t y' ∧
      SumDone l msg base a s ∧ SumDone l msg base b t ∧
      BlsXmd.RISCV64.Plain (launch base a) s ∧ BlsXmd.RISCV64.Plain (launch base b) t := by
  have lft := (pa.first.landed.sum_entry (pa.first.data pa)).physical pa.inputs.valid ia.keyHeld h.agree
  have rgt := (pb.first.landed.sum_entry (pb.first.data pb)).physical pb.inputs.valid ib.keyHeld g.agree
  have pub := sum_public lft rgt (pa.aggregate_pair pb sp keys)
  obtain ⟨e,u,v,r,z,n,ra,rb⟩ := BlsAggregateKeys.RISCV64.paired_serial
    (s := p.session ctx tick h) (b := q.session other tick g) pub (p.loop ctx tick h) (q.loop other tick g)
  obtain ⟨left,ox⟩ := p.resume pa ia h r ra
  obtain ⟨second,oy⟩ := q.resume pb ib g z rb
  refine ⟨_,_,_,_,_,_,_,?_,left,second,ox.1,oy.1,ox.2,oy.2⟩
  change e.length ≤ BlsAggregateKeys.RISCV64.instructionBound x at n
  rw [nativeEvents,List.length_map,BlsAggregateKeys.RISCV64.instructionBound,launch,lft.keys]
  exact n

#print axioms Segment.follow
#print axioms Segment.advance
#print axioms SumSite.resume
#print axioms SumSite.paired

end Crypto.BlsFastVerify.RISCV64.Stages
