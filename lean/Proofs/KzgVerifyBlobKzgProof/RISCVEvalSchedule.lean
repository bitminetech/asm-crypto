import Proofs.KzgVerifyBlobKzgProof.RISCVEvalSerial
import Proofs.KzgVerifyImpl.RISCVAmbient

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Evaluate.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.Domain.Qualified.RISCV64 (scope)

set_option maxRecDepth 22000
set_option maxHeartbeats 3200000


open Crypto.Kzg.Domain.Qualified.RISCV64 (frame table fixedRegion constants)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)
variable {base : Addr} {c : Caller base} {env : c.Environment} {m : Machine} {mem : Arm64.Memory}


open Crypto.BlsClearCofactor.RISCV64 (Ambient Included)
variable {parent : BorrowScope} {ctx : Ambient parent} {tick : Nat}
  {a b s t : CPU} {d n : Machine} {es fs : Events}

open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents nativeRights)
def ScheduledEval (c : Caller base) (ctx : Ambient parent) (tick : Nat) (d : Machine) (a : CPU)
    (events : Events) (last : Machine) (out : CPU) : Prop :=
  ∃ (inc : Included (sc c.cpu) parent) (m : Machine) (mem : Arm64.Memory) (s : CPU)
    (st : Start c ctx tick d a inc m mem s) (es fs : Events) (t : CPU) (n : Machine),
    events = (preludeTrace c.ctx ++ es) ++ fs ∧
    DomainSerial.Through st.landing.call st.landing.ambient es t n ∧
    SailRun c.cpu.pc ctx.schedule (tick + (preludeTrace c.ctx).length + es.length) n t fs last out

structure RealizedEval (c : Caller base) (ctx : Ambient parent) (tick : Nat) (d : Machine) (a : CPU)
    (events : Events) (out : CPU) : Prop where
  serial : BlobRun c out events
  run : ∃ n b, ScheduledEval c ctx tick d a events n b ∧
    Crypto.BlsClearCofactor.RISCV64.Live parent n out b ∧ SystemRegistersAgree d n ∧
    Crypto.Kzg.VerifyImpl.RISCV64.Stages.Allowed parent (nativeEvents events)

variable {inc : Included (sc c.cpu) parent} {st : Start c ctx tick d a inc m mem s}

theorem Start.finish {u : CPU} (st : Start c ctx tick d a inc m mem s)
    (v : Passage st.landing es t) (tail : Suffix c.ctx (shadow c s t) u fs) :
    ∃ out, RealizedEval c ctx tick d a ((preludeTrace c.ctx ++ es) ++ fs) out := by
  obtain ⟨out,r,p⟩ := lifted st.pre st.origin v tail
  have wide := inc.permissions r.allowed
  have rights := wide.right
  have held := fun p hp => inc.protectedAt p (c.held p hp)
  obtain ⟨b,path,same⟩ := p.scheduled ctx.schedule (tick + (preludeTrace c.ctx).length + es.length)
    (st.agree v) (fun i hi a ha => within_scope (rights i hi a ha))
    (fun i j hj => held _ ⟨i,j,Nat.lt_of_lt_of_le hj (Nat.le_add_right _ 2),rfl⟩)
  obtain ⟨n,child,state,sys⟩ := DomainSerial.finish v.run
  have board := st.landing.board.of_system sys
  obtain ⟨fin,sail,done,stable⟩ := scheduled_transfer_preserves_system c.cpu path v.code
    v.place held ctx.ram rights board state
  exact ⟨out,r,fin,b,⟨inc,m,mem,s,st,es,fs,t,n,rfl,child,sail⟩,
    ⟨board.of_system stable,done,same⟩,st.system.trans (sys.trans stable),nativeRights wide⟩

theorem eval_pair {c f : Caller base} (same : SameCaller c f)
    (left right : Ambient parent) (tick : Nat)
    (ic : Included (sc c.cpu) parent) (jf : Included (sc f.cpu) parent)
    (l : Crypto.BlsClearCofactor.RISCV64.Live parent m c.cpu a)
    (r : Crypto.BlsClearCofactor.RISCV64.Live parent n f.cpu b) :
    ∃ u v es, RealizedEval c left tick m a es u ∧ RealizedEval f right tick n b es v ∧
      es.length ≤ instructionBound c.ctx := by
  obtain ⟨_,_,_,one⟩ := c.launch left tick ic l
  obtain ⟨_,_,_,two⟩ := f.launch right tick jf r
  have a := one.landing
  have b := two.landing
  have x := c.dispatch
  have y := f.dispatch
  have pub := same.1
  have sp : (callee c.ctx).reg 2#5 = (callee f.ctx).reg 2#5 := by rw [x.stack,y.stack,pub.stack]
  have dst : (callee c.ctx).reg 10#5 = (callee f.ctx).reg 10#5 := by rw [x.first,y.first,pub.req]
  obtain ⟨es,s,t,first,last,count⟩ := DomainSerial.bounded a.call b.call a.ambient b.ambient
    pub.domain_eq sp dst (x.ret.trans (pub.resume_eq.trans y.ret.symm))
  have l : Passage a es s := ⟨first⟩
  have r : Passage b es t := ⟨last⟩
  have h := c.resources
  have g := f.resources
  obtain ⟨_,_,tail,left,right,cost⟩ := suffix_pair (l.returned one.origin) (r.returned two.origin) pub same.2
    h.inputs g.inputs h.link g.link

  obtain ⟨u,one⟩ := one.finish l left
  obtain ⟨v,two⟩ := two.finish r right
  have eq := prelude_public pub h.ready g.ready h.live g.live
  refine ⟨u,v,_,one,?_,?_⟩
  · rw [eq.1]
    exact two
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add eq.2 count) cost

#print axioms Start.finish
#print axioms eval_pair

end Crypto.Kzg.Evaluate.RISCV64
