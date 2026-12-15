import Proofs.BlsEthAggregatePubkeys.RISCVFinish

namespace Crypto.BlsEthAggregatePubkeys.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.BlsAggregateKeys.RISCV64 (ops_length)
open Crypto.BlsG1Compress.RISCV64 (Caller SerialPath clip)
local notation "BCEvents" => Crypto.BlsG1Compress.RISCV64.Events

set_option maxRecDepth 21000
set_option maxHeartbeats 4800000

def instructionBound (s : CPU) := childBound s + BlsG1Compress.RISCV64.instructionBound + 37

variable {s b : Session} {t x : Position}

theorem child_pair {a b : Addr} (pc : a = b) (l : Caller a) (r : Caller b)
    (same : BlsG1Compress.RISCV64.SamePublic l.cpu r.cpu) :
    ∃ (e f : BCEvents) (i j k u v w : CPU), e.all = f.all ∧
       SerialPath (clip l) e i j k ∧ SerialPath (clip r) f u v w := by
  subst b
  exact BlsG1Compress.RISCV64.complete_pair (clip l) (clip r)
    ⟨same.stack,same.input,same.output,same.returnAddress⟩

theorem deliver (same : SamePublic s.cpu b.cpu) (ls : EnvironmentEvents s) (lb : EnvironmentEvents b)
    (h : AtCompress s t) (k : AtCompress b x) :
    ∃ e u v, Track s t e u ∧ Track b x e v ∧ e.length ≤ BlsG1Compress.RISCV64.instructionBound ∧
      Compressed s u ∧ Compressed b v := by
  have lo : (layoutAt s.cpu).low = (layoutAt b.cpu).low := congrArg (· - 256#64) same.stack
  have args : BlsG1Compress.RISCV64.SamePublic t.cpu x.cpu :=
    ⟨h.stack.trans (lo.trans k.stack.symm),h.input.trans (lo.trans k.input.symm),
      h.output.trans (same.dest.trans k.output.symm),by rw [h.link,k.link,same.pc]⟩
  obtain ⟨e,f,i,j,k₁,l,m,n,eq,first,second⟩ :=
    child_pair (congrArg compressBase same.pc) (compressionCaller h) (compressionCaller k) args
  obtain ⟨u,left,a⟩ := compression_step h ls first
  obtain ⟨v,right,c⟩ := compression_step k lb second
  rw [← eq] at right
  exact ⟨_,u,v,left,right,first.bound,a,c⟩

theorem exit_pair (same : SamePublic s.cpu b.cpu) (ls : EnvironmentEvents s) (lb : EnvironmentEvents b) :
    ∃ e u v, Track s s.first e u ∧ Track b b.first e v ∧
      e.length + 15 ≤ instructionBound s.cpu ∧ Exit s u ∧ Exit b v := by
  obtain ⟨e,t,x,l,r,len,a,c⟩ := decision same ls lb
  by_cases ok : status (list s.cpu) = 0#64
  · have ok' : status (list b.cpu) = 0#64 := by rw [← same.keys];exact ok
    obtain ⟨y,ty,h⟩ := a.to_compress ok
    obtain ⟨z,xz,k⟩ := c.to_compress ok'
    have start : (localCPU s t).pc = (localCPU b x).pc := by
      rw [local_pc,local_pc,a.pc,c.pc,destination,destination,if_pos ok,if_pos ok',same.pc]
    obtain ⟨args,n⟩ := compress_public start
    rw [← args] at xz
    obtain ⟨f,u,v,cy,cz,bound,m,p⟩ := deliver same ls lb h k
    have path := (l.append ty).track.append cy
    have path' := (r.append xz).track.append cz
    obtain ⟨i,ui,ei⟩ := m.success path.live
    obtain ⟨j,vj,ej⟩ := p.success path'.live
    have suffix : observations success (localCPU s u) = observations success (localCPU b v) := by
      rw [(success_events _).2,(success_events _).2,local_pc,local_pc,m.pc,p.pc,same.pc]
    rw [← suffix] at vj
    refine ⟨_,i,j,path.append ui.track,path'.append vj.track,?_,ei,ej⟩
    rw [List.length_append,List.length_append,List.length_append,n,ops_length,
      show success.length = 1 by decide +kernel,instructionBound]
    omega
  · have bad : status (list b.cpu) ≠ 0#64 := by rw [← same.keys];exact ok
    exact ⟨e,t,x,l.track,r.track,by rw [instructionBound];omega,a.reject ok,c.reject bad⟩

open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)

def Execution (s : Session) (e : Events) (out : CPU) : Prop :=
  ∃ f g t n, Walk s s.first f t ∧ NativeRun s.sched t.tick t.machine t.cpu g n out ∧
    StateAgrees n out ∧ SystemRegistersAgree s.machine n ∧ e = f ++ g

structure Complete (s : Session) (e : Events) (u : Position) : Prop where
  track : Track s s.first e u
  run : Execution s e u.cpu

theorem complete {e f : Events} (head : Track s s.first e t) (tail : Route s t f x) :
    Complete s (e ++ f) x :=
  ⟨head.append tail.track,⟨e,f,t,x.machine,head.walk,tail.path.run,tail.path.state,
    head.system.trans tail.path.system,rfl⟩⟩

theorem paired_serial (same : SamePublic s.cpu b.cpu) (ls : EnvironmentEvents s) (lb : EnvironmentEvents b) :
    ∃ e u v, Complete s e u ∧ Complete b e v ∧
      e.length ≤ instructionBound s.cpu ∧ Result s.cpu u.cpu ∧ Result b.cpu v.cpu := by
  obtain ⟨e,t,x,l,r,n,a,c⟩ := exit_pair same ls lb
  obtain ⟨u,left,result⟩ := a.finish
  obtain ⟨v,right,other⟩ := c.finish
  have eq := restore_public (s := localCPU s t) (t := localCPU b x)
    (by rw [local_pc,local_pc,a.pc,c.pc,same.pc])
    (by rw [local_reg,local_reg,a.stack,c.stack,layoutAt,layoutAt,same.stack])
  rw [← eq] at right
  refine ⟨_,u,v,complete l left,complete r right,?_,result,other⟩
  rw [List.length_append,ops_length,show restore.length = 15 by decide +kernel]
  exact n

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard)
open Crypto.BlsKeyValidatePoint.RISCV64 (restrictSchedule)
open Crypto.BlsKeyValidate.RISCV64 (shifted rejoin_run)
open Crypto.BlsAggregateKeys.RISCV64 (stationary)
open Crypto.BlsSkToPk.RISCV64 (Held held_compress)
open Crypto.BlsG1Compress.RISCV64 (AmbientSailExecution)

theorem Walk.stationary_frame {e : Events} (run : Walk s t e x)
    (idle : s.sched = stationary (sc s.cpu).protected) : Held (fun _ => True) t.cpu e x.cpu := by
  induction run with
  | append _ _ ih jh => exact ih.append jh
  | @native t u e path tm =>
    rw [idle] at path
    let incl : ∀ p, (sc s.cpu).protected p → True := fun _ _ => trivial
    have actual : NativeRun (restrictSchedule (shifted (stationary (fun _ => True)) 0) incl)
        t.tick t.machine t.cpu e u.machine u.cpu := path
    exact fun p hit away => (rejoin_run actual).frame p hit away
  | @compression t u e c ctx entry machine sub schedule run tm =>
    have ambient : AmbientSailExecution ctx e u.cpu := by
      obtain ⟨a,i,j,k,l,m,n,x,y,z,w,f,g,h⟩ := run
      exact ⟨a,i,j,k,l,m,n,u.machine,x,y,z,w,f,g,h⟩
    rw [idle] at schedule
    rw [← entry]
    exact held_compress (ctx := ctx) (env := stationary (fun _ => True)) (fun _ _ => trivial) schedule ambient

theorem serial {c : CPU} {m : Machine} (res : Resources c.pc c)
    (board : ScalarBoard m) (state : StateAgrees m c) :
    ∃ e out, Execution ⟨c,res,stationary (sc c).protected,m,board,state⟩ e out ∧
      e.length ≤ instructionBound c ∧ Result c out ∧ out.reg 3#5 = c.reg 3#5 ∧
      out.reg 4#5 = c.reg 4#5 ∧ ∀ p, ¬(sc c).exclusive p → out.mem.cells p = c.mem.cells p := by
  let a : Session := ⟨c,res,stationary (sc c).protected,m,board,state⟩
  let loop : EnvironmentEvents a :=
    ⟨fun _ _ => ⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩,
      fun _ _ => ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩⟩
  obtain ⟨e,u,_,r,_,n,result,_⟩ :=
    paired_serial (s := a) (b := a) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ loop loop
  exact ⟨e,u.cpu,r.run,n,result,r.track.gp,r.track.tp,fun p outside =>
    r.track.walk.stationary_frame rfl p trivial
      (fun i hi x hx hit => outside ((r.track.owned i hi x hx).2.1 p hit))⟩

#print axioms paired_serial
#print axioms serial
end Crypto.BlsEthAggregatePubkeys.RISCV64
