import Proofs.BlsAggregateKeys.RISCVReached
import Proofs.BlsAggregateKeys.RISCVFinish

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (observations)
set_option maxRecDepth 21000
set_option maxHeartbeats 2800000

def instructionBound (s : CPU) := (list s).length * roundBound + 255

variable {s b : Session} {t x : Position}

theorem commit_public {l r : CPU} (pc : l.pc = r.pc) (sp : l.reg 2#5 = r.reg 2#5)
    (out : l.reg 18#5 = r.reg 18#5) :
    commitTrace l = commitTrace r ∧ (commitTrace l).length = 112 := by
  obtain ⟨eq,n,site,_⟩ := writtenTrace_public pc sp out
  constructor
  · rw [commitTrace,commitTrace,eq,success_bytes]
    have one (z : CPU) : observations [Crypto.X25519.Invert.RISCV64.scalar (.addi 10 0 0) 2] z =
        [[.fetch z.pc 2]] := rfl
    rw [one,one,site]
  · rw [commitTrace,List.length_append,n,ops_length,success_bytes];rfl

theorem reject {err} (h : done s (.error err) t)
    (bad : reference (list s.cpu) = .error err) : Exit s t := by
  have no : ∀ p, reference (list s.cpu) ≠ .ok p := by simp [bad]
  cases err <;> exact rejected_exit h (by rw [status,bad];rfl) no

theorem published (same : Public s.cpu b.cpu) (a : done s (reference (list s.cpu)) t)
    (d : done b (reference (list b.cpu)) x) :
    ∃ e u v, Route s t e u ∧ Route b x e v ∧ e.length ≤ 112 ∧ Exit s u ∧ Exit b v := by
  cases eq : reference (list s.cpu) with
  | ok p =>
    have right : reference (list b.cpu) = .ok p := by rw [← same.keys,eq]
    rw [eq] at a
    rw [right] at d
    change Committing s p t at a
    change Committing b p x at d
    obtain ⟨u,l,f⟩ := publish a eq
    obtain ⟨v,r,g⟩ := publish d right
    obtain ⟨events,n⟩ := commit_public (l := localCPU s t) (r := localCPU b x)
      (by rw [local_pc,local_pc,a.pc,d.pc,same.pc])
      (by rw [local_reg,local_reg,a.active.stack,d.active.stack,same.stack])
      (by rw [local_reg,local_reg,a.output,d.output,same.output])
    rw [← events] at r
    exact ⟨_,u,v,l,r,n.le,f,g⟩
  | error err =>
    have right : reference (list b.cpu) = .error err := by rw [← same.keys,eq]
    rw [eq] at a
    rw [right] at d
    have f := reject a eq
    have g := reject d right
    exact ⟨[],t,x,Route.nil _ _ f.running.state,Route.nil _ _ g.running.state,by decide,f,g⟩

theorem paired_serial (same : Public s.cpu b.cpu) (ls : LoopResources s) (lb : LoopResources b) :
    ∃ e u v, Route s s.first e u ∧ Route b b.first e v ∧
      e.length ≤ instructionBound s.cpu ∧ Result s.cpu u.cpu ∧ Result b.cpu v.cpu := by
  obtain ⟨e,t,x,l,r,n,a,d⟩ := reached same ls lb
  obtain ⟨f,w,y,lt,rx,m,c,h⟩ := published same a d
  obtain ⟨u,left,result⟩ := c.finish
  obtain ⟨v,right,other⟩ := h.finish
  have eq := restore_public (s := localCPU s w) (t := localCPU b y)
    (by rw [local_pc,local_pc,c.pc,h.pc,same.pc])
    (by rw [local_reg,local_reg,c.stack,h.stack,same.stack])
  rw [← eq] at right
  refine ⟨_,u,v,(l.append lt).append left,(r.append rx).append right,?_,result,other⟩
  rw [List.length_append,List.length_append,ops_length,show restore.length = 15 by decide +kernel]
  unfold instructionBound
  omega

open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun restrictSchedule)
open Crypto.BlsKeyValidate.RISCV64 (shifted rejoin_run)

def stationary (P : Addr → Prop) : MemorySchedule P :=
  ⟨fun _ c => c.mem, fun _ _ _ _ => rfl⟩

theorem serial {c : CPU} {m : Machine} (res : Resources c.pc c) (image : AdditionImage c)
    (board : ScalarBoard m) (state : StateAgrees m c) :
    ∃ e n out, NativeRun (stationary (fun _ => True)) 0 m c e n out ∧
      StateAgrees n out ∧ SystemRegistersAgree m n ∧ e.length ≤ instructionBound c ∧
      Result c out ∧ out.reg 3#5 = c.reg 3#5 ∧ out.reg 4#5 = c.reg 4#5 ∧
      ∀ p, ¬(sc c).exclusive p → out.mem.cells p = c.mem.cells p := by
  let a : Session := ⟨c,res,stationary (sc c).protected,m,board,state⟩
  let loop : LoopResources a :=
    ⟨image,fun _ _ => ⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩,
      fun _ _ => ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩⟩
  obtain ⟨e,u,_,r,_,n,result,_⟩ :=
    paired_serial (s := a) (b := a) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ loop loop
  let incl : ∀ p, (sc c).protected p → True := fun _ _ => trivial
  have actual : NativeRun (restrictSchedule (shifted (stationary (fun _ => True)) 0) incl)
      0 m c e u.machine u.cpu := r.path.run
  have run := rejoin_run actual
  exact ⟨e,u.machine,u.cpu,run,r.path.state,r.path.system,n,result,r.gp,r.tp,
    fun p outside => run.frame p trivial (fun i hi x hx hit => outside ((r.path.owned i hi x hx).2.1 p hit))⟩

#print axioms paired_serial
#print axioms serial
end Crypto.BlsAggregateKeys.RISCV64
