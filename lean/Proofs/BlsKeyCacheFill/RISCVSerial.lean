import Proofs.BlsKeyCacheFill.RISCVFinish
import Proofs.BlsKeyCacheFill.RISCVIteration
namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (observations)

set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {s b : Session} {t x : Position} {i : Nat}

theorem loop_pair (same : Public s.origin b.origin) (fuel : Nat) (l : Loop s i t) (r : Loop b i x)
    (fit : (request s.origin).stop - i ≤ fuel) :
    ∃ u v e, Route s t e u ∧ Route b x e v ∧
      e.length ≤ fuel * roundBound + 17 ∧ Result s.cpu u.cpu ∧ Result b.cpu v.cpu := by
  induction fuel generalizing i t x with
  | zero =>
    have done : (request s.origin).stop ≤ i := by omega
    obtain ⟨_,a,f⟩ := l.finish done
    obtain ⟨_,d,g⟩ := r.finish (by rw [←same.layout];exact done)
    refine ⟨_,_,_,a,?_,?_,f,g⟩
    · rw [exit_public same l r done];exact d
    · rw [Nat.zero_mul,exitTrace,List.length_append,ops_length,ops_length];decide +kernel
  | succ n ih =>
    by_cases test : i < (request s.origin).stop
    · obtain ⟨e,u,y,p,q,bound,one,two⟩ := round_pair same l r ⟨l.ready.cursor.start,test⟩
      obtain ⟨_,_,_,a,d,k,f,g⟩ := ih one two (by omega)
      refine ⟨_,_,_,p.append a,q.append d,?_,f,g⟩
      rw [List.length_append,Nat.succ_mul]
      omega
    · obtain ⟨_,_,_,a,d,k,f,g⟩ := ih l r (by omega)
      refine ⟨_,_,_,a,d,?_,f,g⟩
      rw [Nat.succ_mul]
      omega

def instructionBound (s : CPU) := ((request s).stop - (request s).first) * roundBound + 40

theorem paired_serial (same : Public s.cpu b.cpu) :
    ∃ e u v, Route s s.first e u ∧ Route b b.first e v ∧
      e.length ≤ instructionBound s.cpu ∧ Result s.cpu u.cpu ∧ Result b.cpu v.cpu := by
  have localEq := same.local_eq (s := s) (b := b)
  obtain ⟨_,p,l⟩ := Loop.begin s
  obtain ⟨_,q,r⟩ := Loop.begin b
  rw [←localEq.layout] at r
  have eq := begin_public localEq.pc localEq.stack localEq.layout
    (saved_request s.origin s.good s.valid s.apart) (saved_request b.origin b.good b.valid b.apart)
  obtain ⟨_,_,_,h,k,n,f,g⟩ := loop_pair localEq _ l r le_rfl
  rw [←eq] at q
  refine ⟨_,_,_,p.append h,q.append k,?_,f,g⟩
  have := begin_bound s.origin
  rw [List.length_append,instructionBound,←s.request_eq]
  omega

open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun restrictSchedule)
open Crypto.BlsKeyValidate.RISCV64 (shifted rejoin_run)

def stationary (P : Addr → Prop) : MemorySchedule P :=
  ⟨fun _ c => c.mem, fun _ _ _ _ => rfl⟩

theorem serial {c : CPU} {m : Machine} (res : Resources c.pc c)
    (board : ScalarBoard m) (state : StateAgrees m c) :
    ∃ e n out, NativeRun (stationary (fun _ => True)) 0 m c e n out ∧
      StateAgrees n out ∧ SystemRegistersAgree m n ∧ e.length ≤ instructionBound c ∧
      Result c out ∧ out.reg 3#5 = c.reg 3#5 ∧ out.reg 4#5 = c.reg 4#5 ∧
      ∀ p, ¬(sc c).exclusive p → out.mem.cells p = c.mem.cells p := by
  let a : Session := ⟨c,res,stationary (sc c).protected,m,board,state⟩
  obtain ⟨e,u,_,r,_,n,result,_⟩ :=
    paired_serial (s := a) (b := a) ⟨rfl,rfl,rfl,⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩,rfl⟩
  let incl : ∀ p, (sc c).protected p → True := fun _ _ => trivial
  have actual : NativeRun (restrictSchedule (shifted (stationary (fun _ => True)) 0) incl)
      0 m c e u.machine u.cpu := r.path.run
  have run := rejoin_run actual
  exact ⟨e,u.machine,u.cpu,run,r.path.state,r.path.system,n,result,r.gp,r.tp,
    fun p outside => run.frame p trivial (fun i hi x hx hit => outside ((r.path.owned i hi x hx).2.1 p hit))⟩

#print axioms paired_serial
#print axioms serial
end Crypto.BlsKeyCacheFill.RISCV64
