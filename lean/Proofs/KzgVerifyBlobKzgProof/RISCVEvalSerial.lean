import Proofs.KzgEvaluate.RISCVEqual
import Proofs.KzgVerifyBlobKzgProof.RISCVEvalDomain
import Proofs.BlsHashToG2Point.Access

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Evaluate.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.BlsFp6Mul.RISCV64 (view_mem restricted_read64)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.Kzg.Domain.Qualified.RISCV64 (scope)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsHashToG2Point (Retained)
open private answer_eq from Proofs.KzgEvaluate.RISCVComplete

variable {base : Addr}

def quiet (c : Caller base) : c.Environment where
  schedule := ⟨fun _ s => s.mem,fun _ _ _ _ => rfl⟩
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  permitted := fun _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

namespace DomainSerial
open Crypto.Kzg.QuotientInDomain.RISCV64.DomainSerial
open Crypto.Kzg.Domain.Qualified.RISCV64 (Call Environment Scheduled PublicCall paired_scheduled)

private theorem bounded {i j : Addr} (a : Call i) (b : Call j)
    (ea : Environment i a.cpu) (eb : Environment j b.cpu) (base : i = j)
    (stack : a.cpu.reg 2#5 = b.cpu.reg 2#5)
    (dest : a.cpu.reg 10#5 = b.cpu.reg 10#5)
    (link : a.cpu.reg 1#5 = b.cpu.reg 1#5) :
    ∃ es u v, Scheduled a ea es u ∧ Scheduled b eb es v ∧ es.length ≤ Domain.Qualified.RISCV64.stepBound := by
  subst j
  exact Domain.Qualified.RISCV64.paired_bounded ea eb (show PublicCall a b from ⟨stack,dest,link⟩)
end DomainSerial

private theorem retain_read {m n : Arm64.Memory}
    (keep : ∀ p, m.canRead p 1 = true → n.canRead p 1 = true) (p : Addr) (k : Nat)
    (h : m.canRead p k = true) : n.canRead p k = true := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true] at h
    have first := keep p (by
      simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Bool.and_true,Bool.and_eq_true]
      exact ⟨h.1.1,h.2.1⟩)
    have rest := ih (p+1#64) (by
      simp only [Arm64.Memory.canRead,Bool.and_eq_true]
      exact ⟨h.1.2,h.2.2⟩)
    simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_true,Bool.and_eq_true] at first rest ⊢
    exact ⟨⟨first.1,rest.1⟩,first.2,rest.2⟩


variable {c : Caller base} {s t u : CPU} {es fs : Events} {m : Machine} {mem : Arm64.Memory}
    {e : Entry c (quiet c) m mem}

private theorem keep {a : Context} {x y : CPU} {f} (h : a.Path x f y) : Retained x.mem y.mem := by
  refine ⟨funext h.keeps_permissions,retain_read ?_⟩
  intro p can
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
    h.keeps_access (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using can)

private theorem midAccess (o : Origin c s) (v : Visit e es t) : Retained s.mem (overlay c s t).mem := by
  have keepOne (p : Addr) : DomainSerial.Flags p s.mem (overlay c s t).mem := by
    by_cases hit : (scope c.ctx.domain (callee c.ctx)).exclusive p
    · have h := c.own p hit
      have eq : (callee c.ctx).mem.cells p = s.mem.cells p := by
        rw [o.seen,owned_cells _ s p h]
      exact ((DomainSerial.Flags.same eq).trans (v.flags p h)).trans (DomainSerial.Flags.same (overlay_in hit))
    · exact DomainSerial.Flags.same (overlay_out hit)
  exact ⟨funext fun p => (keepOne p).perm,retain_read (fun p => (keepOne p).read)⟩

structure BlobRun (c : Caller base) (out : CPU) (events : Events) : Prop where
  path : ∃ m mem, ∃ e : Entry c (quiet c) m mem, ∃ s t es fs,
    c.ctx.Path c.cpu (preludeTrace c.ctx) s ∧ Origin c s ∧ Visit e es t ∧
    c.ctx.Path (overlay c s t) fs out ∧ events = (preludeTrace c.ctx ++ es) ++ fs
  result : Result c.cpu out
  outside : ∀ p, ¬(sc c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p
  access : Retained c.cpu.mem out.mem
  platform : ∀ i, i = 3#5 ∨ i = 4#5 → out.reg i = c.cpu.reg i
  allowed : Allowed c events

private theorem lifted (pre : c.ctx.Path c.cpu (preludeTrace c.ctx) s)
    (o : Origin c s) (v : Visit e es t) (tail : Suffix c.ctx (shadow c s t) u fs) :
    ∃ out, BlobRun c out ((preludeTrace c.ctx ++ es) ++ fs) := by
  obtain ⟨out,p,eq,frame⟩ := restore_replay (scope := sc c.cpu) tail.path (overlay c s t) rfl
  have r := tail.result
  rw [eq] at r
  refine ⟨out,⟨m,mem,e,s,t,es,fs,pre,o,v,p,rfl⟩,⟨?_,r.status,r.pc,r.stack,r.saved⟩,
    fun p h => (frame p h).trans (v.frame o p h),
    (keep (a := c.ctx) pre).trans ((midAccess o v).trans (keep (a := c.ctx) p)),
    fun i hi => (replay_platform c.cpu (overlay c s t) out p (v.initial_code o) i hi).trans (v.reg i hi),?_⟩
  · have answer : residue (restrictedCPU (sc c.cpu) out).mem (request c.cpu).result =
        FrInverse.encodeValue ((request c.cpu).answer c.cpu.mem) :=
      r.output.trans (congrArg FrInverse.encodeValue (answer_eq c c.ctx.req))
    simpa only [view,residue,readLimbs,restrictedCPU,view_mem,restricted_read64] using answer
  · intro i hi
    rcases List.mem_append.mp hi with before|last
    · exact (List.mem_append.mp before).elim (e.allowed i) (v.allowed i)
    exact tail.path.borrowed_accesses (Crypto.BlsFp6Mul.RISCV64.restricted_scope
      (sc c.cpu) (overlay c s t).mem) i last

theorem eval_pair {c d : Caller base} (same : SameCaller c d) :
    ∃ u v es, BlobRun c u es ∧ BlobRun d v es ∧ es.length ≤ instructionBound c.ctx := by
  obtain ⟨_,_,a⟩ := c.enter (quiet c)
  obtain ⟨_,_,b⟩ := d.enter (quiet d)
  obtain ⟨_,pa,sa,fa⟩ := restore_replay (scope := sc c.cpu) c.dispatch.path c.cpu rfl
  have o : Origin c _ := ⟨sa,fa⟩
  obtain ⟨_,pb,sb,fb⟩ := restore_replay (scope := sc d.cpu) d.dispatch.path d.cpu rfl
  have p : Origin d _ := ⟨sb,fb⟩
  have x := c.dispatch
  have y := d.dispatch
  have pub := same.1
  have sp : (callee c.ctx).reg 2#5 = (callee d.ctx).reg 2#5 := by rw [x.stack,y.stack,pub.stack]
  have dst : (callee c.ctx).reg 10#5 = (callee d.ctx).reg 10#5 := by rw [x.first,y.first,pub.req]
  obtain ⟨es,s,t,first,last,count⟩ := DomainSerial.bounded a.call b.call a.ambient b.ambient
    pub.domain_eq sp dst (x.ret.trans (pub.resume_eq.trans y.ret.symm))
  have l : Visit a es s := ⟨first⟩
  have r : Visit b es t := ⟨last⟩
  have h := c.resources
  have g := d.resources
  obtain ⟨_,_,tail,left,right,cost⟩ := suffix_pair (l.returned o) (r.returned p) pub same.2
    h.inputs g.inputs h.link g.link

  obtain ⟨u,one⟩ := lifted pa o l left
  obtain ⟨v,two⟩ := lifted pb p r right
  have eq := prelude_public pub h.ready g.ready h.live g.live
  refine ⟨u,v,_,one,?_,?_⟩
  · rw [eq.1]
    exact two
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add eq.2 count) cost

#print axioms eval_pair

end Crypto.Kzg.Evaluate.RISCV64
