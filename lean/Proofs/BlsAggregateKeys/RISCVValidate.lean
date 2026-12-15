import Proofs.BlsAggregateKeys.RISCVActive
import Proofs.BlsG1Uncompress.ARMBytes

set_option maxRecDepth 20000
set_option maxHeartbeats 5400000

namespace Crypto.BlsKeyValidatePoint.RISCV64
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees)
open Crypto.BlsG1Uncompress.RISCV64 (SamePublic)

theorem retire_same_address {left right : Addr} {s t : CPU}
    {envS : MemorySchedule (scopeAt left s).protected} {envT : MemorySchedule (scopeAt right t).protected}
    {m n : Machine} (eq : left = right) (pcS : s.pc = left) (pcT : t.pc = right)
    (hS : Resources left s) (hT : Resources right t) (same : SamePublic s t)
    (boardS : ScalarBoard m) (boardT : ScalarBoard n) (stateS : StateAgrees m s) (stateT : StateAgrees n t) :
    ∃ events mOut nOut u v, events.length ≤ instructionBound ∧
      Path (scopeAt left s) envS 0 m s events mOut u ∧
      Path (scopeAt right t) envT 0 n t events nOut v ∧ Result left s u ∧ Result right t v := by
  subst right
  exact retire_pair pcS pcT hS hT same boardS boardT stateS stateT

end Crypto.BlsKeyValidatePoint.RISCV64

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.BlsG1Double (pointRegion pointValue coordinates readPoint)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput callerOutput Path restrictSchedule)
open Crypto.BlsKeyValidate.RISCV64 (shifted rejoin)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes SamePublic)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_mem)
open EthLib.Cryptography.Bls (G1 Fp BLSPubkey)

structure Validating (s : Session) (i : Nat) (k : BLSPubkey) (p : G1 Fp) (t : Position) : Prop where
  active : Active s t
  entry : Arrival s.cpu.pc s.cpu t.cpu
  regs : Registers s.cpu i t.cpu
  input : t.cpu.reg 10#5 = ((header s.cpu).slot i).base
  bytes : callerBytes t.cpu = k
  value : pointValue t.cpu.mem (layoutAt s.cpu).low = coordinates p

structure Validated (s : Session) (i : Nat) (k : BLSPubkey) (p : G1 Fp) (t : Position) : Prop where
  active : Active s t
  pc : t.cpu.pc = s.cpu.pc + 142#64
  regs : Registers s.cpu i t.cpu
  status : t.cpu.reg 10#5 = BlsKeyValidatePoint.status k
  point : ∀ q, BlsKeyValidatePoint.reference k = some q →
    readPoint t.cpu.mem ((layoutAt s.cpu).low + 144#64) = q
  value : pointValue t.cpu.mem (layoutAt s.cpu).low = coordinates p

variable {s b : Session} {t u x : Position} {i : Nat} {k : BLSPubkey} {tail : Keys} {p : G1 Fp}

theorem Ready.validate (r : Ready s i (k::tail) p t) :
    ∃ u, Route s t (validateTrace (localCPU s t)) u ∧ Validating s i k p u := by
  have run := r.active.running
  obtain ⟨u,path,a⟩ := run.retire (validate_path s.cpu (localCPU s t) r.pc run.loaded run.exec)
  obtain ⟨pc,lr,sp,src,dst,out,key,num,mem⟩ := validate_entry s.cpu.pc (localCPU s t) r.pc
  have active := r.active.next path a sp mem
  have ptr := (a.reg _).symm.trans (src.trans r.regs.key)
  have c : Header.Cursor (header s.cpu) s.cpu.mem i k tail := ⟨r.suffix⟩
  refine ⟨u,path,active,⟨a.pc.symm.trans pc,(a.reg _).symm.trans lr,active.stack,
    ⟨i,c.inside,?_⟩,(a.reg _).symm.trans (dst.trans (congrArg (· + 144#64) r.active.stack))⟩,
    ⟨(a.reg _).symm.trans (out.trans r.regs.output),(a.reg _).symm.trans (key.trans r.regs.key),
      (a.reg _).symm.trans (num.trans r.regs.count)⟩,ptr,?_,(a.point mem).trans r.value⟩
  · rw [callerInput,ptr];rfl
  · rw [callerBytes,ptr,← read_word_bytes]
    exact c.read s.res.placed.input
      (fun x hit => active.running.static x (.inr (.inr (.inr (.inr hit)))))

def validateScope (s : Session) (t : Position) :=
  BlsKeyValidatePoint.RISCV64.scopeAt (pointBase s.cpu.pc) t.cpu

theorem Validating.exclusive (r : Validating s i k p t) (z : Addr)
    (h : (validateScope s t).exclusive z) :
    (layoutAt s.cpu).callee.Contains z ∨ (layoutAt s.cpu).point.Contains z := by
  obtain ⟨stack,point⟩ := child_regions r.entry
  rcases h with h|h
  · rw [stack] at h;exact .inl h
  · rw [point] at h;exact .inr h

theorem Validating.finish (r : Validating s i k p t) {e : Events}
    (run : Route s t e u)
    (held : ∀ j ∈ e, ∀ a ∈ j, CallAccess (validateScope s t) (memoryEvent a))
    (z : BlsKeyValidatePoint.RISCV64.Result (pointBase s.cpu.pc) t.cpu u.cpu) :
    Validated s i k p u := by
  have g := s.res.placed.good
  have keep := r.active.child run z.stack held (fun x off hit =>
    (r.exclusive x hit).elim off.2.1 (fun h => off.2.2 (g.point_inside _ h)))
  have exactValue : pointValue u.cpu.mem (layoutAt s.cpu).low = pointValue t.cpu.mem (layoutAt s.cpu).low :=
    point_agrees _ _ _ s.res.placed.acc.1 (fun x hit => run.unchanged held x (s.acc x hit)
      (fun h => (r.exclusive x h).elim (fun f => g.callee_workspace x ⟨f,g.acc_inside _ hit⟩)
        (fun f => g.acc_point x ⟨hit,f⟩)))
  refine ⟨keep,z.pc.trans r.entry.link,
    ⟨(z.saved _ (frameSlot_mem 3)).trans r.regs.output,(z.saved _ (frameSlot_mem 4)).trans r.regs.key,
      (z.saved _ (frameSlot_mem 5)).trans r.regs.count⟩,z.status.trans (congrArg _ r.bytes),?_,
    exactValue.trans r.value⟩
  intro q h
  have eq := z.point q (by rw [r.bytes];exact h)
  rw [r.entry.scratch] at eq
  exact eq

theorem validate_pair (same : Public s.cpu b.cpu)
    (left : Validating s i k p t) (right : Validating b i k p x) :
    ∃ e u y, Route s t e u ∧ Route b x e y ∧
      e.length ≤ BlsKeyValidatePoint.RISCV64.instructionBound ∧
      Validated s i k p u ∧ Validated b i k p y := by
  have l := left.active.running
  have r := right.active.running
  have publicArgs : SamePublic t.cpu x.cpu := by
    refine ⟨?_,?_,?_,?_,left.bytes.trans right.bytes.symm⟩
    · rw [left.entry.stack,right.entry.stack,same.stack]
    · rw [left.input,right.input,same.layout]
    · rw [left.entry.scratch,right.entry.scratch,same.stack]
    · rw [left.entry.link,right.entry.link,same.pc]
  obtain ⟨e,m,n,v,w,bound,a,d,z,h⟩ := BlsKeyValidatePoint.RISCV64.retire_same_address
    (envS := restrictSchedule (shifted s.sched t.tick) (child_protected s.res left.entry))
    (envT := restrictSchedule (shifted b.sched x.tick) (child_protected b.res right.entry))
    (congrArg pointBase same.pc) left.entry.pc right.entry.pc
    (admit s.res left.entry l.path.choose_spec.path) (admit b.res right.entry r.path.choose_spec.path)
    publicArgs l.board r.board l.state r.state
  have ra : Route s t e ⟨v,m,t.tick+e.length⟩ :=
    ⟨rejoin (outer := sc s.cpu) (fun p h => .inl (child_exclusive s.res left.entry p h)) a,rfl,z.gp,z.tp⟩
  have rb : Route b x e ⟨w,n,x.tick+e.length⟩ :=
    ⟨rejoin (outer := sc b.cpu) (fun p h => .inl (child_exclusive b.res right.entry p h)) d,rfl,h.gp,h.tp⟩
  exact ⟨e,_,_,ra,rb,bound,left.finish ra a.owned z,right.finish rb d.owned h⟩

#print axioms validate_pair
end Crypto.BlsAggregateKeys.RISCV64
