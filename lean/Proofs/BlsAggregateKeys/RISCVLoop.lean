import Proofs.BlsAggregateKeys.RISCVWindows

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations execute)
open Crypto.BlsG1Double (pointValue coordinates pointRegion)
open Crypto.BlsG1AddAffine (copied_point)
open Crypto.BlsFp12Conjugate (copied_outside)
open EthLib.Cryptography.Bls (G1 Fp BLSPubkey)

set_option maxRecDepth 21000
set_option maxHeartbeats 6100000

structure Moved (s : Session) (i : Nat) (p : G1 Fp) (t : Position) : Prop where
  active : Active s t
  pc : t.cpu.pc = s.cpu.pc+172#64
  regs : Registers s.cpu i t.cpu
  value : pointValue t.cpu.mem (layoutAt s.cpu).low = coordinates p

structure Committing (s : Session) (p : G1 Fp) (t : Position) : Prop where
  active : Active s t
  pc : t.cpu.pc = s.cpu.pc+182#64
  output : t.cpu.reg 18#5 = (output s.cpu).base
  value : pointValue t.cpu.mem (layoutAt s.cpu).low = coordinates p

def done (s : Session) (result : Sum) (t : Position) : Prop :=
  match result with
  | .ok p => Committing s p t
  | .error .emptyPubkeyList => Returning s 9#64 t
  | .error _ => Returning s 5#64 t

def model (s : Session) : LoopModel Position (List Access) where
  path := Route s
  append := fun h k => h.append k
  ready := Ready s
  done := done s
  nil := by
    intro t p h
    change Committing s p t at h
    exact Route.nil s t h.active.running.state

def Copying (s : CPU) := ∀ n ≤ 18, Copied s (copied s n) n

variable {s b : Session} {t x : Position} {i : Nat} {k : BLSPubkey} {p : G1 Fp} {tail : Keys}

theorem Added.move (r : Added s i p t) :
    ∃ u, Route s t (moveTrace (localCPU s t)) u ∧ Moved s i p u ∧ Copying (moving (localCPU s t)) := by
  let z := localCPU s t
  have a := r.active.running
  have lo : z.reg 2 = (layoutAt s.cpu).low := r.active.stack
  have v := s.res.placed
  obtain ⟨run,mem,copy⟩ := move_path s.cpu z a.loaded a.exec r.pc
    (by rw [lo];exact v.acc.1) (by rw [lo];exact s.res_valid)
    (by rw [lo];exact s.separate.1) (by rw [lo];exact a.resRead) (by rw [lo];exact a.accWrite)
  obtain ⟨u,path,h⟩ := a.retire run
  obtain ⟨_,_,_,sp,out,key,num,_,pc⟩ := vector_start z
  have c : Copied (moving z) (moved z) 18 := copy 18 le_rfl
  rw [lo] at mem
  have loc : z.pc = s.cpu.pc+154#64 := r.pc
  refine ⟨u,path,⟨⟨a.next path,(h.reg _).symm.trans (c.stack.trans (sp.trans r.active.stack)),?_⟩,
    h.pc.symm.trans ?_,⟨(h.reg _).symm.trans (c.output.trans (out.trans r.regs.output)),
      (h.reg _).symm.trans (c.key.trans (key.trans r.regs.key)),
      (h.reg _).symm.trans (c.count.trans (num.trans r.regs.count))⟩,?_⟩,copy⟩
  · intro x off
    rw [← h.owned _ off.1,mem]
    have away : ¬(pointRegion (layoutAt s.cpu).low).Contains x :=
      fun hit => off.2.2 (v.good.acc_inside x hit)
    exact (copied_outside _ _ _ 18 v.acc.1 x away).trans
      ((local_owned s t x off.1).trans (r.active.memory x off))
  · rw [c.pc,if_pos rfl,moving,pc,loc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · have dest := point_agrees u.cpu.mem (moved z).mem _ v.acc.1
      (fun x hit => (h.owned _ (s.acc x hit)).symm)
    have src := point_agrees z.mem t.cpu.mem _ s.res_valid
      (fun x hit => local_owned s t x (.inl (s.separate.2 x hit)))
    rw [dest,mem,copied_point,src]
    exact r.value

theorem Moved.next (r : Moved s i p t)
    (c : Header.Cursor (header s.cpu) s.cpu.mem i k tail) :
    ∃ u, Route s t (observations iterate (localCPU s t)) u ∧ (model s).atIndex (i+1) tail p u := by
  have a := r.active.running
  obtain ⟨u,path,h⟩ := a.retire (iterate_path s.cpu (localCPU s t) a.loaded a.exec r.pc)
  obtain ⟨ptr,cnt,out,mem,sp,pc⟩ := iterate_effect (localCPU s t)
  have next := r.active.next path h sp mem
  have key := ptr.trans ((congrArg (· + 48#64) r.regs.key).trans ((header s.cpu).slot_succ i).symm)
  have count : (localCPU s t).reg 20#5 - 1#64 = (header s.cpu).remaining (i+1) :=
    (congrArg (· - 1#64) r.regs.count).trans ((header s.cpu).remaining_succ c.inside)
  have value := (h.point mem).trans r.value
  have out' := (h.reg _).symm.trans (out.trans r.regs.output)
  rw [local_pc,r.pc,count] at pc
  simp only [c.finished s.res.placed.input] at pc
  refine ⟨u,path,?_⟩
  cases tail with
  | nil =>
    refine ⟨next,h.pc.symm.trans ?_,out',value⟩
    rw [pc,if_pos rfl,BitVec.add_assoc];rfl
  | cons j ks =>
    refine ⟨next,h.pc.symm.trans ?_,⟨out',(h.reg _).symm.trans key,(h.reg _).symm.trans
      (cnt.trans count)⟩,c.next.suffix,value⟩
    rw [pc,if_neg (by simp),BitVec.add_assoc];rfl

theorem move_public (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (a : Copying (moving s)) (b : Copying (moving t)) :
    moveTrace s = moveTrace t ∧ (moveTrace s).length = 93 := by
  obtain ⟨x,y,_,_,_,_,_,_,l⟩ := vector_start s
  obtain ⟨u,v,_,_,_,_,_,_,r⟩ := vector_start t
  obtain ⟨e,n⟩ := transfer_public _ _ a b (by rw [moving,moving,l,r,pc])
    (by rw [moving,moving,x,u,sp]) (by rw [moving,moving,y,v,sp]) 18 le_rfl
  have start : observations copyStart s = observations copyStart t := by
    simp (config := {decide := true}) [copyStart,execute,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]
  exact ⟨by rw [moveTrace,moveTrace,start,e],by rw [moveTrace,List.length_append,n];rfl⟩

theorem iterate_public (s t : CPU) (pc : s.pc = t.pc) :
    observations iterate s = observations iterate t ∧ (observations iterate s).length = 3 := by
  simp (config := {decide := true}) [iterate_bytes,advance,testBack,execute,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,pc]

theorem close_pair (same : Public s.cpu b.cpu) (l : Added s i p t) (r : Added b i p x)
    (a : Header.Cursor (header s.cpu) s.cpu.mem i k tail) (d : Header.Cursor (header b.cpu) b.cpu.mem i k tail) :
    ∃ e u y, Route s t e u ∧ Route b x e y ∧ e.length = 96 ∧
      (model s).atIndex (i+1) tail p u ∧ (model b).atIndex (i+1) tail p y := by
  obtain ⟨u,pa,ma,ca⟩ := l.move
  obtain ⟨v,pb,mb,cb⟩ := r.move
  obtain ⟨z,qa,fa⟩ := ma.next a
  obtain ⟨w,qb,fb⟩ := mb.next d
  obtain ⟨eq,n⟩ := move_public (localCPU s t) (localCPU b x) (by rw [local_pc,local_pc,l.pc,r.pc,same.pc])
    (by change t.cpu.reg 2#5 = x.cpu.reg 2#5;rw [l.active.stack,r.active.stack,same.stack]) ca cb
  obtain ⟨iter,m⟩ := iterate_public (localCPU s u) (localCPU b v) (by rw [local_pc,local_pc,ma.pc,mb.pc,same.pc])
  rw [← eq] at pb
  rw [← iter] at qb
  exact ⟨_,z,w,pa.append qa,pb.append qb,by rw [List.length_append,n,m],fa,fb⟩

end Crypto.BlsAggregateKeys.RISCV64
