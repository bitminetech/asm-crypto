import Proofs.BlsAggregateKeys.X86AddPair
import Proofs.BlsAggregateKeys.X86ADXAddPair

namespace Crypto.BlsAggregateKeys.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView Event)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace parent_trace_append)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open EthLib.Cryptography.Bls (G1 Fp BLSPubkey)

set_option maxRecDepth 20000
set_option maxHeartbeats 4800000

variable {adx : Bool} {base : Val}

structure Moved (s : Session adx base) (i : Nat) (p : G1 Fp) (t : Cpu) : Prop where
  active : Active s t
  pc : t.rip = base+281#64
  regs : Registers s.cpu i t
  value : pointValue (byteView t.mem) (layoutAt s.cpu).low = coordinates p

structure Committing (s : Session adx base) (p : G1 Fp) (t : Cpu) : Prop where
  active : Active s t
  pc : t.rip = base+291#64
  output : t.regs.get .rbp = (output s.cpu).base
  value : pointValue (byteView t.mem) (layoutAt s.cpu).low = coordinates p

def done (s : Session adx base) (result : Sum) (t : Cpu) : Prop :=
  match result with
  | .ok p => Committing s p t
  | .error .emptyPubkeyList => Returning s 9#64 t
  | .error _ => Returning s 5#64 t

def model (s : Session adx base) : LoopModel Cpu Event where
  path := s.path
  append := fun h k => h.append k
  ready := Ready s
  done := done s
  nil := fun {_ _} _ => .nil _

def Copying (s : Cpu) := ∀ n ≤ 18, Copied s (copied s n) n

theorem point_hit {p : Val} (v : (pointRegion p).Valid) {i j : Nat} (a : i < 18) (b : j < 8) :
    (pointRegion p).Contains (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ v _ (by change 8 * i+j < 144;omega)

variable {s b : Session adx base} {t x : Cpu} {i : Nat} {k : BLSPubkey} {p : G1 Fp} {tail : Keys}

theorem Added.move (r : Added s i p t) :
    s.path t (moveTrace t) (moved t) ∧ Moved s i p (moved t) ∧ Copying (moving t) := by
  have g := s.res.placed.good
  have lo : dst t = (layoutAt s.cpu).low := r.active.stack
  have d : pointRegion (dst t) = (layoutAt s.cpu).accumulator := by rw [lo,Stack.accumulator_eq];rfl
  have z : pointRegion (src t) = result s.cpu := by rw [src,lo,result,Stack.result_eq];rfl
  have vd : (pointRegion (dst t)).Valid := by
    rw [d];exact g.extent _ _ (by change 2512+144 ≤ 3000;decide)
  have vz : (pointRegion (src t)).Valid := by
    rw [z];exact g.extent _ _ (by change 2512+288+144 ≤ 3000;decide)
  have sep := g.result_separate 288 (by decide) (by change 288+144+48 ≤ 488;decide)
  have apart : (pointRegion (dst t)).Disjoint (pointRegion (src t)) := by rw [d,z];exact sep.1
  have read : ∀ i < 18, ReadWord s.rights (src t + BitVec.ofNat 64 (8 * i)) := by
    intro i hi j hj
    have hit := point_hit vz hi hj
    rw [z] at hit
    exact s.read _ (.inl (g.inside _ _ g.workspace_fits _ (sep.2.2 _ hit)))
  have write : ∀ i < 18, WriteWord s.rights (dst t + BitVec.ofNat 64 (8 * i)) := by
    intro i hi j hj
    have hit := point_hit vd hi hj
    rw [d] at hit
    exact s.write _ (.inl (g.inside 2512 144 (by change 2512+144 ≤ 3000;decide) _ hit))
  obtain ⟨run,mem,copy⟩ := move_path base t s.rights r.pc r.active.code s.res.code r.active.live
    (s.addr 262 (by decide +kernel)) vd vz apart read write
  obtain ⟨_,before⟩ := r.active.path
  have link := embed_main (adx := adx) run
  obtain ⟨_,sp,out,key,num,_,pc,_⟩ := vector_start t r.active.live
  have c : Copied (moving t) (moved t) 18 := copy 18 le_rfl
  refine ⟨link,⟨⟨⟨_,before.append link⟩,c.stack.trans (sp.trans r.active.stack),c.live,
    r.active.memory.trans ?_⟩,?_,⟨c.output.trans (out.trans r.regs.output),
      c.key.trans (key.trans r.regs.key),c.count.trans (num.trans r.regs.count)⟩,?_⟩,copy⟩
  · rw [mem]
    apply Preserves.accumulator g
    intro x off
    exact reverse_outside _ _ _ vd x (by rw [lo];exact off)
  · rw [c.pc,if_pos rfl,moving,pc,r.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · rw [mem,← lo,reverse_point _ _ _ vd,src,lo]
    exact r.value

theorem Moved.next (r : Moved s i p t)
    (c : Header.Cursor (header s.cpu) (byteView s.cpu.mem) i k tail) :
    s.path t (parentTrace iterate t) (execute iterate t) ∧
      (model s).atIndex (i+1) tail p (execute iterate t) := by
  have target : canonical (t.rip + (-74#64)) = true := by
    rw [r.pc,BitVec.add_assoc]
    exact s.addr 207 (by decide +kernel)
  obtain ⟨ptr,cnt,out,mem,sp,live,pc⟩ := iterate_effect t r.active.live target
  have run := embed_main (adx := adx) (iterate_path r.pc r.active.code s.res.code r.active.live target)
  have next := r.active.next run sp live mem
  have key := ptr.trans ((congrArg (· + 48#64) r.regs.key).trans ((header s.cpu).slot_succ i).symm)
  have count : t.regs.get .r13 - 1#64 = (header s.cpu).remaining (i+1) :=
    (congrArg (· - 1#64) r.regs.count).trans ((header s.cpu).remaining_succ c.inside)
  have value := (congrArg (fun m => pointValue (byteView m) (layoutAt s.cpu).low) mem).trans r.value
  rw [r.pc,count] at pc
  simp only [c.finished s.res.placed.input] at pc
  refine ⟨run,?_⟩
  cases tail with
  | nil =>
    refine ⟨next,?_,out.trans r.regs.output,value⟩
    rw [pc,if_pos rfl,BitVec.add_assoc];rfl
  | cons j ks =>
    refine ⟨next,?_,⟨out.trans r.regs.output,key,cnt.trans count⟩,c.next.suffix,value⟩
    rw [pc,if_neg (by simp),BitVec.add_assoc];rfl

def closeTrace (t : Cpu) := moveTrace t ++ parentTrace iterate (moved t)
def advanced (t : Cpu) := execute iterate (moved t)

theorem Added.close (r : Added s i p t)
    (c : Header.Cursor (header s.cpu) (byteView s.cpu.mem) i k tail) :
    s.path t (closeTrace t) (advanced t) ∧ (model s).atIndex (i+1) tail p (advanced t) ∧
    Moved s i p (moved t) ∧ Copying (moving t) := by
  obtain ⟨run,mid,copy⟩ := r.move
  obtain ⟨step,final⟩ := mid.next c
  exact ⟨run.append step,final,mid,copy⟩

theorem iterate_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace iterate s = parentTrace iterate t ∧ (parentTrace iterate s).length = 3 := by
  have a := (advance_effect s ls).2.2.2.2.2.1
  have b := (advance_effect t lt).2.2.2.2.2.1
  rw [iterate_bytes,parent_trace_append,parent_trace_append]
  simp only [parentTrace,a,b]
  simp only [advance,parentTrace]
  rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ ls rfl,
    Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ lt rfl]
  simp only [Cpu.setFlags,Cpu.setReg,Cpu.setRip,pc]
  exact ⟨rfl,rfl⟩

theorem close_public (same : Public s.cpu b.cpu)
    (l : Added s i p t) (r : Added b i p x)
    (u : Moved s i p (moved t)) (y : Moved b i p (moved x))
    (a : Copying (moving t)) (d : Copying (moving x)) :
    closeTrace t = closeTrace x ∧ (closeTrace t).length = 76 := by
  have pc := l.pc.trans r.pc.symm
  obtain ⟨_,sp,_,_,_,_,loc,_⟩ := vector_start t l.active.live
  obtain ⟨_,sp',_,_,_,_,loc',_⟩ := vector_start x r.active.live
  obtain ⟨eq,m⟩ := transfer_public _ _ a d
    (by rw [moving,moving,loc,loc',pc]) (by rw [moving,moving,sp,sp',l.active.stack,r.active.stack,same.stack]) 18 le_rfl
  obtain ⟨next,n⟩ := iterate_public (moved t) (moved x) u.active.live y.active.live (u.pc.trans y.pc.symm)
  have start : parentTrace copyStart t = parentTrace copyStart x := by
    simp only [copyStart,parentTrace,pc]
    rfl
  refine ⟨by rw [closeTrace,closeTrace,moveTrace,moveTrace,start,eq,next],?_⟩
  rw [closeTrace,moveTrace,List.length_append,List.length_append,n,m]
  rfl

end Crypto.BlsAggregateKeys.X86_64
