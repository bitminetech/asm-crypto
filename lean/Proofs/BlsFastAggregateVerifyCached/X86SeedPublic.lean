import Proofs.BlsFastAggregateVerifyCached.X86SeedPath
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append leaWord)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.X86_64 (WriteWord fillZ)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace parent_trace_append copy_one_public zeros_public copyOne)

set_option maxRecDepth 20000
set_option maxHeartbeats 5600000

theorem initX_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (sv : (⟨s.rip+21463#64,48⟩ : Region).Valid)
    (dv : (pointRegion (s.regs.get .rsp+0#64)).Valid)
    (sep : (pointRegion (s.regs.get .rsp+0#64)).Disjoint ⟨s.rip+21463#64,48⟩) :
    parentTrace (startX ++ copyOne 6) s = parentTrace (startX ++ copyOne 6) t := by
  obtain ⟨a,b,_,_,l,u,_⟩ := first_start s ls
  obtain ⟨c,d,_,_,r,v,_⟩ := first_start t lt
  have pref : parentTrace startX s = parentTrace startX t := by
    simp only [startX,parentTrace]
    simp only [leaWord,step,Op.lockIllegal,Cpu.stopped,ls,lt,Cpu.setReg,Cpu.setRip,pc]
    rfl
  rw [parent_trace_append,parent_trace_append,pref]
  exact congrArg (_ ++ ·) (copy_one_public u v
    (by rw [a];exact sv) (by rw [c,← pc];exact sv) (by rw [b];exact dv) (by rw [d,← sp];exact dv)
    (by rw [a,b];exact sep) (by rw [c,d,← pc,← sp];exact sep)
    (by rw [l,r,pc]) (by rw [a,c,pc]) (by rw [b,d,sp]) 6 le_rfl)

theorem initY_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (sv : (⟨s.rip+21406#64,48⟩ : Region).Valid)
    (dv : (pointRegion (s.regs.get .rsp+48#64)).Valid)
    (sep : (pointRegion (s.regs.get .rsp+48#64)).Disjoint ⟨s.rip+21406#64,48⟩) :
    parentTrace (startY ++ copyOne 6) s = parentTrace (startY ++ copyOne 6) t := by
  obtain ⟨a,b,_,_,l,u,_⟩ := second_start s ls
  obtain ⟨c,d,_,_,r,v,_⟩ := second_start t lt
  have pref : parentTrace startY s = parentTrace startY t := by
    simp only [startY,parentTrace]
    simp only [leaWord,step,Op.lockIllegal,Cpu.stopped,ls,lt,Cpu.setReg,Cpu.setRip,pc]
    rfl
  rw [parent_trace_append,parent_trace_append,pref]
  exact congrArg (_ ++ ·) (copy_one_public u v
    (by rw [a];exact sv) (by rw [c,← pc];exact sv) (by rw [b];exact dv) (by rw [d,← sp];exact dv)
    (by rw [a,b];exact sep) (by rw [c,d,← pc,← sp];exact sep)
    (by rw [l,r,pc]) (by rw [a,c,pc]) (by rw [b,d,sp]) 6 le_rfl)

theorem initZ_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (a b : Authority) (w : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val)))
    (v : ∀ i : Fin 18, WriteWord b (t.regs.get .rsp + BitVec.ofNat 64 (8 * i.val))) :
    parentTrace (startZ ++ fillZ 6) s = parentTrace (startZ ++ fillZ 6) t := by
  obtain ⟨x,z,_,l,_,u,_⟩ := clear_start s ls
  obtain ⟨y,f,_,r,_,h,_⟩ := clear_start t lt
  have pref : parentTrace startZ s = parentTrace startZ t := by
    simp only [startZ,parentTrace]
    simp only [leaWord,step,Op.lockIllegal,Cpu.stopped,ls,lt,Cpu.setReg,Cpu.setRip,pc]
    rfl
  rw [parent_trace_append,parent_trace_append,pref]
  rw [sp] at x w
  exact congrArg (_ ++ ·) (zeros_public _ u h z f x y w v (by rw [l,r,pc]) 6 le_rfl)

theorem setup_public (s t : Cpu) (base : Val) (pc : s.rip = base + 113#64) (pc' : t.rip = base + 113#64)
    (live : s.ms = none) (alive : t.ms = none) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (g : InitSpace (s.regs.get .rsp) (base + 21576#64))
    (a b : Authority) (w : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val)))
    (v : ∀ i : Fin 18, WriteWord b (t.regs.get .rsp + BitVec.ofNat 64 (8 * i.val))) :
    parentTrace initCode s = parentTrace initCode t := by

  have lit : s.rip + 21463#64 = base + 21576#64 := by rw [pc,BitVec.add_assoc];rfl
  obtain ⟨_,sx,lx,px,_⟩ := initX_effect s live (by rw [lit];exact g.valid)
    (by rw [BitVec.add_zero];exact g.first) (by rw [lit,BitVec.add_zero];exact g.x)
  have mid : (initX s).rip + 21406#64 = base + 21576#64 := by
    rw [px,pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨_,sy,ly,py,_⟩ := initY_effect _ lx (by rw [mid];exact g.valid)
    (by rw [sx];exact g.second) (by rw [mid,sx];exact g.y)
  have lit' : t.rip + 21463#64 = base + 21576#64 := by rw [pc',BitVec.add_assoc];rfl
  obtain ⟨_,sx',lx',px',_⟩ := initX_effect t alive (by rw [lit'];exact g.valid)
    (by rw [BitVec.add_zero,← sp];exact g.first) (by rw [lit',BitVec.add_zero,← sp];exact g.x)
  have mid' : (initX t).rip + 21406#64 = base + 21576#64 := by
    rw [px',pc',BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨_,sy',ly',py',_⟩ := initY_effect _ lx' (by rw [mid'];exact g.valid)
    (by rw [sx',← sp];exact g.second) (by rw [mid',sx',← sp];exact g.y)
  have first := initX_public s t live alive (pc.trans pc'.symm) sp
    (by rw [lit];exact g.valid) (by rw [BitVec.add_zero];exact g.first)
    (by rw [lit,BitVec.add_zero];exact g.x)
  have second := initY_public _ _ lx lx' (by rw [px,px',pc,pc']) (by rw [sx,sx',sp])
    (by rw [mid];exact g.valid) (by rw [sx];exact g.second) (by rw [sx,mid];exact g.y)
  have third := initZ_public _ _ ly ly' (by rw [py,py',px,px',pc,pc'])
    (by rw [sy,sy',sx,sx',sp]) a b (by rw [sy,sx];exact w) (by rw [sy',sx'];exact v)
  have decomp : initCode = ((startX ++ copyOne 6) ++ (startY ++ copyOne 6)) ++
      (startZ ++ fillZ 6) := by simp only [initCode,List.append_assoc]
  rw [decomp,parent_trace_append,parent_trace_append (startX ++ copyOne 6),
    parent_trace_append _ _ t,parent_trace_append (startX ++ copyOne 6) _ t]
  simp only [execute_append,initX,initY] at first second third ⊢
  rw [third,second,first]

theorem setup_length (s : Cpu) : (parentTrace initCode s).length = 42 := by
  have len (ops : List Instr) (z : Cpu) : (parentTrace ops z).length = ops.length := by
    induction ops generalizing z with
    | nil => rfl
    | cons i tail ih => rw [parentTrace,List.length_cons,List.length_cons,ih]
  rw [len]
  rfl

#print axioms initX_public
#print axioms initY_public
#print axioms initZ_public
#print axioms setup_public
#print axioms setup_length

end Crypto.BlsFastAggregateVerifyCached.X86_64
