import Proofs.BlsAggregateKeys.X86InitPath
import Proofs.BlsAggregateKeys.X86Space
import Proofs.BlsAggregateKeys.X86Boundary
import Proofs.BlsG1Mul.X86InfinityTrace

namespace Crypto.BlsAggregateKeys.X86_64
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
    (sv : (⟨s.rip+37309#64,48⟩ : Region).Valid)
    (dv : (pointRegion (s.regs.get .rsp+0#64)).Valid)
    (sep : (pointRegion (s.regs.get .rsp+0#64)).Disjoint ⟨s.rip+37309#64,48⟩) :
    parentTrace (startX ++ copyOne 6) s = parentTrace (startX ++ copyOne 6) t := by
  obtain ⟨a,b,_,_,l,u,_⟩ := first_start s ls
  obtain ⟨c,d,_,_,r,v,_⟩ := first_start t lt
  have pref : parentTrace startX s = parentTrace startX t := by
    simp only [startX,parentTrace]
    simp only [leaWord,step,Op.lockIllegal,Operand.locked,Cpu.stopped,ls,lt,Cpu.setReg,Cpu.setRip,pc]
    rfl
  rw [parent_trace_append,parent_trace_append,pref]
  exact congrArg (_ ++ ·) (copy_one_public u v
    (by rw [a];exact sv) (by rw [c,← pc];exact sv) (by rw [b];exact dv) (by rw [d,← sp];exact dv)
    (by rw [a,b];exact sep) (by rw [c,d,← pc,← sp];exact sep)
    (by rw [l,r,pc]) (by rw [a,c,pc]) (by rw [b,d,sp]) 6 le_rfl)

theorem initY_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (sv : (⟨s.rip+37252#64,48⟩ : Region).Valid)
    (dv : (pointRegion (s.regs.get .rsp+48#64)).Valid)
    (sep : (pointRegion (s.regs.get .rsp+48#64)).Disjoint ⟨s.rip+37252#64,48⟩) :
    parentTrace (startY ++ copyOne 6) s = parentTrace (startY ++ copyOne 6) t := by
  obtain ⟨a,b,_,_,l,u,_⟩ := second_start s ls
  obtain ⟨c,d,_,_,r,v,_⟩ := second_start t lt
  have pref : parentTrace startY s = parentTrace startY t := by
    simp only [startY,parentTrace]
    simp only [leaWord,step,Op.lockIllegal,Operand.locked,Cpu.stopped,ls,lt,Cpu.setReg,Cpu.setRip,pc]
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
    simp only [leaWord,step,Op.lockIllegal,Operand.locked,Cpu.stopped,ls,lt,Cpu.setReg,Cpu.setRip,pc]
    rfl
  rw [parent_trace_append,parent_trace_append,pref]
  rw [sp] at x w
  exact congrArg (_ ++ ·) (zeros_public _ u h z f x y w v (by rw [l,r,pc]) 6 le_rfl)

theorem setup_public (s t : Cpu) (base : Val) (pc : s.rip = base + 40#64) (pc' : t.rip = base + 40#64)
    (live : s.ms = none) (alive : t.ms = none) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (g : InitSpace (s.regs.get .rsp) (base + 37352#64))
    (a b : Authority) (w : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val)))
    (v : ∀ i : Fin 18, WriteWord b (t.regs.get .rsp + BitVec.ofNat 64 (8 * i.val))) :
    parentTrace setup s = parentTrace setup t := by
  obtain ⟨k,n,o,p,m,r,l⟩ := first_effect s live
  have lit : (step firstKey s).rip + 37309#64 = base + 37352#64 := by
    rw [p,pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨mx,sx,lx,px,ox,kx,nx⟩ := initX_effect _ l (by rw [lit];exact g.valid)
    (by rw [r,BitVec.add_zero];exact g.first) (by rw [lit,r,BitVec.add_zero];exact g.x)
  have mid : (initX (step firstKey s)).rip + 37252#64 = base + 37352#64 := by
    rw [px,p,pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨my,sy,ly,py,oy,ky,ny⟩ := initY_effect _ lx (by rw [mid];exact g.valid)
    (by rw [sx,r];exact g.second) (by rw [mid,sx,r];exact g.y)
  obtain ⟨k',n',o',p',m',r',l'⟩ := first_effect t alive
  have lit' : (step firstKey t).rip + 37309#64 = base + 37352#64 := by
    rw [p',pc',BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨mx',sx',lx',px',ox',kx',nx'⟩ := initX_effect _ l' (by rw [lit'];exact g.valid)
    (by rw [r',BitVec.add_zero];rw [← sp];exact g.first) (by rw [lit',r',BitVec.add_zero];rw [← sp];exact g.x)
  have mid' : (initX (step firstKey t)).rip + 37252#64 = base + 37352#64 := by
    rw [px',p',pc',BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨my',sy',ly',py',oy',ky',ny'⟩ := initY_effect _ lx' (by rw [mid'];exact g.valid)
    (by rw [sx',r'];rw [← sp];exact g.second) (by rw [mid',sx',r'];rw [← sp];exact g.y)

  have first := initX_public _ _ l l' (by rw [p,p',pc,pc']) (by rw [r,r',sp])
    (by rw [lit];exact g.valid) (by rw [r,BitVec.add_zero];exact g.first)
    (by rw [r,lit,BitVec.add_zero];exact g.x)
  have second := initY_public _ _ lx lx' (by rw [px,px',p,p',pc,pc']) (by rw [sx,sx',r,r',sp])
    (by rw [mid];exact g.valid) (by rw [sx,r];exact g.second) (by rw [sx,r,mid];exact g.y)
  have third := initZ_public _ _ ly ly' (by rw [py,py',px,px',p,p',pc,pc'])
    (by rw [sy,sy',sx,sx',r,r',sp]) a b (by rw [sy,sx,r];exact w) (by rw [sy',sx',r'];exact v)
  have decomp : setup = firstKey :: (((startX ++ copyOne 6) ++ (startY ++ copyOne 6)) ++
      (startZ ++ fillZ 6)) := by rw [setup_bytes,initCode];simp only [List.append_assoc]
  rw [decomp,parentTrace,parentTrace,pc,pc']
  have obs (z : Cpu) : Crypto.P256.PointMul.X86_64.observes z firstKey = some [] := rfl
  rw [obs,obs]
  rw [parent_trace_append,parent_trace_append (startX ++ copyOne 6),
    parent_trace_append _ _ (step firstKey t),parent_trace_append (startX ++ copyOne 6) _ (step firstKey t)]
  simp only [execute_append,initX,initY] at first second third ⊢
  rw [third,second,first]

end Crypto.BlsAggregateKeys.X86_64
