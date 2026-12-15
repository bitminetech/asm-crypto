import Proofs.BlsSkToPk.X86PrepareReplay

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (copy_one_public parentTrace)
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

variable {a b : Authority} {s t : Cpu} {base : Val}

theorem generator_public (p : Starts base s) (q : Starts base t)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (a : Authority) (b : Authority)
    (g : WordGrants a (base+39320#64) (s.regs.get .rsp+32#64) 12)
    (k : WordGrants b (base+39320#64) (t.regs.get .rsp+32#64) 12) :
    generatorTrace s = generatorTrace t := by
  obtain ⟨x,y,_,_,pos,l,_⟩ := generator_start s p.live
  obtain ⟨x',y',_,_,pos',l',_⟩ := generator_start t q.live
  have f := (xy_permissions 12 _ a l (by rw [x,y,p.pc,BitVec.add_assoc]; exact g)).2
  have j := (xy_permissions 12 _ b l' (by rw [x',y',q.pc,BitVec.add_assoc]; exact k)).2
  rw [generatorTrace,generatorTrace,generatorSetup_public p.live q.live (p.pc.trans q.pc.symm),
    copy_bytes.1,f,j,pos,pos',x,x',y,y',p.pc,q.pc,sp]

theorem one_public (p : OneStart base s) (q : OneStart base t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) : oneTrace s = oneTrace t := by
  obtain ⟨x,y,_,_,pos,l,_⟩ := one_start s p.live
  obtain ⟨x',y',_,_,pos',l',_⟩ := one_start t q.live
  rw [oneTrace,oneTrace,oneSetup_public p.live q.live (p.pc.trans q.pc.symm),copy_bytes.2]
  have pool : (execute oneSetup s).regs.get .rcx = base+38888#64 := by rw [x,p.pc,BitVec.add_assoc];rfl
  have pool' : (execute oneSetup t).regs.get .rcx = base+38888#64 := by rw [x',q.pc,BitVec.add_assoc];rfl
  have eq := copy_one_public l l' (by rw [pool];exact p.src) (by rw [pool'];exact q.src)
    (by rw [y];exact p.dst) (by rw [y'];exact q.dst)
    (by rw [pool,y];exact p.sep) (by rw [pool',y'];exact q.sep)
    (by rw [pos,pos',p.pc,q.pc]) (pool.trans pool'.symm) (by rw [y,y',sp]) 6 (by decide)
  rw [eq]

theorem prepare_public (p : Starts base s) (q : Starts base t)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (g : WordGrants a (base+39320#64) (s.regs.get .rsp+32#64) 12)
    (k : WordGrants b (base+39320#64) (t.regs.get .rsp+32#64) 12) :
    prepareTrace s = prepareTrace t := by
  obtain ⟨i,x,l,f⟩ := p.after
  obtain ⟨j,y,m,h⟩ := q.after
  rw [prepareTrace,prepareTrace,generator_public p q sp a b g k,one_public i j (by rw [x,y,sp]),
    mulArgs_public l m (f.trans h.symm)]

end Crypto.BlsSkToPk.X86_64
