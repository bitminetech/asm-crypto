import Proofs.BlsAggregateKeys.X86Install

namespace Crypto.BlsAggregateKeys.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.X86_64 (WriteWord)
open Crypto.X86_64 (byteView)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

def prepared (s : Cpu) := initZ (initY (initX (step firstKey s)))

theorem prepared_code (s : Cpu) : execute setup s = prepared s := by
  rw [setup_bytes,show firstKey :: initCode = [firstKey] ++ initCode by rfl,execute_append,initCode]
  simp only [execute_append]
  rfl

structure InitSpace (sp one : Val) : Prop where
  valid : (⟨one,48⟩ : Region).Valid
  first : (pointRegion sp).Valid
  second : (pointRegion (sp + 48#64)).Valid
  x : (pointRegion sp).Disjoint ⟨one,48⟩
  y : (pointRegion (sp + 48#64)).Disjoint ⟨one,48⟩

theorem prepare_effect (s : Cpu) (base : Val) (pc : s.rip = base + 40#64) (live : s.ms = none)
    (g : InitSpace (s.regs.get .rsp) (base + 37352#64))
    (a : Authority) (w : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val))) :
    let t := prepared s
    byteView t.mem = install (byteView s.mem) (s.regs.get .rsp) (base + 37352#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = base + 207#64 ∧ t.ms = none ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 + s.regs.get .rbx ∧
    t.regs.get .r13 = s.regs.get .r13 := by
  obtain ⟨k,n,o,p,m,r,l⟩ := first_effect s live
  have lit : (step firstKey s).rip + 37309#64 = base + 37352#64 := by
    rw [p,pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨mx,sx,lx,px,ox,kx,nx⟩ := initX_effect _ l (by rw [lit];exact g.valid)
    (by rw [r,BitVec.add_zero];exact g.first) (by rw [lit,r,BitVec.add_zero];exact g.x)
  have mid : (initX (step firstKey s)).rip + 37252#64 = base + 37352#64 := by
    rw [px,p,pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨my,sy,ly,py,oy,ky,ny⟩ := initY_effect _ lx (by rw [mid];exact g.valid)
    (by rw [sx,r];exact g.second) (by rw [mid,sx,r];exact g.y)
  obtain ⟨mz,sz,lz,pz,oz,kz,nz⟩ := initZ_effect _ ly a (by rw [sy,sx,r];exact w)
  refine ⟨?_,sz.trans (sy.trans (sx.trans r)),?_,lz,oz.trans (oy.trans (ox.trans o)),
    kz.trans (ky.trans (kx.trans k)),nz.trans (ny.trans (nx.trans n))⟩
  · rw [prepared,mz,my,mx,sy,sx,mid,lit,m,r,BitVec.add_zero];rfl
  · rw [prepared,pz,py,px,p,pc]
    simp only [BitVec.add_assoc]
    rfl

end Crypto.BlsAggregateKeys.X86_64
