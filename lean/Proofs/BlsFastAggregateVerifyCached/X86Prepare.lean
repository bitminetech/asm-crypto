import Proofs.BlsFastAggregateVerifyCached.X86Install

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open Crypto.BlsAggregateKeys (install)
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.X86_64 (WriteWord)
open Crypto.X86_64 (byteView)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000


def prepared (s : Cpu) := initZ (initY (initX s))

theorem prepared_code (s : Cpu) : execute initCode s = prepared s := by
  simp only [initCode,execute_append]
  rfl

structure InitSpace (sp one : Val) : Prop where
  valid : (⟨one,48⟩ : Region).Valid
  first : (pointRegion sp).Valid
  second : (pointRegion (sp + 48#64)).Valid
  x : (pointRegion sp).Disjoint ⟨one,48⟩
  y : (pointRegion (sp + 48#64)).Disjoint ⟨one,48⟩

theorem prepare_effect (s : Cpu) (base : Val) (pc : s.rip = base + 113#64) (live : s.ms = none)
    (g : InitSpace (s.regs.get .rsp) (base + 21576#64))
    (a : Authority) (w : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val))) :
    let t := prepared s
    byteView t.mem = install (byteView s.mem) (s.regs.get .rsp) (base + 21576#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = base + 277#64 ∧ t.ms = none ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .rbx = s.regs.get .rbx := by
  have lit : s.rip + 21463#64 = base + 21576#64 := by rw [pc,BitVec.add_assoc];rfl
  obtain ⟨mx,sx,lx,px,ox,kx,nx,bx⟩ := initX_effect s live (by rw [lit];exact g.valid)
    (by rw [BitVec.add_zero];exact g.first) (by rw [lit,BitVec.add_zero];exact g.x)
  have mid : (initX s).rip + 21406#64 = base + 21576#64 := by
    rw [px,pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨my,sy,ly,py,oy,ky,ny,by'⟩ := initY_effect _ lx (by rw [mid];exact g.valid)
    (by rw [sx];exact g.second) (by rw [mid,sx];exact g.y)
  obtain ⟨mz,sz,lz,pz,oz,kz,nz,bz⟩ := initZ_effect _ ly a (by rw [sy,sx];exact w)
  refine ⟨?_,sz.trans (sy.trans sx),?_,lz,oz.trans (oy.trans ox),
    kz.trans (ky.trans kx),nz.trans (ny.trans nx),bz.trans (by'.trans bx)⟩
  · rw [prepared,mz,my,mx,sy,sx,mid,lit,BitVec.add_zero];rfl
  · rw [prepared,pz,py,px,pc]
    simp only [BitVec.add_assoc]
    rfl

#print axioms prepared_code
#print axioms prepare_effect

end Crypto.BlsFastAggregateVerifyCached.X86_64
