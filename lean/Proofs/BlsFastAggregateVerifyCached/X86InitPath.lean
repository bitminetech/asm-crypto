import Proofs.BlsFastAggregateVerifyCached.X86Prepare
import Proofs.BlsG1Mul.X86OneCopyGrants

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord fillZ fill_z)
open Crypto.BlsG1Mul.Standard.X86_64 (copyOne copy_one_grants parentTrace)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000

theorem initX_grants (s : Cpu) (live : s.ms = none)
    (sv : (⟨s.rip+21463#64,48⟩ : Region).Valid)
    (dv : (pointRegion (s.regs.get .rsp+0#64)).Valid)
    (sep : (pointRegion (s.regs.get .rsp+0#64)).Disjoint ⟨s.rip+21463#64,48⟩)
    (a : Authority)
    (read : ∀ i : Fin 6, ReadWord a (s.rip+21463#64+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (write : ∀ i : Fin 6, WriteWord a (s.regs.get .rsp+0#64+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    DataGrants a (startX ++ copyOne 6) s := by
  obtain ⟨src,dst,mem,sp,pc,ok,out,key,rem,_⟩ := first_start s live
  rw [data_grants_append]
  exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,
    copy_one_grants _ a ok (by rw [src];exact sv) (by rw [dst];exact dv)
      (by rw [src,dst];exact sep) (by rw [src];exact read) (by rw [dst];exact write) 6 (by decide)⟩

theorem initY_grants (s : Cpu) (live : s.ms = none)
    (sv : (⟨s.rip+21406#64,48⟩ : Region).Valid)
    (dv : (pointRegion (s.regs.get .rsp+48#64)).Valid)
    (sep : (pointRegion (s.regs.get .rsp+48#64)).Disjoint ⟨s.rip+21406#64,48⟩)
    (a : Authority)
    (read : ∀ i : Fin 6, ReadWord a (s.rip+21406#64+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (write : ∀ i : Fin 6, WriteWord a (s.regs.get .rsp+48#64+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    DataGrants a (startY ++ copyOne 6) s := by
  obtain ⟨src,dst,mem,sp,pc,ok,out,key,rem,_⟩ := second_start s live
  rw [data_grants_append]
  exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,
    copy_one_grants _ a ok (by rw [src];exact sv) (by rw [dst];exact dv)
      (by rw [src,dst];exact sep) (by rw [src];exact read) (by rw [dst];exact write) 6 (by decide)⟩

theorem initZ_grants (s : Cpu) (live : s.ms = none)
    (a : Authority) (w : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val))) :
    DataGrants a (startZ ++ fillZ 6) s := by
  obtain ⟨dst,zero,sp,pc,mem,ok,out,key,rem,_⟩ := clear_start s live
  rw [data_grants_append]
  exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,
    (fill_z _ a (s.regs.get .rsp) ok zero dst w 6 (by decide)).2⟩


theorem init_grants (s : Cpu) (base : Val) (pc : s.rip = base + 113#64) (live : s.ms = none)
    (g : InitSpace (s.regs.get .rsp) (base + 21576#64)) (a : Authority)
    (read : ∀ i : Fin 6, ReadWord a (base+21576#64+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (w : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val))) :
    DataGrants a initCode s := by
  have lit : s.rip + 21463#64 = base + 21576#64 := by rw [pc,BitVec.add_assoc];rfl
  obtain ⟨mx,sx,lx,px,ox,kx,nx,bx⟩ := initX_effect s live (by rw [lit];exact g.valid)
    (by rw [BitVec.add_zero];exact g.first) (by rw [lit,BitVec.add_zero];exact g.x)
  have mid : (initX s).rip + 21406#64 = base + 21576#64 := by
    rw [px,pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨my,sy,ly,py,oy,ky,ny,by'⟩ := initY_effect _ lx (by rw [mid];exact g.valid)
    (by rw [sx];exact g.second) (by rw [mid,sx];exact g.y)
  have gx := initX_grants s live (by rw [lit];exact g.valid)
    (by rw [BitVec.add_zero];exact g.first) (by rw [lit,BitVec.add_zero];exact g.x)
    a (by rw [lit];exact read) (by
      rw [BitVec.add_zero]
      exact fun i => w ⟨i.val,by omega⟩)
  have gy := initY_grants _ lx (by rw [mid];exact g.valid)
    (by rw [sx];exact g.second) (by rw [mid,sx];exact g.y) a (by rw [mid];exact read) (by
      rw [sx]
      intro i
      have addr : 48#64 + BitVec.ofNat 64 (8 * (i.val : Nat)) =
          BitVec.ofNat 64 (8 * (6 + i.val)) := by revert i;decide +kernel
      rw [BitVec.add_assoc,addr]
      exact w ⟨6 + i.val,by omega⟩)
  have gz := initZ_grants _ ly a (by rw [sy,sx];exact w)

  have decomp : initCode = ((startX ++ copyOne 6) ++ (startY ++ copyOne 6)) ++
      (startZ ++ fillZ 6) := by simp only [initCode,List.append_assoc]
  rw [decomp]
  simp only [data_grants_append,execute_append] at gx gy gz ⊢
  exact ⟨⟨gx,gy⟩,gz⟩

#print axioms initX_grants
#print axioms initY_grants
#print axioms initZ_grants
#print axioms init_grants

end Crypto.BlsFastAggregateVerifyCached.X86_64
