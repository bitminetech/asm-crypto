import Proofs.BlsAggregateKeys.X86Prepare
import Proofs.BlsG1Mul.X86OneCopyGrants

namespace Crypto.BlsAggregateKeys.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants data_grants_append execute_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord fillZ fill_z)
open Crypto.BlsG1Mul.Standard.X86_64 (copyOne copy_one_grants parentTrace)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000

theorem initX_grants (s : Cpu) (live : s.ms = none)
    (sv : (⟨s.rip+37309#64,48⟩ : Region).Valid)
    (dv : (pointRegion (s.regs.get .rsp+0#64)).Valid)
    (sep : (pointRegion (s.regs.get .rsp+0#64)).Disjoint ⟨s.rip+37309#64,48⟩)
    (a : Authority)
    (read : ∀ i : Fin 6, ReadWord a (s.rip+37309#64+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (write : ∀ i : Fin 6, WriteWord a (s.regs.get .rsp+0#64+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    DataGrants a (startX ++ copyOne 6) s := by
  obtain ⟨src,dst,mem,sp,pc,ok,out,key,rem⟩ := first_start s live
  rw [data_grants_append]
  exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,
    copy_one_grants _ a ok (by rw [src];exact sv) (by rw [dst];exact dv)
      (by rw [src,dst];exact sep) (by rw [src];exact read) (by rw [dst];exact write) 6 (by decide)⟩

theorem initY_grants (s : Cpu) (live : s.ms = none)
    (sv : (⟨s.rip+37252#64,48⟩ : Region).Valid)
    (dv : (pointRegion (s.regs.get .rsp+48#64)).Valid)
    (sep : (pointRegion (s.regs.get .rsp+48#64)).Disjoint ⟨s.rip+37252#64,48⟩)
    (a : Authority)
    (read : ∀ i : Fin 6, ReadWord a (s.rip+37252#64+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (write : ∀ i : Fin 6, WriteWord a (s.regs.get .rsp+48#64+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    DataGrants a (startY ++ copyOne 6) s := by
  obtain ⟨src,dst,mem,sp,pc,ok,out,key,rem⟩ := second_start s live
  rw [data_grants_append]
  exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,
    copy_one_grants _ a ok (by rw [src];exact sv) (by rw [dst];exact dv)
      (by rw [src,dst];exact sep) (by rw [src];exact read) (by rw [dst];exact write) 6 (by decide)⟩

theorem initZ_grants (s : Cpu) (live : s.ms = none)
    (a : Authority) (w : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val))) :
    DataGrants a (startZ ++ fillZ 6) s := by
  obtain ⟨dst,zero,sp,pc,mem,ok,out,key,rem⟩ := clear_start s live
  rw [data_grants_append]
  exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,
    (fill_z _ a (s.regs.get .rsp) ok zero dst w 6 (by decide)).2⟩

theorem init_path (s : Cpu) (base : Val) (pc : s.rip = base + 40#64) (live : s.ms = none)
    (g : InitSpace (s.regs.get .rsp) (base + 37352#64)) (a : Authority)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base a)
    (read : ∀ i : Fin 6, ReadWord a (base+37352#64+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (w : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val))) :
    LinkedReplay (mainFamily base) a s (parentTrace setup s) (prepared s) := by
  obtain ⟨k,n,o,p,m,r,l⟩ := first_effect s live
  have lit : (step firstKey s).rip + 37309#64 = base + 37352#64 := by
    rw [p,pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨mx,sx,lx,px,ox,kx,nx⟩ := initX_effect _ l (by rw [lit];exact g.valid)
    (by rw [r,BitVec.add_zero];exact g.first) (by rw [lit,r,BitVec.add_zero];exact g.x)
  have mid : (initX (step firstKey s)).rip + 37252#64 = base + 37352#64 := by
    rw [px,p,pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨my,sy,ly,py,oy,ky,ny⟩ := initY_effect _ lx (by rw [mid];exact g.valid)
    (by rw [sx,r];exact g.second) (by rw [mid,sx,r];exact g.y)
  have gx := initX_grants _ l (by rw [lit];exact g.valid)
    (by rw [r,BitVec.add_zero];exact g.first) (by rw [lit,r,BitVec.add_zero];exact g.x)
    a (by rw [lit];exact read) (by
      rw [r,BitVec.add_zero]
      exact fun i => w ⟨i.val,by omega⟩)
  have gy := initY_grants _ lx (by rw [mid];exact g.valid)
    (by rw [sx,r];exact g.second) (by rw [mid,sx,r];exact g.y) a (by rw [mid];exact read) (by
      rw [sx,r]
      intro i
      have addr : 48#64 + BitVec.ofNat 64 (8 * (i.val : Nat)) =
          BitVec.ofNat 64 (8 * (6 + i.val)) := by revert i;decide +kernel
      rw [BitVec.add_assoc,addr]
      exact w ⟨6 + i.val,by omega⟩)
  have gz := initZ_grants _ ly a (by rw [sy,sx,r];exact w)
  have grant : DataGrants a setup s := by
    have decomp : setup = firstKey :: (((startX ++ copyOne 6) ++ (startY ++ copyOne 6)) ++
        (startZ ++ fillZ 6)) := by rw [setup_bytes,initCode];simp only [List.append_assoc]
    rw [decomp]
    refine ⟨⟨[],rfl,by simp⟩,?_⟩
    simp only [data_grants_append,execute_append] at gx gy gz ⊢
    exact ⟨⟨gx,gy⟩,gz⟩
  rw [← prepared_code]
  exact fragment_replay fragments.2.1 pc code authority grant (by
    rw [prepared_code];exact (prepare_effect s base pc live g a w).2.2.2.1)

end Crypto.BlsAggregateKeys.X86_64
