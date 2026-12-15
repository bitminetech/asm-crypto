import Proofs.BlsSkToPk.X86Block
import Proofs.BlsSkToPk.Memory

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Crypto.BlsSkToPk.X86_64

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg (copyRegion)

def generatorDone (s : Cpu) := execute generatorCopy (execute generatorSetup s)

theorem generator_done (s : Cpu) (base : BitVec 64) (live : s.ms = none)
    (atSite : s.rip = base + 44#64)
    (sv : (⟨base + 39320#64,96⟩ : Region).Valid)
    (dv : (⟨s.regs.get .rsp + 32#64,96⟩ : Region).Valid)
    (sep : (⟨base + 39320#64,96⟩ : Region).Disjoint ⟨s.regs.get .rsp + 32#64,96⟩) :
    let t := generatorDone s
    (byteView t.mem) = copyWords (byteView s.mem) (s.regs.get .rsp + 32#64) (base + 39320#64) 12 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ t.rip = base + 228#64 ∧
    t.regs.get .rbp = s.regs.get .rbp := by
  let u := execute generatorSetup s
  obtain ⟨fromPtr,toPtr,mem,stack,next,ok,kept⟩ := generator_start s live
  have literal : u.regs.get .rcx = base + 39320#64 := by rw [fromPtr,atSite,BitVec.add_assoc]; rfl
  unfold generatorDone
  have h := xy_effect u ok (by rw [literal]; exact sv)
    (by rw [toPtr]; exact dv) (by rw [literal,toPtr]; exact sep)
  obtain ⟨m,st,status,last,output⟩ := h
  rw [literal,toPtr,mem] at m
  rw [next,atSite,BitVec.add_assoc,BitVec.add_assoc] at last
  exact ⟨m,st.trans stack,status,last,output.trans kept⟩

def oneDone (s : Cpu) := execute oneCopy (execute oneSetup s)

theorem one_done (s : Cpu) (base : BitVec 64) (live : s.ms = none)
    (atSite : s.rip = base + 228#64)
    (sv : (⟨base + 38888#64,48⟩ : Region).Valid)
    (dv : (⟨s.regs.get .rsp + 128#64,144⟩ : Region).Valid)
    (sep : (⟨s.regs.get .rsp + 128#64,144⟩ : Region).Disjoint ⟨base + 38888#64,48⟩) :
    let t := oneDone s
    (byteView t.mem) = copyWords (byteView s.mem) (s.regs.get .rsp + 128#64) (base + 38888#64) 6 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ t.rip = base + 289#64 ∧
    t.regs.get .rbp = s.regs.get .rbp := by
  let u := execute oneSetup s
  obtain ⟨fromPtr,toPtr,mem,stack,next,ok,kept⟩ := one_start s live
  have literal : u.regs.get .rcx = base + 38888#64 := by rw [fromPtr,atSite,BitVec.add_assoc]; rfl
  unfold oneDone
  have h := one_effect u ok (by rw [literal]; exact sv)
    (by rw [toPtr]; exact dv) (by rw [literal,toPtr]; exact sep)
  obtain ⟨m,st,status,last,output⟩ := h
  rw [literal,toPtr,mem] at m
  rw [next,atSite,BitVec.add_assoc,BitVec.add_assoc] at last
  exact ⟨m,st.trans stack,status,last,output.trans kept⟩

end Crypto.BlsSkToPk.X86_64
