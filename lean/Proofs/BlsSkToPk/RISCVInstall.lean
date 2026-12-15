import Proofs.BlsSkToPk.RISCVBlock
import Proofs.BlsSkToPk.Memory

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Crypto.BlsSkToPk.RISCV64

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)

def generatorDone (s : CPU) := copyPrefix (execute generatorSetup s) 12

theorem generator_done (s : CPU) (base : BitVec 64)
    (atSite : s.pc = base + 42#64)
    (sv : (⟨base + 25648#64,96⟩ : Region).Valid)
    (dv : (⟨s.reg 2#5 + 32#64,96⟩ : Region).Valid)
    (sep : (⟨s.reg 2#5 + 32#64,96⟩ : Region).Disjoint ⟨base + 25648#64,96⟩) :
    let t := generatorDone s
    t.mem = copyWords s.mem (s.reg 2#5 + 32#64) (base + 25648#64) 12 ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.pc = base + 76#64 ∧
    t.reg 18#5 = s.reg 18#5 := by
  let u := execute generatorSetup s
  obtain ⟨fromPtr,toPtr,mem,stack,next,ok,kept⟩ := generator_start s
  have literal : u.reg 29#5 = base + 25648#64 := by rw [fromPtr,atSite,BitVec.add_assoc]; rfl
  unfold generatorDone
  have h := block_effect true u ok (by unfold sourceBlock; rw [literal]; exact sv)
    (by unfold targetBlock; rw [toPtr]; exact dv)
    (by unfold sourceBlock targetBlock; rw [literal,toPtr]; exact sep)
  obtain ⟨m,st,last,output⟩ := h
  rw [literal,toPtr,mem] at m
  rw [next,atSite,BitVec.add_assoc,BitVec.add_assoc] at last
  exact ⟨m,st.trans stack,last,output.trans kept⟩

def oneDone (s : CPU) := copyPrefix (execute oneSetup s) 6

theorem one_done (s : CPU) (base : BitVec 64)
    (atSite : s.pc = base + 76#64)
    (sv : (⟨base + 25216#64,48⟩ : Region).Valid)
    (dv : (⟨s.reg 2#5 + 128#64,48⟩ : Region).Valid)
    (sep : (⟨s.reg 2#5 + 128#64,48⟩ : Region).Disjoint ⟨base + 25216#64,48⟩) :
    let t := oneDone s
    t.mem = copyWords s.mem (s.reg 2#5 + 128#64) (base + 25216#64) 6 ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.pc = base + 112#64 ∧
    t.reg 18#5 = s.reg 18#5 := by
  let u := execute oneSetup s
  obtain ⟨fromPtr,toPtr,mem,stack,next,ok,kept⟩ := one_start s
  have literal : u.reg 29#5 = base + 25216#64 := by rw [fromPtr,atSite,BitVec.add_assoc]; rfl
  unfold oneDone
  have h := block_effect false u ok (by unfold sourceBlock; rw [literal]; exact sv)
    (by unfold targetBlock; rw [toPtr]; exact dv)
    (by unfold sourceBlock targetBlock; rw [literal,toPtr]; exact sep)
  obtain ⟨m,st,last,output⟩ := h
  rw [literal,toPtr,mem] at m
  rw [next,atSite,BitVec.add_assoc,BitVec.add_assoc] at last
  exact ⟨m,st.trans stack,last,output.trans kept⟩

end Crypto.BlsSkToPk.RISCV64
