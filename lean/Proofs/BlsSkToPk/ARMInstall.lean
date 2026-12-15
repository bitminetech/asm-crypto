import Proofs.BlsSkToPk.ARMBlock
import Proofs.BlsSkToPk.Memory

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Crypto.BlsSkToPk.ARM64

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG1Neg.ARM64 (WordGrants copyRegion pairCode)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

def generatorDone (s : State) := runDecoded generatorCopy (runDecoded generatorSetup s)

theorem generator_done (s : State) (base : BitVec 64)
    (atSite : s.pc = base + 56#64)
    (sv : (⟨base + 32128#64,96⟩ : Region).Valid)
    (dv : (⟨s.sp + 32#64,96⟩ : Region).Valid)
    (rights : WordGrants s.mem (base + 32128#64) (s.sp + 32#64) 12)
    (sep : (⟨base + 32128#64,96⟩ : Region).Disjoint ⟨s.sp + 32#64,96⟩) :
    let t := generatorDone s
    t.mem = copyWords s.mem (s.sp + 32#64) (base + 32128#64) 12 ∧
    t.sp = s.sp ∧ t.status = s.status ∧ t.pc = base + 116#64 ∧
    t.readReg64 .x20 = s.readReg64 .x20 := by
  let u := runDecoded generatorSetup s
  obtain ⟨fromPtr,toPtr,mem,stack,next,ok,kept⟩ := generator_start s
  have literal : u.readReg64 .x11 = base + 32128#64 := by rw [fromPtr,atSite,BitVec.add_assoc]; rfl
  unfold generatorDone
  rw [copy_bytes.1]
  have h := block_effect 6 u (by rw [literal]; exact sv) (by rw [toPtr]; exact dv)
    (by rw [literal,toPtr]; exact sep) (by rw [literal,toPtr,mem]; exact rights)
  obtain ⟨m,st,status,last,output⟩ := h
  rw [literal,toPtr,mem] at m
  rw [next,atSite,BitVec.add_assoc,BitVec.add_assoc] at last
  exact ⟨m,st.trans stack,status.trans ok,last,output.trans kept⟩

def oneDone (s : State) := runDecoded oneCopy (runDecoded oneSetup s)

theorem one_done (s : State) (base : BitVec 64)
    (atSite : s.pc = base + 116#64)
    (sv : (⟨base + 31696#64,48⟩ : Region).Valid)
    (dv : (⟨s.sp + 128#64,48⟩ : Region).Valid)
    (rights : WordGrants s.mem (base + 31696#64) (s.sp + 128#64) 6)
    (sep : (⟨base + 31696#64,48⟩ : Region).Disjoint ⟨s.sp + 128#64,48⟩) :
    let t := oneDone s
    t.mem = copyWords s.mem (s.sp + 128#64) (base + 31696#64) 6 ∧
    t.sp = s.sp ∧ t.status = s.status ∧ t.pc = base + 152#64 ∧
    t.readReg64 .x20 = s.readReg64 .x20 := by
  let u := runDecoded oneSetup s
  obtain ⟨fromPtr,toPtr,mem,stack,next,ok,kept⟩ := one_start s
  have literal : u.readReg64 .x11 = base + 31696#64 := by rw [fromPtr,atSite,BitVec.add_assoc]; rfl
  unfold oneDone
  rw [copy_bytes.2]
  have h := block_effect 3 u (by rw [literal]; exact sv) (by rw [toPtr]; exact dv)
    (by rw [literal,toPtr]; exact sep) (by rw [literal,toPtr,mem]; exact rights)
  obtain ⟨m,st,status,last,output⟩ := h
  rw [literal,toPtr,mem] at m
  rw [next,atSite,BitVec.add_assoc,BitVec.add_assoc] at last
  exact ⟨m,st.trans stack,status.trans ok,last,output.trans kept⟩

end Crypto.BlsSkToPk.ARM64
