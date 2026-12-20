import Proofs.KzgVerifyImpl.Push
import Proofs.KzgVerifyBlobKzgProof.X86Arrange

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (callPC returnPC delta target call callPush)


def entered (c : Phase) (fast : Bool) (s : Cpu) := X86.step (call c fast) s

def Targets (base : Val) (fast : Bool) :=
  ∀ c, canonical (target c fast base) = true


structure Launched (l : Layout) (v : Input) (base : Address) (fast : Bool) (a s : Cpu) (c : Phase) : Prop where
  pc : s.rip = target c fast base
  sp : s.regs.get .rsp = (stack a).child
  link : s.mem.readSize .q (s.regs.get .rsp) = base + BitVec.ofNat 64 (returnPC c)
  actual : parameters l base c s
  step : Progress l v a s
  ready : Ready l v (memory s) c
  settings : s.regs.get .rbx = l.settings
  blob : s.regs.get .rbp = l.blob
  commitment : s.regs.get .r12 = l.commitment
  proof : s.regs.get .r13 = l.proof
  valid : s.regs.get .r15 = l.valid
  poly : s.regs.get .r14 = l.poly.base
  live : s.ms = none

theorem AtCall.launch (p : Entry l v base fast auth a) (h : AtCall l v base a s c)
    (targets : Targets base fast) : Launched l v base fast a (entered c fast s) c := by
  let u := entered c fast s
  have addr : s.regs.get .rsp - 8#64 = (stack a).child := by rw [h.regs.sp]; rfl
  have entered_eq := Wrapper.call_effect fast c s h.pc h.regs.live (targets c)
  have eq : u.regs = s.regs.set .rsp (stack a).child := by
    unfold u entered
    rw [entered_eq,addr]
  have push : u.mem = s.mem.writeSize .q (stack a).child (base + BitVec.ofNat 64 (returnPC c)) := by
    unfold u entered
    rw [entered_eq,addr,(Wrapper.call_offsets c).1]
  have stackEq : u.regs.get .rsp = (stack a).child := by rw [eq,Regs.get_set_same]
  have changed : memory u = (memory s).write64 (stack a).child (base + BitVec.ofNat 64 (returnPC c)) := by
    unfold memory
    rw [push,Crypto.X86_64.byteView_write64]
  have outside : ∀ x, ¬(stack a).returnSlot.Contains x → (memory u).cells x = (memory s).cells x := by
    rw [changed]
    exact BlsPairingCheck.outside_store _ _ (VerifyImpl.return_valid p.inputs.room)
  have ac : Retained (memory s) (memory u) := by rw [changed];exact .store _ _ _
  have patch : VerifyImpl.Update l.worker (stack a) c.slot (memory s) (memory u) :=
    VerifyImpl.Update.link (p.inputs.outer h.step.room) ac outside
  have trail := Trail.stack p.inputs ac (fun x out => outside x fun hit => out (Stack.link_in p.inputs.room x hit))
  change Launched l v base fast a u c
  refine ⟨?_,stackEq,?_,?_,⟨h.step.room,h.step.trail.trans trail,h.step.saved.trans
    (fun x hit => outside x fun z => Stack.link_local p.inputs.room x ⟨z,hit⟩)⟩,
    h.ready.keep (p.inputs.valid.worker h.step.room) patch,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold u entered;rw [entered_eq]
  · rw [push,stackEq,Crypto.X86_64.read64_write64]
  · have r := h.actual
    cases c <;> simpa (config := {decide := true}) [parameters,eq,Regs.get_set_ne] using r
  · rw [eq];exact h.regs.settings
  · rw [eq];exact h.regs.blob
  · rw [eq];exact h.regs.commitment
  · rw [eq];exact h.regs.proof
  · rw [eq];exact h.regs.valid
  · rw [eq];exact h.regs.work
  · unfold u entered;rw [entered_eq];exact h.regs.live

#print axioms AtCall.launch

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
