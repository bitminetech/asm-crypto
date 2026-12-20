import Proofs.KzgVerifyBlobKzgProof.ARMArrange

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


structure Launched (l : Layout) (v : Input) (base : Address) (fast : Bool) (a s : State) (c : Phase) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 (delta c)
  sp : s.sp = (stack a).child
  link : s.readReg64 .lr = base + BitVec.ofNat 64 (returnPC c)
  actual : parameters l base c s
  step : Progress l v fast a s
  ready : Ready l v (memory s) c
  settings : s.readReg64 .x19 = l.settings
  blob : s.readReg64 .x20 = l.blob
  commitment : s.readReg64 .x21 = l.commitment
  proof : s.readReg64 .x22 = l.proof
  valid : s.readReg64 .x24 = l.valid
  area : s.readReg64 .x26 = l.worker.area
  poly : s.readReg64 .x25 = l.poly.base
  live : s.status = .Running

theorem AtCall.launch (h : AtCall l v base fast a s c) :
    Launched l v base fast a (entered c base s) c := by
  have z := h.step.fixed
  have sp : s.sp = (stack a).child := by
    rw [h.regs.sp,Stack.child,show (stack a).link = 0 by rfl]
    simp
  refine ⟨rfl,sp,rfl,?_,⟨h.step.room,h.step.trail,h.step.saved,z.platform,z.vectors,z.scalar,z.fpsr,z.threadPointer⟩,
    h.ready,h.regs.settings,h.regs.blob,h.regs.commitment,h.regs.proof,h.regs.valid,h.regs.work.1,h.regs.work.2,h.regs.live⟩
  cases c <;> exact h.actual

#print axioms AtCall.launch

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
