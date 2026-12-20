import Proofs.KzgVerifyBlobKzgProof.ARMCalcPrepare

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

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


open Wrapper.Follow
variable {c : Calculation}

structure AtCalc (l : Layout) (v : Input) (base : Address) (fast : Bool) (a s : State) (c : Calculation) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (callPC c)
  regs : Registers l (stack a) s false
  step : Progress l v fast a s
  cm : Commitment l v (memory s)
  polynomial : PolynomialAt l v (memory s)
  z : c = .evaluate → Z l v (memory s)
  header : (memory s).read64 l.temp.base = requiredHeader c
  actual : calcParameters l c s

theorem Calculate.atCalc (p : Entry l v base a) (h : Calculate l v base fast a s c) :
    AtCalc l v base fast a (arranged c s) c := by
  have w : Workspace l v := ⟨p.inputs.valid,h.step.room⟩
  have note := h.header p
  obtain ⟨trail,save⟩ := note.step p.inputs w
  have kept : Fixed fast a (arranged c s) := by
    have platform := h.step.fixed.platform
    refine ⟨?_,?_,?_,?_,?_⟩
    · cases c <;> simp (config := {decide := true}) [arranged,stored,Wrapper.Follow.sized,prefixed,
        Arm64.State.setPC,Arm64.State.setMem,Arm64.State.readReg64,Arm64.State.writeReg64,
        Arm64.RegFile.write,Arm64.RegFile.read] at platform ⊢
      all_goals exact platform
    · cases c <;> exact h.step.fixed.vectors
    · cases c <;> exact h.step.fixed.scalar
    · cases c <;> exact h.step.fixed.fpsr
    · cases c <;> exact h.step.fixed.threadPointer
  exact ⟨h.at_call,h.registers,⟨h.step.room,h.step.trail.trans trail,h.step.saved.trans save,kept⟩,
    note.commitment w h.cm,note.poly w h.poly,fun eq => note.z w (h.z eq),note.value,h.actual⟩

structure CalcLaunch (l : Layout) (v : Input) (base : Address) (fast : Bool) (a s : State) (c : Calculation) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 (delta c)
  sp : s.sp = (stack a).child
  link : s.readReg64 .lr = base + BitVec.ofNat 64 (returnPC c)
  actual : calcParameters l c s
  step : Progress l v fast a s
  cm : Commitment l v (memory s)
  polynomial : PolynomialAt l v (memory s)
  z : c = .evaluate → Z l v (memory s)
  header : (memory s).read64 l.temp.base = requiredHeader c
  settings : s.readReg64 .x19 = l.settings
  blob : s.readReg64 .x20 = l.blob
  commitment : s.readReg64 .x21 = l.commitment
  proof : s.readReg64 .x22 = l.proof
  valid : s.readReg64 .x24 = l.valid
  area : s.readReg64 .x26 = l.worker.area
  poly : s.readReg64 .x25 = l.poly.base
  live : s.status = .Running

theorem AtCalc.launch (h : AtCalc l v base fast a s c) :
    CalcLaunch l v base fast a (entered c base s) c := by
  have z := h.step.fixed
  have sp : s.sp = (stack a).child := by
    rw [h.regs.sp,Stack.child,show (stack a).link = 0 by rfl]
    simp
  refine ⟨rfl,sp,rfl,?_,⟨h.step.room,h.step.trail,h.step.saved,z.platform,z.vectors,z.scalar,z.fpsr,z.threadPointer⟩,
    h.cm,h.polynomial,h.z,h.header,h.regs.settings,h.regs.blob,h.regs.commitment,h.regs.proof,h.regs.valid,h.regs.work.1,h.regs.work.2,h.regs.live⟩
  cases c <;> exact h.actual

#print axioms Calculate.atCalc
#print axioms AtCalc.launch

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
