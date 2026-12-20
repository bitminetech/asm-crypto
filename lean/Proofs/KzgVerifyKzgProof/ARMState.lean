import Proofs.KzgVerifyKzgProof.ARMBypass
import Proofs.KzgVerifyKzgProof.ARMArgs
import Proofs.KzgVerifyKzgProof.Ready

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (argPC callPC returnPC arguments)

structure Registers (l : Layout) (k : Stack) (s : State) (first : Bool) : Prop where
  sp : s.sp = k.body
  settings : s.readReg64 .x19 = l.settings
  commitment : s.readReg64 .x20 = l.commitment
  z : s.readReg64 .x21 = l.z
  y : s.readReg64 .x22 = l.y
  proof : s.readReg64 .x23 = l.proof
  valid : s.readReg64 .x25 = l.valid
  work : if first then s.readReg64 .x24 = l.work else s.readReg64 .x26 = l.worker.area
  live : s.status = .Running

structure Progress (l : Layout) (v : Input) (fast : Bool) (a s : State) : Prop where
  room : required ≤ v.capacity
  trail : Trail l v (stack a) (memory a) (memory s)
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  fixed : BlsCoreVerify.ARM64.Stages.Fixed fast a s

structure Before (l : Layout) (v : Input) (base : Address) (fast : Bool) (a s : State) (c : Phase) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (argPC c)
  regs : Registers l (stack a) s (decide (c = .commitment))
  step : Progress l v fast a s
  ready : Ready l v (memory s) c

structure Resumed (l : Layout) (v : Input) (base : Address) (fast : Bool) (a s : State) (c : Phase) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (returnPC c)
  regs : Registers l (stack a) s false
  step : Progress l v fast a s
  ready : Ready l v (memory s) c
  parsed : Parsed l v (memory s) (s.readReg64 .x0) c

attribute [local irreducible] start

theorem Entry.before (p : Entry l v base a) (good : required ≤ v.capacity) :
    Before l v base fast a (testedA a) .commitment := by
  have pc := p.first_pc
  rw [if_pos good] at pc

  have vec : (testedA a).vregs = a.vregs := p.capture.vectors
  exact ⟨pc,⟨p.capture.stack,p.settings,p.commitment,p.z,p.y,p.proof,p.valid,p.scratch,
    p.capture.live.trans p.regs.live⟩,
    ⟨good,p.effect,fun _ _ => rfl,p.capture.platform,BlsXmd.ARM64.vector_registers vec,
      fun _ => vec,p.capture.fpsr,p.capture.threadPointer⟩,True.intro⟩

#print axioms Entry.before

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
