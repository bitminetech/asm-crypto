import Proofs.KzgVerifyKzgProof.RISCVBypass
import Proofs.KzgVerifyKzgProof.RISCVArgs
import Proofs.KzgVerifyKzgProof.Ready

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (argPC callPC returnPC arguments)

structure Registers (l : Layout) (k : Stack) (s : CPU) (first : Bool) : Prop where
  sp : s.reg 2#5 = k.body
  settings : s.reg 9 = l.settings
  commitment : s.reg 18 = l.commitment
  z : s.reg 19 = l.z
  y : s.reg 20 = l.y
  proof : s.reg 21 = l.proof
  valid : s.reg 23 = l.valid
  work : if first then s.reg 22 = l.work else s.reg 24 = l.worker.area

structure Progress (l : Layout) (v : Input) (a s : CPU) : Prop where
  room : required ≤ v.capacity
  trail : Trail l v (stack a) (memory a) (memory s)
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  fixed : BlsXmd.RISCV64.Plain a s

structure Before (l : Layout) (v : Input) (base : Address) (a s : CPU) (c : Phase) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (argPC c)
  regs : Registers l (stack a) s (decide (c = .commitment))
  step : Progress l v a s
  ready : Ready l v (memory s) c

structure Resumed (l : Layout) (v : Input) (base : Address) (a s : CPU) (c : Phase) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (returnPC c)
  regs : Registers l (stack a) s false
  step : Progress l v a s
  ready : Ready l v (memory s) c
  parsed : Parsed l v (memory s) (s.reg 10#5) c

attribute [local irreducible] start

theorem Entry.before (p : Entry l v base a) (good : required ≤ v.capacity) :
    Before l v base a (testedA a) .commitment := by
  have pc := p.first_pc
  rw [if_pos good] at pc

  refine ⟨pc,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨good,p.effect,fun _ _ => rfl,⟨?_,?_⟩⟩,True.intro⟩
  · simpa (config := {decide := true}) [testedA,firstTest,prepared,Wrapper.moved,CPU.reg,CPU.put,stack,Stack.body] using p.capture.stack
  · simpa (config := {decide := true}) [testedA,firstTest,prepared,Wrapper.moved,CPU.reg,CPU.put,stack,Stack.body] using p.settings
  · simpa (config := {decide := true}) [testedA,firstTest,prepared,Wrapper.moved,CPU.reg,CPU.put,stack,Stack.body] using p.commitment
  · simpa (config := {decide := true}) [testedA,firstTest,prepared,Wrapper.moved,CPU.reg,CPU.put,stack,Stack.body] using p.z
  · simpa (config := {decide := true}) [testedA,firstTest,prepared,Wrapper.moved,CPU.reg,CPU.put,stack,Stack.body] using p.y
  · simpa (config := {decide := true}) [testedA,firstTest,prepared,Wrapper.moved,CPU.reg,CPU.put,stack,Stack.body] using p.proof
  · simpa (config := {decide := true}) [testedA,firstTest,prepared,Wrapper.moved,CPU.reg,CPU.put,stack,Stack.body] using p.valid
  · change (testedA a).reg 22 = l.work
    simpa (config := {decide := true}) [testedA,firstTest,CPU.reg,CPU.put] using p.scratch
  · simpa (config := {decide := true}) [testedA,firstTest,prepared,Wrapper.moved,CPU.reg,CPU.put,stack,Stack.body] using p.capture.gp
  · simpa (config := {decide := true}) [testedA,firstTest,prepared,Wrapper.moved,CPU.reg,CPU.put,stack,Stack.body] using p.capture.tp

#print axioms Entry.before

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
