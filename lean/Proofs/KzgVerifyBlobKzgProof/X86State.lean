import Proofs.KzgVerifyBlobKzgProof.Workspace
import Proofs.KzgVerifyBlobKzgProof.X86Bypass
import Proofs.KzgVerifyBlobKzgProof.X86Args
import Proofs.KzgVerifyBlobKzgProof.Ready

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

open Wrapper (argPC callPC returnPC arguments)

structure Registers (l : Layout) (k : Stack) (s : Cpu) (first : Bool) : Prop where
  sp : s.regs.get .rsp = k.body
  settings : s.regs.get .rbx = l.settings
  blob : s.regs.get .rbp = l.blob
  commitment : s.regs.get .r12 = l.commitment
  proof : s.regs.get .r13 = l.proof
  valid : s.regs.get .r15 = l.valid
  work : if first then s.regs.get .r14 = l.work else s.regs.get .r14 = l.poly.base
  live : s.ms = none

structure Progress (l : Layout) (v : Input) (a s : Cpu) : Prop where
  room : required ≤ v.capacity
  trail : Trail l v (stack a) (memory a) (memory s)
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame

structure Before (l : Layout) (v : Input) (base : Address) (a s : Cpu) (c : Phase) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (argPC c)
  regs : Registers l (stack a) s (decide (c = .commitment))
  step : Progress l v a s
  ready : Ready l v (memory s) c

structure Resumed (l : Layout) (v : Input) (base : Address) (a s : Cpu) (c : Phase) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (returnPC c)
  regs : Registers l (stack a) s false
  step : Progress l v a s
  ready : Ready l v (memory s) c
  parsed : Parsed l v (memory s) (s.regs.get .rax) c

attribute [local irreducible] start

theorem Entry.before (p : Entry l v base fast auth a) (good : required ≤ v.capacity) :
    Before l v base a (testedA a) .commitment := by
  have pc := p.first_pc
  rw [if_pos good] at pc

  have liveP : (prepared a).ms = none := p.capture.live
  obtain ⟨regs,_,mem,live⟩ := amount_effect (prepared a) liveP
  have same : memory (testedA a) = memory (start a) := by
    change byteView (sized (prepared a)).mem = _
    rw [mem]
    rfl
  refine ⟨pc,?_,⟨good,?_,?_⟩,True.intro⟩
  · have eq : (testedA a).regs = (prepared a).regs.set .rax 2097152 := regs
    constructor
    · rw [eq]; exact p.capture.stack
    · rw [eq]; exact p.settings
    · rw [eq]; exact p.blob
    · rw [eq]; exact p.commitment
    · rw [eq]; exact p.proof
    · rw [eq]; exact p.valid
    · change (testedA a).regs.get .r14 = l.work
      rw [eq]; exact p.scratch
    · exact live
  · rw [same]; exact p.effect
  · rw [same]; exact .refl _ _

#print axioms Entry.before

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
