import Proofs.KzgVerifyBlobKzgProof.X86Prepare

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

open Wrapper (arguments argsLog callPC)

structure AtCall (l : Layout) (v : Input) (base : Address) (a s : Cpu) (c : Phase) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (callPC c)
  regs : Registers l (stack a) s false
  step : Progress l v a s
  ready : Ready l v (memory s) c
  actual : parameters l base c s

theorem Before.arrange (h : Before l v base a s c) :
    AtCall l v base a (arguments c s) c := by
  have mem : memory (arguments c s) = memory s := by cases c <;> simp only [memory,arguments]
  refine ⟨h.at_call,h.registers,?_,by rw [mem]; exact h.ready,h.parameters⟩
  refine ⟨h.step.room,by rw [mem];exact h.step.trail,by rw [mem];exact h.step.saved⟩

theorem Before.args (p : Entry l v base fast auth a) (h : Before l v base a s c) :
    LinkedReplay (profileWrapperFamily fast base) auth s (argsLog c s) (arguments c s) :=
  Wrapper.args_linked c h.pc h.regs.live (p.image _ h.step.trail.toEffect) p.code

theorem Before.args_pair (p : Entry l v base fast auth a) (q : Entry l v base fast right b)
    (h : Before l v base a s c) (g : Before l v base b t c) :
    ∃ e, List.length e ≤ 5 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e (arguments c s) ∧
      LinkedReplay (profileWrapperFamily fast base) right t e (arguments c t) := by
  have eq : argsLog c s = argsLog c t := by
    rw [argsLog,argsLog,h.pc,g.pc]
  refine ⟨_,?_,h.args p,by rw [eq];exact g.args q⟩
  cases c
  · exact (by decide : 3 ≤ 5)
  · exact (by decide : 3 ≤ 5)
  · exact (by decide : 2 ≤ 5)
  · exact (by decide : 3 ≤ 5)

#print axioms Before.arrange
#print axioms Before.args
#print axioms Before.args_pair

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
