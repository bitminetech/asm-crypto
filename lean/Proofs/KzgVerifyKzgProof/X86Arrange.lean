import Proofs.KzgVerifyKzgProof.X86Prepare

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.X86_64.Stages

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
open Crypto.KzgVerifyKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (arguments argsLog callPC)

structure AtCall (l : Layout) (v : Input) (base : Address) (a s : Cpu) (c : Phase) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (callPC c)
  regs : Registers l (stack a) s false
  step : Progress l v a s
  ready : Ready l v (memory s) c
  actual : parameters l c s

theorem Before.arrange (p : Entry l v base fast auth a) (h : Before l v base a s c) :
    AtCall l v base a (arguments c s) c := by
  have mem : memory (arguments c s) = memory s := by cases c <;> simp only [memory,arguments]
  refine ⟨h.at_call,h.registers,?_,by rw [mem]; exact h.ready,h.parameters p⟩
  refine ⟨h.step.room,by rw [mem];exact h.step.trail,by rw [mem];exact h.step.saved⟩

def ArgumentRead (auth : Authority) (a : Cpu) : Prop :=
  ∀ p, DataByte (rd (a.regs.get .rsp + 8#64)) p → canonical p = true ∧ auth.readable p

theorem Before.args (p : Entry l v base fast auth a) (h : Before l v base a s c) (read : ArgumentRead auth a) :
    LinkedReplay (profileWrapperFamily fast base) auth s (argsLog c s) (arguments c s) :=
  Wrapper.args_linked c h.pc h.regs.live (p.image _ h.step.trail.toEffect) p.code (by
    intro _
    have addr : s.regs.get .rsp + 64 = a.regs.get .rsp + 8#64 := by
      rw [h.regs.sp]
      unfold stack Stack.body
      bv_omega
    rw [addr]
    exact read)

theorem Before.args_pair (p : Entry l v base fast auth a) (q : Entry l v base fast right b)
    (h : Before l v base a s c) (g : Before l v base b t c)
    (sp : a.regs.get .rsp = b.regs.get .rsp) (r : ArgumentRead auth a) (u : ArgumentRead right b) :
    ∃ e, List.length e ≤ 5 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e (arguments c s) ∧
      LinkedReplay (profileWrapperFamily fast base) right t e (arguments c t) := by
  have eq : argsLog c s = argsLog c t := by
    cases c <;> simp only [argsLog,Wrapper.argRows,h.pc,g.pc,h.regs.sp,g.regs.sp,stack,Stack.body,sp]
  refine ⟨_,?_,h.args p r,by rw [eq];exact g.args q u⟩
  cases c
  · exact (by decide : 3 ≤ 5)
  · exact (by decide : 2 ≤ 5)
  · exact (by decide : 2 ≤ 5)
  · exact (by decide : 2 ≤ 5)
  · exact (by decide : 3 ≤ 5)

#print axioms Before.arrange
#print axioms Before.args
#print axioms Before.args_pair

end Crypto.Kzg.VerifyKzgProof.X86_64.Stages
