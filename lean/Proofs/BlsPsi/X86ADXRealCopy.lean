import Proofs.BlsPsi.X86ADXCapture
import Proofs.BlsFp2Mul.X86Copy

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.BlsFp12Conjugate.X86_64 (src dst copyWord Copied)

def coordinateOffset (y : Bool) : Val := if y then 96#64 else 0#64

def realSetup (y : Bool) : List Instr :=
  [moveAddress .rcx .rsp (coordinateOffset y) (if y then 5 else 4),moveAddress .rdx .rsp 192#64 8]

def realCode (y : Bool) : List Instr := realSetup y ++ (List.replicate 6 copyWord).flatten

def realSite (y : Bool) : Nat := if y then 284 else 149

theorem real_checked (y : Bool) : checkPacket (realSite y) (realCode y) = true := by cases y <;> decide +kernel

structure RealArguments (y : Bool) (s t : Cpu) : Prop where
  live : t.ms = none
  source : src t = s.regs.get .rsp+coordinateOffset y
  target : dst t = s.regs.get .rsp+192#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  pc : t.rip = s.rip+(if y then 13#64 else 12#64)
  saved : ∀ r, r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r

theorem real_arguments (y : Bool) (s : Cpu) (live : s.ms = none) :
    RealArguments y s (execute (realSetup y) s) := by
  change RealArguments y s
    (step (moveAddress .rdx .rsp 192#64 8) (step (moveAddress .rcx .rsp (coordinateOffset y) (if y then 5 else 4)) s))
  rw [show step (moveAddress .rcx .rsp (coordinateOffset y) (if y then 5 else 4)) s = _ from
    lea_reg s .rcx .rsp (coordinateOffset y) (if y then 5 else 4) live]
  rw [show step (moveAddress .rdx .rsp 192#64 8) _ = _ from lea_reg _ .rdx .rsp 192#64 8 (by exact live)]
  refine ⟨live,?_,?_,?_,rfl,?_,?_⟩
  · simp (config := {decide := true}) [src,Regs.get_set_ne,Regs.get_set_same]
  · simp (config := {decide := true}) [dst,Regs.get_set_ne,Regs.get_set_same]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · cases y <;> simp [BitVec.add_assoc] <;> rfl
  · intro r notSrc notDst
    simp [Regs.get_set_ne _ _ _ _ notSrc.symm,Regs.get_set_ne _ _ _ _ notDst.symm]

structure RealCopied (y : Bool) (s t : Cpu) : Prop where
  memory : byteView t.mem = copyWords (byteView s.mem) (s.regs.get .rsp+192#64) (s.regs.get .rsp+coordinateOffset y) 6
  pc : t.rip = s.rip+(if y then 97#64 else 96#64)
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none

theorem real_copied (y : Bool) (s : Cpu) (live : s.ms = none)
    (output : (copiedRegion (s.regs.get .rsp+192#64) 6).Valid)
    (input : (copiedRegion (s.regs.get .rsp+coordinateOffset y) 6).Valid)
    (separate : (copiedRegion (s.regs.get .rsp+192#64) 6).Disjoint
      (copiedRegion (s.regs.get .rsp+coordinateOffset y) 6)) :
    RealCopied y s (execute (realCode y) s) := by
  let t := execute (realSetup y) s
  have a : RealArguments y s t := real_arguments y s live
  have copied := Crypto.BlsFp2Mul.X86_64.copy_six t a.live (a.target.symm ▸ output)
    (a.source.symm ▸ input) (.inr (a.target.symm ▸ a.source.symm ▸ separate)) 6 (by decide)
  rw [realCode,execute_append]
  change RealCopied y s (execute _ t)
  refine ⟨?_,?_,copied.stack.trans a.stack,copied.live⟩
  · rw [copied.memory,a.memory,a.target,a.source]
  · rw [copied.pc,a.pc,BitVec.add_assoc]
    cases y <;> rfl

end Crypto.BlsPsi.X86_64.ADX
