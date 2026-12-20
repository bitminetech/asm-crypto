import Proofs.BlsFp2NegLegacy.X86Code
import Proofs.BlsFp2MulNr.X86Copy
import Proofs.BlsFp2Neg.X86Entry

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
namespace Crypto.BlsFp2NegLegacy.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (argOffset argLength lea_reg)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.X86_64 (src dst Copied)
open Crypto.BlsFp2MulNr.X86_64 (copy copy_prefix)

def setupCopy (high : Bool) : List Instr :=
  [⟨.lea .q .rcx (fromReg .rbp (argOffset high)), 4⟩, ⟨.lea .q .rdx (fromReg .rsp 0), 4⟩]

def setupCall (high : Bool) : List Instr :=
  [⟨.lea .q .rdi (fromReg .rsp 0), 4⟩,
   ⟨.lea .q .rsi (fromReg .rbx (argOffset high)), if high then 4 else 3⟩]

theorem prepare_split (high : Bool) :
    prepare high = setupCopy high ++ copy ++ setupCall high := by cases high <;> rfl

def operand (high : Bool) (s : Cpu) : Val := s.regs.get .rbp + argOffset high

theorem start_copy (high : Bool) (s : Cpu) (live : s.ms = none) :
    let t := execute (setupCopy high) s
    src t = operand high s ∧ dst t = s.regs.get .rsp ∧ t.mem = s.mem ∧
    t.rip = s.rip + 8#64 ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rbp = s.regs.get .rbp := by
  simp (config := {decide := true}) [setupCopy, execute, lea_reg, live, src, dst, operand,
    Regs.get_set_ne, BitVec.add_assoc]

theorem setup_call (high : Bool) (s : Cpu) (live : s.ms = none) :
    let t := execute (setupCall high) s
    t.regs.get .rdi = s.regs.get .rsp ∧ t.regs.get .rsi = s.regs.get .rbx + argOffset high ∧
    t.mem = s.mem ∧ t.rip = s.rip + argLength high ∧ t.ms = none ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp := by
  cases high <;>
    simp (config := {decide := true}) [setupCall, execute, lea_reg, live, argLength, argOffset,
      Regs.get_set_ne, BitVec.add_assoc]

structure Prepared (high : Bool) (s t : Cpu) : Prop where
  input : t.regs.get .rdi = s.regs.get .rsp
  output : t.regs.get .rsi = s.regs.get .rbx + argOffset high
  memory : byteView t.mem = copyWords (byteView s.mem) (s.regs.get .rsp) (operand high s) 6
  pc : t.rip = s.rip + (if high then 100#64 else 99#64)
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  savedResult : t.regs.get .rbx = s.regs.get .rbx
  savedInput : t.regs.get .rbp = s.regs.get .rbp

theorem prepare_effect (high : Bool) (s : Cpu) (live : s.ms = none)
    (stack : (copiedRegion (s.regs.get .rsp) 6).Valid)
    (input : (copiedRegion (operand high s) 6).Valid)
    (separate : (copiedRegion (s.regs.get .rsp) 6).Disjoint (copiedRegion (operand high s) 6)) :
    Prepared high s (execute (prepare high) s) := by
  let t := execute (setupCopy high) s
  let u := execute copy t
  obtain ⟨source, target, mem, pc, running, sp, res, arg⟩ := start_copy high s live
  have copied : Copied t u 6 := by
    apply copy_prefix t running _ _ _ 6 (by decide)
    · rw [show dst t = _ from target]; exact stack
    · rw [show src t = _ from source]; exact input
    · rw [show dst t = _ from target, show src t = _ from source]; exact .inr separate
  rw [prepare_split, execute_append, execute_append]
  obtain ⟨a, b, m, p, l, st, d, r⟩ := setup_call high u copied.live
  refine ⟨a.trans (copied.stack.trans sp), ?_, ?_, ?_, l, st.trans (copied.stack.trans sp),
    d.trans (copied.dstSaved.trans res), r.trans (copied.srcSaved.trans arg)⟩
  · rw [b, copied.dstSaved, res]
  · rw [m, copied.memory]
    unfold t
    rw [mem, target, source]
  · rw [p, copied.pc]
    unfold t
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    cases high <;> rfl

#print axioms prepare_effect

end Crypto.BlsFp2NegLegacy.X86_64
