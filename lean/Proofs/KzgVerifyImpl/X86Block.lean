import Proofs.KzgVerifyImpl.X86Start
import Proofs.BlsSkToPk.X86Block

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000

namespace Crypto.Kzg.VerifyImpl.X86_64

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copyWords)

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64
open Crypto.BlsG1Mul.Standard.X86_64 (copy_one)

def Chunk.ops : Chunk → List Instr
  | .key => copyKey
  | .generator => copyGenerator
  | .one => copyOne
  | .h | .q => copyTwist
  | .realH | .realQ => copyOne

theorem words_code :
    Chunk.key.ops = copySequence 18 ∧ Chunk.generator.ops = copySequence 12 ∧
    Chunk.one.ops = Crypto.BlsG1Mul.Standard.X86_64.copyOne 6 := by
  exact ⟨rfl,rfl,rfl⟩

theorem twist_code : copyTwist = copySequence 24 := rfl

def block (c : Chunk) (s : Cpu) := execute c.ops s

structure Copied (c : Chunk) (s t : Cpu) : Prop where
  mem : byteView t.mem = copyWords (byteView s.mem) (s.regs.get .rdx) (s.regs.get .rcx) c.words
  pc : t.rip = s.rip + BitVec.ofNat 64 (c.finish - c.body)
  stack : t.regs.get .rsp = s.regs.get .rsp
  key : t.regs.get .rbx = s.regs.get .rbx
  msg : t.regs.get .rbp = s.regs.get .rbp
  sig : t.regs.get .r12 = s.regs.get .r12
  work : t.regs.get .r13 = s.regs.get .r13
  valid : t.regs.get .r14 = s.regs.get .r14
  live : t.ms = none

def Chunk.targetBytes : Chunk → Nat
  | .key => 144
  | .generator => 96
  | .one | .realH | .realQ => 144
  | .h | .q => 192

theorem block_effect (c : Chunk) (s : Cpu)
    (live : s.ms = none)
    (source : (⟨s.regs.get .rcx,8*c.words⟩ : Region).Valid)
    (target : (⟨s.regs.get .rdx,c.targetBytes⟩ : Region).Valid)
    (apart : (⟨s.regs.get .rdx,c.targetBytes⟩ : Region).Disjoint ⟨s.regs.get .rcx,8*c.words⟩) :
    Copied c s (block c s) := by
  unfold block
  cases c
  · rw [words_code.1]
    have h := copy_sequence 18 s live
    refine ⟨?_,h.pc,h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.live⟩
    rw [h.memory]
    exact copied_words_memory 18 _ _ _ source target (fun p hit => apart p hit.symm)
  · rw [words_code.2.1]
    have h := copy_sequence 12 s live
    refine ⟨?_,h.pc,h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.live⟩
    rw [h.memory]
    exact copied_words_memory 12 _ _ _ source target (fun p hit => apart p hit.symm)
  · rw [words_code.2.2]
    have h := copy_one s live source target apart 6 (by decide)
    refine ⟨h.memory.trans (Crypto.BlsSkToPk.X86_64.stores s),h.pc,?_,?_,?_,?_,?_,?_,h.live⟩
    all_goals exact h.stable _ (by decide)

  · rw [show Chunk.h.ops = copySequence 24 from twist_code]
    have h := copy_sequence 24 s live
    refine ⟨?_,h.pc,h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.live⟩
    rw [h.memory]
    exact copied_words_memory 24 _ _ _ source target (fun p hit => apart p hit.symm)
  · rw [show Chunk.realH.ops = Crypto.BlsG1Mul.Standard.X86_64.copyOne 6 by rfl]
    have h := copy_one s live source target apart 6 (by decide)
    refine ⟨h.memory.trans (Crypto.BlsSkToPk.X86_64.stores s),h.pc,?_,?_,?_,?_,?_,?_,h.live⟩
    all_goals exact h.stable _ (by decide)

  · rw [show Chunk.q.ops = copySequence 24 from twist_code]
    have h := copy_sequence 24 s live
    refine ⟨?_,h.pc,h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.kept _ (by decide) (by decide) (by decide),h.live⟩
    rw [h.memory]
    exact copied_words_memory 24 _ _ _ source target (fun p hit => apart p hit.symm)
  · rw [show Chunk.realQ.ops = Crypto.BlsG1Mul.Standard.X86_64.copyOne 6 by rfl]
    have h := copy_one s live source target apart 6 (by decide)
    refine ⟨h.memory.trans (Crypto.BlsSkToPk.X86_64.stores s),h.pc,?_,?_,?_,?_,?_,?_,h.live⟩
    all_goals exact h.stable _ (by decide)

#print axioms twist_code
#print axioms words_code
#print axioms block_effect

end Crypto.Kzg.VerifyImpl.X86_64
