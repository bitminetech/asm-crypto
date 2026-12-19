import Proofs.KzgVerifyImpl.ARMStart
import Proofs.BlsSkToPk.ARMBlock

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000

namespace Crypto.Kzg.VerifyImpl.ARM64

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copyWords)

open Arm64 (State Instr RegFile)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG1Neg.ARM64

def Chunk.ops : Chunk → List Instr
  | .key => copyKey
  | .generator => copyGenerator
  | .one => copyOne
  | .h | .q => copyTwist
  | .realH | .realQ => copyOne

def Chunk.pairs (c : Chunk) := c.words / 2

theorem pairs_code (c : Chunk) : c.ops = pairCode c.pairs := by cases c <;> rfl

theorem kept_pairs (n : Nat) (s : State) :
    let t := copiedPairs n s
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,c,d,e⟩ := ih (copyPairState s)
    exact ⟨a,b,c,d,e⟩

def block (c : Chunk) (s : State) := runDecoded c.ops s

structure Copied (c : Chunk) (s t : State) : Prop where
  mem : t.mem = copyWords (s.mem) (s.readReg64 .x12) (s.readReg64 .x11) c.words
  pc : t.pc = s.pc + BitVec.ofNat 64 (c.finish - c.body)
  stack : t.sp = s.sp
  key : t.readReg64 .x19 = s.readReg64 .x19
  msg : t.readReg64 .x20 = s.readReg64 .x20
  sig : t.readReg64 .x21 = s.readReg64 .x21
  work : t.readReg64 .x22 = s.readReg64 .x22
  valid : t.readReg64 .x23 = s.readReg64 .x23
  live : t.status = s.status

theorem block_effect (c : Chunk) (s : State)
    (rights : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) c.words)
    (source : (⟨s.readReg64 .x11,8*c.words⟩ : Region).Valid)
    (target : (⟨s.readReg64 .x12,8*c.words⟩ : Region).Valid)
    (apart : (⟨s.readReg64 .x12,8*c.words⟩ : Region).Disjoint ⟨s.readReg64 .x11,8*c.words⟩) :
    Copied c s (block c s) := by

  have grant : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) (2*c.pairs) := by
    cases c <;> exact rights
  have sv : (copyRegion (s.readReg64 .x11) c.pairs).Valid := by cases c <;> exact source
  have dv : (copyRegion (s.readReg64 .x12) c.pairs).Valid := by cases c <;> exact target
  have sep : (copyRegion (s.readReg64 .x11) c.pairs).Disjoint (copyRegion (s.readReg64 .x12) c.pairs) := by
    cases c <;> exact fun p hit => apart p hit.symm
  rw [block,pairs_code,copy_pairs _ s grant]
  obtain ⟨a,b,d,e,f⟩ := kept_pairs c.pairs s
  obtain ⟨stack,live,pc,_⟩ := Crypto.BlsSkToPk.ARM64.block_frame c.pairs s
  refine ⟨?_,?_,stack,a,b,d,e,f,live⟩
  · rw [copy_pairs_memory _ s sv dv sep,show 2*c.pairs = c.words by cases c <;> rfl]
    rfl
  · rw [pc]; cases c <;> rfl

#print axioms pairs_code
#print axioms kept_pairs
#print axioms block_effect

end Crypto.Kzg.VerifyImpl.ARM64
