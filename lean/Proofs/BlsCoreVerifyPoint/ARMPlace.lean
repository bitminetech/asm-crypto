import Proofs.BlsCoreVerifyPoint.ARMGroupRoute

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

def fromPtr (l : Layout) (base : Address) : Chunk → Address
  | .key => l.point
  | .generator => base + 19536#64
  | .one => base + 19104#64

def toPtr (l : Layout) (c : Chunk) := l.work.base + BitVec.ofNat 64 c.shift

def sourceRegion (l : Layout) (base : Address) (c : Chunk) : Region :=
  ⟨fromPtr l base c,8*c.words⟩

def targetRegion (l : Layout) (c : Chunk) := regionSlice l.work c.shift (8*c.words)

structure Materials (l : Layout) (base : Address) (a : State) : Prop where
  xy : Stable l (stack a) (sourceRegion l base .generator)
  one : Stable l (stack a) (sourceRegion l base .one)
  literals : Literals (memory a) (fromPtr l base .generator) (fromPtr l base .one)
  grants : ∀ c : Chunk, WordGrants a.mem (fromPtr l base c) (toPtr l c) c.words

theorem Materials.source (p : Entry l msg dst base a) (h : Materials l base a) (c : Chunk) :
    Stable l (stack a) (sourceRegion l base c) := by
  cases c
  · exact p.inputs.space.key_stable
  · exact h.xy
  · exact h.one

theorem move_fits (v : l.Valid) (c : Chunk) : c.shift + (8*c.words) ≤ l.work.bytes := by
  have limit : c.shift + (8*c.words) ≤ 880 := by cases c <;> decide
  exact limit.trans (by have := v.room;omega)

structure Placed (l : Layout) (base : Address) (c : Chunk) (s t : State) : Prop extends Started base c s t where
  input : t.readReg64 .x11 = fromPtr l base c
  output : t.readReg64 .x12 = toPtr l c

theorem Progress.place (c : Chunk) (h : Progress l msg base a s c.start) :
    Placed l base c s (runDecoded c.setup s) := by
  have r := setup_effect base c s h.pc
  refine ⟨r,r.src.trans ?_,r.dst.trans ?_⟩
  · cases c
    · exact h.regs.key
    · rfl
    · rfl
  · unfold Chunk.output toPtr
    rw [h.regs.work]

theorem Placed.progress (h : Progress l msg base a s c.start) (r : Placed l base c s t) :
    Progress l msg base a t c.body := by
  have after : memory t = memory s := by unfold memory;rw [r.mem]
  exact ⟨h.regs.setup r.toStarted,r.pc,by rw [after];exact h.trail⟩

theorem Placed.bounds (p : Entry l msg dst base a) (m : Materials l base a) (r : Placed l base c s t) :
    (⟨t.readReg64 .x11,8*c.words⟩ : Region).Valid ∧
    (⟨t.readReg64 .x12,8*c.words⟩ : Region).Valid ∧
    (⟨t.readReg64 .x12,8*c.words⟩ : Region).Disjoint ⟨t.readReg64 .x11,8*c.words⟩ := by
  rw [r.input,r.output]
  have h := m.source p c
  have v := p.inputs.space.layout
  exact ⟨h.valid,regionSlice_valid _ _ _ v.work (move_fits v c),
    fun u hit => h.work u ⟨regionSlice_inside _ _ _ v.work (move_fits v c) u hit.1,hit.2⟩⟩

#print axioms Materials.source
#print axioms move_fits
#print axioms Progress.place
#print axioms Placed.progress
#print axioms Placed.bounds

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
