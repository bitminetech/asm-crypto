import Proofs.KzgVerifyImpl.ARMEntry
import Proofs.KzgVerifyImpl.Zone

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : State}

set_option maxHeartbeats 390000

open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries)
open Crypto.BlsSkToPk (Literals)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsCoreVerifyPoint (copy_access)
variable {c : Chunk}
def fromPtr (l : Layout) (base : Address) : Chunk → Address
  | .key => l.proof
  | .generator => base + 10560#64
  | .one | .realH | .realQ => base + 10128#64
  | .h | .q => base + 10368#64

def toPtr (l : Layout) (c : Chunk) := l.pairs + BitVec.ofNat 64 c.shift

def sourceRegion (l : Layout) (base : Address) (c : Chunk) : Region :=
  ⟨fromPtr l base c,8*c.words⟩

def targetRegion (l : Layout) (c : Chunk) := regionSlice l.zone c.shift (8*c.words)

structure Materials (l : Layout) (base : Address) (a : State) : Prop where
  xy : Constant l (stack a) (sourceRegion l base .generator)
  one : Constant l (stack a) (sourceRegion l base .one)
  twist : Constant l (stack a) (sourceRegion l base .h)
  twistValues : Twist (memory a) (fromPtr l base .h) (fromPtr l base .one)
  literals : Literals (memory a) (fromPtr l base .generator) (fromPtr l base .one)
  grants : ∀ c : Chunk, WordGrants a.mem (fromPtr l base c) (toPtr l c) c.words

theorem Materials.source (p : Entry l arg base a) (h : Materials l base a) (c : Chunk) :
    (sourceRegion l base c).Valid ∧ l.zone.Disjoint (sourceRegion l base c) := by
  have get {r : Region} (v : Constant l (stack a) r) : r.Valid ∧ l.zone.Disjoint r :=
    ⟨v.valid,fun u t => v.work u ⟨p.space.layout.zone_in u t.1,t.2⟩⟩
  cases c
  · exact ⟨p.space.layout.extent .proof,p.space.layout.proof_far⟩
  · exact get h.xy
  · exact get h.one
  · exact get h.twist
  · exact get h.one
  · exact get h.twist
  · exact get h.one

theorem move_fits (_v : l.Valid) (c : Chunk) : c.shift + (8*c.words) ≤ 5480 := by
  cases c <;> decide

structure Placed (l : Layout) (base : Address) (c : Chunk) (s t : State) : Prop extends Started base c s t where
  input : t.readReg64 .x11 = fromPtr l base c
  output : t.readReg64 .x12 = toPtr l c

theorem Progress.place (c : Chunk) (h : Progress l base a s c.start) :
    Placed l base c s (runDecoded c.setup s) := by
  have r := setup_effect base c s h.pc
  refine ⟨r,r.src.trans ?_,r.dst.trans ?_⟩
  · cases c
    · exact congrArg (· + 144#64) h.regs.area
    all_goals rfl
  · unfold Chunk.output toPtr
    rw [h.regs.pairs]

theorem Placed.progress (h : Progress l base a s c.start) (r : Placed l base c s t) :
    Progress l base a t c.body := by
  have after : memory t = memory s := by unfold memory;rw [r.mem]
  exact ⟨h.regs.prepare r.toStarted,r.pc,by rw [after];exact h.trail⟩

theorem Placed.bounds (p : Entry l arg base a) (m : Materials l base a) (r : Placed l base c s t) :
    (⟨t.readReg64 .x11,8*c.words⟩ : Region).Valid ∧
    (⟨t.readReg64 .x12,8*c.words⟩ : Region).Valid ∧
    (⟨t.readReg64 .x12,8*c.words⟩ : Region).Disjoint ⟨t.readReg64 .x11,8*c.words⟩ := by
  rw [r.input,r.output]
  have h := m.source p c
  have v := p.space.layout
  change (sourceRegion l base c).Valid ∧ (targetRegion l c).Valid ∧ (targetRegion l c).Disjoint (sourceRegion l base c)
  exact ⟨h.1,regionSlice_valid l.zone c.shift _ v.zone (move_fits v c),
    fun u hit => h.2 u ⟨regionSlice_inside l.zone c.shift _ v.zone (move_fits v c) u hit.1,hit.2⟩⟩

def resultMem (l : Layout) (base : Address) (c : Chunk) (m : Arm64.Memory) :=
  copyWords m (toPtr l c) (fromPtr l base c) c.words

theorem copy_trail (p : Entry l arg base a) (c : Chunk) (m : Arm64.Memory) :
    Trail l (stack a) m (resultMem l base c m) := by
  have v := p.space.layout
  have fit : c.shift + 8*c.words ≤ 5480 := by cases c <;> decide
  refine Trail.local_write p.space (copy_access m (toPtr l c) (fromPtr l base c) c.words) ?_
  intro u outside
  exact BlsFp12Conjugate.copied_outside m (toPtr l c) (fromPtr l base c) c.words
    (regionSlice_valid l.zone c.shift _ v.zone fit) u (fun hit => outside (regionSlice_inside l.zone c.shift _ v.zone fit u hit))

theorem Placed.ready (p : Entry l arg base a) (m : Materials l base a)
    (h : Progress l base a s c.start) (r : Placed l base c s t) :
    WordGrants t.mem (t.readReg64 .x11) (t.readReg64 .x12) c.words := by
  have kept := ((r.progress h).effect p).access
  intro i hi
  obtain ⟨rd,wr⟩ := m.grants c i hi
  rw [r.input,r.output]
  exact ⟨kept.reads _ _ rd,(retained_write_all kept _ _).trans wr⟩

theorem Placed.copied (p : Entry l arg base a) (m : Materials l base a)
    (h : Progress l base a s c.start) (r : Placed l base c s t) :
    Copied c t (block c t) := by
  obtain ⟨i,j,k⟩ := r.bounds p m
  exact block_effect c t (r.ready p m h) i j k

structure Moved (l : Layout) (base : Address) (a s t : State) (c : Chunk) : Prop where
  progress : Progress l base a t c.finish
  contents : memory t = resultMem l base c (memory s)

theorem Placed.moved (p : Entry l arg base a) (m : Materials l base a)
    (h : Progress l base a s c.start) (r : Placed l base c s t) :
    Moved l base a s (block c t) c := by
  have done := r.copied p m h
  obtain ⟨regs,pos⟩ := (r.progress h).regs.copy done r.pc
  have after : memory (block c t) = resultMem l base c (memory s) := by
    unfold memory resultMem
    rw [done.mem,r.output,r.input,r.mem]
  exact ⟨⟨regs,pos,by rw [after];exact h.trail.trans (copy_trail p c _)⟩,after⟩

#print axioms Materials.source
#print axioms move_fits
#print axioms Progress.place
#print axioms Placed.progress
#print axioms Placed.bounds
#print axioms copy_trail
#print axioms Placed.ready
#print axioms Placed.copied
#print axioms Placed.moved

end Crypto.Kzg.VerifyImpl.ARM64.Stages
