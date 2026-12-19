import Proofs.BlsCoreVerifyPoint.RISCVGroupRoute

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

def fromPtr (l : Layout) (base : Addr) : Chunk → Addr
  | .key => l.point
  | .generator => base + 17584#64
  | .one => base + 17152#64

def toPtr (l : Layout) (c : Chunk) := l.work.base + BitVec.ofNat 64 c.shift

def sourceRegion (l : Layout) (base : Addr) (c : Chunk) : Region :=
  ⟨fromPtr l base c,8*c.words⟩

def targetRegion (l : Layout) (c : Chunk) := regionSlice l.work c.shift (8*c.words)

structure Materials (l : Layout) (base : Addr) (a : CPU) : Prop where
  xy : Stable l (stack a) (sourceRegion l base .generator)
  one : Stable l (stack a) (sourceRegion l base .one)
  literals : Literals (memory a) (fromPtr l base .generator) (fromPtr l base .one)
  grants : ∀ c : Chunk, ∀ i < c.words,
    (Access.read (fromPtr l base c + BitVec.ofNat 64 (8 * i)) .double).permitted a.mem = true ∧
    (Access.write (toPtr l c + BitVec.ofNat 64 (8 * i)) .double).permitted a.mem = true

theorem Materials.source (p : Entry l msg dst base a) (h : Materials l base a) (c : Chunk) :
    Stable l (stack a) (sourceRegion l base c) := by
  cases c
  · exact p.inputs.space.key_stable
  · exact h.xy
  · exact h.one

theorem move_fits (v : l.Valid) (c : Chunk) : c.shift + (8*c.words) ≤ l.work.bytes := by
  have limit : c.shift + (8*c.words) ≤ 880 := by cases c <;> decide
  exact limit.trans (by have := v.room;omega)

structure Placed (l : Layout) (base : Addr) (c : Chunk) (s t : CPU) : Prop extends Started base c s t where
  input : t.reg 29#5 = fromPtr l base c
  output : t.reg 30#5 = toPtr l c

theorem Progress.place (c : Chunk) (h : Progress l msg base a s c.start) :
    Placed l base c s (execute c.setup s) := by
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
    (⟨t.reg 29#5,8*c.words⟩ : Region).Valid ∧
    (⟨t.reg 30#5,8*c.words⟩ : Region).Valid ∧
    (⟨t.reg 30#5,8*c.words⟩ : Region).Disjoint ⟨t.reg 29#5,8*c.words⟩ := by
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

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
