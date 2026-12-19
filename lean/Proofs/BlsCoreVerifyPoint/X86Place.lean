import Proofs.BlsCoreVerifyPoint.X86GroupRoute

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsSkToPk.X86_64 (WordGrants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

def fromPtr (l : Layout) (base : Val) : Chunk → Val
  | .key => l.point
  | .generator => base + 22696#64
  | .one => base + 22264#64

def toPtr (l : Layout) (c : Chunk) := l.work.base + BitVec.ofNat 64 c.shift

def sourceRegion (l : Layout) (base : Val) (c : Chunk) : Region :=
  ⟨fromPtr l base c,8*c.words⟩

def targetRegion (l : Layout) (c : Chunk) := regionSlice l.work c.shift (c.targetBytes)

structure Materials (l : Layout) (base : Val) (auth : Authority) (a : Cpu) : Prop where
  xy : Stable l (stack a) (sourceRegion l base .generator)
  one : Stable l (stack a) (sourceRegion l base .one)
  literals : Literals (memory a) (fromPtr l base .generator) (fromPtr l base .one)
  grants : ∀ c : Chunk, WordGrants auth (fromPtr l base c) (toPtr l c) c.words

theorem Materials.source (p : Entry l msg dst base fast auth a) (h : Materials l base auth a) (c : Chunk) :
    Stable l (stack a) (sourceRegion l base c) := by
  cases c
  · exact p.inputs.space.key_stable
  · exact h.xy
  · exact h.one

theorem move_fits (v : l.Valid) (c : Chunk) : c.shift + (c.targetBytes) ≤ l.work.bytes := by
  have limit : c.shift + (c.targetBytes) ≤ 880 := by cases c <;> decide
  exact limit.trans (by have := v.room;omega)

structure Placed (l : Layout) (base : Val) (c : Chunk) (s t : Cpu) : Prop extends Started base c s t where
  input : t.regs.get .rcx = fromPtr l base c
  output : t.regs.get .rdx = toPtr l c

theorem Progress.place (c : Chunk) (h : Progress l msg base a s c.start) :
    Placed l base c s (execute c.setup s) := by
  have r := setup_effect base c s h.regs.live h.pc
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

theorem Placed.bounds (p : Entry l msg dst base fast auth a) (m : Materials l base auth a) (r : Placed l base c s t) :
    (⟨t.regs.get .rcx,8*c.words⟩ : Region).Valid ∧
    (⟨t.regs.get .rdx,c.targetBytes⟩ : Region).Valid ∧
    (⟨t.regs.get .rdx,c.targetBytes⟩ : Region).Disjoint ⟨t.regs.get .rcx,8*c.words⟩ := by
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

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
