import Proofs.BlsCoreVerifyPoint.RISCVPlace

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

def resultMem (l : Layout) (base : Addr) (c : Chunk) (m : Arm64.Memory) :=
  copyWords m (toPtr l c) (fromPtr l base c) c.words

theorem copy_trail (p : Entry l msg dst base a) (c : Chunk) (m : Arm64.Memory) :
    Trail l (stack a) m (resultMem l base c m) := by
  have v := p.inputs.space.layout
  have fit : c.shift + 8*c.words ≤ l.work.bytes := by
    have limit : c.shift + 8*c.words ≤ 880 := by cases c <;> decide
    exact limit.trans (by have := v.room;omega)
  refine Trail.local_write p.inputs.space (by change 16 ≤ 128;decide) (copy_access _ _ _ _) ?_
  intro u outside _
  exact BlsFp12Conjugate.copied_outside m _ _ _ (regionSlice_valid _ _ _ v.work fit) u
    (fun hit => outside (regionSlice_inside _ _ _ v.work fit u hit))

theorem Placed.ready (p : Entry l msg dst base a) (m : Materials l base a)
    (h : Progress l msg base a s c.start) (r : Placed l base c s t) :
    Grants t c.words := by
  have kept := ((r.progress h).effect p).access
  intro i hi
  obtain ⟨rd,wr⟩ := m.grants c i hi
  rw [r.input,r.output]
  exact ⟨retained_access kept _ rd,retained_access kept _ wr⟩

theorem Placed.copied (p : Entry l msg dst base a) (m : Materials l base a)
    (_h : Progress l msg base a s c.start) (r : Placed l base c s t) :
    Copied c t (block c t) := by
  obtain ⟨i,j,k⟩ := r.bounds p m
  exact block_effect c t r.count i j k

structure Moved (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s t : CPU) (c : Chunk) : Prop where
  progress : Progress l msg base a t c.finish
  contents : memory t = resultMem l base c (memory s)

theorem Placed.moved (p : Entry l msg dst base a) (m : Materials l base a)
    (h : Progress l msg base a s c.start) (r : Placed l base c s t) :
    Moved l msg base a s (block c t) c := by
  have done := r.copied p m h
  obtain ⟨regs,pos⟩ := (r.progress h).regs.copy done r.pc
  have after : memory (block c t) = resultMem l base c (memory s) := by
    unfold memory resultMem
    rw [done.mem,r.output,r.input,r.mem]
  exact ⟨⟨regs,pos,by rw [after];exact h.trail.trans (copy_trail p c _)⟩,after⟩

#print axioms copy_trail
#print axioms Placed.ready
#print axioms Placed.copied
#print axioms Placed.moved

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
