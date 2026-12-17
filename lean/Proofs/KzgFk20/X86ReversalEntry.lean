import Proofs.KzgFk20.X86FftRun
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.X86_64 (Invocation codeRegion inputRegion)
open Crypto.KzgBitReversal.X86_64 (stackRegion scratchRegion)
open Crypto.Kzg.BatchInverse (Scratch)

abbrev reverseBase (w : Session) := receiver w.adx w.base .reversal

structure ReversalImage (w : Session) (b : Bool) (s : Cpu) : Prop where
  code : (codeRegion w.reverseBase).Valid
  apart : w.req.points.Disjoint (codeRegion w.reverseBase)
  count : Literal w.req w.frame w.count
  stride : Literal w.req w.frame w.stride
  length : (view s).read64 w.count = 128#64
  size : (view s).read64 w.stride = 144#64
  countRead : ∀ p, (Region.mk w.count 8).Contains p → canonical p = true ∧ (w.auth b).readable p
  strideRead : ∀ p, (Region.mk w.stride 8).Contains p → canonical p = true ∧ (w.auth b).readable p
  room : 64 ≤ w.frame.child
  away : w.frame.area.Disjoint (codeRegion w.reverseBase)
  back : canonical (link w.base .reversal) = true
  loaded : Crypto.KzgBitReversal.X86_64.loaded Crypto.KzgBitReversal.x86Instructions w.reverseBase s
  exec : ∀ p, (codeRegion w.reverseBase).Contains p → canonical p = true ∧ (w.auth b).executable p

theorem IntoReversal.arena_eq (a : w.IntoReversal b o s es e) :
    arena (s.regs.get .rdi) 7 144 = w.req.points := by
  rw [a.arg0];rfl

theorem IntoReversal.revStack (a : w.IntoReversal b o s es e) (r : w.ReversalImage b s) :
    Scratch w.frame (stackRegion s) := by
  rw [stackRegion,a.stack,BitVec.sub_sub]
  exact w.layout.good.slice (below := 64) (by decide) r.room

theorem IntoReversal.revScratch (a : w.IntoReversal b o s es e) (r : w.ReversalImage b s) :
    Scratch w.frame (scratchRegion s) := by
  rw [scratchRegion,stackRegion,a.stack,BitVec.sub_sub]
  exact w.layout.good.slice (below := 64) (by decide) r.room

def IntoReversal.invocation (a : w.IntoReversal b o s es e) (r : w.ReversalImage b s) : Invocation w.reverseBase where
  cpu := s
  pc := a.pc
  bits := 7
  stride := 144
  bitsPositive := by decide
  bitsFit := by decide
  multiple := by decide
  arrayAligned := fun _ => by rw [a.arg0];exact w.layout.aligned.points
  arrayCode := by rw [a.arena_eq];exact r.apart

  authority := w.auth b
  live := a.live
  strideFit := by decide
  length := by rw [a.arg1,Crypto.X86_64.byteView_read64];exact r.length
  size := by rw [a.arg2,Crypto.X86_64.byteView_read64];exact r.size
  loaded := r.loaded
  stackAligned := by
    rw [a.stack,BitVec.toNat_sub,BitVec.toNat_ofNat]
    have := w.layout.stack
    omega
  returnCanonical := by rw [a.ret];exact r.back
  codeExtent := r.code
  stackExtent := (a.revStack r).valid
  arrayExtent := by rw [a.arena_eq];exact w.layout.valid.points
  arrayStack := by
    rw [a.arena_eq]
    exact fun p hp => w.layout.apart p (.inr (.inl (w.layout.valid.points_inside p hp.1)))
      ((fun q hq => w.layout.child q ((a.revStack r).inside q hq)) p hp.2)
  stackCode := fun p hp => r.away p ⟨(fun q hq => w.layout.child q ((a.revStack r).inside q hq)) p hp.1,hp.2⟩
  codeAccess := r.exec
  readStack := fun p hp => a.ready.read p (.inl (.inr ((fun q hq => w.layout.child q ((a.revStack r).inside q hq)) p hp)))
  writeScratch := fun p hp => a.ready.write p (.inr ((fun q hq => w.layout.child q ((a.revScratch r).inside q hq)) p hp))
  arrayAccess := by
    rw [a.arena_eq]
    intro p hp
    have pt := w.layout.valid.points_inside p hp
    have x := a.ready.read p (.inl (.inl (.inr (.inl pt))))
    exact ⟨x.1,x.2,(a.ready.write p (.inl (.inl pt))).2⟩
  inputsValid := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.arg1];exact r.count.valid
    · rw [a.arg2];exact r.stride.valid
  inputsAligned := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.arg1];exact r.count.aligned
    · rw [a.arg2];exact r.stride.aligned
  inputsArray := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.arg1,a.arena_eq];exact fun p hp => r.count.work p ⟨hp.2,w.layout.valid.points_inside p hp.1⟩
    · rw [a.arg2,a.arena_eq];exact fun p hp => r.stride.work p ⟨hp.2,w.layout.valid.points_inside p hp.1⟩
  inputsRead := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.arg1];exact r.countRead
    · rw [a.arg2];exact r.strideRead
  inputsStack := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.arg1];exact fun p hp => r.count.stack p ⟨hp.2,(fun q hq => w.layout.child q ((a.revStack r).inside q hq)) p hp.1⟩
    · rw [a.arg2];exact fun p hp => r.stride.stack p ⟨hp.2,(fun q hq => w.layout.child q ((a.revStack r).inside q hq)) p hp.1⟩

#print axioms IntoReversal.invocation

end Session

end Crypto.Kzg.Fk20.X86_64
