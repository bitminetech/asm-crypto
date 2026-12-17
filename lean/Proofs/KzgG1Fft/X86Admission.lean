import Proofs.KzgFft.X86Reverse
import Proofs.KzgG1Fft.X86Dispatch

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {c : Context} {s t : Cpu}
open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.X86_64 (Invocation codeRegion inputRegion)
open Crypto.KzgBitReversal.X86_64 (stackRegion scratchRegion)
open Crypto.Kzg.BatchInverse (Scratch)

def revAt (c : Context) := reversalBase c.adx c.base
def strideRegion (c : Context) : Region := ⟨strideAt c,8⟩

structure ReversalImage (c : Context) : Prop where
  code : Fixed c (codeRegion (revAt c))
  literal : Fixed c (strideRegion c)
  aligned : (strideAt c).toNat % 8 = 0
  size : (view c.entry).read64 (strideAt c) = 144#64

  readable : ∀ p, (strideRegion c).Contains p → canonical p = true ∧ c.auth.readable p
  loaded : Crypto.KzgBitReversal.X86_64.loaded Crypto.KzgBitReversal.x86Instructions (revAt c) c.entry
  exec : ∀ p, (codeRegion (revAt c)).Contains p → canonical p = true ∧ c.auth.executable p

variable (a : Dispatched c s) (r : ReversalImage c)
include a

theorem Dispatched.arena_eq : arena (s.regs.get .rdi) c.req.k 144 = c.req.state := by
  rw [a.state,arena,Request.state,Request.n,Nat.mul_comm]

theorem Dispatched.length :
    (view s).read64 c.req.count = BitVec.ofNat 64 (2^c.req.k) :=
  (a.ready.layout.length_same a.away).trans a.opened.inputs.size

theorem Dispatched.orderFixed : Fixed c c.req.length := by
  have l := a.ready.layout
  exact ⟨l.valid.length,fun p hp => l.apart p (.inl (.inr hp.2)) hp.1,
    fun p hp => l.valid.fixed p (.inr hp)⟩


theorem Dispatched.revStack : Scratch c.frame (stackRegion s) := by
  rw [stackRegion,a.stack,BitVec.sub_sub]
  exact Scratch.slice a.ready.layout.good (below := 64) (by decide) (by change 64 ≤ 1888;decide)

theorem Dispatched.revScratch : Scratch c.frame (scratchRegion s) := by
  rw [scratchRegion,stackRegion,a.stack,BitVec.sub_sub]
  exact Scratch.slice a.ready.layout.good (below := 64) (by decide) (by change 64 ≤ 1888;decide)

include r
theorem Dispatched.literal :
    (view s).read64 (strideAt c) = 144#64 := by
  exact (r.literal.word a.away rfl).trans r.size

theorem Dispatched.loaded : Crypto.KzgBitReversal.X86_64.loaded Crypto.KzgBitReversal.x86Instructions (revAt c) s := by
  intro i hi
  have h := hi
  rw [Crypto.KzgBitReversal.X86_64.image_length] at h
  have ex := r.exec _ (Crypto.ARM64.Imported.caller_region_contains_offset _ r.code.valid i h)
  exact (congrArg UInt8.ofBitVec (a.path.keeps_unwritable _ (a.ready.rights.separate _ ex.2))).trans (r.loaded i hi)


omit a r in
def Dispatched.invocation (a : Dispatched c s) (r : ReversalImage c) : Invocation (revAt c) where
  cpu := s
  pc := a.pc
  bits := c.req.k
  stride := 144
  bitsPositive := a.ready.layout.valid.positive
  bitsFit := Nat.lt_trans a.ready.layout.valid.bound (by decide)
  multiple := by decide
  arrayAligned := fun _ => by rw [a.state];exact a.ready.layout.aligned.1
  arrayCode := by rw [a.arena_eq];exact fun p hp => r.code.frozen p hp.2 hp.1

  authority := c.auth
  live := a.live
  strideFit := by decide
  length := by rw [a.count,Crypto.X86_64.byteView_read64];exact a.length
  size := by rw [a.stride,Crypto.X86_64.byteView_read64];exact a.literal r
  loaded := a.loaded r
  stackAligned := by
    rw [a.stack,BitVec.toNat_sub,BitVec.toNat_ofNat]
    have := a.ready.layout.stack
    omega
  returnCanonical := by
    rw [a.ret]
    exact (a.ready.rights.code 38 (by cases c.adx <;> decide +kernel)).1
  codeExtent := r.code.valid
  stackExtent := a.revStack.valid
  arrayExtent := by rw [a.arena_eq];exact a.ready.layout.valid.state
  arrayStack := by
    rw [a.arena_eq]
    have l := a.ready.layout
    exact fun p hp => l.apart p (.inr hp.1) (a.revStack.area l.good p hp.2)
  stackCode := fun p hp => r.code.away p ⟨a.revStack.area a.ready.layout.good p hp.1,hp.2⟩
  codeAccess := r.exec
  readStack := fun p hp => a.ready.read p (.inr (a.revStack.area a.ready.layout.good p hp))
  writeScratch := fun p hp => a.ready.write p (.inr (a.revScratch.area a.ready.layout.good p hp))
  arrayAccess := by
    rw [a.arena_eq]
    intro p hp
    have h := a.ready
    have x := h.read p (.inl (.inr hp))
    exact ⟨x.1,x.2,(h.write p (.inl hp)).2⟩
  inputsValid := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count]
      exact a.orderFixed.valid
    · rw [a.stride]
      exact r.literal.valid
  inputsAligned := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count]
      exact a.ready.layout.aligned.2.1
    · rw [a.stride]
      exact r.aligned
  inputsArray := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count,a.arena_eq]
      exact fun p hp => a.orderFixed.frozen p hp.2 hp.1
    · rw [a.stride,a.arena_eq]
      exact fun p hp => r.literal.frozen p hp.2 hp.1
  inputsRead := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count]
      exact fun p hp => a.ready.read p (.inl (.inl (.inr hp)))
    · rw [a.stride]
      exact r.readable
  inputsStack := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count]
      exact fun p hp => a.orderFixed.away p ⟨a.revStack.area a.ready.layout.good p hp.1,hp.2⟩
    · rw [a.stride]
      exact fun p hp => r.literal.away p ⟨a.revStack.area a.ready.layout.good p hp.1,hp.2⟩

#print axioms Dispatched.invocation

end Crypto.Kzg.G1Fft.X86_64
