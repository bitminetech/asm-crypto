import Proofs.KzgFft.ARMDispatch

set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : State}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.ARM64 (Invocation codeRegion inputRegion)

def revAt (c : Context) := reversalBase c.base
def strideRegion (c : Context) : Region := ⟨strideAt c,8⟩

structure ReversalImage (c : Context) : Prop where
  code : Fixed c (codeRegion (revAt c))
  literal : Fixed c (strideRegion c)
  aligned : (strideAt c).toNat % 8 = 0
  size : (view c.entry).read64 (strideAt c) = 32#64

  readable : ∀ p, (strideRegion c).Contains p → c.entry.mem.canRead p 1 = true
  loaded : (Crypto.KzgBitReversal.ARM64.image (revAt c)).CodeLoaded c.entry.mem

variable (a : Dispatched c s) (r : ReversalImage c)
include a

theorem Dispatched.arena_eq : arena (s.readReg64 .x0) c.req.k 32 = c.req.state := by
  rw [a.state,arena,Request.state,Request.n,Nat.mul_comm]

theorem Dispatched.length :
    (view s).read64 c.req.count = BitVec.ofNat 64 (2^c.req.k) :=
  (a.active.ready.layout.length_same a.away).trans a.opened.inputs.size

theorem Dispatched.orderFixed : Fixed c c.req.length := by
  have l := a.active.ready.layout
  exact ⟨l.valid.length,fun p hp => l.apart p (.inl (.inr (.inl hp.2))) hp.1,
    fun p hp hit => l.valid.fixed p (.inr (.inl hit)) hp⟩


include r
theorem Dispatched.literal :
    (view s).read64 (strideAt c) = 32#64 := by
  have eq := a.active.frame.word r.literal.valid r.literal.away r.literal.frozen 0 (by change 8 ≤ 8;decide)
  simpa [strideRegion] using eq.trans (by simpa [strideRegion] using r.size : (view c.entry).read64 ((strideRegion c).base + BitVec.ofNat 64 0) = 32#64)


omit a r in
def Dispatched.invocation (a : Dispatched c s) (r : ReversalImage c) : Invocation (revAt c) where
  cpu := s
  pc := a.pc
  bits := c.req.k
  stride := 32
  bitsPositive := a.active.ready.layout.valid.positive
  bitsFit := Nat.lt_trans a.active.ready.layout.valid.bound (by decide)
  multiple := by decide
  arrayAligned := fun _ => by rw [a.state];exact a.active.ready.layout.aligned.1
  arrayCode := by rw [a.arena_eq];exact fun p hp => r.code.frozen p hp.1 hp.2

  stackAligned := by rw [a.stack];exact a.active.ready.layout.stack
  codeValid := r.code.valid
  lengthArg := by rw [a.count];exact a.length
  sizeArg := by rw [a.stride];exact a.literal r
  extent := by rw [a.arena_eq];exact a.active.ready.layout.valid.state
  readable := by rw [a.arena_eq];exact fun p hp => a.active.ready.read p (.inl (.inr hp))
  writable := by rw [a.arena_eq];exact fun p hp => a.active.ready.write p (.inr hp)

  live := a.live
  imageLoaded := a.path.keeps_code r.loaded
  returnAligned := by
    rw [a.ret]
    have := a.active.ready.aligned
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  inputValid := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count]
      exact a.orderFixed.valid
    · rw [a.stride]
      exact r.literal.valid
  inputAligned := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count]
      exact a.active.ready.layout.aligned.2.1
    · rw [a.stride]
      exact r.aligned
  arrayInputs := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count,a.arena_eq]
      exact fun p hp => a.orderFixed.frozen p hp.1 hp.2
    · rw [a.stride,a.arena_eq]
      exact fun p hp => r.literal.frozen p hp.1 hp.2
  inputRead := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count]
      exact fun p hp => a.active.ready.read p (.inl (.inl (.inr (.inl hp))))
    · rw [a.stride]
      exact fun p hp => Crypto.BlsFp2Inverse.ARM64.keeps_read a.path p 1 (r.readable p hp)

#print axioms Dispatched.invocation
end Crypto.Kzg.Fft.ARM64
