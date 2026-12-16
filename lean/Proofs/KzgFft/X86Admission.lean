import Proofs.KzgFft.X86Dispatch

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : Cpu}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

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
  size : (view c.entry).read64 (strideAt c) = 32#64

  readable : ∀ p, (strideRegion c).Contains p → canonical p = true ∧ c.auth.readable p
  loaded : Crypto.KzgBitReversal.X86_64.loaded Crypto.KzgBitReversal.x86Instructions (revAt c) c.entry
  exec : ∀ p, (codeRegion (revAt c)).Contains p → canonical p = true ∧ c.auth.executable p

variable (a : Dispatched c s) (r : ReversalImage c)
include a

theorem Dispatched.arena_eq : arena (s.regs.get .rdi) c.req.k 32 = c.req.state := by
  rw [a.state,arena,Request.state,Request.n,Nat.mul_comm]

theorem Dispatched.length :
    (view s).read64 c.req.count = BitVec.ofNat 64 (2^c.req.k) :=
  (a.active.ready.layout.length_same a.away).trans a.opened.inputs.size

theorem Dispatched.orderFixed : Fixed c c.req.length := by
  have l := a.active.ready.layout
  exact ⟨l.valid.length,fun p hp => l.apart p (.inl (.inr (.inl hp.2))) hp.1,
    fun p hp hit => l.valid.fixed p (.inr (.inl hit)) hp⟩


theorem Dispatched.revStack : Scratch c.frame (stackRegion s) := by
  rw [stackRegion,a.stack,BitVec.sub_sub]
  exact Scratch.slice a.active.ready.layout.good (below := 64) (by decide) (by change 64 ≤ 72;decide)

theorem Dispatched.revScratch : Scratch c.frame (scratchRegion s) := by
  rw [scratchRegion,stackRegion,a.stack,BitVec.sub_sub]
  exact Scratch.slice a.active.ready.layout.good (below := 64) (by decide) (by change 64 ≤ 72;decide)

include r
theorem Dispatched.literal :
    (view s).read64 (strideAt c) = 32#64 := by
  have eq := a.active.frame.word r.literal.valid r.literal.away r.literal.frozen 0 (by change 8 ≤ 8;decide)
  simpa [strideRegion] using eq.trans (by simpa [strideRegion] using r.size : (view c.entry).read64 ((strideRegion c).base + BitVec.ofNat 64 0) = 32#64)

theorem Dispatched.loaded : Crypto.KzgBitReversal.X86_64.loaded Crypto.KzgBitReversal.x86Instructions (revAt c) s := by
  refine preserveCode (s := c.entry) (t := s) a.path.keeps_unwritable a.active.ready.rights.separate ?_ r.loaded
  intro i hi
  rw [Crypto.KzgBitReversal.X86_64.image_length] at hi
  exact r.exec _ (Crypto.ARM64.Imported.caller_region_contains_offset _ r.code.valid i hi)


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

  authority := c.auth
  live := a.live
  strideFit := by decide
  length := by rw [a.count,Crypto.X86_64.byteView_read64];exact a.length
  size := by rw [a.stride,Crypto.X86_64.byteView_read64];exact a.literal r
  loaded := a.loaded r
  stackAligned := by rw [a.stack];exact Layout.link_aligned a.active.ready.layout
  returnCanonical := by rw [a.ret];exact a.opened.running.canonical_at 38 (by decide)
  codeExtent := r.code.valid
  stackExtent := a.revStack.valid
  arrayExtent := by rw [a.arena_eq];exact a.active.ready.layout.valid.state
  arrayStack := by
    rw [a.arena_eq]
    have l := a.active.ready.layout
    exact fun p hp => l.apart p (.inr hp.1) (a.revStack.area l.good p hp.2)
  stackCode := fun p hp => r.code.away p ⟨a.revStack.area a.active.ready.layout.good p hp.1,hp.2⟩
  codeAccess := r.exec
  readStack := fun p hp => a.active.ready.read p (.inr (a.revStack.area a.active.ready.layout.good p hp))
  writeScratch := fun p hp => a.active.ready.write p (.inl (a.revScratch.area a.active.ready.layout.good p hp))
  arrayAccess := by
    rw [a.arena_eq]
    intro p hp
    have h := a.active.ready
    have x := h.read p (.inl (.inr hp))
    exact ⟨x.1,x.2,(h.write p (.inr hp)).2⟩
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
      exact a.active.ready.layout.aligned.2.1
    · rw [a.stride]
      exact r.aligned
  inputsArray := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count,a.arena_eq]
      exact fun p hp => a.orderFixed.frozen p hp.1 hp.2
    · rw [a.stride,a.arena_eq]
      exact fun p hp => r.literal.frozen p hp.1 hp.2
  inputsRead := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count]
      exact fun p hp => a.active.ready.read p (.inl (.inl (.inr (.inl hp))))
    · rw [a.stride]
      exact r.readable
  inputsStack := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count]
      exact fun p hp => a.orderFixed.away p ⟨a.revStack.area a.active.ready.layout.good p hp.1,hp.2⟩
    · rw [a.stride]
      exact fun p hp => r.literal.away p ⟨a.revStack.area a.active.ready.layout.good p hp.1,hp.2⟩

#print axioms Dispatched.invocation
end Crypto.Kzg.Fft.X86_64
