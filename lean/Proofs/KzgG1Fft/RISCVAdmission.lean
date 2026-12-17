import Proofs.KzgFft.RISCVReverse
import Proofs.KzgG1Fft.RISCVDispatch

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {c : Context} {s t : CPU}
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.RISCV64 (Invocation codeRegion inputRegion)

def revAt (c : Context) := reversalBase c.base
def strideRegion (c : Context) : Region := ⟨strideAt c,8⟩

structure ReversalImage (c : Context) : Prop where
  code : Fixed c (codeRegion (revAt c))
  literal : Fixed c (strideRegion c)
  aligned : (strideAt c).toNat % 8 = 0
  size : (view c.entry).read64 (strideAt c) = 144#64

  readable : ∀ p, (strideRegion c).Contains p → c.entry.mem.canRead p 1 = true
  bytes : loaded Crypto.KzgBitReversal.riscvInstructions (revAt c) c.entry
  exec : CodeGrants Crypto.KzgBitReversal.riscvInstructions (revAt c) c.entry

variable (a : Dispatched c s) (r : ReversalImage c)
include a

theorem Dispatched.arena_eq : arena (s.reg 10#5) c.req.k 144 = c.req.state := by
  rw [a.state,arena,Request.state,Request.n,Nat.mul_comm]

theorem Dispatched.length :
    (view s).read64 c.req.count = BitVec.ofNat 64 (2^c.req.k) :=
  (a.ready.layout.length_same a.away).trans a.opened.inputs.size

theorem Dispatched.orderFixed : Fixed c c.req.length := by
  have l := a.ready.layout
  exact ⟨l.valid.length,fun p hp => l.apart p (.inl (.inr hp.2)) hp.1,
    fun p hp => l.valid.fixed p (.inr hp)⟩


include r
theorem Dispatched.literal :
    (view s).read64 (strideAt c) = 144#64 := by
  exact (r.literal.word a.away rfl).trans r.size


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

  stackAligned := by rw [a.stack];exact a.ready.layout.stack
  codeValid := r.code.valid
  lengthArg := by rw [a.count];exact a.length
  sizeArg := by rw [a.stride];exact a.literal r
  extent := by rw [a.arena_eq];exact a.ready.layout.valid.state
  readable := by rw [a.arena_eq];exact fun p hp => a.ready.read p (.inl (.inr hp))
  writable := by rw [a.arena_eq];exact fun p hp => a.ready.write p (.inl hp)

  image := by
    intro i hi
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ r.code.valid i
      (by change i < 108; rw [Crypto.KzgBitReversal.RISCV64.image_bytes] at hi;omega)
    have same := a.away _ (fun h => r.code.away _ ⟨h,hit⟩)
    exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ same)).trans (r.bytes i hi)
  executable := ⟨r.exec.align,(Crypto.Kzg.BatchInverse.exec_of_perm a.path.keeps_permissions _ _).trans r.exec.executable⟩
  link := by
    rw [a.ret]
    have := a.ready.exec.align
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
  inputAlign := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count]
      exact a.ready.layout.aligned.2.1
    · rw [a.stride]
      exact r.aligned
  arrayInput := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count,a.arena_eq]
      exact fun p hp => a.orderFixed.frozen p hp.2 hp.1
    · rw [a.stride,a.arena_eq]
      exact fun p hp => r.literal.frozen p hp.2 hp.1
  inputRead := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · rw [a.count]
      exact fun p hp => a.ready.read p (.inl (.inl (.inr hp)))
    · rw [a.stride]
      intro p hp
      simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
        a.path.keeps_access (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using r.readable p hp)

#print axioms Dispatched.invocation

end Crypto.Kzg.G1Fft.RISCV64
