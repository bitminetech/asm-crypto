import Proofs.BlsMillerLoop.ARMFieldTable

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open EthLib.Cryptography.Bls (Fp12)

structure FieldReady (b : Buffers) (k : Stack) (base : Word) (s : Arm64.State) : Prop where
  aligned : Aligned b
  fits : k.fits
  top : s.sp = k.child
  sp : s.spAligned = true
  lr : (s.readReg64 .lr).toNat % 4 = 0
  live : s.status = .Running
  code : ∀ j, (programAt base j).CodeLoaded s.mem
  access : Access b k.full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)

variable {b : Buffers} {k : Stack} {base : Word} {s : Arm64.State} {m : Arm64.Memory}
  {f : Fp12} {left right : List Row} {add : Bool} {r : Row}

theorem SquareArgs.entry (a : SquareArgs b s) (v : FieldReady b k base s)
    (pc : s.pc = squareBase base) (room : 2416 ≤ k.depth)
    (table : SquareTable b k base m) (same : Preserves b k m s.mem)
    (rd : ∀ p, BlsFp12Square.ARM64.constantMember (squareBase base) p → s.mem.canRead p 1 = true)
    (acc : Acc s.mem b.f f) :
    ∃ c : BlsFp12Square.ARM64.Invocation (squareBase base), c.cpu = s := by
  have inc : Within (BlsFp12Square.ARM64.frame s) k.full := by
    rw [square_stack,v.top];exact Stack.child_in v.fits room
  have grants := v.access.squaring inc
  rw [← a.areas.1,← a.areas.2] at grants
  have outside (p : Word) (hit : (BlsFp12Square.ARM64.scope (squareBase base) s).exclusive p) :
      written b k.full p := by
    rcases hit with output | stack
    · rw [a.areas.2] at output
      exact .inr (.inl (v.access.frame.buffers.square.2 p output))
    · exact .inr (.inr (.inl (inc p stack)))
  have alignedPC : (squareBase base).toNat % 4 = 0 := by have := table.aligned; omega
  have aa : (s.readReg64 .x0).toNat % 8 = 0 := by rw [a.input];exact v.aligned.acc
  have ao : (s.readReg64 .x1).toNat % 8 = 0 := by rw [a.result];exact v.aligned.work
  have available : 2416 ≤ s.sp.toNat := by rw [v.top];exact room.trans (Stack.available v.fits)
  refine ⟨⟨s,pc,v.live,table.aligned,fun op => (table.pools op).valid,table.addresses,
    alignedPC,v.sp,v.lr,aa,ao,available,grants.inputValid 0,grants.outputValid,grants.inputOutput 0,
    grants.inputStack 0,grants.outputStack,fun i => (table.code i).valid,fun i => v.code (.square i),
    (table.pools .product).valid,table.addresses .product,table.wide.valid,?_,
    fun p h => table.noWrite (outside p h),grants.readInput 0,grants.readOutput,grants.writeOutput,
    grants.readStack,grants.writeStack,rd,?_,table.current same⟩,rfl⟩
  · rintro p hit ⟨i,inCode⟩
    exact (table.code i).outside p (outside p hit) inCode
  · intro i
    change (BlsFp6Neg.readFp6 s.mem (BlsFp12Mul.coefficientAt (s.readReg64 .x0) i)).canonical
    rw [a.input]
    exact acc.canonical i

theorem MultiplyArgs.entry (a : MultiplyArgs b s) (v : FieldReady b k base s)
    (pc : s.pc = lineBase base) (room : 1744 ≤ k.depth)
    (table : LineTable b k base m) (same : Preserves b k m s.mem)
    (rd : ∀ p, BlsFp12MulLineStandard.ARM64.constantMember (lineBase base) p → s.mem.canRead p 1 = true)
    (pending : Pending b (memory s) add left right r f) :
    ∃ c : BlsFp12MulLineStandard.ARM64.Invocation (lineBase base), c.cpu = s := by
  have inc : Within (BlsFp12MulLineStandard.ARM64.frame s) k.full := by
    rw [mullinestandard_stack,v.top];exact Stack.child_in v.fits room
  have grants := v.access.multiply inc
  rw [← a.areas.1,← a.areas.2] at grants
  have outside (p : Word) (hit : (BlsFp12MulLineStandard.ARM64.scope (lineBase base) s).exclusive p) :
      written b k.full p := by
    rcases hit with output | stack
    · rw [a.areas.2] at output
      exact .inr (.inl (v.access.frame.buffers.mul.2 p output))
    · exact .inr (.inr (.inl (inc p stack)))
  have alignedPC : (lineBase base).toNat % 4 = 0 := by have := table.aligned; omega
  have aa (j : Fin 3) : ((BlsFp12MulLineStandard.ARM64.layout s).inputBase j).toNat % 8 = 0 := by
    change ((BlsFp12MulLineStandard.ARM64.inputArea s j).base).toNat % 8 = 0
    rw [a.areas.1]
    exact v.aligned.mulIn j
  have ao : (s.readReg64 .x2).toNat % 8 = 0 := by rw [a.result];exact v.aligned.temp
  have available : 1744 ≤ s.sp.toNat := by rw [v.top];exact room.trans (Stack.available v.fits)
  have now := table.current same
  refine ⟨⟨s,pc,v.live,alignedPC,v.sp,v.lr,aa,ao,available,grants.inputValid,grants.outputValid,
    grants.inputOutput,grants.inputStack,grants.outputStack,fun i => (table.code i).valid,
    fun i => v.code (.line i),table.aligned,table.product.valid,fun op => (table.pools op).valid,
    table.addresses,now.scalar,now.value,now.inverse,table.wide.valid,?_,
    fun p h => table.noWrite (outside p h),grants.readInput,grants.writeOutput,grants.readOutput,
    grants.readStack,grants.writeStack,rd,a.canonical pending,now.squaredValue⟩,rfl⟩
  rintro p hit ⟨i,inCode⟩
  exact (table.code i).outside p (outside p hit) inCode

#print axioms SquareArgs.entry
#print axioms MultiplyArgs.entry

end Crypto.BlsMillerLoop.ARM64
