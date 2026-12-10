import Proofs.BlsG1Mul.ARMStandardAddInvocation
import Proofs.BlsG1Mul.ARMStandardGrants
import Proofs.BlsG1Mul.ARMStandardReplay

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem frame_read64 {s t : State} {pool : Region} (valid : pool.Valid)
    (away : (activeStack s).Disjoint pool)
    (outside : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (offset : Nat) (fits : offset+8 ≤ pool.bytes) :
    t.mem.read64 (pool.base+BitVec.ofNat 64 offset) = s.mem.read64 (pool.base+BitVec.ofNat 64 offset) := by
  apply read64_eq_of_cells
  intro i
  apply outside
  intro touched
  apply away _ ⟨touched,?_⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset pool valid _ (by have := i.isLt; omega)

theorem frame_words {s t : State} {pool : Region} (valid : pool.Valid)
    (away : (activeStack s).Disjoint pool)
    (outside : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (fits : 48 ≤ pool.bytes) :
    BlsFpNeg.ARM64.readWords t.mem pool.base = BlsFpNeg.ARM64.readWords s.mem pool.base := by
  have h (off : Nat) (bound : off+8 ≤ 48) := frame_read64 valid away outside off (bound.trans fits)
  have first : t.mem.read64 pool.base = s.mem.read64 pool.base := by simpa using h 0 (by decide)
  have second : t.mem.read64 (pool.base+8#64) = s.mem.read64 (pool.base+8#64) := h 8 (by decide)
  have third : t.mem.read64 (pool.base+16#64) = s.mem.read64 (pool.base+16#64) := h 16 (by decide)
  have fourth : t.mem.read64 (pool.base+24#64) = s.mem.read64 (pool.base+24#64) := h 24 (by decide)
  have fifth : t.mem.read64 (pool.base+32#64) = s.mem.read64 (pool.base+32#64) := h 32 (by decide)
  have sixth : t.mem.read64 (pool.base+40#64) = s.mem.read64 (pool.base+40#64) := h 40 (by decide)
  change BlsFpNeg.Words.mk (t.mem.read64 pool.base) (t.mem.read64 (pool.base+8#64))
      (t.mem.read64 (pool.base+16#64)) (t.mem.read64 (pool.base+24#64))
      (t.mem.read64 (pool.base+32#64)) (t.mem.read64 (pool.base+40#64)) =
    BlsFpNeg.Words.mk (s.mem.read64 pool.base) (s.mem.read64 (pool.base+8#64))
      (s.mem.read64 (pool.base+16#64)) (s.mem.read64 (pool.base+24#64))
      (s.mem.read64 (pool.base+32#64)) (s.mem.read64 (pool.base+40#64))
  rw [first,second,third,fourth,fifth,sixth]

theorem double_code_after {base : Word} {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution base s events t) (stack : t.sp = s.sp)
    (outside : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (code : DoubleCode base s) : DoubleCode base t := by
  have region : activeStack t = activeStack s := by unfold activeStack; rw [stack]
  refine ⟨fun i => path.keeps_code (code.loaded i),code.valid,code.poolValid,
    fun i => region ▸ code.away i,fun op => region ▸ code.poolAway op,
    fun op p hit => path.keeps_read p 1 (code.poolRead op p hit),?_,?_⟩
  · intro op
    exact (frame_words (code.poolValid op) (code.poolAway op) outside (by cases op <;> simp [BlsG1Double.Standard.ARM64.constantPool])).trans (code.modulus op)
  · exact (frame_read64 (code.poolValid .mul) (code.poolAway .mul) outside 48 (by change _ ≤ 56; decide)).trans code.inverse

theorem add_code_after {base : Word} {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution base s events t) (stack : t.sp = s.sp)
    (outside : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (code : AddCode base s) : AddCode base t := by
  have region : activeStack t = activeStack s := by unfold activeStack; rw [stack]
  refine ⟨fun i => path.keeps_code (code.loaded i),code.valid,code.poolValid,code.oneValid,
    fun i => region ▸ code.away i,fun op => region ▸ code.poolAway op,region ▸ code.oneAway,
    fun op p hit => path.keeps_read p 1 (code.poolRead op p hit),fun p hit => path.keeps_read p 1 (code.oneRead p hit),?_,?_,?_⟩
  · intro op
    exact (frame_words (code.poolValid op) (code.poolAway op) outside (by cases op <;> simp [BlsG1Add.Standard.ARM64.constantPool])).trans (code.modulus op)
  · exact (congrArg BlsFpNeg.Words.value (frame_words code.oneValid code.oneAway outside (by change 48 ≤ 48; decide))).trans code.one
  · exact (frame_read64 (code.poolValid .mul) (code.poolAway .mul) outside 48 (by change _ ≤ 56; decide)).trans code.inverse


#print axioms double_code_after
#print axioms add_code_after
end Crypto.BlsG1Mul.ARM64.Standard
