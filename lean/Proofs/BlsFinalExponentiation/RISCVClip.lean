import Proofs.BlsFinalExponentiation.RISCVFull

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm view_mem restricted_read8 restricted_read64
  restricted_scope restricted_read restricted_write restricted_exec)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2 readFp6)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  size : Nat
  entry : Entry cpu cpu size

variable {base : Addr}

def Call.scope (c : Call base) := parameters c.cpu c.cpu c.size

theorem Placed.restrict {s : CPU} {m : Arm64.Memory} (h : Placed s m) (sc : BorrowScope)
    (text : ∀ p, Text s p → sc.protected p) : Placed s (restrictMem sc m) := by
  refine ⟨?_,h.valid,h.even,?_,?_,?_,?_⟩
  · intro b cs code j hj
    change UInt8.ofBitVec ((restrictMem sc m).read8 (b + BitVec.ofNat 64 j)) = _
    rw [restricted_read8]; exact h.loaded code j hj
  · intro b cs code
    have place := h.place code
    refine ⟨place.window,?_,place.packed⟩
    have held : ∀ i < byteLength cs + 2, sc.protected (b + BitVec.ofNat 64 i) :=
      fun i hi => text _ ⟨_,_,code,caller_region_contains_offset _ (h.valid code) i hi⟩
    exact (restricted_exec held).trans place.executable
  · intro t pc r j hj
    rw [restricted_read8]; exact h.inverseTail t pc r j hj
  · intro t pc r j hj
    rw [restricted_read8]; exact h.multiplyTail t pc r j hj
  · intro t pc r j hj
    rw [restricted_read8]; exact h.powerTail t pc r j hj

theorem Tables.restrict {s : CPU} {m : Arm64.Memory} (h : Tables s m) (sc : BorrowScope) :
    Tables s (restrictMem sc m) := by
  refine ⟨h.valid,h.ram,h.aligned,?_,?_,?_,?_,?_,?_⟩
  · intro e; rw [restricted_read64]; exact h.exponents e
  · intro u pc
    have t := h.inv u pc
    refine {
      exponent := t.exponent
      pool := t.pool
      addPool := t.addPool
      negPool := t.negPool
      one := t.one
      arithmetic := t.arithmetic
      arithmeticMatch := by simpa only [readLimbs,restricted_read64] using t.arithmeticMatch
      arithmeticInverse := by simpa only [restricted_read64] using t.arithmeticInverse
      localWindow := t.localWindow
      localMatch := by simpa only [readLimbs,restricted_read64] using t.localMatch
      exponentMatch := by simpa only [readLimbs,restricted_read64] using t.exponentMatch
      oneMatch := by simpa only [readLimbs,restricted_read64] using t.oneMatch
      addMatch := by simpa only [readLimbs,restricted_read64] using t.addMatch
      negMatch := by simpa only [readLimbs,restricted_read64] using t.negMatch
      poolMatch := by simpa only [readLimbs,restricted_read64] using t.poolMatch
      inverseMatch := by simpa only [restricted_read64] using t.inverseMatch
    }
  · intro u pc
    have t := h.mul u pc
    refine {
      arithmetic := t.arithmetic
      arithmeticMatch := by simpa only [readLimbs,restricted_read64] using t.arithmeticMatch
      arithmeticInverse := by simpa only [restricted_read64] using t.arithmeticInverse
      localWindow := t.localWindow
      localMatch := by simpa only [readLimbs,restricted_read64] using t.localMatch
    }
  · intro u pc
    have t := h.conj u pc
    refine {
      poolAligned := t.poolAligned
      constantsValid := t.constantsValid
      modulus := by simpa only [readWords,restricted_read64] using t.modulus
    }
  · intro u pc
    have t := h.frob u pc
    refine {
      negateAligned := t.negateAligned
      tableValid := t.tableValid
      powersValue := by simpa only [readFp2,readWords,restricted_read64] using t.powersValue
      offsets := by
        intro i
        constructor
        · simpa only [Arm64.Memory.read16,restricted_read8] using (t.offsets i).offset
        · simpa only [Arm64.Memory.read16,restricted_read8] using (t.offsets i).degree
      negModulus := by simpa only [readWords,restricted_read64] using t.negModulus
      poolAlign := t.poolAlign
      modulus := by simpa only [readWords,restricted_read64] using t.modulus
      inverse := by simpa only [restricted_read64] using t.inverse
      powersAligned := t.powersAligned
    }
  · intro u pc
    have t := h.pow u pc
    refine {
      constantsRAM := t.constantsRAM
      constantsAligned := t.constantsAligned
      constantsValid := t.constantsValid
      identity := by simpa only [readWords,restricted_read64] using t.identity
      modulus := by simpa only [readLimbs,restricted_read64] using t.modulus
      localMatch := by simpa only [readLimbs,restricted_read64] using t.localMatch
      localAligned := t.localAligned
      inverse := by simpa only [restricted_read64] using t.inverse
    }

theorem restrict_exclusive {sc : BorrowScope} (m : Arm64.Memory) {p : Addr} (h : sc.exclusive p) :
    (restrictMem sc m).cells p = m.cells p := by
  have own : sc.protected p := .inr h
  simp [restrictMem,restrictPerm,own,h]

private theorem clip_read {s : CPU} {sc : BorrowScope} {p : Addr} (held : sc.protected p)
    (h : s.mem.canRead p 1 = true) : (view sc s).mem.canRead p 1 = true := by
  rw [view_mem,restricted_read]
  · exact h
  · intro i hi
    have : i = 0 := by omega
    simpa [this] using held

noncomputable def clipped (c : Call base) : Invocation base := by
  have e := c.entry
  refine ⟨c.cpu,view c.scope c.cpu,c.size,c.pc,?_,c.scope,
    (fun _ h => .inl (.inl h)),(fun p h w => (e.separated p w).1 h),restricted_scope c.scope c.cpu.mem⟩
  refine ⟨rfl,e.stackAligned,e.available,e.stackRAM,e.sourceRAM,e.resultRAM,e.workRAM,
    e.returnAligned,e.valid,?_,?_,e.placed.restrict c.scope (fun _ h => .inl (.inl h)),e.tables.restrict c.scope,
    e.stackInput,e.stackOutput,e.stackWork,?_,?_,?_,?_,e.separated⟩
  · change (view c.scope c.cpu).mem.read64 (c.cpu.reg 11#5) = _
    rw [view_mem,restricted_read64]; exact e.extent
  · intro i
    change (readFp6 (view c.scope c.cpu).mem (BlsFp12Mul.coefficientAt (c.cpu.reg 10#5) i)).canonical
    simp only [view_mem,readFp6,readFp2,readWords,restricted_read64]
    exact e.canonical i
  · exact fun p h => clip_read (sc := c.scope) (.inl (.inr (.inl h))) (e.readConstants p h)
  · exact fun p h => clip_read (sc := c.scope) (.inl (.inr (.inr h))) (e.readInput p h)
  · exact fun p h => clip_read (sc := c.scope) (.inr h) (e.readExclusive p h)
  · intro p h
    rw [view_mem,restricted_write]
    · exact e.writeExclusive p h
    · intro i hi
      have : i = 0 := by omega
      simpa [this] using (show c.scope.exclusive p from h)

end Crypto.BlsFinalExponentiation.RISCV64
