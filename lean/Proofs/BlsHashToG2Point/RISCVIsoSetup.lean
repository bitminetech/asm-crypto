import Proofs.BlsHashToG2Point.IsoData
import Proofs.BlsIsoMapG2.RISCVPaired

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.IsoCall

open Crypto.BlsIsoMapG2.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

structure Setup (l : Layout) (k : Fin 2) (base : Address) (sc : BorrowScope) (s : CPU) : Prop where
  room : Room l (s.reg 2) 1840
  src : s.reg 10 = l.addr (.xy k)
  dst : s.reg 11 = l.addr (.q k)
  data : Reduced s.mem (l.addr (.xy k))
  curve : Table (inputValue s)
  curveValid : (inputArea s true).Valid
  curveAligned : ((layout s).inputBase true).toNat % 8 = 0
  curveWork : (inputArea s true).Disjoint l.work
  curveStack : (inputArea s true).Disjoint (frame s)

  workWindow : ∀ b, RAMWindow (l.addr b) (l.area b).bytes
  curveWindow : RAMWindow (inputArea s true).base (inputArea s true).bytes

  workRead : ∀ p, l.work.Contains p → s.mem.canRead p 1 = true
  workWrite : ∀ p, l.work.Contains p → s.mem.canWrite p 1 = true
  curveRead : ∀ p, (inputArea s true).Contains p → s.mem.canRead p 1 = true
  noCode : ∀ p, l.work.Contains p ∨ (frame s).Contains p → ¬ (∃ i : Image, (i.region s).Contains p)
  noLiteral : ∀ p, l.work.Contains p ∨ (frame s).Contains p → ¬ constants s p
  pc : s.pc = base
  mapped : Mapped s s
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address s) s.mem
  returnAligned : (s.reg 1).toNat % 2 = 0
  stackAligned : (s.reg 2).toNat % 16 = 0
  stackRAM : RAMWindow (frame s).base stackBytes
  exponent : Window (Crypto.BlsFp2Inverse.RISCV64.exponentArea (inverseBase s))
  pool : Window (Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase s))
  addPool : Window (Crypto.BlsFp2Inverse.RISCV64.addArea (inverseBase s))
  negPool : Window (Crypto.BlsFp2Inverse.RISCV64.negArea (inverseBase s))
  one : Window (Crypto.BlsFp2Inverse.RISCV64.oneArea (inverseBase s))
  arithmetic : ∀ op, Window (arithmeticPool s op)
  arithmeticMatch : ∀ op, readLimbs s.mem (arithmeticPool s op).base = modulusWords
  arithmeticInverse : s.mem.read64 ((arithmeticPool s .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  readStack : ∀ p, (frame s).Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (frame s).Contains p → s.mem.canWrite p 1 = true
  readConstants : ∀ p, constants s p → s.mem.canRead p 1 = true
  exponentMatch : (readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea (inverseBase s)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.oneArea (inverseBase s)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  addMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.addArea (inverseBase s)).base = modulusWords
  negMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.negArea (inverseBase s)).base = modulusWords
  poolMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase s)).base = modulusWords
  inverseMatch : s.mem.read64 ((Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase s)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  ambientIncludes : ∀ p, (scope s).protected p → sc.protected p
  ambientConstantReadOnly : ∀ p, constants s p → ¬sc.exclusive p
  permissions : ScopedPermissions sc s.mem

variable {l : Layout} {k : Fin 2} {base : Address} {sc : BorrowScope} {s : CPU}
namespace Setup
variable (h : Setup l k base sc s)
include h

theorem input_base : (layout s).inputBase false = l.addr (.xy k) := h.src
theorem output_base : (layout s).resultBase = l.addr (.q k) := h.dst

theorem input_eq : inputArea s false = l.area (.xy k) := by
  change (⟨s.reg 10,192⟩ : Region) = _
  rw [h.src]
  rfl

theorem output_eq : outputArea s = l.area (.q k) := by
  change (⟨s.reg 11,288⟩ : Region) = _
  rw [h.dst]
  rfl

theorem exclusive (p : Address) (e : (scope s).exclusive p) :
    l.work.Contains p ∨ (frame s).Contains p := by
  rcases e with out | stack
  · rw [h.output_eq] at out
    exact .inl (h.room.valid.inside _ _ out)
  · exact .inr stack

theorem canonical : BlsIsoMapG2.canonicalInputs (inputValue s) := by
  exact iso_parameters h.input_base h.data h.curve

theorem separation (p : Address) (e : (scope s).exclusive p) : ¬(scope s).shared p := by
  intro sh
  have w := h.exclusive p e
  rcases sh with im | lit | ⟨b,hit⟩
  · exact h.noCode p w im
  · exact h.noLiteral p w lit
  · cases b
    · rw [h.input_eq] at hit
      rcases e with out | stk
      · rw [h.output_eq] at out
        exact h.room.valid.iso_input k k p ⟨out,hit⟩
      · exact h.room.area _ p ⟨stk,hit⟩
    · exact w.elim (fun a => h.curveWork p ⟨hit,a⟩) (fun a => h.curveStack p ⟨hit,a⟩)

end Setup

noncomputable def invoke (h : Setup l k base sc s) : Invocation base where
  cpu := s
  pc := h.pc
  mapped := h.mapped
  placement := h.placement
  returnAligned := h.returnAligned
  stackAligned := h.stackAligned
  stackAvailable := h.room.available
  stackRAM := h.stackRAM
  input := by
    rintro (_|_)
    · rw [h.input_eq]; exact ⟨h.room.valid.area _,h.room.valid.aligned _,h.workWindow _⟩
    · exact ⟨h.curveValid,h.curveAligned,h.curveWindow⟩
  output := by rw [h.output_eq]; exact ⟨h.room.valid.area _,h.room.valid.aligned _,h.workWindow _⟩
  exponent := h.exponent
  pool := h.pool
  addPool := h.addPool
  negPool := h.negPool
  one := h.one
  arithmetic := h.arithmetic
  arithmeticMatch := h.arithmeticMatch
  arithmeticInverse := h.arithmeticInverse
  inputOutput := by
    rintro (_|_) <;> rw [h.output_eq]
    · rw [h.input_eq]; exact fun p hit => h.room.valid.iso_input k k p ⟨hit.2,hit.1⟩
    · exact fun p hit => h.curveWork p ⟨hit.1,h.room.valid.inside _ _ hit.2⟩
  inputStack := by
    rintro (_|_)
    · rw [h.input_eq]; exact fun p hit => h.room.area _ p ⟨hit.2,hit.1⟩
    · exact h.curveStack
  outputStack := by rw [h.output_eq]; exact fun p hit => h.room.area _ p ⟨hit.2,hit.1⟩
  separated := h.separation
  readInput := by
    rintro (_|_)
    · rw [h.input_eq]; exact fun p hit => h.workRead p (h.room.valid.inside _ _ hit)
    · exact h.curveRead
  readOutput := by rw [h.output_eq]; exact fun p hit => h.workRead p (h.room.valid.inside _ _ hit)
  writeOutput := by rw [h.output_eq]; exact fun p hit => h.workWrite p (h.room.valid.inside _ _ hit)
  readStack := h.readStack
  writeStack := h.writeStack
  readConstants := h.readConstants
  exponentMatch := h.exponentMatch
  oneMatch := h.oneMatch
  addMatch := h.addMatch
  negMatch := h.negMatch
  poolMatch := h.poolMatch
  inverseMatch := h.inverseMatch
  parameters := h.canonical
  ambient := sc
  ambientIncludes := h.ambientIncludes
  ambientConstantReadOnly := h.ambientConstantReadOnly
  permissions := h.permissions

#print axioms Setup.input_base
#print axioms Setup.output_base
#print axioms Setup.input_eq
#print axioms Setup.output_eq
#print axioms Setup.exclusive
#print axioms Setup.canonical
#print axioms Setup.separation

end Crypto.BlsHashToG2Point.RISCV64.IsoCall
