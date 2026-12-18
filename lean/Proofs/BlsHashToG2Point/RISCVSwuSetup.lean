import Proofs.BlsHashToG2Point.Room
import Proofs.BlsSimpleSwu.RISCVInvocation
import Proofs.BlsFp12Mul.ARMBorrowView

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.MapCall

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.Baseline (Region BorrowScope)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime Z)
open BlsFp6Mul (fromFp2 reduced)
open Crypto.BlsSimpleSwu.RISCV64
open Crypto.BlsSimpleSwu (encoded_reduced)
open Crypto.BlsFp6Mul (fromFp2 reduced)

structure Setup (l : Layout) (k : Fin 2) (base : BitVec 64) (s : CPU) : Prop where
  room : Room l (s.reg 2) 2544
  src : input s = l.area (.u k)
  dst : output s = l.area (.xy k)
  data : l.ready s.mem k
  workCode : ∀ i, l.work.Disjoint (codeArea s i)
  workLiteral : ∀ i, l.work.Disjoint (literalArea s i)
  frameCode : ∀ i, (frame s).Disjoint (codeArea s i)
  frameLiteral : ∀ i, (frame s).Disjoint (literalArea s i)
  workRead : ∀ p, l.work.Contains p → s.mem.canRead p 1 = true
  workWrite : ∀ p, l.work.Contains p → s.mem.canWrite p 1 = true

  ram : ∀ b, RAMWindow (l.addr b) (l.area b).bytes
  pc : s.pc = base
  encoded : ∀ i : Image, Loaded i.bytes (i.address s) s.mem
  placed : ∀ i : Image, ChunkCodePlacement i.bytes (i.address s) s.mem
  alignedCode : ∀ i : Image, (i.address s).toNat % 2 = 0
  validCode : ∀ i, (codeArea s i).Valid
  alignedReturn : (s.reg 1).toNat % 2 = 0
  stackAligned : (s.reg 2).toNat % 16 = 0
  stackRAM : RAMWindow (frame s).base 2544
  literals : ∀ k, Window (literalArea s k)
  readFrame : ∀ p, (frame s).Contains p → s.mem.canRead p 1 = true
  writeFrame : ∀ p, (frame s).Contains p → s.mem.canWrite p 1 = true
  readLiteral : ∀ k p, (literalArea s k).Contains p → s.mem.canRead p 1 = true
  constants : Constants s s.mem

variable {l : Layout} {k : Fin 2} {base : BitVec 64} {s : CPU}

theorem Setup.value (h : Setup l k base s) :
    BlsSimpleSwu.RISCV64.parameter s = fromFp2 (l.param k) := by
  unfold BlsSimpleSwu.RISCV64.parameter
  rw [h.src]
  exact h.data

theorem Setup.separation (h : Setup l k base s) :
    ∀ p, (scope s).exclusive p → ¬(scope s).shared p := by
  intro p ex shared
  change (output s).Contains p ∨ (frame s).Contains p at ex
  change (input s).Contains p ∨ _ at shared
  rw [h.dst] at ex
  rw [h.src] at shared
  rcases ex with out | stk <;> rcases shared with src | ⟨i,im⟩ | ⟨i,lit⟩
  · exact h.room.valid.swu_input k k p ⟨out,src⟩
  · exact h.workCode i p ⟨h.room.valid.inside _ _ out,im⟩
  · exact h.workLiteral i p ⟨h.room.valid.inside _ _ out,lit⟩
  · exact h.room.area (.u k) p ⟨stk,src⟩
  · exact h.frameCode i p ⟨stk,im⟩
  · exact h.frameLiteral i p ⟨stk,lit⟩

def invoke (h : Setup l k base s) : Resources base where
  cpu := s
  stackAvailable := h.room.available
  inputWindow := by
    rw [h.src]
    exact ⟨h.room.valid.area _,h.room.valid.aligned _,h.ram _⟩
  outputWindow := by
    rw [h.dst]
    exact ⟨h.room.valid.area _,h.room.valid.aligned _,h.ram _⟩
  stackOutput := by rw [h.dst]; exact h.room.area _
  separated := h.separation
  readInput := by rw [h.src]; exact fun q hit => h.workRead q (h.room.valid.inside _ _ hit)
  writeOutput := by rw [h.dst]; exact fun q hit => h.workWrite q (h.room.valid.inside _ _ hit)
  canonical := by rw [h.value]; exact encoded_reduced _
  pc := h.pc
  encoded := h.encoded
  placed := h.placed
  alignedCode := h.alignedCode
  validCode := h.validCode
  alignedReturn := h.alignedReturn
  stackAligned := h.stackAligned
  stackRAM := h.stackRAM
  literals := h.literals
  readFrame := h.readFrame
  writeFrame := h.writeFrame
  readLiteral := h.readLiteral
  constants := h.constants

#print axioms Setup.value
#print axioms Setup.separation

end Crypto.BlsHashToG2Point.RISCV64.MapCall
