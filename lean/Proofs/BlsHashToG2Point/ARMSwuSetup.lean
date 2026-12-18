import Proofs.BlsHashToG2Point.Room
import Proofs.BlsSimpleSwu.ARMInvocation
import Proofs.BlsFp12Mul.ARMBorrowView

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.MapCall

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsSimpleSwu.ARM64
open Crypto.BlsSimpleSwu (encoded_reduced)
open Crypto.BlsFp6Mul (fromFp2 reduced)

structure Setup (l : Layout) (k : Fin 2) (base : BitVec 64) (s : State) : Prop where
  room : Room l (s.sp) 2432
  src : input s = l.area (.u k)
  dst : output s = l.area (.xy k)
  data : l.ready s.mem k
  workCode : ∀ i, l.work.Disjoint (codeArea base i)
  workLiteral : ∀ i, l.work.Disjoint (literalArea base i)
  frameCode : ∀ i, (frame s).Disjoint (codeArea base i)
  frameLiteral : ∀ i, (frame s).Disjoint (literalArea base i)
  workRead : ∀ p, l.work.Contains p → s.mem.canRead p 1 = true
  workWrite : ∀ p, l.work.Contains p → s.mem.canWrite p 1 = true

  placement : ∀ i j, j < (imageAt base i).code.length →
    (codeArea base i).Contains ((imageAt base i).base + BitVec.ofNat 64 j)
  atEntry : s.pc = base
  live : s.status = .Running
  alignedPC : base.toNat % 8 = 0
  alignedSP : s.spAligned = true
  alignedReturn : (s.readReg64 .lr).toNat % 4 = 0
  validCode : ∀ i, (codeArea base i).Valid
  validLiteral : ∀ k, (literalArea base k).Valid
  alignedLiteral : ∀ k, (literalArea base k).base.toNat % 8 = 0
  loaded : ∀ i, (imageAt base i).CodeLoaded s.mem
  readFrame : ∀ p, (frame s).Contains p → s.mem.canRead p 1 = true
  writeFrame : ∀ p, (frame s).Contains p → s.mem.canWrite p 1 = true
  readLiteral : ∀ k p, (literalArea base k).Contains p → s.mem.canRead p 1 = true
  constants : Constants base s.mem

variable {l : Layout} {k : Fin 2} {base : BitVec 64} {s : State}

theorem Setup.value (h : Setup l k base s) :
    BlsSimpleSwu.ARM64.parameter s = fromFp2 (l.param k) := by
  unfold BlsSimpleSwu.ARM64.parameter
  rw [h.src]
  exact h.data

theorem Setup.separation (h : Setup l k base s) :
    ∀ p, (scope base s).exclusive p → ¬(scope base s).shared p := by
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

open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped code_view restrict_byte_read
  restrict_byte_write readWords_view)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

theorem pair_view (sc : BorrowScope) (s : State) (p : BitVec 64) :
    readPair (view sc s).mem p = readPair s.mem p := by
  simp only [readPair,BlsFp6Neg.readFp2,readWords,view_mem,restricted_read64]

theorem constants_view (sc : BorrowScope) (s : State) (h : Constants base s.mem) :
    Constants base (view sc s).mem := by
  have w (p : BitVec 64) : readWords (view sc s).mem p = readWords s.mem p := by
    simp only [readWords,view_mem,restricted_read64]
  constructor
  · rw [w]
    exact h.one
  · rw [pair_view]
    exact h.coeffA
  · rw [pair_view]
    exact h.coeffB
  · rw [pair_view]
    exact h.coeffZ
  · rw [view_mem,readWords_view]
    exact h.curveSquared
  · intro i
    rw [w]
    exact h.squareModulus i
  · rw [view_mem,readWords_view]
    exact h.squared
  · rw [w]
    exact h.half
  · rw [w]
    exact h.inverseExponent
  · rw [w]
    exact h.invExponent
  · rw [w]
    exact h.invOne
  · intro i e
    rw [w]
    exact h.directModulus i e
  · intro i e
    rw [view_mem,restricted_read64]
    exact h.mulInverse i e
  · rw [w]
    exact h.exponent
  · rw [w]
    exact h.rootOne

noncomputable def invoke (h : Setup l k base s) : Invocation base where
  cpu := view (scope base s) s
  atEntry := h.atEntry
  live := h.live
  alignedPC := h.alignedPC
  alignedSP := h.alignedSP
  alignedReturn := h.alignedReturn
  alignedInput := by change (input s).base.toNat % 8 = 0; rw [h.src]; exact h.room.valid.aligned _
  alignedOutput := by change (output s).base.toNat % 8 = 0; rw [h.dst]; exact h.room.valid.aligned _
  stackAvailable := h.room.available
  canonical := by
    change reduced (readPair (view (scope base s) s).mem (input s).base)
    rw [pair_view,h.src]
    exact (congrArg reduced h.data).mpr (encoded_reduced (l.param k))
  inputValid := by change (input s).Valid; rw [h.src]; exact h.room.valid.area _
  outputValid := by change (output s).Valid; rw [h.dst]; exact h.room.valid.area _
  validCode := h.validCode
  validLiteral := h.validLiteral
  alignedLiteral := h.alignedLiteral
  stackOutput := by change (frame s).Disjoint (output s); rw [h.dst]; exact h.room.area _
  separated := h.separation
  loaded := fun i => code_view (h.loaded i) (sc := scope base s)
    (fun j fit => .inl (.inr (.inl ⟨i,h.placement i j fit⟩)))
  readInput := by
    intro p hit
    change (input s).Contains p at hit
    apply restrict_byte_read (sc := scope base s) (.inl (.inl hit))
    rw [h.src] at hit
    exact h.workRead p (h.room.valid.inside _ _ hit)
  writeOutput := by
    intro p hit
    change (output s).Contains p at hit
    apply restrict_byte_write (sc := scope base s) (.inl hit)
    rw [h.dst] at hit
    exact h.workWrite p (h.room.valid.inside _ _ hit)
  readFrame := fun p hit => restrict_byte_read (sc := scope base s) (.inr (.inr hit)) (h.readFrame p hit)
  writeFrame := fun p hit => restrict_byte_write (sc := scope base s) (.inr hit) (h.writeFrame p hit)
  readLiteral := fun i p hit => restrict_byte_read (sc := scope base s)
    (.inl (.inr (.inr ⟨i,hit⟩))) (h.readLiteral i p hit)
  constants := constants_view _ _ h.constants
  permissions := view_scoped _ _

theorem invoke_value (h : Setup l k base s) :
    BlsSimpleSwu.ARM64.parameter (invoke h).cpu = fromFp2 (l.param k) := by
  change readPair (view (scope base s) s).mem (input s).base = _
  rw [pair_view]
  exact h.value

#print axioms Setup.value
#print axioms Setup.separation
#print axioms pair_view
#print axioms constants_view
#print axioms invoke_value

end Crypto.BlsHashToG2Point.ARM64.MapCall
