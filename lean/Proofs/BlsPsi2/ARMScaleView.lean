import Proofs.BlsPsi2.ARMInvocation
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.BlsFp2MulFp.ARMTrace

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Mul (fieldRegion pairRegion fieldValue coeffs)
open Crypto.BlsFpNeg (modulus Words modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped restrict_byte_read restrict_byte_write
  code_view restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)

namespace Scale
export Crypto.BlsFp2MulFp.ARM64 (Image Invocation NativeResult SamePublic CallRun layout constants stack scopeAt
  imageRegion keepPlatform)
end Scale

def scaleInput (s : State) : Region := pairRegion (Scale.layout s).input
def scaleOutput (s : State) : Region := pairRegion (Scale.layout s).output
def scaleScalar (s : State) : Region := fieldRegion (Scale.layout s).scalar

structure ScaleEntry (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  loaded : ∀ i : Scale.Image, (i.program base).CodeLoaded s.mem
  codeValid : ∀ i : Scale.Image, (Scale.imageRegion base i).Valid
  inputValid : (scaleInput s).Valid
  scalarValid : (scaleScalar s).Valid
  outputValid : (scaleOutput s).Valid
  stackValid : (Scale.stack s).Valid
  poolValid : (Scale.constants base).Valid
  stackInput : (Scale.stack s).Disjoint (scaleInput s)
  stackScalar : (Scale.stack s).Disjoint (scaleScalar s)
  stackOutput : (Scale.stack s).Disjoint (scaleOutput s)
  stackCode : ∀ i : Scale.Image, (Scale.stack s).Disjoint (Scale.imageRegion base i)
  outputCode : ∀ i : Scale.Image, (scaleOutput s).Disjoint (Scale.imageRegion base i)
  stackPool : (Scale.stack s).Disjoint (Scale.constants base)
  outputPool : (scaleOutput s).Disjoint (Scale.constants base)
  separated : (scaleOutput s).Disjoint (scaleInput s)
  outputScalar : (scaleOutput s).Disjoint (scaleScalar s)
  readScalar : ∀ p, (scaleScalar s).Contains p → s.mem.canRead p 1 = true
  readInput : ∀ p, (scaleInput s).Contains p → s.mem.canRead p 1 = true
  writeOutput : ∀ p, (scaleOutput s).Contains p → s.mem.canWrite p 1 = true
  readStack : ∀ p, (Scale.stack s).Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (Scale.stack s).Contains p → s.mem.canWrite p 1 = true
  readPool : ∀ p, (Scale.constants base).Contains p → s.mem.canRead p 1 = true
  inputCanonical : (coeffs s.mem (Scale.layout s).input).canonical
  scalarCanonical : fieldValue s.mem (Scale.layout s).scalar < modulus
  modulus : readWords s.mem (Scale.constants base).base = modulusWords
  inverse : s.mem.read64 ((Scale.constants base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  stackAligned : s.spAligned = true
  saveAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  leafAligned : (Scale.layout s).spill.base &&& 15#64 = 0#64
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  inputAligned : (Scale.layout s).input.toNat % 8 = 0
  scalarAligned : (Scale.layout s).scalar.toNat % 8 = 0
  outputAligned : (Scale.layout s).output.toNat % 8 = 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem text_geometry (base : Address) (i : Scale.Image) :
    (i.program base).base = (Scale.imageRegion base i).base ∧
      (i.program base).code.length = (Scale.imageRegion base i).bytes := by
  constructor
  · cases i <;> rfl
  · cases i <;>
      simp only [BlsFp2MulFp.ARM64.Image.program,BlsFp2MulFp.ARM64.imageRegion,
        BlsFpMul.ARM64.imageRegion,BlsFpMul.ARM64.image,Crypto.Poly1305.ARM64.routineImage,
        Crypto.HMACSHA256.ARM64.programAt] <;> decide +kernel

theorem words_view (scope : BorrowScope) (m : Arm64.Memory) (p : Address) :
    readWords (restrictMem scope m) p = readWords m p := by
  simp only [readWords,restricted_read64]

theorem coeffs_view (scope : BorrowScope) (m : Arm64.Memory) (p : Address) :
    coeffs (restrictMem scope m) p = coeffs m p := by
  simp only [coeffs,words_view]

noncomputable def scaleView {base : Address} {s : State} (a : ScaleEntry base s) : Scale.Invocation base := by
  let area := Scale.scopeAt base s
  let small := view area s
  have shape : Scale.layout small = Scale.layout s := rfl
  have frame : Scale.stack small = Scale.stack s := rfl
  have scope : Scale.scopeAt base small = area := rfl
  refine {
    cpu := small, pc := a.pc, live := a.live, map := ?_, permissions := scope ▸ ?_,
    codesValid := a.codeValid, inputValid := shape.symm ▸ a.inputValid,
    scalarValid := shape.symm ▸ a.scalarValid, outputValid := shape.symm ▸ a.outputValid,
    stackValid := frame.symm ▸ a.stackValid, poolValid := a.poolValid,
    stackInput := ?_, stackScalar := ?_, stackOutput := ?_,
    stackCode := frame.symm ▸ a.stackCode, outputCode := shape.symm ▸ a.outputCode,
    stackPool := frame.symm ▸ a.stackPool, outputPool := shape.symm ▸ a.outputPool,
    shares := .inr (shape.symm ▸ a.separated), outputScalar := shape.symm ▸ a.outputScalar,
    readScalar := ?_, readInput := ?_, writeOutput := ?_, readStack := ?_, writeStack := ?_,
    readPool := ?_, inputCanonical := ?_, scalarCanonical := ?_, modulus := ?_, inverse := ?_,
    spAligned := a.stackAligned, saveAligned := a.saveAligned, leafAligned := shape.symm ▸ a.leafAligned,
    returnAligned := a.returnAligned, inputAligned := shape.symm ▸ a.inputAligned,
    scalarAligned := shape.symm ▸ a.scalarAligned, outputAligned := shape.symm ▸ a.outputAligned
  }
  · intro i
    apply code_view (a.loaded i)
    intro off fits
    apply Or.inl
    apply Or.inl
    refine ⟨i,?_⟩
    obtain ⟨addr,extent⟩ := text_geometry base i
    rw [addr]
    exact caller_region_contains_offset _ (a.codeValid i) _ (extent ▸ fits)
  · exact view_scoped area s.mem
  · rw [shape,frame]; exact a.stackInput
  · rw [shape,frame]; exact a.stackScalar
  · rw [shape,frame]; exact a.stackOutput
  · intro p inside
    rw [shape] at inside
    exact restrict_byte_read (.inl (.inr (.inr ⟨.inr inside,fun hit => a.outputScalar p ⟨hit,inside⟩⟩)))
      (a.readScalar p inside)
  · intro p inside
    rw [shape] at inside
    exact restrict_byte_read (.inl (.inr (.inr ⟨.inl inside,fun hit => a.separated p ⟨hit,inside⟩⟩)))
      (a.readInput p inside)
  · intro p inside
    rw [shape] at inside
    exact restrict_byte_write (.inl inside) (a.writeOutput p inside)
  · intro p inside
    rw [frame] at inside
    exact restrict_byte_read (.inr (.inr inside)) (a.readStack p inside)
  · intro p inside
    rw [frame] at inside
    exact restrict_byte_write (.inr inside) (a.writeStack p inside)
  · exact fun p inside => restrict_byte_read (.inl (.inr (.inl inside))) (a.readPool p inside)
  · rw [shape]
    change (coeffs (restrictMem area s.mem) (Scale.layout s).input).canonical
    rw [coeffs_view]
    exact a.inputCanonical
  · rw [shape]
    change fieldValue (restrictMem area s.mem) (Scale.layout s).scalar < _
    unfold fieldValue
    rw [words_view]
    exact a.scalarCanonical
  · exact (words_view area s.mem _).trans a.modulus
  · exact (restricted_read64 area s.mem _).trans a.inverse

end Crypto.BlsPsi2.ARM64
