import Proofs.BlsPsi2.X86ADXNegAdmission

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXNegValues : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

private theorem y_reduced (p : Crypto.BlsG2Neg.Point) : Crypto.BlsFp6Mul.reduced (Crypto.BlsG2Affine.reference p).2 := by
  unfold Crypto.BlsG2Affine.reference
  let y := (Crypto.BlsG2Affine.decode p).toAffine.2
  exact ⟨y.c0.lt,y.c1.lt⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem affine_y {base : Val} {c : Invocation base} {s : Cpu}
    (r : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s) :
    (Crypto.BlsFp6Neg.readFp2 (byteView s.mem) (affineArea (scratch c.cpu).base 1).base).canonical := by
  have y := congrArg Prod.snd r.value
  have addr : (Crypto.BlsG2Affine.X86_64.layout (affineCall c).cpu).outputBase = (scratch c.cpu).base :=
    (affine_entry c).output
  change ((Crypto.BlsFpMul.X86_64.readLimbs s.mem
    ((Crypto.BlsG2Affine.X86_64.layout (affineCall c).cpu).outputBase+96#64)).value,
    (Crypto.BlsFpMul.X86_64.readLimbs s.mem
      ((Crypto.BlsG2Affine.X86_64.layout (affineCall c).cpu).outputBase+96#64+48#64)).value) = _ at y
  rw [addr,limbs_view,limbs_view] at y
  change Crypto.BlsFp6Mul.reduced ((readWords (byteView s.mem) ((scratch c.cpu).base+96#64)).value,
    (readWords (byteView s.mem) ((scratch c.cpu).base+96#64+48#64)).value)
  rw [y]
  exact y_reduced _

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem select_x_outside {base : Val} {c : Invocation base} {s : Cpu}
    (b : BeforeSelect c false s) (p : Val) (away : ¬(selectedDst c.cpu false).Contains p) :
    (byteView (selectedCPU false s).mem).cells p = (byteView s.mem).cells p := by
  have en := select_entry b
  have output := (select_stage b).2
  have d : 96 ≤ (p-(selectCPU false s).regs.get .rdi).toNat := by
    rw [en.dst]
    exact caller_outside_delta _ (coordinate_valid c.pointValid 0) p away
  let start := selectCPU false s
  let word := chosenWord start (finite c.cpu)
  have h : byteView (selectedCPU false s).mem =
      Crypto.HMACSHA256.ARM64.writeWords (byteView start.mem) (start.regs.get .rdi) word 12 :=
    output.memory
  have same : start.mem = s.mem := (select_arguments s false b.live).1.mem
  exact (congrArg (fun m : Arm64.Memory => m.cells p) h).trans
    ((writeWords_outside _ _ word 12 p d).trans (congrArg (fun m : Mem => (byteView m).cells p) same))

structure NegValues {base : Val} (c : Invocation base) (t : Cpu) : Prop where
  source : (Crypto.BlsFp2NegStandard.X86_64.readCoefficients t (Crypto.BlsFp2NegStandard.X86_64.left t).base).canonical
  pool : memoryWords t (negatePool base c.cpu).base = modulusWords

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem neg_values {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (r : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s)
    (path : ScalePath (scaleCall r) events t)
    (result : ScaleResult (scaleCall r) t) :
    NegValues c (negateCPU base (selectedCPU false t)) := by
  let ready := x_select_ready r path result
  let mid := selectedCPU false t
  let x := negateCPU base mid
  have neg := (neg_setup ready).2
  have scaled := (scale_setup r).2
  have view (p : Val) (h : ¬(callSlot c.cpu).Contains p) : (byteView x.mem).cells p = (byteView mid.mem).cells p :=
    congrArg (fun v => some (none,v)) (neg.outside p h)
  have affineInput : (Crypto.BlsFp6Neg.fp2Region (affineArea (scratch c.cpu).base 1).base).Valid := neg_source_valid c
  constructor
  · unfold Crypto.BlsFp2NegStandard.X86_64.readCoefficients
    rw [Crypto.BlsFp2NegStandard.X86_64.mem_layout,Crypto.BlsFp2NegStandard.X86_64.mem_layout]
    change (Crypto.BlsFp6Neg.readFp2 (byteView x.mem) (Crypto.BlsFp2NegStandard.X86_64.left x).base).canonical
    rw [show (Crypto.BlsFp2NegStandard.X86_64.left x).base = _ from neg.src]
    have memory : Crypto.BlsFp6Neg.readFp2 (byteView x.mem) (affineArea (scratch c.cpu).base 1).base =
        Crypto.BlsFp6Neg.readFp2 (byteView s.mem) (affineArea (scratch c.cpu).base 1).base := by
      apply Crypto.BlsFp6Neg.fp2_bytes_agree _ _ affineInput
      intro p h
      have y := neg_source_inside c p h
      have slot : ¬(callSlot c.cpu).Contains p := fun hit => scratch_callSlot c p ⟨hit,y⟩
      have input : ¬(pointArea c.cpu).Contains p := fun hit => c.pointStack p ⟨hit,scratch_inside c p y⟩
      have dst : ¬(selectedDst c.cpu false).Contains p := fun hit => input (coordinate_inside c.pointValid 0 p hit)
      have child : ¬(scaleFrame c.cpu).Contains p := fun hit => scaleFrame_scratch c p ⟨hit,y⟩
      have temp : ¬(temporary (pointArea c.cpu).base).Contains p := fun hit => input ((scale_windows c).outputInside p hit)
      exact (view p slot).trans ((select_x_outside ready p dst).trans
        (congrArg (fun b => some (none,b)) ((scale_outside r path p child temp).trans (scaled.outside p slot))))
    rw [memory]
    exact affine_y r
  · rw [Crypto.BlsFp2Inverse.X86_64.memory_words,limbs_view]
    have same : ReadSame (byteView x.mem) (byteView c.cpu.mem) (negatePool base c.cpu) := by
      intro p h
      have shared : (scope base c.cpu).shared p := .inr (.inl (.inr (.inr (.inr (.inl h)))))
      have frame : ¬(frame c.cpu).Contains p := fun w => c.separated p (.inr w) shared
      have pt : ¬(pointArea c.cpu).Contains p := fun w => c.separated p (.inl w) shared
      have slot : ¬(callSlot c.cpu).Contains p := fun w => frame (callSlot_inside c p w)
      have dst : ¬(selectedDst c.cpu false).Contains p := fun w => pt (coordinate_inside c.pointValid 0 p w)
      exact (view p slot).trans ((select_x_outside ready p dst).trans
        (congrArg (fun b => some (none,b)) ((scale_outside r path p
          (fun w => frame (scaleFrame_inside c p w)) (fun w => pt ((scale_windows c).outputInside p w))).trans
          ((scaled.outside p slot).trans ((affine_preserves r p
            (fun w => frame (affine_spill_inside c p w)) (fun w => frame (scratch_inside c p w))).trans
             ((affine_entry c).unchanged p frame))))))
    have limbs := same.limbs c.negatePoolValid (by change 48 ≤ 48; decide)
    change readWords (byteView x.mem) (negatePool base c.cpu).base =
      readWords (byteView c.cpu.mem) (negatePool base c.cpu).base at limbs
    rw [limbs]
    exact (limbs_view _ _).symm.trans c.negateModulus

end Crypto.BlsPsi2.X86_64.ADX
