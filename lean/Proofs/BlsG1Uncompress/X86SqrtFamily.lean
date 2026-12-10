import Proofs.BlsG1Uncompress.X86FamilySum
import Proofs.BlsG1Uncompress.X86StandardMultiply
import Proofs.BlsG1Uncompress.X86ADXMultiply
import Proofs.BlsG1Uncompress.X86AfterCubeCall
import Proofs.BlsFpSqrt.X86StandardPaired

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState)
open Crypto.X86_64.Linked (Family LinkedReplay sumFamily)
open Crypto.BlsFpPow.X86_64 (scaleIndex)
open Crypto.BlsFpSqrt.X86_64.Standard (Invocation Native SamePublic SerialResult powerAt multiplyAt)

def sqrtWrapperFamily (fast : Bool) (base : Val) : Family Unit where
  bytes := fun _ => Crypto.BlsFpSqrt.X86_64.Standard.instructions fast
  address := fun _ => base
  decoder := fun _ => Crypto.BlsFpSqrt.X86_64.decodeChunk
  form := fun _ => Crypto.BlsFpSqrt.X86_64.WrapperForm
  observes := fun _ => Crypto.BlsFpSqrt.X86_64.accesses
  observes_overlay _ := Crypto.Poly1305.X86_64.localAccesses_overlay
  memory_effect form := form.memory_effect
  platform form s live := by cases form with | ordinary known => exact Crypto.X25519.Invert.X86_64.linked_platform known s live

def powerWrapperFamily (fast : Bool) (base : Val) : Family Unit where
  bytes := fun _ => Crypto.BlsFpPow.X86_64.Standard.instructions fast
  address := fun _ => base
  decoder := fun _ => Crypto.BlsFpPow.X86_64.Standard.decodeChunk
  form := fun _ => Crypto.BlsFpPow.X86_64.WrapperForm
  observes := fun _ => Crypto.BlsFpPow.X86_64.accesses
  observes_overlay _ := Crypto.Poly1305.X86_64.localAccesses_overlay
  memory_effect form := form.memory_effect
  platform form s live := by
    cases form with
    | ordinary allowed => exact Crypto.X25519.Invert.X86_64.linked_platform allowed s live
    | scale exactOp =>
      subst exactOp
      have direction (x y : Val) (count : Nat) (cf overflow af : Bool) (f : Flags) :
          (Flags.shiftFlags .shl .q x y count cf overflow af f).df = f.df := rfl
      simp (config := {decide := true}) [platformState, scaleIndex, X86.step, Cpu.stopped, live, Op.lockIllegal,
        Flags.shiftCount, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Value.trunc_q, Value.writeView_q, direction]

theorem sqrt_wrapper_replay {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu} {events : List Event}
    (path : Crypto.BlsFpSqrt.X86_64.Standard.WrapperReplay fast base rights s events t) :
    LinkedReplay (sqrtWrapperFamily fast base) rights s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step (family := sqrtWrapperFamily fast base) (r := ()) live fetched form seen grants ih

theorem power_wrapper_replay {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu} {events : List Event}
    (path : Crypto.BlsFpPow.X86_64.Standard.WrapperReplay fast base rights s events t) :
    LinkedReplay (powerWrapperFamily fast base) rights s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step (family := powerWrapperFamily fast base) (r := ()) live fetched form seen grants ih

end Crypto.BlsG1Uncompress.X86_64
