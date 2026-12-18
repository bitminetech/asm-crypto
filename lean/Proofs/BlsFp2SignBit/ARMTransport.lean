import Proofs.BlsFp2SignBit.ARMExterior

namespace Crypto.BlsFp2SignBit.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported

theorem transport_abi {m n s t : State} (serial : ModeledCPUABI m n)
    (initial : CPUProjection m = CPUProjection s) (final : CPUProjection n = CPUProjection t) : ModeledCPUABI s t := by
  have field {A : Type} (get : State → A) (project : ∀ u, get (CPUProjection u) = get u)
      (held : get n = get m) : get t = get s := by
    have begin := congrArg get initial
    have end_ := congrArg get final
    simp only [project] at begin end_
    exact end_.symm.trans (held.trans begin)
  refine ⟨?_, field State.sp projection_sp serial.stack, field State.vregs (fun _ => rfl) serial.vectors,
    field State.fpsr (fun _ => rfl) serial.fpsr, field State.tpidrEl0 (fun _ => rfl) serial.threadPointer⟩
  funext i
  exact field (fun u => nonvolatile u i) (fun _ => projection_read64 _ _) (congrFun serial.nonvolatile i)

end Crypto.BlsFp2SignBit.ARM64
