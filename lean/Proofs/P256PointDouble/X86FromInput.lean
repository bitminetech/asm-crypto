import Proofs.P256PointDouble.X86ExecuteResources

namespace Crypto.P256.PointDouble.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open EthLib.Cryptography.Secp256r1 (Montgomery)

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

/-- Tie the arithmetic inputs to the actual caller buffer before the prologue.
    The machine resources refer to the deterministic state after the copies. -/
theorem execute_from_input {base : Val} {a : Authority} (s : Cpu) (p : Point Montgomery)
    (input : InputPhase base a s)
    (raw : pointAt s (s.regs.get .rsi) = ⟨p.x.raw.val, p.y.raw.val, p.z.raw.val⟩)
    (readable : (inputRegion s).Valid) (saveValid : (savedRegion s).Valid)
    (apart : (savedRegion s).Disjoint (inputRegion s))
    (work : Resources base a (loadPoint s))
    (b : values (loadPoint s) 10 = coefficient.raw.val)
    (output : ∀ t, CallSequence base a (List.finRange 34) (loadPoint s) t → OutputPhase base a t) :
    ∃ out events, LinkedReplay (family base) a s events out ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      pointAt out (s.regs.get .rdi) =
        ⟨(reference p).x.raw.val, (reference p).y.raw.val, (reference p).z.raw.val⟩ := by
  have openEffect := open_frame_effect s input.live
  have copy : Copied copyIn (openFrame s) (loadPoint s) 12 := by
    unfold loadPoint
    rw [← input_copy_shape]
    exact copy_prefix _ _ _ (by decide) openEffect.live input.validInput input.validLocal input.separate
  have coordinates := (loaded_coordinates s input.live copy readable saveValid apart).trans raw
  have x := congrArg Point.x coordinates
  have y := congrArg Point.y coordinates
  have z := congrArg Point.z coordinates
  have start : (loadPoint s).rip = base + 140#64 := by
    rw [copy.pc, openEffect.pc, input.start]
    change base + 34#64 + 106#64 = base + 140#64
    bv_omega
  have grants := derive_point_grants (loadPoint s) p start copy.live work x y z b
  exact execute_with_frame_grants s p input grants x y z b output

end Crypto.P256.PointDouble.X86_64
