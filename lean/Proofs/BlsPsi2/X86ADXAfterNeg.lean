import Proofs.BlsPsi2.X86ADXThroughNeg

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem y_select_ready {base : Val} {c : Invocation base} {before s t : Cpu} {route}
    (entry : NegEntry c before s) (ran : NegResult c s t route) : BeforeSelect c true t := by
  refine ⟨ran.pc,ran.point,ran.stack,ran.mask,ran.live,?_⟩
  intro i off width
  let p := i.address c.cpu base+BitVec.ofNat 64 off
  have code : codeMember base c.cpu p :=
    ⟨i,caller_region_contains_offset (i.extent c.cpu base) (c.valid i) off width⟩
  have noStack : ¬(negFrame c.cpu).Contains p :=
    fun h => c.separated p (.inr (neg_frame_inside c p h)) (.inl code)
  have noOut : ¬(temporary (pointArea c.cpu).base).Contains p :=
    fun h => c.separated p (.inl ((scale_windows c).outputInside p h)) (.inl code)
  exact (congrArg UInt8.ofBitVec (ran.outside p noOut noStack)).trans (entry.code i off width)

end Crypto.BlsPsi2.X86_64.ADX
