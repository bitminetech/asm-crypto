import Proofs.BlsPsi2.X86ThroughScale

namespace Crypto.BlsPsi2.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure ScaleReturned {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base+161#64
  rsp : s.regs.get .rsp = c.cpu.regs.get .rsp-248#64
  point : s.regs.get .rbx = c.cpu.regs.get .rdi
  mask : s.regs.get .r12 = (affineCPU base c.cpu).regs.get .r12
  live : s.ms = none
  code : ∀ i : Image, loaded i.bytes (i.address c.cpu base) s

theorem scale_outside {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s)
    (run : Crypto.BlsFp2MulFp.X86_64.Path (scaleCall prior).cpu (scaleCall prior).authority
      (scaleCPU base s) events t)
    (p : Val) (stack : ¬(scaleFrame c.cpu).Contains p) (out : ¬(temporary (pointArea c.cpu).base).Contains p) :
    t.mem.read p = (scaleCPU base s).mem.read p := by
  have geo := scale_geometry (scale_setup prior).2
  apply run.keeps_unwritten p
  intro written
  have owned : (Crypto.BlsFp2MulFp.X86_64.parameters (scaleCPU base s)).exclusive p := written.2
  change (Crypto.BlsFp2MulFp.X86_64.outputRegion (scaleCPU base s)).Contains p ∨
    (Crypto.BlsFp2MulFp.X86_64.stackRegion (scaleCPU base s)).Contains p at owned
  rw [geo.output,geo.stack] at owned
  exact owned.elim out stack

set_option maxRecDepth 15000 in
theorem scale_returned {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s)
    (run : Crypto.BlsFp2MulFp.X86_64.Path (scaleCall prior).cpu (scaleCall prior).authority
      (scaleCPU base s) events t)
    (result : Crypto.BlsFp2MulFp.X86_64.NativeResult (scaleCall prior) t) : ScaleReturned c t := by
  have e := (scale_setup prior).2
  have sp : t.regs.get .rsp = (scaleCPU base s).regs.get .rsp+8#64 := result.stack
  have returned : t.rip = (scaleCPU base s).mem.readSize .q ((scaleCPU base s).regs.get .rsp) := result.returns
  have point : t.regs.get .rbx = (scaleCPU base s).regs.get .rbx := result.saved 0
  have mask : t.regs.get .r12 = (scaleCPU base s).regs.get .r12 := result.saved 2
  refine ⟨returned.trans e.link,?_,point.trans e.point,mask.trans e.mask,result.live,?_⟩
  · rw [sp,e.rsp,callSlot_start,BitVec.sub_add_cancel]
  · intro i off width
    let p := i.address c.cpu base+BitVec.ofNat 64 off
    have code : codeMember base c.cpu p :=
      ⟨i,caller_region_contains_offset (i.extent c.cpu base) (c.valid i) off width⟩
    have noStack : ¬(scaleFrame c.cpu).Contains p :=
      fun h => c.separated p (.inr (scaleFrame_inside c p h)) (.inl code)
    have noOut : ¬(temporary (pointArea c.cpu).base).Contains p :=
      fun h => c.separated p (.inl ((scale_windows c).outputInside p h)) (.inl code)
    exact (congrArg UInt8.ofBitVec (scale_outside prior run p noStack noOut)).trans (e.code i off width)

end Crypto.BlsPsi2.X86_64
