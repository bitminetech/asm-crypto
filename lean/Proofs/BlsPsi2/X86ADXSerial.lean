import Proofs.BlsPsi2.X86ADXPoint

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXSerial : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)

def returnedInput (base : Val) (a : Cpu) := clearedStatus (normalInput base (scaledCPU base a))
def finalCPU (base : Val) (a : Cpu) := execute leave (returnedInput base a)

structure Serial {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  point : readState (byteView out.mem) (pointArea c.cpu).base = reference (originalPoint c.cpu)
  returns : out.rip = c.cpu.mem.readSize .q (incoming c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  status : out.regs.get .rax = 0#64
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  live : out.ms = none
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(pointArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p

attribute [local irreducible] affineCPU scaleCPU scaledCPU selectedCPU negInput negOutput normalInput clearedStatus in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem outer_serial {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a}
    {events : List Event} {route} (o : Outer c a r events route) :
    LinkedReplay (wrapper base) c.authority (returnedInput base a) (localTrace leave (returnedInput base a)) (finalCPU base a) ∧
      Serial c (finalCPU base a) := by
  let input := normalInput base (scaledCPU base a)
  let atReturn := returnedInput base a
  have tail := o.normal
  have loaded := tail.path.keeps_code (c.rights .wrapper) (o.ready.code .wrapper)
  obtain ⟨exit,ret⟩ := finish tail.pc tail.sp tail.live loaded (outer_words o)
  refine ⟨exit,⟨?_,ret.pc,ret.sp,ret.status.trans tail.status,ret.keep,?_,ret.live,?_⟩⟩
  · exact (congrArg (fun m : Mem => readState (byteView m) (pointArea c.cpu).base) ret.memory).trans (outer_point o)
  · have p0 := (through_affine_setup c).keeps_platform
    have p1 : platformState a = platformState (affineCPU base c.cpu) := r.platform
    have p2 := o.scalePrep.keeps_platform
    have p3 : platformState (scaledCPU base a) = platformState (scaleCPU base a) := o.scaled.platform
    have p4 := o.selectX.keeps_platform
    have p5 := o.negPrep.keeps_platform
    have p6 := o.neg.platform
    have p7 := o.selectY.keeps_platform
    have p8 := tail.path.keeps_platform
    exact exit.keeps_platform.trans (p8.trans (p7.trans (p6.trans (p5.trans (p4.trans (p3.trans (p2.trans (p1.trans p0))))))))
  · intro p stack point
    have keep := serial_keeps o p point (fun h => stack (callSlot_inside c p h))
      (fun h => stack (affine_spill_inside c p h)) (fun h => stack (scratch_inside c p h))
      (fun h => stack (scaleFrame_inside c p h)) (fun h => stack (neg_frame_inside c p h))
    have cell : (byteView atReturn.mem).cells p = (byteView c.cpu.mem).cells p :=
      keep.trans (congrArg (fun w => some (none,w)) (capture_outside c p stack))
    have one : atReturn.mem.read p = c.cpu.mem.read p := congrArg Prod.snd (Option.some.inj cell)
    exact (congrArg (fun m : Mem => m.read p) ret.memory).trans one

end Crypto.BlsPsi2.X86_64.ADX
