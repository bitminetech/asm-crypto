import Proofs.Ed25519PublicKey.X86CopyResult
import Proofs.Ed25519PublicKey.X86PointMulReference
import Proofs.Ed25519PublicKey.X86PowerReference

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (returnCode return_run restored_stack_and_link)
open Crypto.Ed25519.PublicKey (scalarMul prefixPoint_complete)
open Crypto.X25519.Invert (ProductChain exponent)

theorem return_preserves_memory (s : Cpu) (frame : Val) (len : Nat) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + frame + 48#64)) = true) :
    (run (returnCode frame len) s).mem = s.mem :=
  (congrArg Cpu.mem (return_run s frame len live target)).trans (restored_stack_and_link s frame len).2.2

structure MulReturnMath (s : Cpu) : Prop where
  apart : ReadingCopy (mulFinished s) 0 16
  target : (mulFinished s).regs.get .rbx = s.regs.get .rdi
  live : (mulFinished s).ms = none
  returnedLive : (mulOutput s).ms = none
  returnCanonical : canonical ((mulOutput s).mem.readSize .q ((mulOutput s).regs.get .rsp + 392#64 + 48#64)) = true

structure PowerReturnMath (base : Val) (s : Cpu) : Prop where
  math : PowerMathPlacement base s (fieldAt s (s.regs.get .rdi))
  apart : ReadingCopy (powerFinished base s) 32 4
  target : (powerFinished base s).regs.get .rbx = s.regs.get .rdx
  live : (powerFinished base s).ms = none
  returnedLive : (powerOutput base s).ms = none
  returnCanonical : canonical ((powerOutput base s).mem.readSize .q ((powerOutput base s).regs.get .rsp + 72#64 + 48#64)) = true

attribute [local irreducible] run mulFinished powerFinished mulPrefix powerPrefix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulReturned_reference {base authority s q scalar} (path : PointMulPlacement base authority s)
    (input : MulReferencePlacement authority s q scalar) (final : MulReturnMath s) :
    (pointAt (mulReturned s) (s.regs.get .rdi)).point = scalarMul q 256 scalar := by
  have copy := copiedPoint (mulFinished s) final.live final.apart
  rw [final.target] at copy
  have output : pointAt (mulOutput s) (s.regs.get .rdi) = pointAt (mulFinished s) ((mulFinished s).regs.get .rsp) := copy
  have unchanged : (mulReturned s).mem = (mulOutput s).mem :=
    return_preserves_memory (mulOutput s) 392#64 7 final.returnedLive final.returnCanonical
  have exactPoint : pointAt (mulReturned s) (s.regs.get .rdi) = pointAt (mulOutput s) (s.regs.get .rdi) := by
    unfold pointAt fieldAt Crypto.X25519.Add.X86_64.memoryWords
    rw [unchanged]
  rw [exactPoint, output]
  change accumulator (mulFinished s) = _
  unfold mulFinished
  exact (mulPrefix_reference path input 256 (by decide)).trans (prefixPoint_complete q scalar 256)

private theorem copiedPower_at (done : Cpu) (target : Val) (live : done.ms = none)
    (apart : ReadingCopy done 32 4) (dst : done.regs.get .rbx = target) :
    fieldAt (run powerOutputCode done) target = powerAccumulator done :=
  (congrArg (fieldAt (run powerOutputCode done)) dst.symm).trans (copiedPower done live apart)

private theorem restoredPower_mem (out : Cpu) (live : out.ms = none)
    (target : canonical (out.mem.readSize .q (out.regs.get .rsp + 72#64 + 48#64)) = true) :
    (run powerRestore (powerStatusReady out)).mem = out.mem := by
  let ready := powerStatusReady out
  have frame := powerStatus_frame out live
  have link : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 72#64 + 48#64)) = true := by
    rw [show ready.mem = out.mem from frame.1, show ready.regs.get .rsp = out.regs.get .rsp from frame.2.1]
    exact target
  exact (return_preserves_memory ready 72#64 4 frame.2.2.2 link).trans frame.1

private theorem fieldAt_sameMemory (a b : Cpu) (target : Val) (same : a.mem = b.mem) :
    fieldAt a target = fieldAt b target := by
  unfold fieldAt Crypto.X25519.Add.X86_64.memoryWords
  rw [same]

private theorem powerFinished_eq_prefix (base : Val) (s : Cpu) :
    powerFinished base s = powerPrefix base s 255 := by
  unfold powerFinished
  rfl

private theorem powerFinished_reference {base authority s} (path : PowerPlacement base authority s)
    (math : PowerMathPlacement base s (fieldAt s (s.regs.get .rdi))) :
    ProductChain (fieldAt s (s.regs.get .rdi)) 255 exponent (powerAccumulator (powerFinished base s)) :=
  (congrArg (fun done => ProductChain (fieldAt s (s.regs.get .rdi)) 255 exponent (powerAccumulator done))
    (powerFinished_eq_prefix base s)).mpr (powerPrefix_reference path math 255 (by decide))

private theorem powerReturned_field {base s} (input : PowerReturnMath base s) :
    fieldAt (powerReturned base s) (s.regs.get .rdx) = powerAccumulator (powerFinished base s) := by
  have memory := (congrArg Cpu.mem (powerReturned_afterStatus base s)).trans
    (restoredPower_mem (powerOutput base s) input.returnedLive input.returnCanonical)
  exact (fieldAt_sameMemory (powerReturned base s) (powerOutput base s) (s.regs.get .rdx) memory).trans
    (copiedPower_at (powerFinished base s) (s.regs.get .rdx) input.live input.apart input.target)

theorem powerReturned_reference {base authority s} (path : PowerPlacement base authority s)
    (input : PowerReturnMath base s) :
    ProductChain (fieldAt s (s.regs.get .rdi)) 255 exponent (fieldAt (powerReturned base s) (s.regs.get .rdx)) :=
  (congrArg (ProductChain (fieldAt s (s.regs.get .rdi)) 255 exponent) (powerReturned_field input)).mpr
    (powerFinished_reference path input.math)

end Crypto.Ed25519.PublicKey.X86_64
