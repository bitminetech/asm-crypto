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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerReturned_reference {base authority s} (path : PowerPlacement base authority s)
    (input : PowerReturnMath base s) :
    ProductChain (fieldAt s (s.regs.get .rdi)) 255 exponent (fieldAt (powerReturned base s) (s.regs.get .rdx)) := by
  have copy := copiedPower (powerFinished base s) input.live input.apart
  rw [input.target] at copy
  have output : fieldAt (powerOutput base s) (s.regs.get .rdx) = powerAccumulator (powerFinished base s) := copy
  let out := powerOutput base s
  let ready := powerStatusReady out
  have frame := powerStatus_frame out input.returnedLive
  have link : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 72#64 + 48#64)) = true := by
    rw [show ready.mem = out.mem from frame.1, show ready.regs.get .rsp = out.regs.get .rsp from frame.2.1]
    exact input.returnCanonical
  have unchanged : (powerReturned base s).mem = (powerOutput base s).mem :=
    (congrArg Cpu.mem (powerReturned_afterStatus base s)).trans
      ((return_preserves_memory ready 72#64 4 frame.2.2.2 link).trans frame.1)
  have exactField : fieldAt (powerReturned base s) (s.regs.get .rdx) = fieldAt (powerOutput base s) (s.regs.get .rdx) := by
    unfold fieldAt Crypto.X25519.Add.X86_64.memoryWords
    rw [unchanged]
  rw [exactField, output]
  unfold powerFinished
  exact powerPrefix_reference path input.math 255 (by decide)

end Crypto.Ed25519.PublicKey.X86_64
