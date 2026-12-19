import Proofs.BlsMillerLoop.X86FieldEntry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.HMACSHA256 (stackRegion)

structure FieldResult (b : Buffers) (k : Stack) (s t : X86.Cpu) (sq : Bool) : Prop where
  returned : Returned s t
  effect : FieldEffect b k (memory s) (memory t)
  value : if sq then
    BlsFp12Square.X86_64.outputValue s t = BlsFp12Square.reference (BlsFp12Square.X86_64.inputValue s)
    else BlsFp12MulLineStandard.X86_64.outputValue s t =
      BlsFp12MulLineStandard.reference (BlsFp12MulLineStandard.X86_64.inputValue s)

variable {b : Buffers} {k : Stack} {s t : X86.Cpu} {base : Word} {v : Crypto.BlsMillerLoop.State}
  {f : Fp12} {add : Bool} {r : Row} {left right : List Row} {m out : Arm64.Memory}

theorem FieldResult.squared (res : FieldResult b k s t true)
    (a : SquareArgs b s) (h : Holds b (memory s) v) (frame : Frame b k.full) (fits : k.fits)
    (copy : CopyBack b b.work (memory t) out) : Impact b k (memory s) out ∧ Holds b out (square v) := by
  obtain ⟨impact,entries⟩ := res.effect.copy copy fits frame
  exact ⟨impact,a.complete h frame.buffers entries res.value copy.value⟩

theorem FieldResult.multiplied (res : FieldResult b k s t false)
    (a : MultiplyArgs b s) (prev : Walk b m add left (r::right) f)
    (h : Pending b (memory s) add left right r f) (frame : Frame b k.full) (fits : k.fits)
    (copy : CopyBack b b.temp (memory t) out) :
    Impact b k (memory s) out ∧ Walk b out add (left ++ [r]) right f := by
  obtain ⟨impact,entries⟩ := res.effect.copy copy fits frame
  exact ⟨impact,a.complete h prev frame.buffers entries res.value copy.value⟩

theorem SquareArgs.post [BlsFp12Square.X86_64.FeatureProfile] {c : BlsFp12Square.X86_64.Invocation base}
    (a : SquareArgs b c.cpu) (frame : Frame b k.full) (fits : k.fits)
    (top : c.cpu.regs.get .rsp = k.child) (room : 2344 ≤ k.depth)
    (res : BlsFp12Square.X86_64.SerialResult c t) : FieldResult b k c.cpu t true :=
  ⟨returned_square res,a.effect frame fits top room res,res.value⟩

theorem MultiplyArgs.post [BlsFp12MulLineStandard.X86_64.FeatureProfile] {c : BlsFp12MulLineStandard.X86_64.Invocation base}
    (a : MultiplyArgs b c.cpu) (frame : Frame b k.full) (fits : k.fits)
    (top : c.cpu.regs.get .rsp = k.child) (room : 1704 ≤ k.depth)
    (res : BlsFp12MulLineStandard.X86_64.SerialResult c t) : FieldResult b k c.cpu t false :=
  ⟨returned_multiply res,a.effect frame fits top room res,res.value⟩

#print axioms FieldResult.squared
#print axioms FieldResult.multiplied
#print axioms SquareArgs.post
#print axioms MultiplyArgs.post

end Crypto.BlsMillerLoop.X86_64
