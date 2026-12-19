import Proofs.BlsMillerLoop.ARMPointTable
import Proofs.BlsMillerLoop.ARMEffects
import Proofs.BlsMillerDouble.ARMEqual
import Proofs.BlsMillerAdd.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMiller.ARM64 (view_original)
open Crypto.BlsFp12Mul.ARM64 (restore_linked_path)
variable {base : Word}
variable {s : Arm64.State} {b : Buffers} {k : Stack} {left right : List Row}
  {r : Row} {f : Fp12}

theorem DoubleArgs.physical (a : DoubleArgs b left.length s)
    (h : Walk b (memory s) false left (r::right) f) (frame : Frame b k.full) (fits : k.fits)
    (top : s.sp = k.child) (room : 1248 ≤ k.depth)
    (entry : BlsMillerDouble.ARM64.Entry (stepBase false base) s) :
    ∃ out es, Path base s es out ∧ BlsMillerDouble.ARM64.Transcript (stepBase false base) (BlsMillerDouble.ARM64.clip (stepBase false base) s) es ∧
      Returned s out ∧ Impact b k (memory s) (memory out) ∧
      Pending b (memory out) false left right r f := by
  have orig := view_original (BlsMillerDouble.ARM64.scope (stepBase false base) s) s (BlsMillerDouble.ARM64.locations s)
  have localEntry : BlsMillerDouble.ARM64.Entry (stepBase false base) (BlsMillerDouble.ARM64.clip (stepBase false base) s) :=
    ⟨entry.ctx.clip,entry.aligned,entry.live,entry.pc⟩
  obtain ⟨localOut,es,path,res,record⟩ := BlsMillerDouble.ARM64.serial localEntry (orig.inputs (a.inputs h))
  obtain ⟨out,raw,viewed,kept⟩ :=
    restore_linked_path (scope := BlsMillerDouble.ARM64.scope (stepBase false base) s) path s rfl
  rw [viewed] at res
  have value := BlsMillerDouble.ARM64.lift_outcome (s := s) (t := out) res
  exact ⟨out,es,lift_point raw,record,a.consume h frame fits top room value kept⟩

theorem AddArgs.physical (a : AddArgs b left.length s)
    (h : Walk b (memory s) true left (r::right) f) (frame : Frame b k.full) (fits : k.fits)
    (top : s.sp = k.child) (room : 2816 ≤ k.depth)
    (entry : BlsMillerAdd.ARM64.Entry (stepBase true base) s) :
    ∃ out es, Path base s es out ∧ BlsMillerAdd.ARM64.Transcript (stepBase true base) (BlsMillerAdd.ARM64.clip (stepBase true base) s) es ∧
      Returned s out ∧ Impact b k (memory s) (memory out) ∧
      Pending b (memory out) true left right r f := by
  have orig := view_original (BlsMillerAdd.ARM64.scope (stepBase true base) s) s (BlsMillerAdd.ARM64.locations s)
  have localEntry : BlsMillerAdd.ARM64.Entry (stepBase true base) (BlsMillerAdd.ARM64.clip (stepBase true base) s) :=
    ⟨entry.ctx.clip,entry.aligned,entry.live,entry.pc⟩
  obtain ⟨localOut,es,path,res,record⟩ := BlsMillerAdd.ARM64.serial localEntry (orig.inputs (a.inputs h))
  obtain ⟨out,raw,viewed,kept⟩ :=
    restore_linked_path (scope := BlsMillerAdd.ARM64.scope (stepBase true base) s) path s rfl
  rw [viewed] at res
  have value := BlsMillerAdd.ARM64.lift_outcome (s := s) (t := out) res
  exact ⟨out,es,lift_point raw,record,a.consume h frame fits top room value kept⟩

#print axioms DoubleArgs.physical
#print axioms AddArgs.physical

end Crypto.BlsMillerLoop.ARM64
