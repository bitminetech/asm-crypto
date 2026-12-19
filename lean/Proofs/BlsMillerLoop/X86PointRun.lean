import Proofs.BlsMillerLoop.X86PointTable
import Proofs.BlsMillerLoop.X86Effects

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.Baseline (Authority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile] {start : X86.Cpu} {auth : Authority}
variable {s : X86.Cpu} {b : Buffers} {k : Stack} {left right : List Row}
  {r : Row} {f : Fp12}

theorem DoubleArgs.physical (a : DoubleArgs b left.length s)
    (h : Walk b (memory s) false left (r::right) f) (frame : Frame b k.full) (fits : k.fits)
    (top : s.regs.get .rsp = k.child) (room : 1144 ≤ k.depth)
    (pc : s.rip = stepBase false start.rip) (entry : BlsMillerDouble.X86_64.Entry s auth) :
    ∃ out es, Path start auth s es out ∧ BlsMillerDouble.X86_64.Transcript s auth es ∧
      Returned s out ∧ Impact b k (memory s) (memory out) ∧
      Pending b (memory out) false left right r f := by
  obtain ⟨out,es,path,res,record,kept⟩ := BlsMillerDouble.X86_64.serial entry (a.inputs h)
  refine ⟨out,es,.point pc path,record,a.consume h frame fits top room res ?_⟩
  intro p no
  simp only [memory,Crypto.X86_64.byteView,Arm64.Memory.ofFn,kept p no]

theorem AddArgs.physical (a : AddArgs b left.length s)
    (h : Walk b (memory s) true left (r::right) f) (frame : Frame b k.full) (fits : k.fits)
    (top : s.regs.get .rsp = k.child) (room : 2712 ≤ k.depth)
    (pc : s.rip = stepBase true start.rip) (entry : BlsMillerAdd.X86_64.Entry s auth) :
    ∃ out es, Path start auth s es out ∧ BlsMillerAdd.X86_64.Transcript s auth es ∧
      Returned s out ∧ Impact b k (memory s) (memory out) ∧
      Pending b (memory out) true left right r f := by
  obtain ⟨out,es,path,res,record,kept⟩ := BlsMillerAdd.X86_64.serial entry (a.inputs h)
  refine ⟨out,es,.point pc path,record,a.consume h frame fits top room res ?_⟩
  intro p no
  simp only [memory,Crypto.X86_64.byteView,Arm64.Memory.ofFn,kept p no]

#print axioms DoubleArgs.physical
#print axioms AddArgs.physical

end Crypto.BlsMillerLoop.X86_64
