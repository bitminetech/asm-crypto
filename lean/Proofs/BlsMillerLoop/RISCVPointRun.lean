import Proofs.BlsMillerLoop.RISCVPointTable
import Proofs.BlsMillerLoop.RISCVEffects
import Proofs.BlsMillerDouble.RISCVEqual
import Proofs.BlsMillerAdd.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMiller.RISCV64 (Resources clipped_original sumAnchor)
variable {start : Crypto.RISCV64.CPU}
variable {s : Crypto.RISCV64.CPU} {b : Buffers} {k : Stack} {left right : List Row}
  {r : Row} {f : Fp12}

theorem DoubleArgs.physical (a : DoubleArgs b left.length s)
    (h : Walk b (memory s) false left (r::right) f) (frame : Frame b k.full) (fits : k.fits)
    (top : s.reg 2 = k.child) (room : 1200 ≤ k.depth)
    (pc : s.pc = stepBase false start.pc)
    (entry : Resources false s (BlsMillerDouble.RISCV64.locations s) 816) (link : (s.reg 1).toNat % 2 = 0) :
    ∃ out es, Path start s es out ∧ BlsMillerDouble.RISCV64.Transcript (BlsMillerDouble.RISCV64.clip s) es ∧
      Returned s out ∧ Impact b k (memory s) (memory out) ∧
      Pending b (memory out) false left right r f := by
  have orig := clipped_original false s (BlsMillerDouble.RISCV64.locations s) 816
  obtain ⟨localOut,es,path,res,record⟩ :=
    BlsMillerDouble.RISCV64.serial (s := BlsMillerDouble.RISCV64.clip s) entry.clip (orig.inputs (a.inputs h)) link
  obtain ⟨out,raw,viewed,kept,_⟩ := entry.transport path
  rw [viewed] at res
  have value := BlsMillerDouble.RISCV64.lift_outcome (s := s) (t := out) res
  exact ⟨out,es,lift_point pc raw,record,a.consume h frame fits top room value kept⟩

theorem AddArgs.physical (a : AddArgs b left.length s)
    (h : Walk b (memory s) true left (r::right) f) (frame : Frame b k.full) (fits : k.fits)
    (top : s.reg 2 = k.child) (room : 2784 ≤ k.depth)
    (pc : s.pc = stepBase true start.pc)
    (entry : Resources true s (BlsMillerAdd.RISCV64.locations s) 720) (link : (s.reg 1).toNat % 2 = 0)
    (suffix : BlsMillerAdd.RISCV64.Suffix (sumAnchor s).pc s.mem) :
    ∃ out es, Path start s es out ∧ BlsMillerAdd.RISCV64.Transcript (BlsMillerAdd.RISCV64.clip s) es ∧
      Returned s out ∧ Impact b k (memory s) (memory out) ∧
      Pending b (memory out) true left right r f := by
  have orig := clipped_original true s (BlsMillerAdd.RISCV64.locations s) 720
  have suffix' : BlsMillerAdd.RISCV64.Suffix (sumAnchor (BlsMillerAdd.RISCV64.clip s)).pc (BlsMillerAdd.RISCV64.clip s).mem := by
    intro i fit
    simp only [BlsMillerAdd.RISCV64.clip,BlsMiller.RISCV64.clipped,BlsFp6Mul.RISCV64.view_mem,
      BlsFp6Mul.RISCV64.restricted_read8]
    exact suffix i fit
  obtain ⟨localOut,es,path,res,record⟩ :=
    BlsMillerAdd.RISCV64.serial (s := BlsMillerAdd.RISCV64.clip s) entry.clip suffix' (orig.inputs (a.inputs h)) link
  obtain ⟨out,raw,viewed,kept,_⟩ := entry.transport path
  rw [viewed] at res
  have value := BlsMillerAdd.RISCV64.lift_outcome (s := s) (t := out) res
  exact ⟨out,es,lift_point pc raw,record,a.consume h frame fits top room value kept⟩

#print axioms DoubleArgs.physical
#print axioms AddArgs.physical

end Crypto.BlsMillerLoop.RISCV64
