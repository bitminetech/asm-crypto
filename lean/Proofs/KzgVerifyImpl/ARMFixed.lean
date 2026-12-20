import Proofs.KzgVerifyImpl.ARMFront
import Proofs.KzgVerifyImpl.ARMPlatform
import Proofs.BlsG1Mul.ARMStandardPlatform
import Proofs.BlsG1Add.ARMStandardPlatform

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : State}


open Crypto.ARM64.Imported (ModeledCPUABI)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.Kzg.FrCanonical.ARM64 (Invocation finished call_ready return_frame serial_result)

variable {fast : Bool}

theorem Fixed.frame {keep : Nat → Bool} (r : RegisterFrame keep s t) (h : keep 18 = true) : Fixed fast s t :=
  ⟨r.regs 18 h,BlsXmd.ARM64.vector_registers r.vectors,fun _ => r.vectors,r.fpsr,r.threadPointer⟩

theorem Fixed.abi (z : ModeledCPUABI s t) : Fixed fast s t :=
  ⟨congrFun z.nonvolatile 0,BlsXmd.ARM64.vector_registers z.vectors,
    fun _ => z.vectors,z.fpsr,z.threadPointer⟩

theorem canonical_fixed (v : Invocation base) : Fixed fast v.cpu (finished v.cpu) := by
  have ready := call_ready v
  obtain ⟨w,mem,value,_,live,ok⟩ := ready.multiply
  exact Fixed.abi (serial_result ready w mem value live ok (return_frame ready w mem)).abi

theorem Journey.fixed {e} (h : Journey base s e t) : Fixed fast s t := by
  induction h with
  | wrapper r => exact Fixed.of_full (wrapper_platform r)
  | neg done _ =>
    subst_vars
    exact Fixed.frame (Crypto.KzgFrNeg.ARM64.frame _) (by decide)
  | canon cpu path =>
    obtain ⟨_,_,_,_,_,rfl⟩ := path
    subst_vars
    exact canonical_fixed _
  | mulP r => exact Fixed.frame (Crypto.BlsG1Mul.ARM64.Standard.family_platform r) (by decide)
  | addP r => exact Fixed.frame (Crypto.BlsG1Add.Standard.ARM64.family_platform r) (by decide)
  | flip kept _ => exact Fixed.frame kept (by decide)
  | mulQ kept _ =>
    exact ⟨kept.2.2.2,BlsXmd.ARM64.vector_registers kept.1,fun _ => kept.1,kept.2.1,kept.2.2.1⟩
  | addQ kept _ => exact Fixed.abi kept
  | pairing _ _ z => exact Fixed.abi z.abi
  | append _ _ a b => exact a.trans b

#print axioms Fixed.frame
#print axioms Fixed.abi
#print axioms canonical_fixed
#print axioms Journey.fixed

end Crypto.Kzg.VerifyImpl.ARM64.Stages
