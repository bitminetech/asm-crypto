import Proofs.BlsMillerLoop.X86OnRow

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

theorem Sweep.length (phase : Sweep) (s : X86.Cpu) : (phase.events s).length = 3 := rfl

theorem Sweep.public (phase : Sweep) {s t : Cpu}
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    phase.events s = phase.events t := by
  have a := (bumped s ls).2.2.2.1
  have b := (bumped t lt).2.2.2.1
  have front : observations bump s = observations bump t := by
    simp only [bump,observations]
    rw [step_add_reg_op .q .r15 false (.imm 576#64) ls rfl,
      step_add_reg_op .q .r15 false (.imm 576#64) lt rfl]
    simp (config := {decide := true}) [observed,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,Regs.get_set_ne,pc,sp]
  simp only [Sweep.events,a,b,front,pc]

#print axioms Sweep.length
#print axioms Sweep.public

end Crypto.BlsMillerLoop.X86_64
