import Proofs.BlsMillerLoop.X86LocalWrite
import Proofs.BlsClearCofactor.X86Boundary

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
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.X86_64 (byteView_write64)
open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

open Crypto.BlsFp12CyclotomicPow.X86_64 (grants_append observations_append)
open Crypto.Poly1305.X86_64 (execute_append)

def SaveWrites (s : Cpu) (auth : Authority) :=
  ∀ p, (stack s).savedArea.Contains p → CanWrite auth p

def RestoreReads (s : Cpu) (auth : Authority) :=
  ∀ i < 56, CanRead auth (s.regs.get .rsp+8#64+BitVec.ofNat 64 i)

theorem push_grants (live : s.ms = none) (fit : (stack s).fits)
    (write : SaveWrites s auth) : Grants auth (callerEnter 8#64 4) s :=
  BlsClearCofactor.X86_64.capture_grants s auth live
    (Stack.save_valid fit (by exact (by decide : 8 ≤ 56))) write

theorem push_public (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    observations (callerEnter 8#64 4) s = observations (callerEnter 8#64 4) t :=
  BlsClearCofactor.X86_64.capture_public s t ls lt pc sp

theorem release_grants (live : s.ms = none) (read : RestoreReads s auth) : Grants auth release s :=
  BlsClearCofactor.X86_64.restore_data s auth live read

theorem release_public (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) : observations release s = observations release t :=
  BlsClearCofactor.X86_64.restore_public s t ls lt pc sp

variable [FeatureProfile]
local instance : BlsFp12CyclotomicPow.X86_64.FeatureProfile := ⟨BlsG2Double.X86_64.hasADX⟩

theorem capture_grants (live : s.ms = none) (fit : (stack s).fits)
    (access : BlsMillerLoop.Access (buffers s) (stack s).full (CanRead auth) (CanWrite auth)) :
    Grants auth capture s := by
  have write : SaveWrites s auth := fun p h =>
    access.writes p (.inr (.inr (.inl (Stack.local_in fit p (Stack.save_in fit
      (by exact (by decide : 8 ≤ 56)) p h)))))
  have p := push_effect s live
  have q := install_effect (pushed s) p.live
  have top := q.top.trans p.top
  have w := (counter_grants access top fit (by exact (by decide : 8 ≤ 56))).2
  change Grants auth (callerEnter 8#64 4 ++ install ++ beginPass) s
  rw [grants_append,grants_append,execute_append]
  exact ⟨⟨push_grants live fit write,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,
    ⟨[],rfl,by simp⟩,trivial⟩,restart_grants q.live w⟩

#print axioms push_grants
#print axioms push_public
#print axioms release_grants
#print axioms release_public
#print axioms capture_grants

end Crypto.BlsMillerLoop.X86_64
