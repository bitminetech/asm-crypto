import Proofs.BlsMillerLoop.ARMReload

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code savedRegister restoreCode)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)

open Crypto.ARM64.Imported (ModeledCPUABI nonvolatile)
open Crypto.HMACSHA256.ARM64 (return_code restoreState restored_register)

structure Restored (s t u : Arm64.State) : Prop where
  link : u.pc = s.readReg64 .lr
  live : u.status = .Running
  abi : ModeledCPUABI s u
  mem : u.mem = t.mem

theorem BeforeReturn.restore (a : Entry base s) (h : BeforeReturn base s t xs) :
    Restored s t (released t) := by
  rw [released,return_code _ _ (h.aligned a) (release_grants h.active)]
  refine ⟨h.word 1,h.active.live,⟨?_,?_,h.vregs,h.fpsr,h.tpidrEl0⟩,rfl⟩
  · funext i
    have all : ∀ i : Fin 13, i.val = 0 ∨
        ∃ j : Fin 12, Arm64.Reg.gpr (BitVec.ofNat 5 (18 + i.val)) = savedRegister j.val := by
      decide +kernel
    rcases all i with first | ⟨j,eq⟩
    · unfold nonvolatile
      rw [first]
      exact h.x18
    · unfold nonvolatile
      rw [eq,restored_register]
      exact h.word j
  · change t.sp + 96#64 = s.sp
    rw [h.active.top];exact BitVec.sub_add_cancel _ _

theorem Entry.releasePath (a : Entry base s) (h : BeforeReturn base s t xs) :
    Path base t (releaseEvents t) (released t) ∧ Restored s t (released t) := by
  have restored := h.restore a
  exact ⟨fragment_exact h.active.placed release_checked h.pos restored.live,restored⟩

#print axioms BeforeReturn.restore
#print axioms Entry.releasePath

end Crypto.BlsMillerLoop.ARM64
