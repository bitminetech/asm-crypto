import Proofs.BlsPairingCheck.X86Enter

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsMillerLoop.X86_64 (spill Restored)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.BlsClearCofactor.X86_64 (ReturnReady)
open Crypto.BlsMillerLoop.X86_64 (RestoreReads)
open Crypto.X86_64 (savedReg)
open Crypto.BlsMillerLoop.X86_64 (Pushed push_effect pushed)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.X86_64 (callerEnter loadWord)
open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside)
open Crypto.X86_64 (byteView)

open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations_append)


omit [FeatureProfile] in
theorem install_public (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none)
    (ptr : s.regs.get .rdi = t.regs.get .rdi) :
    observations install s = observations install t := by
  have moved (u : Cpu) (d a : GPR) (ok : u.ms = none) :
      X86.step (move d a) u = {u with regs := u.regs.set d (u.regs.get a), rip := u.rip + 3#64} :=
    Crypto.BlsFp2Neg.X86_64.move_effect u d a ok
  simp only [install,observations,moved,ls,lt,loadWord]
  rw [step_mov_reg_mem .q .r13 _ (by rfl) rfl,step_mov_reg_mem .q .r13 _ (by rfl) rfl,
    step_lea _ _ _ (by rfl) rfl,step_lea _ _ _ (by rfl) rfl]
  simp (config := {decide := true}) [move,observed,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    clearCount,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,pc,ptr]

theorem Begin.capture_public (h : Related start other) (a : Begin start auth) (b : Begin other rights)
    (eq : buffers start = buffers other) : captureEvents start = captureEvents other := by
  have pc := h.pc
  have sp : start.regs.get .rsp = other.regs.get .rsp := by
    exact congrArg Stack.sp h.stack
  have same : (pushed start).rip = (pushed other).rip := by rw [a.push.pc,b.push.pc,pc]
  have left := (pushed_args a.push).1
  have right := (pushed_args b.push).1
  rw [eq] at left
  change observations (callerEnter 8#64 4 ++ install) start =
    observations (callerEnter 8#64 4 ++ install) other
  rw [observations_append,observations_append _ _ other,
    BlsMillerLoop.X86_64.push_public a.live b.live pc sp]
  exact congrArg (List.append _) (install_public same a.push.live b.push.live (left.trans right.symm))

#print axioms install_public
#print axioms Begin.capture_public

end Crypto.BlsPairingCheck.X86_64
