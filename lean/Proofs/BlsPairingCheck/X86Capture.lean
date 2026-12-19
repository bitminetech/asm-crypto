import Proofs.BlsPairingCheck.X86Install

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

open Crypto.BlsFp12CyclotomicPow.X86_64 (grants_append)

theorem Begin.grants (h : Begin s auth) :
    Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth capture s := by
  have own : (stack s).link ≤ (stack s).own := by exact (by decide : 8 ≤ 56)
  have head := BlsClearCofactor.X86_64.capture_grants s auth h.live
    (Stack.save_valid h.fits own)
    (fun p hit => h.access.writes p (.inr (.inr (Stack.local_in h.fits p
      (Stack.save_in h.fits own p hit)))))
  change Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth (callerEnter 8#64 4 ++ install) s
  rw [grants_append]
  refine ⟨head,?_⟩
  let u := pushed s
  change Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth install u
  have live : u.ms = none := h.push.live
  have ptr : u.regs.get .rdi = (buffers s).pairs := (pushed_args h.push).1
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,
    ⟨[⟨false,(buffers s).pairs,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  · have moved (t : Cpu) (d a : GPR) (ok : t.ms = none) :
        X86.step (move d a) t = {t with regs := t.regs.set d (t.regs.get a), rip := t.rip + 3#64} :=
      Crypto.BlsFp2Neg.X86_64.move_effect t d a ok
    simp (config := {decide := true}) [observed,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      loadWord,fromReg,Ea.addr,Ea.offset,Regs.get_set_ne,moved,live,ptr]
  · intro a hit p incl
    obtain rfl := List.mem_singleton.mp hit
    obtain ⟨j,fit,rfl⟩ := incl
    exact h.access.reads _ (.inl ((buffers s).header_in _
      (caller_region_contains_offset _ h.access.frame.header j fit)))

def captured (s : X86.Cpu) := installed (pushed s)
def captureEvents (s : X86.Cpu) : Trace := observations capture s

omit [FeatureProfile] in
theorem capture_size (s : X86.Cpu) : (captureEvents s).length = 13 := rfl

theorem Begin.installed (h : Begin s auth) :
    let t := captured s
    Preserved (pushed s) t ∧ t.rip = s.rip + 33#64 ∧
    memory t = memory (pushed s) ∧ Pointers (buffers s) 0 (buffers s).count 0 t := by
  obtain ⟨pairs,work,out⟩ := pushed_args h.push
  obtain ⟨fixed,pc,mem,ptrs⟩ := install_effect (l := buffers s) pairs work out
    (pushed_count h.push h.fits h.access.frame) h.push.live
  refine ⟨fixed,?_,mem,ptrs⟩
  rw [captured,pc,h.push.pc,BitVec.add_assoc]
  rfl

#print axioms Begin.grants
#print axioms capture_size
#print axioms Begin.installed

end Crypto.BlsPairingCheck.X86_64
