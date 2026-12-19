import Proofs.BlsPairingCheck.X86RouteTrace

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

theorem Cursor.enqueue_effect (h : Cursor start auth l Route.enqueue.offset i n k s) :
    Routed l start.rip i n (k+1) 771 s (execute Route.enqueue.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  have live := h.active.live
  simp only [Route.ops,X86_64.advance,immediate,execute,List.foldl_cons,List.foldl_nil]
  rw [step_add_reg_op .q .r15 false (.imm 1#64) live rfl]
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Regs.get_set_ne,Flags.addResult,
    work,output,remn,cur,num,pos,BitVec.add_assoc,BitVec.ofNat_add]
  rfl

#print axioms Cursor.enqueue_effect

end Crypto.BlsPairingCheck.X86_64
