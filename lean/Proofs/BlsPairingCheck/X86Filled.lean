import Proofs.BlsPairingCheck.X86RouteTrace
import Proofs.BlsPairingCheck.Counter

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

theorem Cursor.filled_effect (h : Cursor start auth l Route.filled.offset i n k s) (bound : k < 2^64) :
    Routed l start.rip i n k (if k = 4 then 794 else 567) s (execute Route.filled.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  have z : BitVec.ofNat 64 k = 4#64 ↔ k = 4 := word_eq bound 4 (by decide)
  have eq4 (v : Word) : v - 4#64 = 0#64 ↔ v = 4#64 := by
    constructor
    · intro h
      have add := congrArg (fun x : Word => x + 4#64) h
      simpa only [BitVec.sub_add_cancel,BitVec.zero_add] using add
    · intro h
      simp [h]
  have live := h.active.live
  have safe := Route.filled.safe h.active
  simp only [Route.target] at safe
  simp only [Route.ops,full,immediate,execute,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  rw [step_cmp_reg_imm .q .r15 4#64 live]
  rw [step_jcc _ _ (by exact live) (fun _ => by simpa [BitVec.add_assoc,pos] using safe)]
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases hn : k = 4
  all_goals simp (config := {decide := true}) [Cpu.getReg,Value.trunc_q,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Cc.eval,eq4,
    work,output,remn,cur,num,pos,BitVec.add_assoc,z,hn]
  all_goals rfl

#print axioms Cursor.filled_effect

end Crypto.BlsPairingCheck.X86_64
