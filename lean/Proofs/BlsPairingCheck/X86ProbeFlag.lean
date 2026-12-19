import Proofs.BlsPairingCheck.X86ProbeLoop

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
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations_append)
open Crypto.BlsMillerLoop.X86_64 (joined)


def zeroFlag (s : X86.Cpu) : Bool := s.flags.zf

def endEvents (q : Probe) (s : X86.Cpu) : Trace := observations (probeFinish q) s

omit [FeatureProfile] in
theorem end_limit (q : Probe) (s : X86.Cpu) : (endEvents q s).length ≤ 2 := by
  cases q
  · exact (by decide : 2 ≤ 2)
  · exact (by decide : 2 ≤ 2)
  · exact (by decide : 1 ≤ 2)

theorem Cursor.decide_probe {hit : Bool} (h : Cursor start auth l (compareAt q) i n k s)
    (v : (s.regs.get .rax == 0#64) = hit) :
    let t := execute (probeFinish q) s
    Routed l start.rip i n k (probeNext q hit) s t ∧ zeroFlag t = hit := by
  dsimp only
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  have pc := h.pc
  cases q <;> simp only [compareAt] at pc
  all_goals have live := h.active.live
  all_goals have safe := h.active.skip_target
  all_goals simp only [probeFinish,test,List.cons_append,List.nil_append,execute,List.foldl_cons,List.foldl_nil]
  all_goals rw [step_test_reg_reg .q .rax .rax live]
  all_goals try rw [step_jcc _ _ (by exact live) (fun _ => by simpa [BitVec.add_assoc,pc] using safe)]
  all_goals cases hit
  all_goals refine ⟨⟨⟨?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.getReg,Value.trunc_q,
    zeroFlag,probeNext,work,output,remn,cur,num,pc,BitVec.add_assoc,v]
  all_goals rfl

#print axioms end_limit
#print axioms Cursor.decide_probe

end Crypto.BlsPairingCheck.X86_64
