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


omit [FeatureProfile] in
theorem clear_count (s : Cpu) (live : s.ms = none) :
    X86.step clearCount s =
      let (aux, afterOracle) := s.undefBit
      { afterOracle with
        regs := s.regs.set .r15 0#64
        flags := Flags.logic .d 0#64 aux s.flags
        rip := s.rip + 3#64 } := by
  simp [clearCount,X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    Value.writeView,Cpu.undefBit,show Value.trunc .d 0#64 = 0#64 from rfl]

theorem Cursor.initial_effect (h : Cursor start auth l Route.initial.offset i n k s) (bound : n < 2^64) :
    Routed l start.rip i n k (if n = 0 then 909 else 567) s (execute Route.initial.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  have z : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := word_eq bound 0 (by decide)
  have live := h.active.live
  have safe := Route.initial.safe h.active
  simp only [Route.target] at safe
  simp only [Route.ops,test,execute,List.foldl_cons,List.foldl_nil]
  rw [step_test_reg_reg .q _ _ (by exact live)]
  rw [step_jcc _ _ (by exact live) (fun _ => by simpa [BitVec.add_assoc,pos] using safe)]
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases hn : n = 0
  all_goals simp (config := {decide := true}) [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.getReg,Value.trunc_q,
    work,output,remn,cur,num,pos,BitVec.add_assoc,z,hn]
  all_goals rfl

theorem Cursor.drain_effect (h : Cursor start auth l Route.drain.offset i n k s) (bound : k < 2^64) :
    Routed l start.rip i n k (if k = 0 then 909 else 799) s (execute Route.drain.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  have z : BitVec.ofNat 64 k = 0#64 ↔ k = 0 := word_eq bound 0 (by decide)
  have live := h.active.live
  have safe := Route.drain.safe h.active
  simp only [Route.target] at safe
  simp only [Route.ops,test,execute,List.foldl_cons,List.foldl_nil]
  rw [step_test_reg_reg .q _ _ (by exact live)]
  rw [step_jcc _ _ (by exact live) (fun _ => by simpa [BitVec.add_assoc,pos] using safe)]
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases hn : k = 0
  all_goals simp (config := {decide := true}) [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.getReg,Value.trunc_q,
    work,output,remn,cur,num,pos,BitVec.add_assoc,z,hn]
  all_goals rfl

theorem Cursor.restart_effect (h : Cursor start auth l Route.restart.offset i n k s) (bound : n < 2^64) :
    Routed l start.rip i n 0 (if n = 0 then 909 else 567) s (execute Route.restart.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  have z : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := word_eq bound 0 (by decide)
  have live := h.active.live
  have safe := Route.restart.safe h.active
  simp only [Route.target] at safe
  simp only [Route.ops,test,execute,List.foldl_cons,List.foldl_nil]
  rw [clear_count s live]
  simp only [Cpu.undefBit]
  rw [step_test_reg_reg .q _ _ (by exact live)]
  rw [step_jcc _ _ (by exact live) (fun _ => by simpa [BitVec.add_assoc,pos] using safe)]
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases hn : n = 0
  all_goals simp (config := {decide := true}) [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.getReg,Value.trunc_q,Regs.get_set_ne,
    work,output,remn,cur,pos,BitVec.add_assoc,z,hn]
  all_goals rfl

#print axioms clear_count
#print axioms Cursor.initial_effect
#print axioms Cursor.drain_effect
#print axioms Cursor.restart_effect

end Crypto.BlsPairingCheck.X86_64
