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
private theorem decReg (s : Cpu) (live : s.ms = none) :
    X86.step (immediate .sub .r13 1#64) s =
      {s with regs := s.regs.set .r13 (s.regs.get .r13 - 1#64),
              flags := Flags.sub .q (s.regs.get .r13) 1#64 s.flags, rip := s.rip + 4#64} := by
  simp [immediate,X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Value.writeView,
    Flags.subResult,Value.trunc_q]

theorem Cursor.consume_effect (h : Cursor start auth l Route.consume.offset i (n+1) k s) (bound : n < 2^64) :
    Routed l start.rip (i+1) n k (if n = 0 then 794 else 784) s (execute Route.consume.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  have z : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := word_eq bound 0 (by decide)
  have live := h.active.live
  have safe := Route.consume.safe h.active
  simp only [Route.target] at safe
  simp only [Route.ops,bump,execute,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  rw [step_add_reg_op .q .r14 false (.imm 432) live rfl,decReg _ (by exact live)]
  rw [step_jcc _ _ (by exact live) (fun _ => by simpa [BitVec.add_assoc,pos] using safe)]
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Regs.get_set_ne,Flags.addResult,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Cc.eval,
    work,output,remn,cur,num,pos,BitVec.add_assoc,Layout.next_pair,dec_remaining,z]
  all_goals first | rfl | (by_cases hn : n = 0 <;> simp [hn])

#print axioms Cursor.consume_effect

end Crypto.BlsPairingCheck.X86_64
