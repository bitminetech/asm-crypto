import Proofs.BlsPairingCheck.X86FinalRun
import Proofs.BlsPairingCheck.Write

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
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)

def lengthCode : List Instr := finalArgs.take 1

theorem length_checked : scalarCheck 909 lengthCode = true := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel

omit [FeatureProfile] in
theorem length_exact (s : Cpu) (live : s.ms = none) :
    execute lengthCode s = {s with mem := s.mem.writeSize .q (s.regs.get .rbp + 1152#64) 2888#64, rip := s.rip + 11#64} := by
  simp only [lengthCode,finalArgs,List.cons_append,List.nil_append,List.take_succ_cons,List.take_zero,
    execute,List.foldl_cons,List.foldl_nil]
  rw [X86.step]
  simp (config := {decide := true}) [Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,
    Cpu.setRip,Ea.addr,Ea.offset,fromReg]

omit [FeatureProfile] in
theorem length_effect (h : Pointers l i n k s) (live : s.ms = none) :
    let t := execute lengthCode s
    Preserved s t ∧ t.rip = s.rip + 11#64 ∧ memory t = (memory s).write64 l.queue 2888#64 ∧
    Pointers l i n k t := by
  rw [length_exact s live]
  refine ⟨⟨rfl,rfl⟩,rfl,?_,h.work,h.output,h.remaining,h.current,h.count⟩
  change Crypto.X86_64.byteView (s.mem.writeSize .q (s.regs.get .rbp + 1152#64) 2888#64) = _
  rw [Crypto.X86_64.byteView_write64,h.work]
  rfl

#print axioms length_checked
#print axioms length_exact
#print axioms length_effect

end Crypto.BlsPairingCheck.X86_64
