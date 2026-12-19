import Proofs.BlsPairingCheck.X86ProbeFlag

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


def flagOp : Instr := ⟨.setcc .e (.reg .rax),3⟩

theorem publish_checked : decodeAt 1547 = some flagOp ∧
    1547 + flagOp.len ≤ byteLength (bytes hasADX) ∧ scalarCheck 1550 publish.tail = true := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel

omit [FeatureProfile] in
theorem flag_value (s : Cpu) (live : s.ms = none) :
    (execute (publish.take 2) s).regs.get .rax = (if zeroFlag s then 1 else 0) := by
  simp only [publish,List.take_succ_cons,List.take_zero,execute,List.foldl_cons,List.foldl_nil]
  rw [step_setcc_reg .e .rax live,step_movx .zero .d .b .rax .rax (by exact live)]
  simp only [Regs.get_set_same,Cpu.getReg,Value.zext,Cc.eval,zeroFlag]
  by_cases v : s.flags.zf = true <;> simp [v,Value.writeView,Value.trunc,Size.mask] <;> bv_kernel

omit [FeatureProfile] in
theorem publish_effect (ptr : s.regs.get .r12 = l.valid) (live : s.ms = none) :
    let t := execute publish s
    Preserved s t ∧ t.rip = s.rip + 10#64 ∧
    memory t = (memory s).write64 l.valid (if zeroFlag s then 1 else 0) := by
  dsimp only
  let u := execute (publish.take 2) s
  have facts : Preserved s u ∧ u.rip = s.rip + 6#64 ∧ u.mem = s.mem ∧ u.regs.get .r12 = l.valid := by
    simp only [u,publish,List.take_succ_cons,List.take_zero,execute,List.foldl_cons,List.foldl_nil]
    rw [step_setcc_reg .e .rax live,step_movx .zero .d .b .rax .rax (by exact live)]
    exact ⟨⟨rfl,rfl⟩,by simp [BitVec.add_assoc],rfl,ptr⟩
  have val : u.regs.get .rax = _ := flag_value s live
  change let t := X86.step (saveWord .r12 0 .rax 4) u
         Preserved s t ∧ t.rip = s.rip + 10#64 ∧ memory t = _
  rw [saveWord,step_mov_mem_reg .q _ .rax (facts.1.live.trans live) rfl]
  refine ⟨⟨facts.1.stack,facts.1.live⟩,?_,?_⟩
  · simp [facts.2.1,BitVec.add_assoc]
  · simp (config := {decide := true}) [memory,BlsMillerLoop.X86_64.memory,
      Ea.addr,Ea.offset,fromReg,Cpu.getReg,Value.trunc_q,val,facts.2.2.1,facts.2.2.2,
      Crypto.X86_64.byteView_write64]

#print axioms publish_checked
#print axioms flag_value
#print axioms publish_effect

end Crypto.BlsPairingCheck.X86_64
