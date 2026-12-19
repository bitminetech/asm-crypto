import Proofs.BlsPairingCheck.X86CompareAccess
import Proofs.BlsPairingCheck.X86CompareStep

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

variable {b : Word}

open Crypto.BlsG1Add.X86_64 (scanCompare scan_load scan_xor scan_or logicState)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def cmpEvents (s : X86.Cpu) : Trace := observations compareWord s

omit [FeatureProfile] in
theorem cmp_limit (s : X86.Cpu) : (cmpEvents s).length ≤ 8 :=
  (by decide : 5 ≤ 8)

omit [FeatureProfile] in
theorem CheckReady.effect (h : CheckReady auth s) (p : Pointers l i n k s) :
    Compared l i n k s (execute compareWord s) :=
  compare_step p h.live

omit [FeatureProfile] in
theorem cmp_public (h : CheckReady auth s) (g : CheckReady rights t)
    (pc : s.rip = t.rip)
    (left : s.regs.get .rcx = t.regs.get .rcx) (right : s.regs.get .rdx = t.regs.get .rdx) :
    cmpEvents s = cmpEvents t := by
  have form (a : Cpu) (live : a.ms = none) :
      cmpEvents a =
        [(a.rip,scanCompare[0]!,[⟨false,a.regs.get .rcx,8⟩]),
         (a.rip+3#64,scanCompare[1]!,[⟨false,a.regs.get .rdx,8⟩]),
         (a.rip+6#64,scanCompare[2]!,[]),(a.rip+9#64,scanCompare[3]!,[]),
         (a.rip+13#64,scanCompare[4]!,[])] := by
    change observations scanCompare a = _
    simp (disch := simp only [logicState,live]) only [scanCompare,observations,scan_load,scan_xor,scan_or,lea_reg]
    simp [logicState,BlsG1Add.X86_64.readAt,fromReg,observed,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,Regs.get_set_ne,BitVec.add_assoc]
  rw [form s h.live,form t g.live,pc,left,right]

omit [FeatureProfile] in
theorem CheckReady.grants (h : CheckReady auth s) :
    Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth compareWord s := by
  change Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth scanCompare s
  unfold scanCompare
  refine ⟨⟨[⟨false,s.regs.get .rcx,8⟩],?_,?_⟩,⟨[⟨false,s.regs.get .rdx,8⟩],?_,?_⟩,
    ⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  · simp [BlsG1Add.X86_64.readAt,fromReg,observed,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,Ea.addr,Ea.offset]
  · intro e mem p hit
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨j,hj,rfl⟩ := hit
    exact h.left j hj
  · rw [scan_load _ h.live]
    simp (config := {decide := true}) [BlsG1Add.X86_64.readAt,fromReg,observed,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,Regs.get_set_ne]
  · intro e mem p hit
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨j,hj,rfl⟩ := hit
    exact h.right j hj

#print axioms cmp_limit
#print axioms CheckReady.effect
#print axioms cmp_public
#print axioms CheckReady.grants

end Crypto.BlsPairingCheck.X86_64
