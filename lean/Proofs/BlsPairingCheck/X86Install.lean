import Proofs.BlsPairingCheck.X86Spill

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

def install : List Instr := [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx,loadWord .r13 .rbx 0 3,
   ⟨.lea .q .r14 (fromReg .rbx 8),4⟩,clearCount]

def installed (s : X86.Cpu) := execute install s

theorem capture_checked : scalarCheck 0 capture = true := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel

omit [FeatureProfile] in
theorem install_effect (pairs : s.regs.get .rdi = l.pairs)
    (work : s.regs.get .rsi = l.work) (out : s.regs.get .rdx = l.valid)
    (count : (memory s).read64 l.pairs = BitVec.ofNat 64 l.count) (live : s.ms = none) :
    let t := installed s
    Preserved s t ∧ t.rip = s.rip + 19#64 ∧ memory t = memory s ∧
    Pointers l 0 l.count 0 t := by
  dsimp only
  have moved (t : Cpu) (d a : GPR) (ok : t.ms = none) :
      X86.step (move d a) t = {t with regs := t.regs.set d (t.regs.get a), rip := t.rip + 3#64} :=
    Crypto.BlsFp2Neg.X86_64.move_effect t d a ok
  change (byteView s.mem).read64 l.pairs = _ at count
  rw [← Crypto.X86_64.byteView_read64] at count
  simp only [installed,install,loadWord,execute,List.foldl_cons,List.foldl_nil]
  rw [moved _ .rbx .rdi live,moved _ .rbp .rsi (by exact live),moved _ .r12 .rdx (by exact live),
    step_mov_reg_mem .q .r13 _ (by exact live) rfl,step_lea _ _ _ (by exact live) rfl,clear_count _ (by exact live)]
  refine ⟨⟨?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [Cpu.undefBit,Regs.get_set_ne,Ea.addr,Ea.offset,
    fromReg,Value.writeView_q,pairs,work,out,count,Layout.start,BitVec.add_assoc]
  all_goals rfl

#print axioms capture_checked
#print axioms install_effect

end Crypto.BlsPairingCheck.X86_64
