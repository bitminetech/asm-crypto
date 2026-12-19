import Proofs.BlsPairingCheck.X86Decision
import Proofs.BlsPairingCheck.Copy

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

open Crypto.BlsFp12Conjugate (copyWords)
variable {j : Nat}
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)

def readyCopy : List Instr := [Crypto.BlsFp12CyclotomicPow.X86_64.clear]
def wordCode : List Instr := copyBody ++ [⟨.jcc .ne (-25#64),2⟩]

def copyAt (j : Nat) : Nat := if j = 72 then 897 else 872

structure Index (l : Layout) (j : Nat) (s : X86.Cpu) : Prop where
  idx : s.regs.get .rax = BitVec.ofNat 64 (8*j)

set_option maxHeartbeats 11000000 in
theorem copy_checked :
    scalarCheck 870 readyCopy = true ∧ scalarCheck 872 wordCode = true := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel

omit [FeatureProfile] in
theorem setup_copy (p : Pointers l i n k s) (live : s.ms = none) :
    let t := execute readyCopy s
    Preserved s t ∧ t.rip = s.rip + 2#64 ∧ memory t = memory s ∧
    Pointers l i n k t ∧ Index l 0 t := by
  dsimp only
  simp only [readyCopy,clear,execute,List.foldl_cons,List.foldl_nil,
    Crypto.HMACSHA256.X86_64.xor_accumulator _ live]
  obtain ⟨work,output,remn,cur,num⟩ := p
  refine ⟨⟨?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩,⟨?_⟩⟩
  all_goals simp (config := {decide := true}) [Cpu.undefBit,Regs.get_set_ne,work,output,remn,cur,num]
  rfl

def startEvents (s : X86.Cpu) : Trace := observations readyCopy s
def copyEvents (s : X86.Cpu) : Trace := observations wordCode s

omit [FeatureProfile] in
theorem start_limit (s : X86.Cpu) : (startEvents s).length ≤ 3 :=
  (by decide : 1 ≤ 3)

omit [FeatureProfile] in
theorem copy_limit (s : X86.Cpu) : (copyEvents s).length ≤ 6 :=
  (by decide : 5 ≤ 6)

omit [FeatureProfile] in
theorem start_events (pc : s.rip = t.rip)  :
    startEvents s = startEvents t := by
  cases s
  cases t
  simp only at pc
  subst_vars
  rfl

#print axioms copy_checked
#print axioms setup_copy
#print axioms start_limit
#print axioms copy_limit
#print axioms start_events

end Crypto.BlsPairingCheck.X86_64
