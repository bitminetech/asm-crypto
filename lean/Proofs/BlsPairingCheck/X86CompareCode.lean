import Proofs.BlsPairingCheck.X86Walk
import Proofs.BlsPairingCheck.Unit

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

structure OneData (start : X86.Cpu) (auth : Authority) (l : Layout) : Prop where
  pool : UnitPool l (stack start).full (memory start) (oneBase start.rip)
  reads : Allows (CanRead auth) (copiedRegion (oneBase start.rip) 6)

theorem Cursor.one_access {off : Nat} (h : Cursor start auth l off i n k s) (d : OneData start auth l) :
    UnitPool l (stack start).full (memory s) (oneBase start.rip) ∧
    OneAccess (CanRead auth) (CanWrite auth) l.work (oneBase start.rip) 66 := by
  have p := d.pool.keep h.travel.kept
  exact ⟨p,p.access h.active.access d.reads⟩

def checkStart := compareOne.take 4
def checkEnd : List Instr := [test .rax,⟨.jcc .ne 474,6⟩]

def checks (n : Nat) := (List.replicate n compareWord).flatten

omit [FeatureProfile] in
theorem checks_next (j : Nat) : checks (j+1) = checks j ++ compareWord := by
  simp only [checks,List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,
    List.append_nil]

set_option maxHeartbeats 18000000 in
theorem comparison_checked :
    scalarCheck 943 checkStart = true ∧ scalarCheck 962 (checks 6) = true ∧
    scalarCheck 1064 checkEnd = true := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel

structure Comparing (l : Layout) (src : Word) (j : Nat) (s : X86.Cpu) : Prop where
  left : s.regs.get .rcx = word l.temp j
  right : s.regs.get .rdx = word src j
  value : s.regs.get .rax = differences (memory s) l.temp src j


theorem Active.publish_target (h : Active start auth l s) :
    canonical (start.rip + 1547#64) = true := by
  have fit : 1547 < byteLength (bytes hasADX) := by
    cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel
  exact ((h.placed.execute .wrapper).code 1547 fit).1

#print axioms Cursor.one_access
#print axioms checks_next
#print axioms comparison_checked
#print axioms Active.publish_target

end Crypto.BlsPairingCheck.X86_64
