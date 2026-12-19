import Proofs.BlsPairingCheck.X86IssueTrace
import Proofs.BlsPairingCheck.X86Match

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

structure Inputs (start : X86.Cpu)  (auth : Authority) (l : Layout) (xs : List Pair) : Prop where
  data : ScanData start auth l xs
  final : FinalData start auth l
  one : OneData start auth l

structure Computed (start : X86.Cpu)  (auth : Authority) (l : Layout) (answer : Bool)
    (s : X86.Cpu) (es : Trace) (t : X86.Cpu) : Prop where
  path : Path start auth s es t
  active : Active start auth l t
  fixed : Preserved s t
  pc : t.rip = start.rip + 1557#64
  value : (memory t).read64 l.valid = if answer then 1 else 0
  outside : Preserves l (stack start).full (memory s) (memory t)
  saved : Unchanged (memory s) (memory t) (stack start).localFrame

theorem Motion.finish (a : Motion start auth l s es t) (h : Cursor start auth l 1547 i n k t)
    (flag : zeroFlag t = answer) :
    Computed start auth l answer s (es ++ issued t) (execute publish t) := by
  obtain ⟨run,active,fixed,pc,mem⟩ := h.issue
  refine ⟨a.path.append run,active,a.fixed.trans fixed,pc,?_,?_,?_⟩
  · rw [mem,flag,read_stored]
  · rw [mem]
    exact a.impact.keeps.publish (outside_store _ _ active.access.frame.output)
  · rw [mem]
    refine a.impact.saved.trans ?_
    intro p hit
    exact outside_store _ _ active.access.frame.output p (fun bad =>
      active.access.frame.outputStack p ⟨Stack.local_in active.fits p hit,bad⟩)

def computeBound (n : Nat) := pairingBound n + 392 + 3

theorem Cursor.compute (h : Related start other) (d : Inputs start auth l xs) (e : Inputs other rights l xs)
    (a : Cursor start auth l 558 0 l.count 0 s) (b : Cursor other rights l 558 0 l.count 0 t)
    (one : values (memory s) l.work = oneValue) (two : values (memory t) l.work = oneValue) :
    ∃ u z es, es.length ≤ computeBound l.count ∧
      Computed start auth l (reference xs) s es u ∧ Computed other rights l (reference xs) t es z := by
  obtain ⟨u,z,front,len,x,y,r,m,same,result,_⟩ :=
    Cursor.pairing h d.data e.data d.final e.final a b one two
  obtain ⟨v,w,back,cap,left,right,p,q⟩ :=
    Cursor.compare_result h r m d.one e.one same result
  have eq := Cursor.issued_public h left.cursor right.cursor
  have g := (y.append right.toMotion).finish right.cursor q
  rw [← eq] at g
  exact ⟨_,_,_,by rw [List.length_append,List.length_append]
                  exact Nat.add_le_add (Nat.add_le_add len cap) (issued_limit v),
    (x.append left.toMotion).finish left.cursor p,g⟩

#print axioms Motion.finish
#print axioms Cursor.compute

end Crypto.BlsPairingCheck.X86_64
