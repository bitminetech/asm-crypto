import Proofs.BlsPairingCheck.ARMIssueTrace
import Proofs.BlsPairingCheck.ARMMatch

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}

structure Inputs (start : Arm64.State) (l : Layout) (xs : List Pair) : Prop where
  data : ScanData start l xs
  final : FinalData start l
  one : OneData start l

structure Computed (start : Arm64.State) (l : Layout) (answer : Bool)
    (s : Arm64.State) (es : Trace) (t : Arm64.State) : Prop where
  path : Path start.pc s es t
  active : Active start l t
  fixed : Preserved s t
  pc : t.pc = start.pc + 1056#64
  value : (memory t).read64 l.valid = if answer then 1 else 0
  outside : Preserves l (stack start).full (memory s) (memory t)
  saved : Unchanged (memory s) (memory t) (stack start).localFrame

theorem Motion.finish (a : Motion start l s es t) (h : Cursor start l 1048 i n k t)
    (flag : zeroFlag t = answer) :
    Computed start l answer s (es ++ issued t) (runDecoded publish t) := by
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

theorem Cursor.compute (h : Related start other) (d : Inputs start l xs) (e : Inputs other l xs)
    (a : Cursor start l 224 0 l.count 0 s) (b : Cursor other l 224 0 l.count 0 t)
    (one : values (memory s) l.work = oneValue) (two : values (memory t) l.work = oneValue) :
    ∃ u z es, es.length ≤ computeBound l.count ∧
      Computed start l (reference xs) s es u ∧ Computed other l (reference xs) t es z := by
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

end Crypto.BlsPairingCheck.ARM64
