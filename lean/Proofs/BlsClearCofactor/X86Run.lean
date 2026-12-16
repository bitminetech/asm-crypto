import Proofs.BlsClearCofactor.X86Stage

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsClearCofactor.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsClearCofactorImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)


open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (hasADX)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {a b : Authority} {s t u : Cpu} {e f : Trace} {wide : BorrowScope}

open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
variable {k : Callee}

open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

variable {c d : Resources base} {i j : Slot} {r : Region} {n : Site}

open Crypto.X86_64 (byteView_write64 byteView_read64)
open Crypto.HMACSHA256.X86_64 (frame_saved_outside frame_saved_memory)
open Crypto.Poly1305.X86_64 (enteredCaller caller_enter_execution entered_caller_state callerStack)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsG1Add.ARM64 (word_store_outside)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)

open Crypto.BlsG2Mul.Standard.X86_64 (parent_length)

structure Same (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  src : s.regs.get .rdi = t.regs.get .rdi
  work : s.regs.get .rsi = t.regs.get .rsi
  dst : s.regs.get .rdx = t.regs.get .rdx
  linkEq : link s = link t

theorem Same.loc_eq (h : Same s t) : loc s = loc t := by
  simp only [loc,h.src,h.work,h.dst]

theorem Same.frame_eq (h : Same s t) : activeStack s = activeStack t := by
  simp only [activeStack,h.stack]

theorem Stage.public (x : Stage c n s e) (y : Stage d n t f) (same : Same c.cpu d.cpu) :
    Public (op n).callee s t := by
  refine public_args (l := loc c.cpu) (o := op n) (x.nested.pc.trans y.nested.pc.symm)
    ?_ (x.ret.trans y.ret.symm) x.args ?_
  · rw [x.nested.sp,y.nested.sp,link_base,link_base,same.frame_eq]
  · rw [same.loc_eq];exact y.args

theorem advance (x : Cursor c n.val s e) (y : Cursor d n.val t e)
    (len : e.length ≤ budget n.val) (same : Same c.cpu d.cpu) :
    ∃ l r g, g.length ≤ budget (n.val+1) ∧ Cursor c (n.val+1) l g ∧ Cursor d (n.val+1) r g := by
  have left := x.stage (n := n)
  have right := y.stage (n := n)
  have pre := prefix_public n (x.pc.trans y.pc.symm)
    (x.sp.trans (same.frame_eq.trans y.sp.symm)) x.live y.live
  rw [←pre] at right
  obtain ⟨l,r,g,steps,lp,rp⟩ := paired (request left.nested left.args left.values)
    (request right.nested right.args right.values) (left.public right same)
  refine ⟨l,r,_,?_,left.next lp,right.next rp⟩
  rw [budget_succ,List.length_append,List.length_append,prefixEvents,List.length_append,parent_length]
  exact Nat.add_le_add (Nat.add_le_add_right len _) steps

theorem start_public (same : Same c.cpu d.cpu) : startEvents c.cpu = startEvents d.cpu := by
  have x := begin_call c
  have y := begin_call d
  rw [startEvents,startEvents,capture_public _ _ c.live d.live (c.pc.trans d.pc.symm) same.stack,
    move_events _ x.live,move_events _ y.live,x.pc,y.pc]

theorem run (same : Same c.cpu d.cpu) (i : Nat) (ok : i ≤ 12) :
    ∃ l r g, g.length ≤ budget i ∧ Cursor c i l g ∧ Cursor d i r g := by
  induction i with
  | zero =>
    have y := initial d
    rw [← start_public (c := c) (d := d) same] at y
    refine ⟨_,_,_,?_,initial c,y⟩
    rw [startEvents,List.length_append,parent_length,parent_length]
    exact Nat.le_refl _
  | succ i ih =>
    obtain ⟨_,_,_,len,x,y⟩ := ih (by omega)
    exact advance (n := ⟨i,ok⟩) x y len same

#print axioms run
end Crypto.BlsClearCofactor.X86_64
