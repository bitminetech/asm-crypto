import Proofs.BlsSimpleSwu.X86Invoke

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256 (stackRegion_slice regionSlice_subset)
open Crypto.BlsFp6Mul (Pair reduced)
open Crypto.BlsG2Uncompress.X86_64 (CallFrame)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

def value (origin current : Cpu) (op : Operand) :=
  read (layout origin) (byteView current.mem) op

structure Wrote (base : Val) (origin before after : Cpu) (site : CallSite)
    (i : Fin 9) (v : Pair) : Prop extends LocalState base origin after (site.offset + 5) where
  result : value origin after (.work i) = v
  kept : ∀ p, ¬(layout origin).child.Contains p →
    ¬((Operand.work i).region (layout origin)).Contains p → after.mem.read p = before.mem.read p

variable {i : Fin 9} {x : Pair}

theorem Wrote.other (g : Geometry a) (w : Wrote base a s t site i x)
    (op : Operand) (ne : Operand.work i ≠ op) :
    value a t op = value a s op := by
  apply preserves_read g.layout_valid ne
  intro p h k
  simp only [byteView, Arm64.Memory.ofFn, w.kept p h k]

theorem LocalState.advance (h : LocalState base a s site.start) (g : Geometry a)
    (call : AtChild fast base site a s t) (exit : CallFrame t u)
    (keep : ∀ p, ¬(layout a).child.Contains p → ¬(layout a).workArea.Contains p →
      u.mem.read p = t.mem.read p) : LocalState base a u (site.offset + 5) := by
  have retained (p : Val) (away : ¬(layout a).child.Contains p)
      (other : ¬(layout a).workArea.Contains p) : u.mem.read p = s.mem.read p :=
    (keep p away other).trans (call.outside g p away)
  refine ⟨call.returned exit, ?_, ?_⟩
  · intro p saved
    exact (retained p (fun hit => g.saved_child p ⟨hit,saved⟩)
      (fun hit => g.saved_work p ⟨hit,saved⟩)).trans (h.saved p saved)
  · intro p out
    exact (retained p (fun hit => out (g.child hit)) (fun hit => out (g.work hit))).trans (h.frame p out)

theorem LocalState.write (h : LocalState base a s site.start) (g : Geometry a)
    (call : AtChild fast base site a s t) (exit : CallFrame t u)
    (result : value a u (.work i) = x)
    (keep : ∀ p, ¬(layout a).child.Contains p → ¬((Operand.work i).region (layout a)).Contains p →
      u.mem.read p = t.mem.read p) : Wrote base a s u site i x :=
  ⟨h.advance g call exit (fun p away other => keep p away
    (fun hit => other (work_inside g.layout_valid i hit))), result,
    fun p away other => (keep p away other).trans (call.outside g p away)⟩

theorem AtChild.spill (h : AtChild fast base site a s t) (g : Geometry a)
    (size : Nat) (fits : size ≤ 1416) {p : Val}
    (hit : (Region.mk (t.regs.get .rsp - BitVec.ofNat 64 size) size).Contains p) :
    (layout a).child.Contains p := by
  have region : Region.mk (t.regs.get .rsp - BitVec.ofNat 64 size) size =
      regionSlice (frame a) (1416 - size) size := by
    rw [frame, stackRegion_slice _ _ _ _ (by omega), h.stack, workingStack, BitVec.sub_sub, BitVec.sub_sub]
    have eq : 2360 - (1416 - size) = 944 + size := by omega
    rw [eq, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  rw [region] at hit
  exact regionSlice_subset _ (1416 - size) size 0 1424 g.valid (by omega) (by omega)
    (by change _ ≤ 2360; decide) p hit

theorem values_from_bytes {c : BlsFp2Add.Coefficients} (valid : reduced x)
    (equal : c.bytes = BlsG2Uncompress.packed x) : c.values = x := by
  have h := congrArg (fun e : BlsFp2Add.Element => (EthLib.Base.ByteOrder.ofLE e.c0,
    EthLib.Base.ByteOrder.ofLE e.c1)) equal
  simp only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words, BlsG2Uncompress.packed,
    field_bytes _ valid.1, field_bytes _ valid.2] at h
  exact h

#print axioms Wrote.other
#print axioms LocalState.advance
#print axioms LocalState.write
#print axioms AtChild.spill
#print axioms values_from_bytes

end Crypto.BlsSimpleSwu.X86_64
