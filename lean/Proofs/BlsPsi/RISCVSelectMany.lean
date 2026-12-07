import Proofs.BlsPsi.RISCVSelectReplay
import Proofs.BlsG1Double.SelectMemory

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.BlsPsi2 (finiteMask)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset canExec_cells_eq read8_of_cell)
open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG1Double (later_read)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)

def selectionMany (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => iteration (selectionMany s n)

def pickWord (s : CPU) (finite : Bool) (i : Nat) :=
  s.mem.read64 ((if finite then s.reg 14 else s.reg 13)+BitVec.ofNat 64 (8 * i))

structure RegionRights (s : CPU) : Prop where
  dst : (copiedRegion (s.reg 15) 36).Valid
  oldValid : (copiedRegion (s.reg 13) 36).Valid
  src : (copiedRegion (s.reg 14) 36).Valid
  separate : (copiedRegion (s.reg 15) 36).Disjoint (copiedRegion (s.reg 14) 36)
  distinctOld : (copiedRegion (s.reg 15) 36).Disjoint (copiedRegion (s.reg 13) 36)
  old : ∀ i < 36, (Access.read (s.reg 13+BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true
  new : ∀ i < 36, (Access.read (s.reg 14+BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true
  write : ∀ i < 36, (Access.write (s.reg 15+BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

structure Selected (s t : CPU) (finite : Bool) (n : Nat) : Prop where
  pc : t.pc = if n = 36 then s.pc+24#64 else s.pc
  count : t.reg 12 = BitVec.ofNat 64 (36-n)
  mask : t.reg 16 = s.reg 16
  point : t.reg 9 = s.reg 9
  stack : t.reg 2 = s.reg 2
  dst : t.reg 15 = s.reg 15+BitVec.ofNat 64 (8*n)
  old : t.reg 13 = s.reg 13+BitVec.ofNat 64 (8*n)
  src : t.reg 14 = s.reg 14+BitVec.ofNat 64 (8*n)
  memory : t.mem = writeWords s.mem (s.reg 15) (pickWord s finite) n

attribute [local irreducible] selectionMany in
theorem many_selected (s : CPU) (rights : RegionRights s) (finite : Bool)
    (mask : s.reg 16 = finiteMask finite) (count : s.reg 12 = 36#64) (n : Nat) (fits : n ≤ 36) :
    Selected s (selectionMany s n) finite n := by
  induction n with
  | zero =>
    rw [selectionMany]
    exact ⟨rfl,count,rfl,rfl,rfl,(BitVec.add_zero _).symm,(BitVec.add_zero _).symm,(BitVec.add_zero _).symm,rfl⟩
  | succ n ih =>
    let t := selectionMany s n
    have p : Selected s t finite n := ih (by omega)
    have down : t.reg 12 = BitVec.ofNat 64 (36-(n+1)+1) := by
      rw [p.count,show 36 - n = 36 - (n+1) + 1 by omega]
    have one := iteration_effect t finite (p.mask.trans mask) (by omega : 36 - (n+1) < 36) down
    rw [selectionMany]
    refine ⟨?_,one.count,one.mask.trans p.mask,one.point.trans p.point,one.stack.trans p.stack,?_,?_,?_,?_⟩
    · rw [one.pc,p.pc,if_neg (by omega : n ≠ 36)]
      by_cases done : n+1 = 36
      · rw [if_pos done,if_pos (by omega : 36-(n+1) = 0)]
      · rw [if_neg done,if_neg (by omega : 36-(n+1) ≠ 0)]
    · rw [one.dst,p.dst,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [one.old,p.old,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [one.src,p.src,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · let value := if finite then s.reg 14 else s.reg 13
      have chosen : (if finite then t.reg 14 else t.reg 13) = value+BitVec.ofNat 64 (8*n) := by
        cases finite
        · exact p.old
        · exact p.src
      have legal : (copiedRegion value 36).Valid := by
        cases finite
        · exact rights.oldValid
        · exact rights.src
      have apart : s.reg 15 = value ∨ (copiedRegion (s.reg 15) 36).Disjoint (copiedRegion value 36) := by
        cases finite
        · exact .inr rights.distinctOld
        · exact .inr rights.separate
      rw [one.memory,chosen,p.dst,p.memory,later_read _ _ _ _ _ _ _ rights.dst legal apart (by omega) (by omega)]
      rfl

def wrapperRegion (base : Addr) : Region := ⟨base,byteLength riscvInstructions⟩

structure SelectionText (base : Addr) (s : CPU) : Prop where
  valid : (wrapperRegion base).Valid
  loaded : Loaded riscvInstructions base s.mem
  permits : CodeGrants riscvInstructions base s
  separate : (wrapperRegion base).Disjoint (copiedRegion (s.reg 15) 36)

private theorem keeps_wrapper {base : Addr} {s t : CPU} {finite : Bool} {n : Nat}
    (text : SelectionText base s) (rights : RegionRights s) (p : Selected s t finite n) (fits : n ≤ 36) :
    Loaded riscvInstructions base t.mem ∧ CodeGrants riscvInstructions base t := by
  have outside (i : Nat) (inside : i < byteLength riscvInstructions) :
      t.mem.cells (base+BitVec.ofNat 64 i) = s.mem.cells (base+BitVec.ofNat 64 i) := by
    rw [p.memory]
    apply writeWords_outside
    have distance := caller_outside_delta _ rights.dst (base+BitVec.ofNat 64 i) (fun collide =>
      text.separate _ ⟨caller_region_contains_offset _ text.valid _ inside,collide⟩)
    change 288 ≤ (base+BitVec.ofNat 64 i-s.reg 15).toNat at distance
    omega
  exact ⟨fun i hi => (congrArg UInt8.ofBitVec (read8_of_cell _ (outside i hi))).trans (text.loaded i hi),
    ⟨text.permits.align,(canExec_cells_eq _ _ _ _ outside).trans text.permits.executable⟩⟩

theorem iteration_grants {s t : CPU} {finite : Bool} {n : Nat}
    (p : Selected s t finite n) (rights : RegionRights s) (room : n < 36) : SelectionGrants t := by
  have readAt (r : Reg) (old : r = 13 ∨ r = 14) :
      (Access.read (t.reg r + BitVec.ofNat 64 0) .double).permitted t.mem = true := by
    have address (q : Reg) (same : t.reg q = s.reg q+BitVec.ofNat 64 (8*n))
        (allowed : (Access.read (s.reg q+BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true) :
        (Access.read (t.reg q+BitVec.ofNat 64 0) .double).permitted t.mem = true := by
      change (_ && _) = true at allowed ⊢
      rw [Bool.and_eq_true] at allowed
      rw [same,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero,p.memory]
      rw [Bool.and_eq_true]
      exact ⟨allowed.1,writeWords_canRead _ _ _ _ _ _ allowed.2⟩
    rcases old with rfl | rfl
    · exact address _ p.old (rights.old n room)
    · exact address _ p.src (rights.new n room)
  refine ⟨?_,?_⟩
  · intro r inside off _ fits
    have zero : off = 0 := by omega
    subst off
    have index : r = 13 ∨ r = 14 := by simpa using inside
    exact readAt r index
  · intro r inside off _ fits
    have reg : r = 15 := List.mem_singleton.mp inside
    have zero : off = 0 := by omega
    subst r; subst off
    rw [p.dst,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero,p.memory]
    change (_ && _) = true
    rw [writeWords_canWrite]
    exact rights.write n room

def selectionSchedule (pc old src dst : Addr) : Nat → List (List Access)
  | 0 => []
  | n+1 => selectionSchedule pc old src dst n ++
      events pc (old+BitVec.ofNat 64 (8*n)) (src+BitVec.ofNat 64 (8*n)) (dst+BitVec.ofNat 64 (8*n))

private theorem append_replay {base : Addr} {s t u : CPU} {head rest}
    (a : Replay riscvInstructions base s head t) (b : Replay riscvInstructions base t rest u) :
    Replay riscvInstructions base s (head ++ rest) u := by
  induction a with
  | nil => exact b
  | step fetched perm _ ih => exact .step fetched perm (ih b)

attribute [local irreducible] selectionMany in
theorem many_replay {base : Addr} {s : CPU} (finite : Bool)
    (pc : s.pc = base+BitVec.ofNat 64 selectSite) (text : SelectionText base s)
    (rights : RegionRights s) (mask : s.reg 16 = finiteMask finite) (count : s.reg 12 = 36#64)
    (n : Nat) (fits : n ≤ 36) :
    Replay riscvInstructions base s (selectionSchedule s.pc (s.reg 13) (s.reg 14) (s.reg 15) n)
      (selectionMany s n) := by
  induction n with
  | zero => rw [selectionMany]; exact .nil _
  | succ n ih =>
    let middle := selectionMany s n
    have front := ih (by omega)
    have done := many_selected s rights finite mask count n (by omega)
    have currentPC : middle.pc = s.pc := done.pc.trans (if_neg (by omega))
    have checked := keeps_wrapper text rights done (by omega)
    have tail := selection_replay (currentPC.trans pc) checked.1 checked.2 (iteration_grants done rights (by omega))
    rw [currentPC,done.old,done.dst,done.src] at tail
    rw [selectionMany]
    exact append_replay front tail

end Crypto.BlsPsi.RISCV64
