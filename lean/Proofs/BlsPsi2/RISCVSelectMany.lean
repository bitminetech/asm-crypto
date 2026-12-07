import Proofs.BlsPsi2.RISCVSelectReplay
import Proofs.BlsG1Double.SelectMemory

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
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
  dst : (copiedRegion (s.reg 13) 12).Valid
  src : (copiedRegion (s.reg 14) 12).Valid
  separate : (copiedRegion (s.reg 13) 12).Disjoint (copiedRegion (s.reg 14) 12)
  old : ∀ i < 12, (Access.read (s.reg 13+BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true
  new : ∀ i < 12, (Access.read (s.reg 14+BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true
  write : ∀ i < 12, (Access.write (s.reg 13+BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

structure Selected (s t : CPU) (finite : Bool) (n : Nat) : Prop where
  pc : t.pc = if n = 12 then s.pc+20#64 else s.pc
  count : t.reg 12 = BitVec.ofNat 64 (12-n)
  mask : t.reg 15 = s.reg 15
  point : t.reg 9 = s.reg 9
  stack : t.reg 2 = s.reg 2
  dst : t.reg 13 = s.reg 13+BitVec.ofNat 64 (8*n)
  src : t.reg 14 = s.reg 14+BitVec.ofNat 64 (8*n)
  memory : t.mem = writeWords s.mem (s.reg 13) (pickWord s finite) n

attribute [local irreducible] selectionMany in
theorem many_selected (s : CPU) (rights : RegionRights s) (finite : Bool)
    (mask : s.reg 15 = finiteMask finite) (count : s.reg 12 = 12#64) (n : Nat) (fits : n ≤ 12) :
    Selected s (selectionMany s n) finite n := by
  induction n with
  | zero =>
    rw [selectionMany]
    exact ⟨rfl,count,rfl,rfl,rfl,(BitVec.add_zero _).symm,(BitVec.add_zero _).symm,rfl⟩
  | succ n ih =>
    let t := selectionMany s n
    have p : Selected s t finite n := ih (by omega)
    have down : t.reg 12 = BitVec.ofNat 64 (12-(n+1)+1) := by
      rw [p.count,show 12 - n = 12 - (n+1) + 1 by omega]
    have one := iteration_effect t finite (p.mask.trans mask) (by omega : 12 - (n+1) < 12) down
    rw [selectionMany]
    refine ⟨?_,one.count,one.mask.trans p.mask,one.point.trans p.point,one.stack.trans p.stack,?_,?_,?_⟩
    · rw [one.pc,p.pc,if_neg (by omega : n ≠ 12)]
      by_cases done : n+1 = 12
      · rw [if_pos done,if_pos (by omega : 12-(n+1) = 0)]
      · rw [if_neg done,if_neg (by omega : 12-(n+1) ≠ 0)]
    · rw [one.dst,p.dst,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [one.src,p.src,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · let value := if finite then s.reg 14 else s.reg 13
      have chosen : (if finite then t.reg 14 else t.reg 13) = value+BitVec.ofNat 64 (8*n) := by
        cases finite
        · exact p.dst
        · exact p.src
      have legal : (copiedRegion value 12).Valid := by
        cases finite
        · exact rights.dst
        · exact rights.src
      have apart : s.reg 13 = value ∨ (copiedRegion (s.reg 13) 12).Disjoint (copiedRegion value 12) := by
        cases finite
        · exact .inl rfl
        · exact .inr rights.separate
      rw [one.memory,chosen,p.dst,p.memory,later_read _ _ _ _ _ _ _ rights.dst legal apart (by omega) (by omega)]
      rfl

def wrapperRegion (base : Addr) : Region := ⟨base,byteLength riscvInstructions⟩

structure SelectionText (base : Addr) (s : CPU) : Prop where
  valid : (wrapperRegion base).Valid
  loaded : Loaded riscvInstructions base s.mem
  permits : CodeGrants riscvInstructions base s
  separate : (wrapperRegion base).Disjoint (copiedRegion (s.reg 13) 12)

private theorem keeps_wrapper {base : Addr} {s t : CPU} {finite : Bool} {n : Nat}
    (text : SelectionText base s) (rights : RegionRights s) (p : Selected s t finite n) (fits : n ≤ 12) :
    Loaded riscvInstructions base t.mem ∧ CodeGrants riscvInstructions base t := by
  have outside (i : Nat) (inside : i < byteLength riscvInstructions) :
      t.mem.cells (base+BitVec.ofNat 64 i) = s.mem.cells (base+BitVec.ofNat 64 i) := by
    rw [p.memory]
    apply writeWords_outside
    have distance := caller_outside_delta _ rights.dst (base+BitVec.ofNat 64 i) (fun collide =>
      text.separate _ ⟨caller_region_contains_offset _ text.valid _ inside,collide⟩)
    change 96 ≤ (base+BitVec.ofNat 64 i-s.reg 13).toNat at distance
    omega
  exact ⟨fun i hi => (congrArg UInt8.ofBitVec (read8_of_cell _ (outside i hi))).trans (text.loaded i hi),
    ⟨text.permits.align,(canExec_cells_eq _ _ _ _ outside).trans text.permits.executable⟩⟩

theorem iteration_grants {s t : CPU} {finite : Bool} {n : Nat}
    (p : Selected s t finite n) (rights : RegionRights s) (room : n < 12) : SelectionGrants t := by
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
    · exact address _ p.dst (rights.old n room)
    · exact address _ p.src (rights.new n room)
  refine ⟨?_,?_⟩
  · intro r inside off _ fits
    have zero : off = 0 := by omega
    subst off
    have index : r = 13 ∨ r = 14 := by simpa using inside
    exact readAt r index
  · intro r inside off _ fits
    have reg : r = 13 := List.mem_singleton.mp inside
    have zero : off = 0 := by omega
    subst r; subst off
    rw [p.dst,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero,p.memory]
    change (_ && _) = true
    rw [writeWords_canWrite]
    exact rights.write n room

def selectionSchedule (pc dst src : Addr) : Nat → List (List Access)
  | 0 => []
  | n+1 => selectionSchedule pc dst src n ++
      events pc (dst+BitVec.ofNat 64 (8*n)) (src+BitVec.ofNat 64 (8*n))

private theorem append_replay {base : Addr} {s t u : CPU} {head rest}
    (a : Replay riscvInstructions base s head t) (b : Replay riscvInstructions base t rest u) :
    Replay riscvInstructions base s (head ++ rest) u := by
  induction a with
  | nil => exact b
  | step fetched perm _ ih => exact .step fetched perm (ih b)

attribute [local irreducible] selectionMany in
theorem many_replay {base : Addr} {s : CPU} (second finite : Bool)
    (pc : s.pc = base+BitVec.ofNat 64 (selectSite second)) (text : SelectionText base s)
    (rights : RegionRights s) (mask : s.reg 15 = finiteMask finite) (count : s.reg 12 = 12#64)
    (n : Nat) (fits : n ≤ 12) :
    Replay riscvInstructions base s (selectionSchedule s.pc (s.reg 13) (s.reg 14) n)
      (selectionMany s n) := by
  induction n with
  | zero => rw [selectionMany]; exact .nil _
  | succ n ih =>
    let middle := selectionMany s n
    have front := ih (by omega)
    have done := many_selected s rights finite mask count n (by omega)
    have currentPC : middle.pc = s.pc := done.pc.trans (if_neg (by omega))
    have checked := keeps_wrapper text rights done (by omega)
    have tail := selection_replay second (currentPC.trans pc) checked.1 checked.2 (iteration_grants done rights (by omega))
    rw [currentPC,done.dst,done.src] at tail
    rw [selectionMany]
    exact append_replay front tail

end Crypto.BlsPsi2.RISCV64
