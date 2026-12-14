import Proofs.BlsFp2Sqrt.X86ComparePath

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted)
open Crypto.BlsFp2Inverse.X86_64 (region_access)

def compareTrace (pc lhs rhs : Val) : Nat → List Event
  | 0 => []
  | n+1 => compareEvents pc lhs rhs ++ compareTrace pc (lhs+8#64) (rhs+8#64) n

structure CompareReads (authority : Authority) (s : Cpu) (n : Nat) : Prop where
  left : ∀ k < n, DataPermitted authority ⟨false, s.regs.get .rcx + BitVec.ofNat 64 (8 * k), 8⟩
  right : ∀ k < n, DataPermitted authority ⟨false, s.regs.get .rdx + BitVec.ofNat 64 (8 * k), 8⟩

set_option maxRecDepth 18000 in
theorem compare_loop {base : Val} {c : Invocation base} {s : Cpu} (ctx : Context c s)
    (off : Nat) (site : off = 137 ∨ off = 395) (pc : s.rip = base + BitVec.ofNat 64 off)
    (canonicalPC : canonical s.rip = true) (live : s.ms = none) (n : Nat)
    (count : s.regs.get .r9 = BitVec.ofNat 64 n) (small : n ≤ 6) (rights : CompareReads c.authority s n) :
    LinkedReplay (family base) c.authority s (compareTrace s.rip (s.regs.get .rcx) (s.regs.get .rdx) n) (compareMany n s) := by
  induction n generalizing s with
  | zero => exact .nil _
  | succ n ih =>
    let t := comparisonIteration s
    have one := compare_linked c ctx off site pc live
      ⟨by simpa only [show BitVec.ofNat 64 (8*0) = 0#64 by rfl, BitVec.add_zero] using rights.left 0 (Nat.succ_pos _),
        by simpa only [show BitVec.ofNat 64 (8*0) = 0#64 by rfl, BitVec.add_zero] using rights.right 0 (Nat.succ_pos _)⟩
    have after : CompareStep s t n := compare_iteration s ⟨n, by omega⟩ live count canonicalPC
    cases n with
    | zero => simpa only [compareTrace, compareMany, List.append_nil] using one
    | succ k =>
      have nextPC : t.rip = s.rip := after.pc.trans (if_neg (Nat.succ_ne_zero k))
      have nextReads : CompareReads c.authority t (k+1) := by
        have bump (j : Nat) : 8#64 + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (8 * (j+1)) := by
          rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_comm]
        constructor
        · intro i fits
          rw [after.lhs, BitVec.add_assoc, bump]
          exact rights.left (i+1) (by omega)
        · intro i fits
          rw [after.rhs, BitVec.add_assoc, bump]
          exact rights.right (i+1) (by omega)
      have tail := ih (ctx.advance one) (nextPC.trans pc) ((congrArg canonical nextPC).trans canonicalPC) after.live
        after.counter (by omega) nextReads
      rw [nextPC, after.lhs, after.rhs] at tail
      exact one.append tail

theorem compare_rights {base : Val} (c : Invocation base) {s : Cpu} {i j : Fin 4}
    (left : s.regs.get .rcx = (slot c.cpu i).base) (right : s.regs.get .rdx = (slot c.cpu j).base) :
    CompareReads c.authority s 6 := by
  constructor
  · intro k fits
    rw [left]
    exact region_access _ (slot_valid c i) false (fun p h => c.stackRead p (slot_inside c i p h)) _ _
      (by change 8 * k+8 ≤ 48; omega)
  · intro k fits
    rw [right]
    exact region_access _ (slot_valid c j) false (fun p h => c.stackRead p (slot_inside c j p h)) _ _
      (by change 8 * k+8 ≤ 48; omega)

end Crypto.BlsFp2Sqrt.X86_64
