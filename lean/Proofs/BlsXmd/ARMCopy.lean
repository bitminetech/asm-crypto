import Proofs.BlsXmd.ARMByte
import Proofs.ARM64.ImportedTailCopy

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

abbrev Address := BitVec 64
def addr (base : Address) (i : Nat) := base + BitVec.ofNat 64 i

def fromAddr (dst : Bool) (s : State) := addr (s.readReg64 (source dst))
def toAddr (s : State) := addr (s.readReg64 .x10)

structure CopyArgs (dst : Bool) (s : State) (n : Nat) : Prop where
  bound : n < 2^64
  count : s.readReg64 .x12 = BitVec.ofNat 64 n
  read : ∀ i < n, s.mem.canRead (fromAddr dst s i) 1 = true
  write : ∀ i < n, s.mem.canWrite (toAddr s i) 1 = true
  apart : ∀ i < n, ∀ j < n, fromAddr dst s i ≠ toAddr s j

def copied (dst : Bool) (s : State) : Nat → State
  | 0 => guardState s
  | i+1 => advance dst (copied dst s i)

structure Prefix (dst : Bool) (s out : State) (n i : Nat) : Prop where
  src : out.readReg64 (source dst) = fromAddr dst s i
  dest : out.readReg64 .x10 = toAddr s i
  count : out.readReg64 .x12 = BitVec.ofNat 64 (n-i)
  other : ∀ r : Reg, r ≠ .x9 → r ≠ .x10 → r ≠ source dst → r ≠ .x12 →
    out.readReg64 r = s.readReg64 r
  stack : out.sp = s.sp
  live : out.status = s.status
  pc : out.pc = s.pc + if i = n then 20 else 4
  readable : ∀ p k, s.mem.canRead p k = true → out.mem.canRead p k = true
  writable : ∀ p k, out.mem.canWrite p k = s.mem.canWrite p k
  perms : ∀ p, out.mem.perm p = s.mem.perm p
  outside : ∀ p, (∀ j < i, p ≠ toAddr s j) → out.mem.cells p = s.mem.cells p
  payload : ∀ j < i, out.mem.read8 (toAddr s j) = s.mem.read8 (fromAddr dst s j)

variable {dst : Bool} {s t : State} {n i : Nat}

theorem Prefix.ready (prev : Prefix dst s t n i) (args : CopyArgs dst s n) (hi : i < n) :
    Ready dst t := by
  constructor
  · rw [prev.src]
    exact prev.readable _ _ (args.read i hi)
  · rw [prev.dest,prev.writable]
    exact args.write i hi

theorem Prefix.last (prev : Prefix dst s t n i) (args : CopyArgs dst s n) (hi : i < n) :
    t.readReg64 .x12 = 1#64 ↔ i+1 = n := by
  have := args.bound
  rw [prev.count]
  constructor
  · intro same
    have v := congrArg BitVec.toNat same
    change (BitVec.ofNat 64 (n-i)).toNat = 1 at v
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at v
    omega
  · intro h
    rw [show n-i = 1 by omega]

theorem addr_succ (base : Address) (i : Nat) :
    addr base i + 1#64 = addr base (i+1) := by
  rw [addr,addr,BitVec.ofNat_add,BitVec.add_assoc]

theorem addr_ne (base : Address) {j i : Nat} (h : j < i) (small : i < 2^64) :
    addr base j ≠ addr base i := by
  intro eq
  have eq' := congrArg (fun x => (x - base).toNat) eq
  simp only [addr,address_delta,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (Nat.lt_trans h small)] at eq'
  omega

theorem Prefix.step (prev : Prefix dst s t n i) (args : CopyArgs dst s n) (hi : i < n) :
    Prefix dst s (advance dst t) n (i+1) := by
  have small := args.bound
  have e := cycle_effect dst t
  have sourceRead : t.mem.read8 (fromAddr dst s i) = s.mem.read8 (fromAddr dst s i) := by
    unfold Memory.read8
    rw [prev.outside _ (fun j hj => args.apart i hi j (by omega))]
  have mem := e.memory
  rw [prev.dest,prev.src,sourceRead] at mem
  refine ⟨?_,?_,?_,fun r a b c d => (e.other r a b c d).trans (prev.other r a b c d),
    e.stack.trans prev.stack,e.live.trans prev.live,?_,?_,?_,?_,?_,?_⟩
  · rw [e.src,prev.src];exact addr_succ _ _
  · rw [e.dest,prev.dest];exact addr_succ _ _
  · rw [e.count,prev.count,← show BitVec.ofNat 64 1 = 1#64 from rfl,
      BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
    congr 1
  · rw [e.pc,prev.pc,if_neg (by omega : i ≠ n)]
    by_cases h : i+1 = n <;> simp [prev.last args hi,h,BitVec.add_assoc]
  · intro p k ok
    rw [mem]
    exact canRead_write8 _ _ _ _ _ (prev.readable p k ok)
  · intro p k
    rw [mem,canWrite_write8,prev.writable]
  · intro p
    rw [mem,perm_write8,prev.perms]
  · intro p away
    rw [mem,cells_write8_outside _ _ _ _ (away i (by omega))]
    exact prev.outside p (fun j hj => away j (by omega))
  · intro j hj
    rw [mem,read8_write8]
    by_cases h : j = i
    · subst j;rw [if_pos rfl]
    · have earlier : j < i := by omega
      rw [if_neg (show toAddr s j ≠ toAddr s i from addr_ne _ earlier (by omega))]
      exact prev.payload j earlier

theorem copy_prefix (args : CopyArgs dst s n) (i : Nat) (limit : i ≤ n) :
    Prefix dst s (copied dst s i) n i := by
  induction i with
  | zero =>
    have small := args.bound
    rw [copied]
    refine ⟨?_,?_,args.count,fun _ _ _ _ _ => rfl,rfl,rfl,?_,fun _ _ h => h,
      fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun j h => by omega⟩
    · simp [guardState,State.setPC,State.readReg64,fromAddr,addr]
    · simp [guardState,State.setPC,State.readReg64,toAddr,addr]
    · change (if s.readReg64 .x12 = 0#64 then s.pc+20#64 else s.pc+4#64) = _
      have zero : s.readReg64 .x12 = 0#64 ↔ 0 = n := by
        rw [args.count]
        constructor
        · intro eq
          have v := congrArg BitVec.toNat eq
          change (BitVec.ofNat 64 n).toNat = 0 at v
          rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at v
          omega
        · rintro rfl;rfl
      rw [if_congr zero rfl rfl]
      split <;> rfl
  | succ i ih => exact (ih (by omega)).step args limit

#print axioms Prefix.ready
#print axioms Prefix.last
#print axioms addr_succ
#print axioms addr_ne
#print axioms Prefix.step
#print axioms copy_prefix

end Crypto.BlsXmd.ARM64
