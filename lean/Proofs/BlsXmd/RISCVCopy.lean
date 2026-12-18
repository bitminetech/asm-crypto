import Proofs.BlsXmd.RISCVByte

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace Crypto.BlsXmd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction Width Branch Memory)
open Crypto.Poly1305.RISCV64 (Op checkFragment fragment_replay Replay execute CodeGrants
  loaded DataGrants)
open Crypto.HMACSHA256.RISCV64 (enterCode returnCode enteredFrame restoredFrame)

open Crypto.Poly1305.RISCV64 (observations dataEvents data_grants_of_events)
open Crypto.RISCV64 (reg_zero reg_put reg_write memory_write pc_write reg_advance pc_advance)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_ne addr_succ Writes Holds)
open Crypto.ARM64.Imported (canRead_write8 canWrite_write8 perm_write8 cells_write8_outside read8_write8)


variable {bytes : List (Array UInt8)} {base : Addr} {s t u : CPU} {ops : List Op}
  {events trace : Events} {off i n : Nat} {dst : Bool}

variable {a : ByteArray}

def fromAddr (dst : Bool) (s : CPU) := addr (s.reg (source dst))
def toAddr (s : CPU) := addr (s.reg 6#5)

structure CopyArgs (dst : Bool) (s : CPU) (n : Nat) : Prop where
  bound : n < 2^64
  count : s.reg 28#5 = BitVec.ofNat 64 n
  read : ∀ i < n, s.mem.canRead (fromAddr dst s i) 1 = true
  write : ∀ i < n, s.mem.canWrite (toAddr s i) 1 = true
  apart : ∀ i < n, ∀ j < n, fromAddr dst s i ≠ toAddr s j

def copied (dst : Bool) (s : CPU) : Nat → CPU
  | 0 => guardState s
  | i+1 => advance dst (copied dst s i)

structure Prefix (dst : Bool) (s out : CPU) (n i : Nat) : Prop where
  src : out.reg (source dst) = fromAddr dst s i
  dest : out.reg 6#5 = toAddr s i
  count : out.reg 28#5 = BitVec.ofNat 64 (n - i)
  other : ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ source dst → r ≠ 28#5 →
    out.reg r = s.reg r
  pc : out.pc = s.pc + if i = n then 22 else 4
  readable : ∀ p k, s.mem.canRead p k = true → out.mem.canRead p k = true
  writable : ∀ p k, out.mem.canWrite p k = s.mem.canWrite p k
  perms : ∀ p, out.mem.perm p = s.mem.perm p
  outside : ∀ p, (∀ j < i, p ≠ toAddr s j) → out.mem.cells p = s.mem.cells p
  payload : ∀ j < i, out.mem.read8 (toAddr s j) = s.mem.read8 (fromAddr dst s j)

theorem Prefix.ready (prev : Prefix dst s t n i) (args : CopyArgs dst s n) (hi : i < n) :
    t.mem.canRead (t.reg (source dst)) 1 = true ∧ t.mem.canWrite (t.reg 6#5) 1 = true := by
  constructor
  · rw [prev.src]
    exact prev.readable _ _ (args.read i hi)
  · rw [prev.dest,prev.writable]
    exact args.write i hi

theorem Prefix.last (prev : Prefix dst s t n i) (args : CopyArgs dst s n) (hi : i < n) :
    t.reg 28#5 = 1#64 ↔ i+1 = n := by
  have := args.bound
  rw [prev.count]
  constructor
  · intro same
    have v := congrArg BitVec.toNat same
    change (BitVec.ofNat 64 (n - i)).toNat = 1 at v
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at v
    omega
  · intro h
    rw [show n - i = 1 by omega]

theorem Prefix.step (prev : Prefix dst s t n i) (args : CopyArgs dst s n) (hi : i < n) :
    Prefix dst s (advance dst t) n (i+1) := by
  have small := args.bound
  have e := cycle_effect dst t
  have sourceRead : t.mem.read8 (fromAddr dst s i) = s.mem.read8 (fromAddr dst s i) := by
    unfold Arm64.Memory.read8
    rw [prev.outside _ (fun j hj => args.apart i hi j (by omega))]
  have mem := e.memory
  erw [prev.dest,prev.src,sourceRead] at mem
  refine ⟨?_,?_,?_,fun r a b c d => (e.other r a b c d).trans (prev.other r a b c d),
    ?_,?_,?_,?_,?_,?_⟩
  · rw [e.src,prev.src];exact addr_succ _ _
  · erw [e.dest,prev.dest];exact addr_succ _ _
  · erw [e.count,prev.count,← show BitVec.ofNat 64 1 = (1 : Addr) from rfl,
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
    refine ⟨?_,?_,args.count,fun _ _ _ _ _ => rfl,?_,fun _ _ h => h,
      fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun j h => by omega⟩
    · change s.reg (source dst) = _;simp [fromAddr,addr]
    · change s.reg 6#5 = _;simp [toAddr,addr]
    · change (if s.reg 28#5 = 0#64 then s.pc+22#64 else s.pc+4#64) = _
      have zero : s.reg 28#5 = 0#64 ↔ 0 = n := by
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

theorem Prefix.frame {dst : Bool} {s out : CPU} (path : Prefix dst s out n i) :
    Writes s.mem out.mem (s.reg 6#5) i :=
  ⟨path.readable,path.writable,path.perms,path.outside⟩

theorem Prefix.copy {dst : Bool} {s out : CPU} (path : Prefix dst s out a.size a.size)
    (data : Holds s.mem (s.reg (source dst)) a) :
    Holds out.mem (s.reg 6#5) a :=
  fun i => (path.payload i.val i.isLt).trans (data i)

#print axioms Prefix.ready
#print axioms Prefix.last
#print axioms Prefix.step
#print axioms copy_prefix
#print axioms Prefix.frame
#print axioms Prefix.copy

end Crypto.BlsXmd.RISCV64
