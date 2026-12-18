import Proofs.BlsXmd.ARMXor

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.HMACSHA256.ARM64 (decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append)

def mixCode : Nat → List Instr
  | 0 => []
  | n+1 => mixCode n ++ xorAt (BitVec.ofNat 64 (8*n))

def mixTrace (pc sp digest dest : Address) : Nat → List InstructionObservation
  | 0 => []
  | i+1 => mixTrace pc sp digest dest i ++ xorEvents (addr pc (16*i)) sp
      (addr digest (8*i)) (digest + (BitVec.ofNat 64 (8*i) + 32)) (addr dest (8*i))

structure XorRights (s : CPU) : Prop where
  grants : ∀ i < 4, ReadyXor s (BitVec.ofNat 64 (8*i))
  apart : ∀ i < 64, 32 ≤ (addr (s.readReg64 .x22) i - s.readReg64 .x26).toNat

structure Mixed (s t : CPU) (i : Nat) : Prop where
  mem : t.mem = writeWords s.mem (s.readReg64 .x26) (mixedWord s) i
  other : ∀ r : Reg, r ≠ .x9 → r ≠ .x10 → t.readReg64 r = s.readReg64 r
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = addr s.pc (16*i)

variable {s t : CPU} {i : Nat}

theorem Mixed.ready (prev : Mixed s t i) (rights : XorRights s) (small : i < 4) :
    ReadyXor t (BitVec.ofNat 64 (8*i)) := by
  have h := rights.grants i small
  have src := prev.other .x22 (by decide) (by decide)
  have dest := prev.other .x26 (by decide) (by decide)
  constructor
  · rw [src,prev.mem];exact writeWords_canRead _ _ _ _ _ _ h.first
  · rw [src,prev.mem];exact writeWords_canRead _ _ _ _ _ _ h.last
  · rw [dest,prev.mem,writeWords_canWrite];exact h.dest

theorem Mixed.input (prev : Mixed s t i) (rights : XorRights s) (small : i < 4)
    (j : Nat) (limit : j+8 ≤ 64) :
    t.mem.read64 (addr (s.readReg64 .x22) j) = s.mem.read64 (addr (s.readReg64 .x22) j) := by
  apply read64_eq_of_cells
  intro k
  rw [prev.mem,addr,BitVec.add_assoc,← BitVec.ofNat_add]
  exact writeWords_outside _ _ _ _ _ (Nat.le_trans (by omega : 8*i ≤ 32)
    (rights.apart _ (by have := k.isLt;omega)))

theorem Mixed.eval (prev : Mixed s t i) (rights : XorRights s) (small : i < 4) :
    combined t (BitVec.ofNat 64 (8*i)) = mixedWord s i := by
  have src := prev.other .x22 (by decide) (by decide)
  have right := prev.input rights small (8*i+32) (by omega)
  rw [addr,BitVec.ofNat_add] at right
  unfold mixedWord combined firstWord lastWord
  rw [src]
  exact congrArg₂ (· ^^^ ·) (prev.input rights small (8*i) (by omega)) right

theorem Mixed.step (prev : Mixed s t i) (rights : XorRights s) (small : i < 4) :
    Mixed s (mixed t (BitVec.ofNat 64 (8*i))) (i+1) := by
  refine ⟨?_,?_,prev.stack,prev.live,?_⟩
  · change t.mem.write64 (t.readReg64 .x26 + _) _ = _
    rw [writeWords,prev.other .x26 (by decide) (by decide),prev.eval rights small,prev.mem]
  · intro r a b
    rw [← prev.other r a b]
    cases r <;> simp_all [mixed,Arm64.State.setMem,Arm64.State.readReg64,Arm64.State.writeReg64,
      Arm64.State.setPC,RegFile.read,RegFile.write,Reg.x9,Reg.x10]
  · change t.pc + 16 = _
    rw [prev.pc,addr,addr,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    rfl

theorem mix_run (rights : XorRights s) (n : Nat) (small : n ≤ 4) :
    Mixed s (runDecoded (mixCode n) s) n ∧
    decodedEvents (mixCode n) s = mixTrace s.pc s.sp (s.readReg64 .x22) (s.readReg64 .x26) n := by
  induction n with
  | zero =>
    refine ⟨⟨rfl,fun _ _ _ => rfl,rfl,rfl,?_⟩,rfl⟩
    simp [mixCode,runDecoded,addr]
  | succ i ih =>
    obtain ⟨prev,events⟩ := ih (by omega)
    have ok := prev.ready rights small
    rw [mixCode,run_append,xor_step _ _ ok,decodedEvents_append,xor_events _ _ ok,events,
      prev.pc,prev.stack,prev.other .x22 (by decide) (by decide),prev.other .x26 (by decide) (by decide)]
    exact ⟨prev.step rights small,rfl⟩

theorem mix_bytes (rights : XorRights s) (seed suffix : ByteArray) (i : Nat)
    (size : seed.size = 32) (first : Holds s.mem (s.readReg64 .x22) seed)
    (digest : Holds s.mem (s.readReg64 .x22+32#64)
      (EthLib.Cryptography.Hash.Sha256.hash (preimage seed suffix i))) :
    Holds (runDecoded (mixCode 4) s).mem (s.readReg64 .x26) (previous seed suffix (i+1)) := by
  rw [(mix_run rights 4 (by decide)).1.mem,previous,chunk_hash]
  exact mixed_bytes _ _ _ size (hash_size _) first digest

#print axioms Mixed.ready
#print axioms Mixed.input
#print axioms Mixed.eval
#print axioms Mixed.step
#print axioms mix_run
#print axioms mix_bytes

end Crypto.BlsXmd.ARM64
