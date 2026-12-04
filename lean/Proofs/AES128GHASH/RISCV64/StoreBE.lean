import Proofs.AES128GHASH.RISCV64.LoadBE
import Proofs.ARM64.ImportedMemory

open AES128GHASH.Image

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Reg Addr Memory)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.ARM64.Imported (address_delta cells_write8_outside read8_write8)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def storeOctetCode (source base temp : Reg) (off : Addr) (i : Nat) : List Op :=
  [scalar (.srli temp source (BitVec.ofNat 6 (56 - 8 * i))) 4,
   scalar (.store .byte temp base (off + BitVec.ofNat 64 i)) 4]

def storeOctets (source base temp : Reg) (off : Addr) : Nat → List Op
  | 0 => []
  | n + 1 => storeOctets source base temp off n ++ storeOctetCode source base temp off n

theorem both_stores_decode :
    ((riscv64.filter fun (off, _) => 0x252 ≤ off && off < 0x292).map Prod.snd).mapM decodeChunk =
      some (storeOctets 14 10 31 0 8) ∧
    ((riscv64.filter fun (off, _) => 0x292 ≤ off && off < 0x2d2).map Prod.snd).mapM decodeChunk =
      some (storeOctets 15 10 31 8 8) := by decide +kernel

def encodedOctet (value : Addr) (i : Nat) : BitVec 8 :=
  (value >>> (56 - 8 * i)).setWidth 8

private theorem run_append (s : CPU) (xs ys : List Op) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  simp only [runDecoded, List.foldl_append]

private theorem store_octet_effect (s : CPU) (source base temp : Reg) (off : Addr) (i : Nat)
    (r : temp ≠ 0#5) (sDiff : source ≠ temp) (bDiff : base ≠ temp) :
    let out := runDecoded (storeOctetCode source base temp off i) s
    out.reg source = s.reg source ∧ out.reg base = s.reg base ∧
    out.mem = s.mem.write8 (s.reg base + off + BitVec.ofNat 64 i) (encodedOctet (s.reg source) i) ∧
    out.pc = s.pc + 8#64 := by
  have shiftFit : 56 - 8 * i < 64 := by omega
  by_cases sourceZero : source = 0#5 <;> by_cases baseZero : base = 0#5 <;>
    simp (config := {decide := true}) [storeOctetCode, scalar, runDecoded, Op.step, encodedOctet,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
      r, sDiff, bDiff, sourceZero, baseZero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt shiftFit,
      BitVec.add_assoc, show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

structure StoredOctets (s out : CPU) (source base : Reg) (off : Addr) (n : Nat) : Prop where
  source_kept : out.reg source = s.reg source
  pointer : out.reg base = s.reg base
  pc : out.pc = s.pc + BitVec.ofNat 64 (8 * n)
  bytes : ∀ i < n, out.mem.read8 (s.reg base + off + BitVec.ofNat 64 i) = encodedOctet (s.reg source) i
  frame : ∀ p, n ≤ (p - (s.reg base + off)).toNat → out.mem.cells p = s.mem.cells p

theorem store_octets_effect (s : CPU) (source base temp : Reg) (off : Addr) (n : Nat)
    (count : n ≤ 8) (dstNonzero : temp ≠ 0#5) (sDiff : source ≠ temp) (bDiff : base ≠ temp) :
    StoredOctets s (runDecoded (storeOctets source base temp off n) s) source base off n := by
  induction n with
  | zero =>
    exact ⟨rfl, rfl, by simp [storeOctets, runDecoded], fun _ h => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    rw [storeOctets, run_append]
    let middle := runDecoded (storeOctets source base temp off n) s
    let out := runDecoded (storeOctetCode source base temp off n) middle
    have old : StoredOctets s middle source base off n := ih (by omega)
    obtain ⟨sourceEq, ptrEq, mem, pc⟩ := store_octet_effect middle source base temp off n dstNonzero sDiff bDiff
    have update : out.mem = middle.mem.write8 (middle.reg base + off + BitVec.ofNat 64 n)
        (encodedOctet (middle.reg source) n) := mem
    refine ⟨sourceEq.trans old.source_kept, ptrEq.trans old.pointer, ?_, ?_, ?_⟩
    · rw [show out.pc = _ from pc, old.pc, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add]
      congr 2
    · intro i hi
      change out.mem.read8 _ = _
      rw [update, old.pointer, old.source_kept, read8_write8]
      by_cases last : i = n
      · subst i
        simp
      · have different : s.reg base + off + BitVec.ofNat 64 i ≠ s.reg base + off + BitVec.ofNat 64 n := by
          intro eq
          have bits := (BitVec.add_right_inj _).mp eq
          have nums := congrArg BitVec.toNat bits
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at nums
          exact last nums
        rw [if_neg different]
        exact old.bytes i (by omega)
    · intro p outside
      change out.mem.cells p = _
      rw [update, old.pointer]
      have different : p ≠ s.reg base + off + BitVec.ofNat 64 n := by
        intro eq
        rw [eq, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at outside
        omega
      rw [cells_write8_outside _ _ _ _ different]
      exact old.frame p (by omega)

#print axioms both_stores_decode
#print axioms store_octets_effect
end AES128GHASH.RV64
