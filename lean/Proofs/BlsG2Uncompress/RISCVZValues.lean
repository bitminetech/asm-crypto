import Proofs.BlsG2Uncompress.RISCVZStores

set_option maxRecDepth 24000
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp12Conjugate (words_agree)
open EthLib.Base.ByteOrder (toLE)

theorem ZAccess.zero_memory (grant : ZAccess base s) (pc : s.pc = base + 0x186#64) :
    (zStored s).mem = writeWords (zOne s).mem (s.reg 2#5 + 240#64) (fun _ => 0#64) 6 := by
  have result := zero_output .finiteZ (zOne s)
  rw [(grant.one_exit pc).2.stack] at result
  exact result

theorem stack_lane (limits : FrameLimits s) (off : Nat) (fits : off + 48 ≤ 400) :
    (s.reg 2#5 + BitVec.ofNat 64 off).toNat = (s.reg 2#5).toNat + off ∧
    (Region.mk (s.reg 2#5 + BitVec.ofNat 64 off) 48).Valid := by
  have room := limits.above
  have addr : (s.reg 2#5 + BitVec.ofNat 64 off).toNat = (s.reg 2#5).toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨addr, by change (s.reg 2#5 + BitVec.ofNat 64 off).toNat + 48 ≤ 2^64; omega⟩

theorem ZAccess.zero_outside (grant : ZAccess base s) (pc : s.pc = base + 0x186#64)
    (limits : FrameLimits s) (p : Addr) (away : ¬(Region.mk (s.reg 2#5 + 240#64) 48).Contains p) :
    (zStored s).mem.cells p = (zOne s).mem.cells p := by
  rw [grant.zero_memory pc]
  apply writeWords_outside
  exact caller_outside_delta _ (stack_lane limits 240 (by decide)).2 p away

theorem ZAccess.z_value (grant : ZAccess base s) (pc : s.pc = base + 0x186#64)
    (limits : FrameLimits s) :
    (readFp2 (zStored s).mem (s.reg 2#5 + 192#64)).bytes = Crypto.BlsG2Uncompress.one := by
  have first := stored_one_bytes .finiteZ base s pc grant.one.sourceValid grant.one.destValid grant.one.separate
  have low : (readWords (zStored s).mem (s.reg 2#5 + 192#64)).bytes =
      toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus) := by
    have keep : readWords (zStored s).mem (s.reg 2#5 + 192#64) =
        readWords (zOne s).mem (s.reg 2#5 + 192#64) := by
      apply words_agree _ _ (stack_lane limits 192 (by decide)).2
      intro p hit
      apply grant.zero_outside pc limits
      have a : (s.reg 2#5 + 192#64).toNat = (s.reg 2#5).toNat + 192 := (stack_lane limits 192 (by decide)).1
      have b : (s.reg 2#5 + 240#64).toNat = (s.reg 2#5).toNat + 240 := (stack_lane limits 240 (by decide)).1
      simp only [Region.Contains, a, b] at hit ⊢
      omega
    rw [keep]
    exact first.trans grant.literal
  have high : (readWords (zStored s).mem (s.reg 2#5 + 240#64)).bytes = toLE 48 0 := by
    rw [grant.zero_memory pc]
    simpa using zero_field .finiteZ (zOne s).mem (s.reg 2#5 + 240#64) 0 (by decide)
  unfold readFp2 BlsFp2Add.Coefficients.bytes
  rw [BitVec.add_assoc]
  exact congrArg₂ Element.mk low high

theorem ZAccess.outside (grant : ZAccess base s) (pc : s.pc = base + 0x186#64)
    (limits : FrameLimits s) (p : Addr)
    (away : p.toNat < (s.reg 2#5).toNat + 192 ∨ (s.reg 2#5).toNat + 288 ≤ p.toNat) :
    (zStored s).mem.cells p = s.mem.cells p := by
  have lo := (stack_lane limits 192 (by decide)).1
  have hi := (stack_lane limits 240 (by decide)).1
  apply Eq.trans (grant.zero_outside pc limits p ?_)
  · apply stored_one_outside .finiteZ base s pc grant.one.sourceValid grant.one.destValid grant.one.separate
    change ¬(Region.mk (s.reg 2#5 + BitVec.ofNat 64 192) 48).Contains p
    simp only [Region.Contains, lo]
    omega
  · change ¬(Region.mk (s.reg 2#5 + BitVec.ofNat 64 240) 48).Contains p
    simp only [Region.Contains, hi]
    omega

#print axioms ZAccess.zero_memory
#print axioms stack_lane
#print axioms ZAccess.zero_outside
#print axioms ZAccess.z_value
#print axioms ZAccess.outside

end Crypto.BlsG2Uncompress.RISCV64
