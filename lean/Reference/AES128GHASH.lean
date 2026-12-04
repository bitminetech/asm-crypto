import Reference.AES128GHASH.Nist
import EthLib.Base.ByteOrder

namespace AES128GHASH
open EthLib.Base.ByteOrder (ofBE toBE ofBE_eq_foldl foldl_ofBE ofBE_lt)

/-- The encoded final block pads missing bytes with zero, independently of scratch. -/
def paddedBytes (input : ByteArray) (off : Nat) : List UInt8 :=
  (List.range 16).map (fun i => (input[off + i]?.getD 0))

def ethPaddedBlock (input : ByteArray) (off : Nat) : Block := BitVec.ofNat 128 (ofBE (paddedBytes input off))

def ethUpdate (y h : Block) (data : ByteArray) : Block :=
  (List.range ((data.size + 15) / 16)).foldl (fun sum i => mul (sum ^^^ ethPaddedBlock data (16 * i)) h) y

theorem eth_two_limbs (high low : List UInt8) (highSize : high.length = 8) (lowSize : low.length = 8) :
    BitVec.ofNat 128 (ofBE (high ++ low)) =
      BitVec.ofNat 64 (ofBE high) ++ BitVec.ofNat 64 (ofBE low) := by
  have value : ofBE (high ++ low) = 2 ^ 64 * ofBE high + ofBE low := by
    rw [ofBE_eq_foldl (high ++ low), List.foldl_append, ← ofBE_eq_foldl high, foldl_ofBE, lowSize]
  have fitHigh : ofBE high < 2 ^ 64 := by simpa only [highSize] using ofBE_lt high
  have fitLow : ofBE low < 2 ^ 64 := by simpa only [lowSize] using ofBE_lt low
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fitHigh, Nat.mod_eq_of_lt fitLow, ← Nat.shiftLeft_add_eq_or_of_lt fitLow, Nat.shiftLeft_eq, value]
  rw [Nat.mul_comm (ofBE high)]
  exact Nat.mod_eq_of_lt (by omega)

set_option maxRecDepth 2048 in
example : mul 0x0388dace60b6a392f328c2b971b2fe78#128 0x66e94bd4ef8a2c3b884cfa59ca342b2e#128 =
    0x5e2ec746917062882c85b0685353deb7#128 := by decide +kernel

set_option maxRecDepth 2048 in
example : ethUpdate 0 0x80000000000000000000000000000000#128 (ByteArray.mk #[0xab]) =
    0xab000000000000000000000000000000#128 := by decide +kernel

#print axioms eth_two_limbs
end AES128GHASH
