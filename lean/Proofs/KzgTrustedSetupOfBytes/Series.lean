import Proofs.KzgTrustedSetupOfBytes.Answer
import Proofs.KzgBitReversal.ReverseWords
import Proofs.KzgBitReversal.IndexWords

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

open Crypto.Baseline (Address Region)
open Crypto.KzgBitReversal (Index reversed reverseWordLoop reverse_word_loop reverseLoop_reference reverse_word)
open Crypto.HMACSHA256 (regionSlice)

inductive Series where
  | lagrange | monomial | second
  deriving DecidableEq

namespace Series

def count : Series → Nat
  | .lagrange | .monomial => 4096
  | .second => 65

def width : Series → Nat
  | .lagrange | .monomial => 48
  | .second => 96

def stride : Series → Nat
  | .lagrange | .monomial => 144
  | .second => 288

def prior : Series → Nat
  | .lagrange => 0
  | .monomial => 4096
  | .second => 8192

def bias : Series → Nat
  | .lagrange => 0
  | .monomial => 589824
  | .second => 1179648

def data (v : Input) : Series → ByteArray
  | .lagrange => v.lagrange
  | .monomial => v.monomial
  | .second => v.second

variable {v : Input} {l : Layout v} {m : Arm64.Memory}

def source (l : Layout v) : (c : Series) → Source (c.data v)
  | .lagrange => l.lagrange
  | .monomial => l.monomial
  | .second => l.second

def position : (c : Series) → Fin c.count → Position
  | .lagrange, i => .lagrange i
  | .monomial, i => .monomial i
  | .second, i => .second i

def index : (c : Series) → Fin c.count → Nat
  | .lagrange, i => (reversed 12 i).val
  | .monomial, i => i.val
  | .second, i => i.val

def payload (c : Series) (l : Layout v) :=
  (c.source l).area.base + BitVec.ofNat 64 (c.source l).offset

def input (c : Series) (l : Layout v) (i : Fin c.count) :=
  (c.source l).item c.width i.val

def output (c : Series) (l : Layout v) (i : Fin c.count) :=
  (c.position i).slot l.out

theorem lengths (c : Series) (h : Sized v) : (c.data v).size = c.count * c.width := by
  cases c
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem held (c : Series) (h : Contents l m) : (c.source l).Held m := by
  cases c
  · exact h.lagrange
  · exact h.monomial
  · exact h.second

theorem payload_eq (c : Series) (h : Contents l m) :
    (c.source l).area.base + m.read64 ((c.source l).area.base + 8#64) = c.payload l := by
  rw [(c.held h).offset]
  rfl

theorem rank (c : Series) (i : Fin c.count) :
    (c.position i).rank = c.prior + i.val := by
  cases c <;> simp [position,Position.rank,prior]

theorem length_bound (c : Series) : 0 < c.count ∧ c.count < 2^64 := by
  cases c <;> decide +kernel

theorem input_base (c : Series) (l : Layout v) (i : Fin c.count) :
    (c.input l i).base = c.payload l + BitVec.ofNat 64 i.val * BitVec.ofNat 64 c.width := by
  simp only [input,Source.item,regionSlice,payload,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc]

theorem output_base (c : Series) (l : Layout v) (i : Fin c.count) :
    (c.output l i).base = l.out + BitVec.ofNat 64 c.bias +
      BitVec.ofNat 64 (c.index i) * BitVec.ofNat 64 c.stride := by
  cases c <;> simp only [output,Position.slot,settings,position,Position.offset,regionSlice,bias,
    index,stride,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc,BitVec.mul_comm,BitVec.zero_add]

theorem input_valid (c : Series) (l : Layout v) (h : Sized v) (i : Fin c.count) :
    (c.input l i).Valid := (c.source l).valid_item (c.lengths h) i

theorem input_bytes (c : Series) (h : Contents l m) (sz : Sized v) (i : Fin c.count) (j : Fin c.width) :
    m.read8 ((c.input l i).base + BitVec.ofNat 64 j.val) =
      (block c.width (c.data v) i.val)[j.val].toBitVec :=
  Source.bytes (c.held h) (c.lengths sz) i j

theorem reverse_native (i : Index 12) :
    (BitVec.ofNat 64 i.val).reverse >>> (52 : Nat) = BitVec.ofNat 64 (reversed 12 i).val :=
  reverse_word 12 (by decide) i

theorem reverse_loop (i : Index 12) :
    reverseWordLoop 12 (BitVec.ofNat 64 i.val) 0#64 = BitVec.ofNat 64 (reversed 12 i).val := by
  have hi : i.val < 4096 := i.isLt
  rw [reverse_word_loop 12 i.val 0 (by omega),reverseLoop_reference]

end Series

#print axioms Series.lengths
#print axioms Series.held
#print axioms Series.payload_eq
#print axioms Series.rank
#print axioms Series.length_bound
#print axioms Series.input_base
#print axioms Series.output_base
#print axioms Series.input_valid
#print axioms Series.input_bytes
#print axioms Series.reverse_native
#print axioms Series.reverse_loop

end Crypto.Kzg.TrustedSetupOfBytes
