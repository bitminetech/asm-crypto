import Proofs.Secp256k1Sign.Nonce

namespace Crypto.Secp256k1.Sign.Frame

/-- Offsets from the local signing stack pointer, common to the three cores.
    The HMAC message holds the selection slot after both seed operations. -/
structure Region where
  start : Nat
  size : Nat
  deriving DecidableEq

def Region.endPos (r : Region) := r.start + r.size

def Region.separate (a b : Region) : Bool :=
  decide (a.endPos ≤ b.start ∨ b.endPos ≤ a.start)

def Region.inside (r : Region) : Bool :=
  decide (r.start % 8 = 0 ∧ 0 < r.size ∧ r.endPos ≤ 1008)

def mac : List Region := [⟨0,56⟩, ⟨64,128⟩, ⟨192,200⟩, ⟨392,32⟩]
def saved : Region := ⟨128,64⟩
def d : Region := ⟨424,32⟩
def e : Region := ⟨456,32⟩
def k : Region := ⟨488,32⟩
def generator : Region := ⟨520,96⟩
def point : Region := ⟨616,96⟩
def xy : Region := ⟨712,64⟩
def r : Region := ⟨776,32⟩
def s : Region := ⟨808,32⟩
def t1 : Region := ⟨840,32⟩
def t2 : Region := ⟨872,32⟩
def t3 : Region := ⟨904,32⟩
def one : Region := ⟨936,32⟩
def r2 : Region := ⟨968,32⟩

/-- Only the on-stack arguments. The modulus and exponent are read-only
    literals outside the frame. Each list ends with its writable result. -/
def round : List (List Region) := [
  [generator,k,point], [point,xy], [r,r2,t1], [d,r2,t2], [t1,t2,t3],
  [e,r2,t2], [t3,t2,s], [k,r2,t2], [t2,t3], [t3,s,t1], [t1,one,s]]

def ordered : List Region → Bool
  | [] => true
  | a :: rest => a.inside && rest.all (Region.separate a) && ordered rest

theorem argument_layout : ordered mac = true ∧ round.length = 11 ∧
    round.all (fun args => ordered (saved :: args)) = true := by decide +kernel

theorem separate_bytes (a b : Region) (sep : a.separate b = true)
    (i j : Nat) (hi : i < a.size) (hj : j < b.size) :
    a.start + i ≠ b.start + j := by
  simp only [Region.separate,decide_eq_true_eq,Region.endPos] at sep
  omega

/-- All 64 bytes read by the selection loop are initialized by the seed
    and the final zero word on x86 and ARM. RV64 explicitly zeros the slot. -/
theorem initialized (i : Nat) (hi : i < saved.size) :
    (121 ≤ saved.start + i ∧ saved.start + i < 121 + 64) ∨
    (184 ≤ saved.start + i ∧ saved.start + i < 184 + 8) := by
  simp only [saved] at *
  omega

theorem after_seed (key hash : Vector UInt8 32) (x y : BitVec 256)
    (c : Mac) (hc : c ∈ ((runCalls key hash x y).1.drop 4)) :
    88 + c.m.size ≤ saved.start ∧ saved.endPos ≤ 192 := by
  have hm := List.mem_map_of_mem (f := shape) hc
  rw [List.map_drop,runCalls_shape] at hm
  have bound : ∀ p ∈ (schedule (validKey key)).drop 4, p.2 ≤ 33 := by
    cases validKey key <;> decide +kernel
  have small : c.m.size ≤ 33 := bound _ hm
  simp only [saved,Region.endPos]
  omega

end Crypto.Secp256k1.Sign.Frame
