import Proofs.SHA512OneShot.X86FinalizeControl
import Proofs.SHA512OneShot.X86ZeroPad
import Reference.SHA512Digest

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.ARM64.Imported (address_delta)
open Crypto.Reference.SHA512Digest (tailCount)
open Crypto.SHA512Block.X86_64 (finalMarkerCode)

def padMark (s : Cpu) := run finalMarkerCode s
def padBlock (s : Cpu) (n : Nat) := zeroFinished (padMark s) (n+1)

structure PadInput (s : Cpu) (count : Val) : Prop where
  countValue : s.mem.readSize .q (s.regs.get .rdi + 64#64) = count
  live : s.ms = none
  loop : canonical (s.rip + 26#64) = true
  exit : canonical (s.rip + 45#64) = true

structure PadResult (s out : Cpu) (count : Val) : Prop where
  cursor : out.rip = s.rip + 45#64
  tail : ∀ j < count.toNat % 128, out.mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 j) =
    s.mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 j)
  marker : out.mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 (count.toNat % 128)) = 128#8
  zeros : ∀ j, count.toNat % 128 < j → j < 128 →
    out.mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 j) = 0#8
  outside : ∀ p, 128 ≤ (p - (s.regs.get .rdi + 72#64)).toNat → out.mem.read p = s.mem.read p

private theorem offset (p : Val) (n : Nat) (fit : n < 2^64) :
    (p + BitVec.ofNat 64 n - p).toNat = n := by
  rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

set_option maxRecDepth 8192 in
theorem padBlock_result (s : Cpu) (count : Val) (ready : PadInput s count) :
    PadResult s (padBlock s (count.toNat % 128)) count := by
  let n := count.toNat % 128
  let src := s.regs.get .rdi + 72#64
  let m := padMark s
  let out := padBlock s n
  have f : n < 128 := Nat.mod_lt _ (by decide)
  have low : count &&& 127#64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [tailCount, BitVec.toNat_ofNat]
    change n = n % 2^64
    exact (Nat.mod_eq_of_lt (by omega : n < 2^64)).symm
  have marked := mark_effect s count ready.live ready.countValue
  have atMarker : m.mem = s.mem.write (src + BitVec.ofNat 64 n) 128#8 := by
    rw [show m.mem = _ from marked.memory, low]
  have testPC : m.rip + 19#64 = s.rip + 45#64 := by
    rw [show m.rip = _ from marked.cursor, BitVec.add_assoc]
    rfl
  have clear := zeroFinished_effect m (n+1) ⟨by
      rw [show m.regs.get .rcx = _ from marked.index, low, BitVec.ofNat_add],
      marked.live, by rw [show m.rip = _ from marked.cursor]; exact ready.loop,
      by rw [testPC]; exact ready.exit⟩ (by omega)
  have data (j : Nat) (inside : j ≤ n) :
      out.mem.read (src + BitVec.ofNat 64 j) = m.mem.read (src + BitVec.ofNat 64 j) := by
    apply clear.2.2
    rw [show m.regs.get .r12 = src from marked.buffer, offset _ _ (by omega)]
    exact Or.inl (by omega)
  refine ⟨clear.1.trans testPC, ?_, ?_, ?_, ?_⟩
  · intro j fits
    rw [data j (by omega), atMarker, Mem.read_write_ne]
    intro eq
    have same := congrArg (fun p : Val => (p-src).toNat) eq
    change (src + BitVec.ofNat 64 j - src).toNat = (src + BitVec.ofNat 64 n - src).toNat at same
    rw [offset _ _ (by omega), offset _ _ (by omega)] at same
    omega
  · rw [data n (by omega), atMarker, Mem.read_write_same]
  · intro j lo hi
    change out.mem.read (src + BitVec.ofNat 64 j) = 0#8
    rw [← show m.regs.get .r12 = src from marked.buffer]
    exact clear.2.1 j (by omega) hi
  · intro p away
    have keep : out.mem.read p = m.mem.read p := clear.2.2 p
      (by rw [show m.regs.get .r12 = src from marked.buffer]; exact Or.inr away)
    rw [keep, atMarker, Mem.read_write_ne]
    intro eq
    rw [eq, offset _ _ (by omega)] at away
    omega

end Crypto.SHA512OneShot.X86_64
