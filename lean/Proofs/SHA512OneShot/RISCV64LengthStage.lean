import Proofs.SHA512OneShot.RISCV64FinalizeControl
import Proofs.SHA512OneShot.RISCV64LengthReference
import Proofs.SHA512Block.RISCV64SeedLengthFrame

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.SHA512Block.RISCV64
open Crypto.ARM64.Imported (address_delta cells_write8_outside)
open EthLib.Base.ByteOrder (toBE)

private theorem littleLength_outside (s : CPU) (n : Nat) (bound : n ≤ 8) (p : Addr)
    (outside : 16 ≤ (p - s.reg 28#5).toNat) :
    (littleLength s n).cells p = s.mem.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have different : ∀ k : Nat, k < 16 → p ≠ s.reg 28#5 + BitVec.ofNat 64 k := by
      intro k size eq
      rw [eq, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64)] at outside
      omega
    have first := different n (by omega)
    have second : p ≠ s.reg 28#5 + BitVec.ofNat 64 n + 8#64 := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
      exact different _ (by omega)
    unfold littleLength storeLengthOctets
    exact (cells_write8_outside _ _ _ _ second).trans
      ((cells_write8_outside _ _ _ _ first).trans (ih (by omega)))

def lengthStart (s : CPU) := execute lengthSetupCore s
def reverseStart (s : CPU) := execute lengthReverseSetup (runLengthStores (lengthStart s) 8)
def writeEncodedLength (s : CPU) := runLengthReverse (reverseStart s) 4

structure LengthResult (s out : CPU) (count : BitVec 64) : Prop where
  cursor : out.pc = s.pc + 98#64
  regs : ∀ r, SeedFrameRegister r → out.reg r = s.reg r
  written : ∀ i : Fin 16, out.mem.read8 ((s.reg 18#5 + 112#64) + BitVec.ofNat 64 i.val) =
    ((toBE 16 (8 * count.toNat)).get i).toBitVec
  outside : ∀ p : Addr, 16 ≤ (p - (s.reg 18#5 + 112#64)).toNat → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
theorem writeEncodedLength_result (s : CPU) (count : BitVec 64)
    (bytes : s.mem.read64 (s.reg 8#5 + 64#64) = count) :
    LengthResult s (writeEncodedLength s) count := by
  let first := lengthStart s
  let stored := runLengthStores first 8
  let reverse := reverseStart s
  have ready := lengthSetup_effect s count bytes
  have written := runLengthStores_effect first ready.index 8 (by decide)
  have reverseArgs := reverseSetup_view stored
  have rev := lengthReverse_effect reverse reverseArgs.1 4 (by decide)
  have pointer : reverse.reg 28#5 = first.reg 28#5 :=
    reverseArgs.2.1.trans ((congrArg (· + 112#64) (written.buffer.trans ready.buffer)).trans ready.pointer.symm)
  have contents : (writeEncodedLength s).mem =
      reverseSeedLength (littleLength first 8) (first.reg 28#5) 4 := by
    rw [show (writeEncodedLength s).mem = _ from rev.memory,
      show reverse.mem = stored.mem from reverseArgs.2.2.1, show stored.mem = _ from written.memory, pointer]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (writeEncodedLength s).pc = _ from rev.pc, show reverse.pc = _ from reverseArgs.2.2.2.1,
      show stored.pc = _ from written.pc, show first.pc = _ from ready.cursor,
      if_neg (by decide : ¬8 < 8), if_neg (by decide : ¬4 < 4), BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc]
    rfl
  · intro r untouched
    have stages : stored.reg r = s.reg r := by
      rcases untouched with rfl | rfl | rfl | rfl
      · exact written.context.trans ready.context
      · exact written.output.trans ready.output
      · exact written.buffer.trans ready.buffer
      · exact written.stack.trans ready.stack
    exact (reverseLength_keeps reverse 4 r untouched).trans
      ((reverseArgs.2.2.2.2 r untouched).trans stages)
  · intro i
    rw [contents, ← show first.reg 28#5 = _ from ready.pointer]
    exact length_bigEndian_reference first count ready.upper ready.lower i
  · intro p apart
    have outside : 16 ≤ (p - first.reg 28#5).toNat := by
      rwa [show first.reg 28#5 = _ from ready.pointer]
    rw [contents, reverseSeedLength_outside _ _ _ _ (by decide) outside,
      littleLength_outside _ _ (by decide) _ outside, show first.mem = s.mem from ready.memory]

end Crypto.SHA512OneShot.RISCV64
