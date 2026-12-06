import Proofs.Ed25519PublicKey.RISCV64EncodeImages
import Proofs.Ed25519PublicKey.RISCV64StackOutput
import Proofs.Ed25519PublicKey.RISCV64PointFieldResult
import Proofs.Ed25519PublicKey.PointEncoding

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word read64_eq_of_cells)
open Crypto.ARM64.Imported (write64_cells_outside)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.Ed25519.PublicKey (setSignBit)

def signWordStart := encodeFinishCode.take 4
def signReady (s : CPU) := execute signWordStart s
def encodeWritten (s : CPU) := writeStackOutput (signReady s) 64 4
def signStore : List Op := [scalar (.store .double 6 8 24#64) 4]

def encodeXLimb (s : CPU) := memoryWords s (s.reg 2#5 + 32#64)
def encodeYLimb (s : CPU) := memoryWords s (s.reg 2#5 + 64#64)

theorem signReady_result (s : CPU) :
    (signReady s).reg 6#5 = (setSignBit (encodeXLimb s) (encodeYLimb s)).high ∧
      (signReady s).mem = s.mem ∧ (signReady s).reg 8#5 = s.reg 8#5 ∧ (signReady s).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [signReady, signWordStart, encodeFinishCode, execute, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, CPU.advance, CPU.put, CPU.reg, setSignBit, encodeXLimb, encodeYLimb,
    memoryWords, BitVec.add_assoc]

private theorem signStore_mem (s : CPU) :
    (execute signStore s).mem = s.mem.write64 (s.reg 8#5 + 24#64) (s.reg 6#5) := rfl

private theorem finish_shape (s : CPU) : execute encodeFinishCode s = execute signStore (encodeWritten s) := by
  have code : encodeFinishCode = signWordStart ++ ((List.range 4).flatMap (stackOutputWord 64)) ++ signStore := rfl
  rw [code, execute_append, execute_append]
  rfl

theorem encodeFinish_memory (s : CPU) (ready : StackOutputAccess (signReady s) 64) :
    (execute encodeFinishCode s).mem =
      (writeWords s.mem (s.reg 8#5) (stackOutputStorage s 64) 4).write64
        (s.reg 8#5 + 24#64) (setSignBit (encodeXLimb s) (encodeYLimb s)).high := by
  have signs := signReady_result s
  have output := stackOutput_effect (signReady s) 64 ready 4 (by decide)
  have slot : ∀ i, stackOutputStorage (signReady s) 64 i = stackOutputStorage s 64 i := by
    intro i
    simp only [stackOutputStorage, signs.2.1, signs.2.2.2]
  rw [finish_shape, signStore_mem, show (encodeWritten s).mem = _ from output.1,
    show (encodeWritten s).reg 8#5 = _ from output.2 _ (by decide),
    show (encodeWritten s).reg 6#5 = _ from output.2 _ (by decide), signs.1, signs.2.1,
    signs.2.2.1, funext slot]

private theorem belowHigh (base : Addr) (i : Fin 3) (j : Fin 8) :
    8 ≤ (base + wordOffset i.val + BitVec.ofNat 64 j.val - (base + 24#64)).toNat := by
  have shift (a b c : Addr) : a + b - (a + c) = b - c := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      a + b = b + a := BitVec.add_comm _ _
      _ = (b - c + c) + a := by rw [BitVec.sub_add_cancel]
      _ = b - c + (a + c) := by ac_rfl
  rw [BitVec.add_assoc, shift]
  exact (by decide +kernel : ∀ (i : Fin 3) (j : Fin 8),
    8 ≤ (wordOffset i.val + BitVec.ofNat 64 j.val - 24#64).toNat) i j

private theorem copyHigh (m : Arm64.Memory) (p value : Addr) : (m.write64 p value).read64 p = value := by
  have w := writeWords_word m p (fun _ => value) 1 0 (by decide) (by decide)
  simpa [writeWords] using w

private theorem encodedWords (out : CPU) (dst : Addr) (x y : Crypto.X25519.Add.Words)
    (lo : out.mem.read64 dst = y.low) (midLo : out.mem.read64 (dst + 8) = y.midLow)
    (midHi : out.mem.read64 (dst + 16) = y.midHigh) (hi : out.mem.read64 (dst + 24) = (setSignBit x y).high) :
    fieldAt out dst = (setSignBit x y).bytes := by
  cases y
  simp only [fieldAt, memoryWords, lo, midLo, midHi, hi, setSignBit]

set_option maxRecDepth 8192 in
theorem encodeFinish_value (s : CPU) (ready : StackOutputAccess (signReady s) 64) :
    fieldAt (execute encodeFinishCode s) (s.reg 8#5) =
      (setSignBit (encodeXLimb s) (encodeYLimb s)).bytes := by
  let out := execute encodeFinishCode s
  let dst := s.reg 8#5
  let stitched := setSignBit (encodeXLimb s) (encodeYLimb s)
  have saved (i : Fin 3) : out.mem.read64 (dst + wordOffset i.val) = stackOutputStorage s 64 i.val := by
    rw [show out.mem = _ from encodeFinish_memory s ready]
    calc
      _ = (writeWords s.mem dst (stackOutputStorage s 64) 4).read64 (dst + wordOffset i.val) := by
        apply read64_eq_of_cells
        intro j
        exact write64_cells_outside _ _ _ _ (belowHigh dst i j)
      _ = _ := writeWords_word _ _ _ 4 i.val (by have := i.isLt; omega) (by decide)
  have lo : out.mem.read64 dst = (encodeYLimb s).low := by
    simpa [stackOutputStorage, wordOffset, encodeYLimb, memoryWords] using saved ⟨0, by decide⟩
  have midLo : out.mem.read64 (dst + 8) = (encodeYLimb s).midLow := saved ⟨1, by decide⟩
  have midHi : out.mem.read64 (dst + 16) = (encodeYLimb s).midHigh := saved ⟨2, by decide⟩
  have hi : out.mem.read64 (dst + 24) = stitched.high := by
    rw [show out.mem = _ from encodeFinish_memory s ready]
    exact copyHigh _ _ stitched.high
  change fieldAt out dst = _
  exact encodedWords out dst _ _ lo midLo midHi hi

end Crypto.Ed25519.PublicKey.RISCV64
