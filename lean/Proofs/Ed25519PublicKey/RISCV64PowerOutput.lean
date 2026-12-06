import Proofs.Ed25519PublicKey.RISCV64PowerSail
import Proofs.Ed25519PublicKey.RISCV64PowerReference
import Proofs.Ed25519PublicKey.RISCV64PointTransfer

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.X25519.Invert (ProductChain exponent)

def powerOutputStorage (s : CPU) (i : Nat) : Addr := s.mem.read64 (s.reg 2#5 + 32#64 + wordOffset i)

def writePowerOutput (s : CPU) (n : Nat) := execute ((List.range n).flatMap powerWriteWord) s

private theorem powerWriteWord_effect (s : CPU) (i : Nat) :
    let out := execute (powerWriteWord i) s
    out.mem = s.mem.write64 (s.reg 8#5 + wordOffset i) (powerOutputStorage s i) ∧
      (∀ r, r ≠ 5#5 → out.reg r = s.reg r) := by
  let got := (s.advance 2).put 5#5 (powerOutputStorage s i)
  have storeAddr : s.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i) = s.reg 2#5 + 32#64 + wordOffset i := by
    rw [wordOffset, BitVec.ofNat_add, BitVec.add_assoc]
  have fetch : (scalar (.load .double 5 2 (BitVec.ofNat 64 (32 + 8 * i))) 2).step s = got := by
    change (s.advance 2).put 5#5 (s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i))) = _
    rw [storeAddr]
    rfl
  have put : (scalar (.store .double 5 8 (wordOffset i)) 4).step got =
      (got.advance 4).write (s.mem.write64 (s.reg 8#5 + wordOffset i) (powerOutputStorage s i)) := by
    change (got.advance 4).write (got.mem.write64 (got.reg 8#5 + wordOffset i) (got.reg 5#5)) = _
    simp (config := {decide := true}) [got]
  simp only [powerWriteWord, execute, List.foldl_cons, List.foldl_nil, show BitVec.ofNat 64 (8 * i) = wordOffset i from rfl, fetch, put]
  refine ⟨rfl, ?_⟩
  intro r keep
  rw [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, if_neg keep,
    Crypto.RISCV64.reg_advance]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

structure PowerOutputAccess (s : CPU) : Prop where
  apart : ∀ (i : Fin 4) (j : Fin 8),
    32 ≤ (s.reg 2#5 + 32#64 + wordOffset i.val + BitVec.ofNat 64 j.val - s.reg 8#5).toNat

set_option maxRecDepth 8192 in
theorem output_prefix (s : CPU) (access : PowerOutputAccess s) (n : Nat) (bound : n ≤ 4) :
    let out := writePowerOutput s n
    out.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (s.reg 8#5) (powerOutputStorage s) n ∧
      ∀ r, r ≠ 5#5 → out.reg r = s.reg r := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := writePowerOutput s n
    have before := ih (by omega)
    have after := powerWriteWord_effect mid n
    have original : powerOutputStorage mid n = powerOutputStorage s n := by
      unfold powerOutputStorage
      rw [before.2 2#5 (by decide)]
      apply read64_eq_of_cells
      intro j
      rw [before.1]
      exact writeWords_outside _ _ _ n _ ((show 8 * n ≤ 32 by omega).trans (access.apart ⟨n, by omega⟩ j))
    have equal : writePowerOutput s (n + 1) = execute (powerWriteWord n) mid := by
      simp only [writePowerOutput, List.range_succ, List.flatMap_append, List.flatMap_singleton, execute_append]
      rfl
    dsimp only
    rw [equal]
    refine ⟨?_, fun r keep => (after.2 r keep).trans (before.2 r keep)⟩
    rw [after.1, before.1, before.2 8#5 (by decide), original]
    rfl

set_option maxRecDepth 8192 in
theorem powerOutput_value (s : CPU) (access : PowerOutputAccess s) :
    fieldAt (writePowerOutput s 4) (s.reg 8#5) = powerAccumulator s := by
  let out := writePowerOutput s 4
  have data (i : Fin 4) : out.mem.read64 (s.reg 8#5 + wordOffset i.val) = powerOutputStorage s i.val := by
    rw [(output_prefix s access 4 (by decide)).1]
    exact writeWords_word _ _ _ 4 i.val i.isLt (by decide)
  have a : out.mem.read64 (s.reg 8#5) = s.mem.read64 (s.reg 2#5 + 32#64) := by
    simpa [powerOutputStorage, wordOffset] using data ⟨0, by decide⟩
  have b : out.mem.read64 (s.reg 8#5 + 8) = s.mem.read64 (s.reg 2#5 + 32#64 + 8) := data ⟨1, by decide⟩
  have c : out.mem.read64 (s.reg 8#5 + 16) = s.mem.read64 (s.reg 2#5 + 32#64 + 16) := data ⟨2, by decide⟩
  have d : out.mem.read64 (s.reg 8#5 + 24) = s.mem.read64 (s.reg 2#5 + 32#64 + 24) := data ⟨3, by decide⟩
  change fieldAt out (s.reg 8#5) = _
  simp only [fieldAt, powerAccumulator, memoryWords, a, b, c, d]

theorem powerReturnWithStatus_serial (s : CPU) :
    execute powerReturnWithStatus s = execute powerReturnCode (powerStatusReady s) := by
  simp only [powerReturnWithStatus, powerStatusReady, execute, List.foldl_cons, List.foldl_nil]

theorem nativePowerReturn_memory (s : CPU) :
    (execute powerReturnWithStatus s).mem = s.mem := by
  have restore : (execute powerReturnCode (powerStatusReady s)).mem = (powerStatusReady s).mem :=
    caller_return_memory 64 (powerStatusReady s)
  exact (congrArg CPU.mem (powerReturnWithStatus_serial s)).trans (restore.trans (powerStatus_frame s).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem powerReturned_productChain (s : CPU) (inv : PowerReferenceInput (powerEntered s) (fieldAt s (s.reg 10#5)))
    (output : PowerOutputAccess (powerComputed s)) (dst : (powerComputed s).reg 8#5 = s.reg 12#5) :
    ProductChain (fieldAt s (s.reg 10#5)) 255 exponent (fieldAt (powerReturned s) (s.reg 12#5)) := by
  have chain := powerLoop_productChain (powerEntered s) _ inv
  have data := powerOutput_value (powerComputed s) output
  have memory : (powerReturned s).mem = (powerCopied s).mem :=
    nativePowerReturn_memory (powerCopied s)
  have same : fieldAt (powerReturned s) (s.reg 12#5) = fieldAt (powerCopied s) (s.reg 12#5) := by
    apply fieldAt_agrees (powerCopied s) (powerReturned s)
    intro j
    exact congrArg (fun m : Arm64.Memory => m.cells (s.reg 12#5 + BitVec.ofNat 64 j.val)) memory
  have copied : fieldAt (powerCopied s) ((powerComputed s).reg 8#5) =
      powerAccumulator (powerComputed s) := data
  have eq := same.trans ((congrArg (fieldAt (powerCopied s)) dst.symm).trans copied)
  have actual : ProductChain (fieldAt s (s.reg 10#5)) 255 exponent
      (powerAccumulator (powerComputed s)) := chain
  exact Eq.mpr (congrArg (ProductChain (fieldAt s (s.reg 10#5)) 255 exponent) eq) actual

end Crypto.Ed25519.PublicKey.RISCV64
