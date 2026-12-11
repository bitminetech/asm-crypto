import Proofs.Ed25519PointDouble.RISCV64FieldCalls

namespace Crypto.Ed25519.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.X25519.Add (fieldRegion Words)
open Crypto.Poly1305.RISCV64 (Replay execute)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.X25519.Add.RISCV64 (memoryWords writeWords)

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

theorem replayExecute {image base s out code events} (path : Replay image base s code events out) :
    out = execute code s := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => exact ih

private theorem fieldWords (s : CPU) (p : Addr) (w : Words) :
    writeWords s p w =
      Crypto.HMACSHA256.ARM64.writeWords s.mem p (Crypto.X25519.Mul.RISCV64.nthWord w) 4 := by
  simp [writeWords, Crypto.HMACSHA256.ARM64.writeWords, Crypto.X25519.Mul.RISCV64.nthWord]

private theorem addWords (s : CPU) (p : Addr) (w : Words) :
    Crypto.Ed25519.Add.RISCV64.writeWords s p w =
      Crypto.HMACSHA256.ARM64.writeWords s.mem p (Crypto.X25519.Mul.RISCV64.nthWord w) 4 := by
  simp [Crypto.Ed25519.Add.RISCV64.writeWords, Crypto.HMACSHA256.ARM64.writeWords,
    Crypto.X25519.Mul.RISCV64.nthWord]

theorem multiplyFrame {base : Addr} (c : Crypto.Ed25519.FeMul.RISCV64.Standard.Invocation base)
    {out : CPU} {events} (run : Replay Crypto.Ed25519.FeMul.RISCV64.instructions base c.cpu
      Crypto.Ed25519.FeMul.RISCV64.program events out) (p : Addr)
    (noResult : ¬(fieldRegion (Crypto.Ed25519.FeMul.RISCV64.resultAddr c.cpu)).Contains p)
    (noScratch : ¬(Crypto.Ed25519.FeMul.RISCV64.scratchRegion c.cpu).Contains p) :
    out.mem.cells p = c.cpu.mem.cells p := by
  open Crypto.Ed25519.FeMul.RISCV64 Crypto.X25519.Mul.RISCV64 in
  have memory := (serial_result c.cpu).1
  rw [replayExecute run, memory, Crypto.X25519.Mul.RISCV64.stackImage]
  obtain ⟨pMem,pSP,_,_,_,_⟩ := Crypto.Ed25519.FeMul.RISCV64.permutation_facts c.cpu
  change (execute Crypto.Ed25519.FeMul.RISCV64.argumentPermutation c.cpu).reg 2 = _ at pSP
  simp only [Crypto.X25519.Mul.RISCV64.stackBase, pSP, pMem]
  exact (writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.resultExtent _ noResult)).trans
    (writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.scratchExtent _ noScratch))

theorem addFrame {base : Addr} (c : Crypto.Ed25519.Add.RISCV64.Standard.Invocation base)
    {out : CPU} {events} (run : Replay Crypto.Ed25519.Add.RISCV64.instructions base c.cpu
      Crypto.Ed25519.Add.RISCV64.program events out) (p : Addr)
    (noResult : ¬(fieldRegion (Crypto.Ed25519.Add.RISCV64.Standard.resultAddr c.cpu)).Contains p) :
    out.mem.cells p = c.cpu.mem.cells p := by
  rw [replayExecute run, (Crypto.Ed25519.Add.RISCV64.serial c.cpu).1, addWords]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.resultExtent _ noResult)

theorem subFrame {base : Addr} (c : Crypto.Ed25519.Sub.RISCV64.Standard.Invocation base)
    {out : CPU} {events} (run : Replay Crypto.Ed25519.Sub.RISCV64.instructions base c.cpu
      Crypto.Ed25519.Sub.RISCV64.program events out) (p : Addr)
    (noResult : ¬(fieldRegion (Crypto.Ed25519.Sub.RISCV64.Standard.resultAddr c.cpu)).Contains p) :
    out.mem.cells p = c.cpu.mem.cells p := by
  rw [replayExecute run, (Crypto.Ed25519.Sub.RISCV64.serial c.cpu).1, fieldWords]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.resultExtent _ noResult)

end Crypto.Ed25519.PointDouble.RISCV64
