import Proofs.SHA512Block.ARM64SeedDigest
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside writeWords_canRead
  writeWords_canWrite read64_eq_of_cells)
open Crypto.SHA512Block.RISCV64 (wordOffset)

def emitDigest (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runDecoded digestWordCode (emitDigest s n)

def serializedWord (s : Arm64.State) (i : Nat) :=
  Arm64.rev64 (s.mem.read64 (s.readReg64 .x19 + wordOffset i))

structure DigestOutputGrant (s : Arm64.State) : Prop where
  index : s.readReg64 .x10 = 0#64
  read : ∀ i : Fin 8, s.mem.canRead (s.readReg64 .x19 + wordOffset i.val) 8 = true
  write : ∀ i : Fin 8, s.mem.canWrite (s.readReg64 .x20 + wordOffset i.val) 8 = true
  separate : ∀ i : Fin 8, ∀ j : Fin 8,
    64 ≤ (s.readReg64 .x19 + wordOffset i.val + BitVec.ofNat 64 j.val - s.readReg64 .x20).toNat

structure DigestOutputView (s out : Arm64.State) (n : Nat) : Prop where
  memory : out.mem = writeWords s.mem (s.readReg64 .x20) (serializedWord s) n
  index : out.readReg64 .x10 = wordOffset n
  ctx : out.readReg64 .x19 = s.readReg64 .x19
  dst : out.readReg64 .x20 = s.readReg64 .x20
  stack : out.sp = s.sp
  status : out.status = s.status
  pc : out.pc = s.pc + (if n = 8 then 24#64 else 0#64)

private theorem hashWord_kept (s : Arm64.State) (ready : DigestOutputGrant s) (n : Nat) (fit : n < 8) :
    (writeWords s.mem (s.readReg64 .x20) (serializedWord s) n).read64 (s.readReg64 .x19 + wordOffset n) =
      s.mem.read64 (s.readReg64 .x19 + wordOffset n) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  exact (show 8 * n ≤ 64 by omega).trans (ready.separate ⟨n, fit⟩ j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem emitDigest_effect (s : Arm64.State) (ready : DigestOutputGrant s) (n : Nat) (bound : n ≤ 8) :
    DigestOutputView s (emitDigest s n) n := by
  induction n with
  | zero =>
    refine ⟨rfl, ready.index, rfl, rfl, rfl, rfl, ?_⟩
    simp [emitDigest]
  | succ n ih =>
    let mid := emitDigest s n
    let i : Fin 8 := ⟨n, by omega⟩
    have prev := ih (by omega)
    have src : digestInputAddr mid = s.readReg64 .x19 + wordOffset n := by
      rw [digestInputAddr, prev.ctx, prev.index]
    have dest : digestOutputAddr mid = s.readReg64 .x20 + wordOffset n := by
      rw [digestOutputAddr, prev.dst, prev.index]
    have localGrant : DigestWordGrant mid := by
      constructor
      · rw [src, prev.memory]
        exact writeWords_canRead _ _ _ _ _ _ (ready.read i)
      · rw [dest, prev.memory, writeWords_canWrite]
        exact ready.write i
    have step := digestWord_effect mid i prev.index localGrant
    change DigestOutputView s (runDecoded digestWordCode mid) (n + 1)
    refine ⟨?_, step.index, step.ctx.trans prev.ctx, step.target.trans prev.dst, step.stack.trans prev.stack,
      step.status.trans prev.status, ?_⟩
    · rw [step.memory, src, dest, prev.memory, hashWord_kept s ready n (by omega)]
      rfl
    · rw [step.pc, prev.pc, if_neg (by omega), BitVec.add_zero]
      by_cases endHere : n + 1 = 8
      · simp [i, endHere]
      · simp [i, endHere, show n + 1 < 8 by omega]

theorem emitDigest_words (s : Arm64.State) (ready : DigestOutputGrant s) (i : Fin 8) :
    (emitDigest s 8).mem.read64 (s.readReg64 .x20 + wordOffset i.val) = serializedWord s i.val := by
  rw [(emitDigest_effect s ready 8 (by decide)).memory, wordOffset]
  exact writeWords_word _ _ _ 8 i.val i.isLt (by decide)

end Crypto.SHA512Block.ARM64
