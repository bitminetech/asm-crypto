import Proofs.Ed25519ScalarReduce.X86SavedBody
import Proofs.Ed25519ScalarReduce.X86SumValues

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 3400000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Ed25519.ScalarReduce.ARM64 (order_words)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.P256.ModAdd (Words selectLimbs selectLimbs_value)
open Crypto.P256.ModAdd.X86_64 (writeLimbs wordAt)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement)
open Crypto.X86_64 (byteView_read64)

private theorem add_read_limbs (m : Mem) (p : Val) :
    Crypto.P256.ModAdd.X86_64.readLimbs m p = readLimbs m p := by
  simp only [Crypto.P256.ModAdd.X86_64.readLimbs, readLimbs, ← byteView_read64]

theorem Invocation.sum_bounds {base : Val} (call : Invocation base) {left right : Words}
    (values : SumWords base call.cpu left right) : SumBounds base call.cpu := by
  obtain ⟨_, path, _⟩ := call.sum_entry_path
  have modulus := call.modulus_limbs_after path
  refine ⟨?_, ?_⟩
  · simp only [add_read_limbs]
    change (readLimbs (sumEntry base call.cpu).mem ((snapshotRegion call.cpu).base + 64#64)).value <
      (readLimbs (sumEntry base call.cpu).mem (poolRegion base).base).value
    rw [modulus, order_words, values.leftStored]
    exact values.leftBound
  · simp only [add_read_limbs]
    change (readLimbs (sumEntry base call.cpu).mem ((snapshotRegion call.cpu).base + 96#64)).value <
      (readLimbs (sumEntry base call.cpu).mem (poolRegion base).base).value
    rw [modulus, order_words, values.rightStored]
    exact values.rightBound

private theorem sum_written {s out : Cpu} (effect : AdditionEffect s out) :
    readLimbs out.mem (s.regs.get .rdi) = (additionWords s).2 := by
  let p := s.regs.get .rdi
  let w := (additionWords s).2
  have lane (i : Fin 4) : out.mem.readSize .q (p + BitVec.ofNat 64 (8 * i.val)) = wordAt w i.val := by
    rw [byteView_read64, effect.memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have w0 := lane 0
  change out.mem.readSize .q (p + 0#64) = w.low at w0
  rw [BitVec.add_zero] at w0
  have w1 : out.mem.readSize .q (p + 8#64) = w.midLow := lane 1
  have w2 : out.mem.readSize .q (p + 16#64) = w.midHigh := lane 2
  have w3 : out.mem.readSize .q (p + 24#64) = w.high := lane 3
  change readLimbs out.mem p = w
  simp only [readLimbs, w0, w1, w2, w3]

attribute [local irreducible] afterSum afterUpper beforeSum beforeFinal afterFinal

theorem Invocation.sum_stored {base : Val} (call : Invocation base) {left right : Words}
    (values : SumWords base call.cpu left right) :
    (readLimbs (afterSum base call.cpu).mem (snapshotRegion call.cpu).base).value =
      (left.value + right.value) % order := by
  obtain ⟨_, path, args⟩ := call.sum_entry_path
  obtain ⟨_, sum⟩ := call.sum_run (call.sum_bounds values)
  let s := sumEntry base call.cpu
  let pre := beforeSum base call.cpu
  let modulus := readLimbs s.mem (poolRegion base).base
  have actualModulus : modulus.value = order := by
    unfold modulus
    rw [call.modulus_limbs_after path, order_words]
  have leftBound : left.value < modulus.value := actualModulus.symm ▸ values.leftBound
  have rightBound : right.value < modulus.value := actualModulus.symm ▸ values.rightBound
  have registers := (Site.sum.call_state base pre).2.1
  have slot : s.regs.get .rdi = (snapshotRegion call.cpu).base := (registers .rdi (by decide)).trans args.result
  have a : s.regs.get .rsi = (snapshotRegion call.cpu).base + 64#64 := (registers .rsi (by decide)).trans args.left
  have b : s.regs.get .rdx = (snapshotRegion call.cpu).base + 96#64 := (registers .rdx (by decide)).trans args.right
  have m : s.regs.get .rcx = (poolRegion base).base := (registers .rcx (by decide)).trans args.table
  have selected : (additionWords s).2 = selectLimbs left right modulus := by
    change selectLimbs (Crypto.P256.ModAdd.X86_64.readLimbs s.mem (s.regs.get .rsi))
      (Crypto.P256.ModAdd.X86_64.readLimbs s.mem (s.regs.get .rdx))
      (Crypto.P256.ModAdd.X86_64.readLimbs s.mem (s.regs.get .rcx)) = _
    simp only [add_read_limbs]
    rw [a, b, m, values.leftStored, values.rightStored]
  have stored := sum_written sum.output
  change readLimbs (afterSum base call.cpu).mem (s.regs.get .rdi) = (additionWords s).2 at stored
  rw [slot] at stored
  rw [stored, selected, selectLimbs_value _ _ _ leftBound rightBound, actualModulus]

private theorem Invocation.literal_keeps_left {base : Val} (call : Invocation base) {s : Cpu}
    (sp : s.regs.get .rsp = (snapshotRegion call.cpu).base) (p : Val)
    (hit : (regionSlice (scratchRegion call.cpu) 56 32).Contains p) :
    (oneMemory s).read p = s.mem.read p := by
  have clear (off : Nat) (lower : 32 ≤ off) (fits : 56 + off + 8 ≤ 240) :
      8 ≤ (p - (s.regs.get .rsp + BitVec.ofNat 64 off)).toNat := by
    let lane := regionSlice (scratchRegion call.cpu) (56 + off) 8
    have valid : lane.Valid := regionSlice_valid _ _ _ call.scratch.extent fits
    have addr : lane.base = s.regs.get .rsp + BitVec.ofNat 64 off := by
      rw [sp]
      change call.cpu.regs.get .rsp - 240#64 + BitVec.ofNat 64 (56 + off) =
        call.cpu.regs.get .rsp - 184#64 + BitVec.ofNat 64 off
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      bv_omega
    have apart : ¬ lane.Contains p := fun other =>
      regionSlices_disjoint _ 56 32 (56 + off) 8 call.scratch.extent (by omega) fits p ⟨hit, other⟩
    rw [← addr]
    exact caller_outside_delta lane valid p apart
  unfold oneMemory
  rw [store64_outside _ _ _ _ (clear 56 (by decide) (by decide)), store64_outside _ _ _ _ (clear 48 (by decide) (by decide)),
    store64_outside _ _ _ _ (clear 40 (by decide) (by decide)), store64_outside _ _ _ _ (clear 32 (by decide) (by decide))]

theorem Invocation.final_left {base : Val} (call : Invocation base) (bounds : SumBounds base call.cpu) :
    readLimbs (finalEntry base call.cpu).mem (ScalarMul.X86_64.leftRegion (finalEntry base call.cpu)).base =
      readLimbs (afterSum base call.cpu).mem (snapshotRegion call.cpu).base := by
  obtain ⟨_, sum⟩ := call.sum_run bounds
  let args := sum.final_arguments
  let lane := regionSlice (scratchRegion call.cpu) 56 32
  have geometry := call.final_geometry args
  have valid : lane.Valid := regionSlice_valid _ _ _ call.scratch.extent (by change 88 ≤ 240; decide)
  have same (p : Val) (hit : lane.Contains p) :
      (finalEntry base call.cpu).mem.read p = (afterSum base call.cpu).mem.read p := by
    have follows := call.slot_keeps_call .standardProduct _ args.stack 56 (by decide) (by decide) p hit
    rw [args.memory] at follows
    exact follows.trans (call.literal_keeps_left sum.stack p hit)
  have asWords := read_limbs_of_agreement _ _ lane valid (by change 32 ≤ 32; decide) same
  rw [geometry.left, asWords, snapshot_slice]
  rfl

theorem FinalRun.reduced {base : Val} {call : Invocation base} {events answer left right}
    (values : SumWords base call.cpu left right) (run : FinalRun call events answer) :
    answer.value =
      reduceLimbs (readLimbs call.cpu.mem (call.cpu.regs.get .rdi)).value
        (readLimbs call.cpu.mem (call.cpu.regs.get .rdi + 32#64)).value := by
  rw [run.standard, call.final_left (call.sum_bounds values), call.sum_stored values,
    values.leftReference, values.rightReference]
  rfl

end Crypto.Ed25519.ScalarReduce.X86_64
