import Proofs.Ed25519ScalarReduce.X86FinalBorrow
import Proofs.P256ModPow.X86Memory

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement write_one_outside written_limbs)
open Crypto.Kzg.FrMul.X86_64 (outputWord)
open Crypto.Ed25519.ScalarReduce.ARM64 (order_words)
open Crypto.X86_64 (byteView byteView_write64)

def standardOne : Words := ⟨1, 0, 0, 0⟩

private theorem literal_contents (s : Cpu) :
    readLimbs (oneMemory s) (s.regs.get .rsp + 32#64) = standardOne := by
  let p := s.regs.get .rsp
  apply written_limbs (m := s.mem)
  have off8 : p + 32#64 + 8#64 = p + 40#64 := by bv_omega
  have off16 : p + 32#64 + 16#64 = p + 48#64 := by bv_omega
  have off24 : p + 32#64 + 24#64 = p + 56#64 := by bv_omega
  simp only [oneMemory, byteView_write64, writeWords, outputWord, standardOne, Nat.reduceSub,
    Nat.reduceMul, BitVec.add_zero]
  change _ = ((((byteView s.mem).write64 (p + 32#64) 1).write64 (p + 32#64 + 8#64) 0)
    |>.write64 (p + 32#64 + 16#64) 0).write64 (p + 32#64 + 24#64) 0
  rw [off8, off16, off24]

attribute [local irreducible] beforeFinal afterSum

theorem Invocation.final_right_words {base : Val} (call : Invocation base)
    (args : FinalArguments base call.cpu)
    (stack : (afterSum base call.cpu).regs.get .rsp = (snapshotRegion call.cpu).base) :
    readLimbs (finalEntry base call.cpu).mem (ScalarMul.X86_64.rightRegion (finalEntry base call.cpu)).base =
      standardOne := by
  let s := finalEntry base call.cpu
  let pre := beforeFinal base call.cpu
  let right := ScalarMul.X86_64.rightRegion s
  let link := ScalarMul.X86_64.linkRegion s
  have geom : FinalGeometry base call.cpu s := call.final_geometry args
  have rightLayout : right = regionSlice (scratchRegion call.cpu) 88 32 := geom.right
  have linkLayout : link = regionSlice (scratchRegion call.cpu) 48 8 := geom.link
  have fits : right.Valid := by
    rw [rightLayout]
    exact regionSlice_valid _ _ _ call.scratch.extent (by change _ ≤ 240; decide)
  have linkValid : link.Valid := by
    rw [linkLayout]
    exact regionSlice_valid _ _ _ call.scratch.extent (by change _ ≤ 240; decide)
  have separated : link.Disjoint right := by
    rw [linkLayout, rightLayout]
    exact regionSlices_disjoint _ 48 8 88 32 call.scratch.extent (by decide) (by change _ ≤ 240; decide)
  have slot : link.base = pre.regs.get .rsp - 8#64 :=
    (Site.standardProduct.call_state base pre).1
  have addr : right.base = (afterSum base call.cpu).regs.get .rsp + 32#64 := by
    change (Site.standardProduct.called base pre).regs.get .rsi =
      (afterSum base call.cpu).regs.get .rsp + 32#64
    have keep : (Site.standardProduct.called base pre).regs.get .rsi = pre.regs.get .rsi :=
      (Site.standardProduct.call_state base pre).2.1 .rsi (by decide)
    exact keep.trans (args.right.trans (congrArg (fun p : Val => p + 32#64) stack.symm))
  calc
    readLimbs s.mem right.base = readLimbs pre.mem right.base := by
      apply read_limbs_of_agreement _ _ right fits
      · rw [rightLayout]
        change 32 ≤ 32
        decide
      · intro p hit
        have push : s.mem = pre.mem.writeSize .q link.base (pre.rip + 5#64) := by
          rw [slot]
          exact (Site.standardProduct.call_state base pre).2.2.1
        rw [push]
        exact write_one_outside pre.mem link linkValid (by rw [linkLayout]; change 8 ≤ 8; decide) _ p
          (fun h => separated p ⟨h, hit⟩)
    _ = standardOne := by
      rw [args.memory, addr]
      exact literal_contents _

theorem Invocation.final_right_bound {base : Val} (call : Invocation base)
    (args : FinalArguments base call.cpu)
    (stack : (afterSum base call.cpu).regs.get .rsp = (snapshotRegion call.cpu).base)
    {events} (path : LinkedRun base call.authority call.cpu events (finalEntry base call.cpu)) :
    (readLimbs (finalEntry base call.cpu).mem (ScalarMul.X86_64.rightRegion (finalEntry base call.cpu)).base).value <
      (readLimbs (finalEntry base call.cpu).mem (poolRegion base).base).value := by
  rw [call.final_right_words args stack, call.modulus_limbs_after path, order_words]
  decide +kernel

end Crypto.Ed25519.ScalarReduce.X86_64
