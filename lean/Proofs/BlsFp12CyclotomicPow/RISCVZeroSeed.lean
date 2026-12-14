import Proofs.BlsFp12CyclotomicPow.RISCVSeedReplay
import Proofs.BlsFp12CyclotomicPow.RISCVRunning

set_option autoImplicit false
set_option maxRecDepth 18000
set_option exponentiation.threshold 384

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction reg_put reg_advance)
open Crypto.Baseline
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_outside slice_valid slice_inside)
open Crypto.BlsFp12Mul (values fromFp12)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne initialized_value)
open Crypto.BlsFp6Mul.RISCV64 (shifted_write)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

theorem zeroArgs_effect (s : CPU) :
    let out := execute zeroArgs s
    out.reg 29#5 = s.pc + 0x530c#64 ∧ out.reg 30#5 = s.reg 9#5 ∧ out.reg 7 = BitVec.ofNat 64 6 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      out.mem = s.mem ∧ out.pc = s.pc + 16#64 := by
  simp (config := {decide := true}) [zeroArgs, execute, scalar_step, Instruction.step, reg_put,
    reg_advance, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

theorem zeroTail_effect (s : CPU) :
    let out := execute zeroTailArgs s
    out.reg 30#5 = s.reg 9#5 + 48#64 ∧ out.reg 7 = BitVec.ofNat 64 66 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.mem = s.mem ∧ out.pc = s.pc + 8#64 := by
  simp (config := {decide := true}) [zeroTailArgs, execute, scalar_step, Instruction.step, reg_put,
    reg_advance, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

theorem zero_checks : checkFragment 0x24 zeroArgs = true ∧ checkFragment 0x46 zeroTailArgs = true := by
  decide +kernel

structure ZeroResult (start out : CPU) : Prop where
  context : Context start out
  stack : out.reg 2#5 = (scratch start).base
  pc : out.pc = start.pc + 0x5a#64
  value : values out.mem (resultRegion start).base = fromFp12 (1 : EthLib.Cryptography.Bls.Fp12)

def zeroSeedObservations (s : CPU) : List (List Crypto.RISCV64.Access) :=
  let first := execute zeroArgs s
  let second := loop copyCycle 6 first
  let third := execute zeroTailArgs second
  observations zeroArgs s ++ (loopObservations copyCycle 6 first ++
    (observations zeroTailArgs second ++ loopObservations zeroCycle 66 third))

theorem zero_seed {base : Addr} (c : Invocation base) (s : CPU) (ready : Running c.cpu s)
    (pc : s.pc = c.cpu.pc + 0x24#64) :
    ∃ out, Path c.cpu s (zeroSeedObservations s) out ∧ ZeroResult c.cpu out := by
  let first := execute zeroArgs s
  have ef := zeroArgs_effect s
  have rom : first.reg 29#5 = (constantRegion c.cpu .one).base := by
    rw [ef.1, pc]
    change c.cpu.pc + 0x24#64 + 0x530c#64 = _
    rw [BitVec.add_assoc]
    rfl
  have dstAddr := ef.2.1.trans ready.pointers.dst
  have atCopy : first.pc = c.cpu.pc + BitVec.ofNat 64 (copySet true) := by
    rw [ef.2.2.2.2.2.2, pc, BitVec.add_assoc]
    rfl
  have firstRun := fragment_observations zero_checks.1 pc (ready.context.placed c)
    ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
  have cb : Context c.cpu first := ready.context.of_mem_eq ef.2.2.2.2.2.1
  let destination := BlsFp12Conjugate.slice (resultRegion c.cpu) 0 48
  have src : copiedRegion (first.reg 29) 6 = constantRegion c.cpu .one := by
    change (⟨first.reg 29#5, 48⟩ : Region) = _
    rw [rom]
    rfl
  have dst : copiedRegion (first.reg 30) 6 = destination := by
    change (⟨first.reg 30#5, 48⟩ : Region) = ⟨(resultRegion c.cpu).base + 0#64, 48⟩
    rw [dstAddr, BitVec.add_zero]
  have firstFits : destination.Valid := slice_valid _ 0 48 c.resultValid
    (by change 0 + 48 ≤ 576; decide) (by decide)
  have dstInside (p : Addr) : destination.Contains p → (resultRegion c.cpu).Contains p :=
    slice_inside _ 0 48 c.resultValid (by change 0 + 48 ≤ 576; decide) (by decide) p
  have apart : (copiedRegion (first.reg 30) 6).Disjoint (copiedRegion (first.reg 29) 6) := by
    rw [src, dst]
    exact fun p h => c.resultConstants .one p ⟨dstInside p h.1, h.2⟩
  have rd : ReadWindow (copiedRegion (first.reg 29) 6) first.mem :=
    src.symm ▸ fun off al fit => cb.grants _ (c.readConstants .one off al fit)
  have wr : WriteWindow (copiedRegion (first.reg 30) 6) first.mem := by
    rw [dst]
    exact shifted_write (fun off align room => cb.grants _ (c.writeResult off align room)) 0 48
      (by decide) (by change 0 + 48 ≤ 576; decide)
  have copyRun := copy_replay _ (copy_checks true) (cb.placed c) atCopy 6 (by decide) ef.2.2.1
    (dst.symm ▸ firstFits) (src.symm ▸ c.constantsValid .one) apart rd wr 6 (by decide)
  obtain ⟨copied, copyPC⟩ := copy_prefix first 6 (by decide) (dst.symm ▸ firstFits)
    (src.symm ▸ c.constantsValid .one) apart ef.2.2.1 6 (by decide)
  let second := loop copyCycle 6 first
  have copyPath : Path c.cpu first (loopObservations copyCycle 6 first) second := by
    have placed := cb.placed c
    simpa using Path.wrapper placed.loaded (placed.execute .wrapper) copyRun (.nil _)
  have untouched (p : Addr) (away : ¬(resultRegion c.cpu).Contains p) : second.mem.cells p = first.mem.cells p := by
    rw [copied.memory]
    exact copied_outside _ _ _ _ (dst.symm ▸ firstFits) _ (fun h => away (dstInside p (dst ▸ h)))
  have c2 := cb.keep copyPath (fun p _ h => untouched p h)
    (fun p h => untouched p (fun w => c.stackResult p ⟨savedArea_inside c p h, w⟩))
  have entry : second.pc = c.cpu.pc + 0x46#64 := by
    change second.pc = _ at copyPC
    rw [copyPC, if_pos (by decide), atCopy, BitVec.add_assoc]
    rfl
  let third := execute zeroTailArgs second
  have next := zeroTail_effect second
  have thirdPC : third.pc = c.cpu.pc + 0x4e#64 := by
    rw [next.2.2.2.2, entry, BitVec.add_assoc]
    rfl
  have tailArgs := fragment_observations zero_checks.2 entry (c2.placed c) ⟨rfl, rfl, trivial⟩
  have c3 : Context c.cpu third := c2.of_mem_eq next.2.2.2.1
  have thirdDst : third.reg 30#5 = (resultRegion c.cpu).base + 48#64 := by
    rw [next.1, copy_loop_reg _ _ _ (by decide) (by decide) (by decide) (by decide), ef.2.2.2.2.1, ready.pointers.dst]
  let zeroRegion := BlsFp12Conjugate.slice (resultRegion c.cpu) 48 528
  have zeroValid : zeroRegion.Valid := slice_valid _ 48 528 c.resultValid
    (by change 48 + 528 ≤ 576; decide) (by decide)
  have zeroInside (p : Addr) : zeroRegion.Contains p → (resultRegion c.cpu).Contains p :=
    slice_inside _ 48 528 c.resultValid (by change 48 + 528 ≤ 576; decide) (by decide) p
  have zeros : copiedRegion (third.reg 30) 66 = zeroRegion := by
    change (⟨third.reg 30#5, 528⟩ : Region) = _
    rw [thirdDst]
    rfl
  have tailWrites : WriteWindow (copiedRegion (third.reg 30) 66) third.mem := by
    rw [zeros]
    exact shifted_write (fun off align room => c3.grants _ (c.writeResult off align room)) 48 528
      (by decide) (by change 48 + 528 ≤ 576; decide)
  have zeroRun := zero_replay (c3.placed c) thirdPC 66 (by decide) next.2.1 tailWrites 66 (by decide)
  obtain ⟨zeroed, finalPC⟩ := zero_prefix third 66 (by decide) next.2.1 66 (by decide)
  let out := loop zeroCycle 66 third
  have zeroPath : Path c.cpu third (loopObservations zeroCycle 66 third) out := by
    have placed := c3.placed c
    simpa using Path.wrapper placed.loaded (placed.execute .wrapper) zeroRun (.nil _)
  have stable (p : Addr) (away : ¬(resultRegion c.cpu).Contains p) : out.mem.cells p = third.mem.cells p := by
    rw [zeroed.memory]
    apply writeWords_outside
    exact caller_outside_delta _ (zeros.symm ▸ zeroValid) p (fun h => away (zeroInside p (zeros ▸ h)))
  have context := c3.keep zeroPath (fun p _ h => stable p h)
    (fun p h => stable p (fun w => c.stackResult p ⟨savedArea_inside c p h, w⟩))
  have seeded : out.mem = initializeOne s.mem (resultRegion c.cpu).base (constantRegion c.cpu .one).base := by
    rw [zeroed.memory, next.2.2.2.1, copied.memory]
    change Crypto.HMACSHA256.ARM64.writeWords (copyWords first.mem (first.reg 30#5) (first.reg 29#5) 6)
      (third.reg 30#5) (fun _ => 0#64) 66 = _
    rw [thirdDst, rom, dstAddr, ef.2.2.2.2.2.1]
    rfl
  have currentOne : Crypto.Kzg.FrMul.pack (BlsFp2Mul.ARM64.readWords s.mem (constantRegion c.cpu .one).base 6) =
      2^384 % BlsFpNeg.modulus := by
    rw [← c.identity, ← BlsFp6Mul.ARM64.packed_words]
    apply congrArg Crypto.Kzg.FrMul.pack
    exact BlsFp2Mul.ARM64.readWords_of_cells _ 6 (c.constantsValid .one) (ready.context.constant c .one)
  refine ⟨out, firstRun.append (copyPath.append (tailArgs.append zeroPath)), ⟨context, ?_, ?_, ?_⟩⟩
  · change (loop zeroCycle 66 third).reg 2#5 = _
    rw [zero_loop_reg _ _ _ (by decide) (by decide), next.2.2.1, copy_loop_reg _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact ef.2.2.2.1.trans ready.pointers.sp
  · change out.pc = _ at finalPC
    rw [finalPC, if_pos (by decide), thirdPC, BitVec.add_assoc]
    rfl
  · rw [seeded]
    exact initialized_value _ c.resultValid currentOne

end Crypto.BlsFp12CyclotomicPow.RISCV64
