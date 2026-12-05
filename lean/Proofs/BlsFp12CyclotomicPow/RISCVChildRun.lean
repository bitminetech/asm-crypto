import Proofs.BlsFp12CyclotomicPow.RISCVSquare
import Proofs.BlsFp12CyclotomicPow.RISCVMul
import Proofs.BlsFp12CyclotomicPow.RISCVContext

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp12Mul (whole element values fromFp12 toFp12)
open Crypto.BlsFp12CyclotomicPow.ARM64 (square_entry square_values)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_mem view_read_coefficients)
open Crypto.BlsFp12Conjugate (slice_inside slices_disjoint)
open EthLib.Cryptography.Bls (Fp12)

theorem view_element (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    element (restrictMem scope m) p = element m p := by
  unfold element
  rw [BlsFp12Mul.RISCV64.view_fp6, BlsFp12Mul.RISCV64.view_fp6]

theorem view_values (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    values (restrictMem scope m) p = values m p := by
  unfold values
  rw [BlsFp12Mul.RISCV64.view_fp6, BlsFp12Mul.RISCV64.view_fp6]

structure ChildResult (start entry out : CPU) (v : Fp12) : Prop where
  returns : out.pc = entry.reg 1#5
  sp : out.reg 2#5 = (savedArea start).base
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = entry.reg (frameSlot i.val).register
  value : values out.mem (resultRegion start).base = fromFp12 v
  outside : ∀ p, ¬(stack start).Contains p → ¬(resultRegion start).Contains p →
    out.mem.cells p = entry.mem.cells p
  saveMemory : ∀ p, (savedArea start).Contains p → out.mem.cells p = entry.mem.cells p

structure SquareTrace (state : CPU) (events : List (List Access)) : Prop where
  trace : ∃ (base : Addr) (invoke : BlsFp12CyclotomicSquare.RISCV64.Invocation base),
    invoke.cpu = view (BlsFp12CyclotomicSquare.RISCV64.parameters state) state ∧ BlsFp12CyclotomicSquare.RISCV64.Transcript invoke.cpu events

theorem SquareTrace.public {a b : CPU} {e f : List (List Access)} (one : SquareTrace a e)
    (two : SquareTrace b f) (same : BlsFp12CyclotomicSquare.RISCV64.SamePublic a b) : e = f := by
  obtain ⟨_, invA, ha, traceA⟩ := one.trace
  obtain ⟨_, invB, hb, traceB⟩ := two.trace
  exact BlsFp12CyclotomicSquare.RISCV64.public_trace invA invB
    (by rw [ha, hb]; exact ⟨same.pc, same.stack, same.result, same.left, same.link⟩) traceA traceB

structure MultiplyTrace (state : CPU) (events : List (List Access)) : Prop where
  trace : ∃ (base : Addr) (invoke : BlsFp12Mul.RISCV64.Invocation base),
    invoke.cpu = view (BlsFp12Mul.RISCV64.parameters state) state ∧ BlsFp12Mul.RISCV64.Transcript invoke.cpu events

theorem MultiplyTrace.public {a b : CPU} {e f : List (List Access)} (one : MultiplyTrace a e)
    (two : MultiplyTrace b f) (same : BlsFp12Mul.RISCV64.SamePublic a b) : e = f := by
  obtain ⟨_, invA, ha, traceA⟩ := one.trace
  obtain ⟨_, invB, hb, traceB⟩ := two.trace
  exact BlsFp12Mul.RISCV64.public_trace invA invB
    (by rw [ha, hb]; exact ⟨same.pc, same.stack, same.result, same.left, same.right, same.link⟩) traceA traceB

theorem square_child_run {base : Addr} (c : Invocation base) (s : CPU) (a : Fp12)
    (code : Placed c.cpu s) (pc : s.pc = (squareAnchor c.cpu).pc) (ctx : ChildContext c.cpu s)
    (val : toFp12 (element s.mem (resultRegion c.cpu).base) = a)
    (member : BlsFp12CyclotomicSquare.InSubgroup a) :
    ∃ out ev, Path c.cpu s ev out ∧ ChildResult c.cpu s out a.cyclotomicSquare ∧ SquareTrace s ev := by
  let sc := BlsFp12CyclotomicSquare.RISCV64.parameters s
  let inv := square_invocation c code pc ctx
  let small := view sc s
  have entry : BlsFp12CyclotomicSquare.ARM64.entryValue (BlsFp12CyclotomicSquare.RISCV64.layout small) small.mem = a := by
    rw [square_entry]
    change toFp12 (element (restrictMem sc s.mem) (s.reg 11#5)) = _
    rw [ctx.left, view_element, val]
  obtain ⟨limited, ev, run, result, transcript⟩ := BlsFp12CyclotomicSquare.RISCV64.serial inv (entry.symm ▸ member)
  obtain ⟨out, whole, eq, frame⟩ := BlsFp12CyclotomicSquare.RISCV64.restore_path run s (show inv.cpu = view sc s from rfl)
  have mapped : BlsFp12CyclotomicSquare.RISCV64.Placed inv.cpu s := by
    refine ⟨?_, ?_, ?_⟩ <;> intro i <;> rw [show i.addr inv.cpu = (Image.square i).address c.cpu from square_image _ s pc i]
    · exact code.image (.square i)
    · exact code.execute (.square i)
    · exact code.even (.square i)
  have all : Path c.cpu s ev out := by simpa using Path.square (show inv.cpu.pc = _ from pc) mapped whole (.nil out)
  have output : values limited.mem (resultRegion c.cpu).base = fromFp12 a.cyclotomicSquare := by
    let l := BlsFp12CyclotomicSquare.RISCV64.layout small
    have effect := square_values l limited.mem (BlsFp12CyclotomicSquare.reference
      (BlsFp12CyclotomicSquare.ARM64.entryValue l small.mem)) result.value
    change values limited.mem (s.reg 10#5) = _ at effect
    rw [ctx.dst, entry] at effect
    change values limited.mem (resultRegion c.cpu).base = fromFp12 (a * a) at effect
    rwa [← BlsFp12CyclotomicSquare.ethlib_cyclotomic_square_correct a member] at effect
  rw [eq, view_mem, view_values] at output
  have resultEq : (BlsFp12CyclotomicSquare.RISCV64.layout s).resultRegion = resultRegion c.cpu :=
    congrArg (fun p => Region.mk p 576) ctx.dst
  have stackEq := squareStack_slice ctx.sp
  have returnPC := result.returns
  have returnSP := result.sp
  have saved := result.saved
  rw [eq] at returnPC returnSP saved
  refine ⟨out, ev, all, ⟨returnPC, returnSP.trans ctx.sp, saved, output, ?_, ?_⟩, ⟨_, inv, rfl, transcript⟩⟩
  · intro p awayStack awayResult
    apply frame
    intro touched
    rcases touched with hit | hit
    · exact awayResult (resultEq ▸ hit)
    · rw [stackEq] at hit
      exact awayStack (slice_inside _ 1264 1264 c.stackValid (by change 1264 + 1264 ≤ 2640; decide) (by decide) p hit)
  · intro p saved
    apply frame
    intro touched
    rcases touched with hit | hit
    · exact c.stackResult p ⟨savedArea_inside c p saved, resultEq ▸ hit⟩
    · rw [stackEq] at hit
      exact slices_disjoint _ 1264 1264 2528 112 c.stackValid (by decide)
        (by change 2528 + 112 ≤ 2640; decide) (by decide) (by decide) p ⟨hit, saved⟩

theorem multiply_child_run {base : Addr} (c : Invocation base) (s : CPU) (a b : Fp12)
    (code : Placed c.cpu s) (pc : s.pc = (multiplyAnchor c.cpu).pc) (ctx : ChildContext c.cpu s)
    (right : s.reg 12#5 = (baseRegion c.cpu).base)
    (canonicalRight : BlsFp12Mul.isCanonical s.mem (baseRegion c.cpu).base)
    (leftVal : toFp12 (element s.mem (resultRegion c.cpu).base) = a)
    (rightVal : toFp12 (element s.mem (baseRegion c.cpu).base) = b) :
    ∃ out ev, Path c.cpu s ev out ∧ ChildResult c.cpu s out (a * b) ∧ MultiplyTrace s ev := by
  let sc := BlsFp12Mul.RISCV64.parameters s
  let inv := multiply_invocation c code pc ctx right canonicalRight
  obtain ⟨limited, ev, run, result, transcript⟩ := BlsFp12Mul.RISCV64.serial inv
  obtain ⟨out, whole, eq, frame⟩ := BlsFp12Mul.RISCV64.restore_path run s (show inv.cpu = view sc s from rfl)
  have mapped : BlsFp12Mul.RISCV64.Placed inv.cpu s := by
    refine ⟨?_, ?_, ?_⟩ <;> intro i <;> rw [show i.addr inv.cpu = (Image.multiply i).address c.cpu from multiply_image _ s pc i]
    · exact code.image (.multiply i)
    · exact code.execute (.multiply i)
    · exact code.even (.multiply i)
  have all : Path c.cpu s ev out := by simpa using Path.multiply (show inv.cpu.pc = _ from pc) mapped whole (.nil out)
  have output := result.value
  change values limited.mem (s.reg 10#5) =
    fromFp12 (toFp12 (element (restrictMem sc s.mem) (s.reg 11#5)) *
      toFp12 (element (restrictMem sc s.mem) (s.reg 12#5))) at output
  rw [ctx.dst, ctx.left, right, view_element, view_element, leftVal, rightVal, eq, view_mem, view_values] at output
  have resultEq : BlsFp12Mul.whole (BlsFp12Mul.RISCV64.layout s).result = resultRegion c.cpu :=
    congrArg (fun p => Region.mk p 576) ctx.dst
  have stackEq := multiplyStack_slice ctx.sp
  have returnPC := result.returns
  have returnSP := result.sp
  have saved := result.saved
  rw [eq] at returnPC returnSP saved
  refine ⟨out, ev, all, ⟨returnPC, returnSP.trans ctx.sp, saved, output, ?_, ?_⟩, ⟨_, inv, rfl, transcript⟩⟩
  · intro p awayStack awayResult
    apply frame
    intro touched
    rcases touched with hit | hit
    · exact awayResult (resultEq ▸ hit)
    · rw [stackEq] at hit
      exact awayStack (slice_inside _ 0 2528 c.stackValid (by change 0 + 2528 ≤ 2640; decide) (by decide) p hit)
  · intro p saved
    apply frame
    intro touched
    rcases touched with hit | hit
    · exact c.stackResult p ⟨savedArea_inside c p saved, resultEq ▸ hit⟩
    · rw [stackEq] at hit
      exact slices_disjoint _ 0 2528 2528 112 c.stackValid (by decide)
        (by change 2528 + 112 ≤ 2640; decide) (by decide) (by decide) p ⟨hit, saved⟩

end Crypto.BlsFp12CyclotomicPow.RISCV64
