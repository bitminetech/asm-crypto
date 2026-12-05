import Proofs.BlsFp12CyclotomicPow.X86Square
import Proofs.BlsFp12CyclotomicPow.X86Multiply
import Proofs.BlsFp12CyclotomicPow.ARMValues

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.BlsFp12Conjugate (slices_disjoint)
open Crypto.BlsFp12Mul (values element fromFp12 toFp12)
open Crypto.BlsFp6Mul.X86_64 (restriction_subset)
open Crypto.BlsFp12CyclotomicPow.ARM64 (square_entry square_values)
open EthLib.Cryptography.Bls (Fp12)

structure ChildResult (start entry out : Cpu) (v : Fp12) : Prop where
  returns : out.rip = entry.mem.readSize .q (callLink start).base
  sp : out.regs.get .rsp = start.regs.get .rsp - 56#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = entry.regs.get (savedReg i)
  value : values (byteView out.mem) (resultRegion start).base = fromFp12 v
  outside : ∀ p, ¬(stack start).Contains p → ¬(resultRegion start).Contains p →
    out.mem.read p = entry.mem.read p
  saveMemory : ∀ p, (savedArea start).Contains p → out.mem.read p = entry.mem.read p

structure SquareTrace (state out : Cpu) (events : List Event) : Prop where
  trace : ∃ (base : Val) (invoke : BlsFp12CyclotomicSquare.X86_64.Invocation base),
    invoke.cpu = state ∧ BlsFp12CyclotomicSquare.X86_64.Transcript invoke.cpu out invoke.authority events

structure MultiplyTrace (state out : Cpu) (events : List Event) : Prop where
  trace : ∃ (base : Val) (invoke : BlsFp12Mul.X86_64.Invocation base),
    invoke.cpu = state ∧ BlsFp12Mul.X86_64.Transcript invoke.cpu out invoke.authority events

theorem SquareTrace.public {a b x y : Cpu} {e f : List Event} (one : SquareTrace a x e)
    (two : SquareTrace b y f) (same : BlsFp12CyclotomicSquare.X86_64.SamePublic a b) : e = f := by
  obtain ⟨_, invA, ha, traceA⟩ := one.trace
  obtain ⟨_, invB, hb, traceB⟩ := two.trace
  exact BlsFp12CyclotomicSquare.X86_64.public_trace invA invB (ha.symm ▸ hb.symm ▸ same) traceA traceB

theorem MultiplyTrace.public {a b x y : Cpu} {e f : List Event} (one : MultiplyTrace a x e)
    (two : MultiplyTrace b y f) (same : BlsFp12Mul.X86_64.SamePublic a b) : e = f := by
  obtain ⟨_, invA, ha, traceA⟩ := one.trace
  obtain ⟨_, invB, hb, traceB⟩ := two.trace
  exact BlsFp12Mul.X86_64.public_trace invA invB (ha.symm ▸ hb.symm ▸ same) traceA traceB

private theorem child_ends (initial inner out : Cpu) (f : ChildContext initial inner)
    (stack : out.regs.get .rsp = inner.regs.get .rsp + 8#64) :
    out.regs.get .rsp = initial.regs.get .rsp - 56#64 := by
  rw [stack, f.sp, call_link_addr]
  bv_omega

theorem square_run {base : Val} (c : Invocation base) (child : Cpu) (a : Fp12)
    (atEntry : child.rip = (squareAnchor c.cpu).rip) (f : ChildContext c.cpu child)
    (placed : Placed c.cpu child c.authority) (value : toFp12 (element (byteView child.mem) (resultRegion c.cpu).base) = a)
    (subgroup : BlsFp12CyclotomicSquare.InSubgroup a) :
    ∃ out events, Path c.cpu c.authority child events out ∧ ChildResult c.cpu child out a.cyclotomicSquare ∧ SquareTrace child out events := by
  let inv := square_invocation c child atEntry f placed
  have source : (BlsFp12CyclotomicSquare.X86_64.layout child).input = (resultRegion c.cpu).base := f.left
  have target : (BlsFp12CyclotomicSquare.X86_64.layout child).result = (resultRegion c.cpu).base := f.result
  have entry : BlsFp12CyclotomicSquare.ARM64.entryValue
      (BlsFp12CyclotomicSquare.X86_64.layout child) (byteView child.mem) = a := by
    rw [square_entry, source, value]
  obtain ⟨out, events, run, result, transcript⟩ := BlsFp12CyclotomicSquare.X86_64.serial inv (entry.symm ▸ subgroup)
  have lifted : Path c.cpu c.authority child events out := by
    have path := Path.square atEntry (restriction_subset c.authority
      (BlsFp12CyclotomicSquare.X86_64.parameters child)) run (.nil out)
    simpa only [List.append_nil] using path
  have valuesEq := square_values (BlsFp12CyclotomicSquare.X86_64.layout child) (byteView out.mem)
    (BlsFp12CyclotomicSquare.reference (BlsFp12CyclotomicSquare.ARM64.entryValue
      (BlsFp12CyclotomicSquare.X86_64.layout child) (byteView child.mem))) result.value
  rw [target, entry] at valuesEq
  change values (byteView out.mem) (resultRegion c.cpu).base = fromFp12 (a * a) at valuesEq
  rw [← BlsFp12CyclotomicSquare.ethlib_cyclotomic_square_correct a subgroup] at valuesEq
  have returns : out.rip = child.mem.readSize .q (callLink c.cpu).base := by
    have h := result.returns
    change out.rip = child.mem.readSize .q (child.regs.get .rsp) at h
    rwa [f.sp] at h
  have outRegion : (BlsFp12CyclotomicSquare.X86_64.layout child).resultRegion = resultRegion c.cpu :=
    congrArg (fun p => Region.mk p 576) target
  refine ⟨out, events, lifted, ⟨returns, child_ends c.cpu child out f result.sp, result.live,
    result.saved, valuesEq, ?_, ?_⟩, ⟨⟨_, inv, rfl, transcript⟩⟩⟩
  · intro p awayStack awayResult
    exact result.frame p (fun h => awayStack (sqStackInside c f p h)) (fun h => awayResult (outRegion ▸ h))
  · intro p saved
    apply result.frame p
    · change ¬(BlsFp12CyclotomicSquare.X86_64.stack child).Contains p
      rw [square_stack_slice f.sp]
      exact fun h => slices_disjoint _ 1216 1144 2376 48 c.stackValid
        (by decide) (by change 2376 + 48 ≤ 2424; decide) (by decide) (by decide) p ⟨h, saved⟩
    · change ¬(Region.mk (child.regs.get .rdi) 576).Contains p
      have eq : (Region.mk (child.regs.get .rdi) 576) = resultRegion c.cpu := congrArg (fun p => Region.mk p 576) f.result
      rw [eq]
      exact fun h => c.stackResult p ⟨slice_saved c p saved, h⟩
where
  slice_saved {base : Val} (c : Invocation base) (p : Val) :
      (savedArea c.cpu).Contains p → (stack c.cpu).Contains p :=
    BlsFp12Conjugate.slice_inside _ 2376 48 c.stackValid (by change 2376 + 48 ≤ 2424; decide) (by decide) p

theorem multiply_run {base : Val} (c : Invocation base) (child : Cpu) (a b : Fp12)
    (atEntry : child.rip = (multiplyAnchor c.cpu).rip) (f : ChildContext c.cpu child)
    (rhs : child.regs.get .rdx = (baseRegion c.cpu).base)
    (rhsGood : BlsFp12Mul.isCanonical (byteView child.mem) (baseRegion c.cpu).base)
    (placed : Placed c.cpu child c.authority)
    (left : toFp12 (element (byteView child.mem) (resultRegion c.cpu).base) = a)
    (right : toFp12 (element (byteView child.mem) (baseRegion c.cpu).base) = b) :
    ∃ out events, Path c.cpu c.authority child events out ∧ ChildResult c.cpu child out (a * b) ∧ MultiplyTrace child out events := by
  let inv := multiply_invocation c child atEntry f rhs rhsGood placed
  obtain ⟨out, events, run, result, transcript⟩ := BlsFp12Mul.X86_64.serial inv
  have lifted : Path c.cpu c.authority child events out := by
    have path := Path.multiply atEntry (restriction_subset c.authority
      (BlsFp12Mul.X86_64.parameters child)) run (.nil out)
    simpa only [List.append_nil] using path
  have valuesEq := result.value
  change values (byteView out.mem) (child.regs.get .rdi) =
    fromFp12 (toFp12 (element (byteView child.mem) (child.regs.get .rsi)) *
      toFp12 (element (byteView child.mem) (child.regs.get .rdx))) at valuesEq
  rw [f.result, f.left, rhs, left, right] at valuesEq
  have returns : out.rip = child.mem.readSize .q (callLink c.cpu).base := by
    have h := result.returns
    change out.rip = child.mem.readSize .q (child.regs.get .rsp) at h
    rwa [f.sp] at h
  have outRegion : BlsFp12Mul.whole (BlsFp12Mul.X86_64.layout child).result = resultRegion c.cpu :=
    congrArg (fun p => Region.mk p 576) f.result
  refine ⟨out, events, lifted, ⟨returns, child_ends c.cpu child out f result.sp, result.live,
    result.saved, valuesEq, ?_, ?_⟩, ⟨⟨_, inv, rfl, transcript⟩⟩⟩
  · intro p awayStack awayResult
    exact result.frame p (fun h => awayStack (mulStackInside c f p h)) (fun h => awayResult (outRegion ▸ h))
  · intro p saved
    apply result.frame p
    · change ¬(BlsFp12Mul.X86_64.stack child).Contains p
      rw [multiply_stack_slice f.sp]
      exact fun h => slices_disjoint _ 0 2360 2376 48 c.stackValid
        (by decide) (by change 2376 + 48 ≤ 2424; decide) (by decide) (by decide) p ⟨h, saved⟩
    · change ¬(Region.mk (child.regs.get .rdi) 576).Contains p
      have eq : (Region.mk (child.regs.get .rdi) 576) = resultRegion c.cpu := congrArg (fun p => Region.mk p 576) f.result
      rw [eq]
      exact fun h => c.stackResult p ⟨square_run.slice_saved c p saved, h⟩

end Crypto.BlsFp12CyclotomicPow.X86_64
