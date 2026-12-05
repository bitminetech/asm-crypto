import Proofs.BlsFp12CyclotomicPow.X86Context
import Proofs.BlsFp12CyclotomicPow.X86Args
import Proofs.BlsFp12CyclotomicPow.X86EntryReplay

set_option autoImplicit false
set_option maxRecDepth 17000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Conjugate (slices_disjoint slice_valid)
open Crypto.BlsFp12Mul (values element fromFp12 toFp12)
open EthLib.Cryptography.Bls (Fp12)

def Child.resume (k : Child) : Nat := k.offset + 5

theorem child_canonical {base : Val} (c : Invocation base) (k : Child) :
    canonical (k.image.address c.cpu) = true := by
  have h := (c.placed.execute k.image).code 0 (by cases k <;> decide +kernel)
  simpa using h.1

private theorem callFrame {base : Val} (c : Invocation base) {s child : Cpu} (ctx : Context c.cpu s)
    (push : child.mem = s.mem.writeSize .q (callLink c.cpu).base (s.rip + 5#64)) :
    Context c.cpu child := by
  have valid := linkSliceValid c
  have byte (p : Val) (h : ¬(callLink c.cpu).Contains p) : child.mem.read p = s.mem.read p := by
    rw [push]
    apply Crypto.HMACSHA256.X86_64.store64_outside
    exact Crypto.ARM64.Imported.caller_outside_delta _ valid p h
  refine ctx.keep (fun p away _ => byte p (fun h => away (linkInside c p h))) ?_
  intro p save
  apply byte p
  intro link
  exact slices_disjoint _ 2360 8 2376 48 c.stackValid (by decide)
    (by change 2376 + 48 ≤ 2424; decide) (by decide) (by decide) p ⟨link, save⟩

private theorem callKeepsResult {base : Val} (c : Invocation base) {s child : Cpu}
    (push : child.mem = s.mem.writeSize .q (callLink c.cpu).base (s.rip + 5#64)) :
    element (byteView child.mem) (resultRegion c.cpu).base =
      element (byteView s.mem) (resultRegion c.cpu).base := by
  apply Crypto.BlsFp12CyclotomicPow.ARM64.element_agree c.resultValid
  intro p result
  apply byteView_cells
  rw [push]
  apply Crypto.HMACSHA256.X86_64.store64_outside
  apply Crypto.ARM64.Imported.caller_outside_delta _ (linkSliceValid c) p
  exact fun h => c.stackResult p ⟨linkInside c p h, result⟩

private theorem callKeepsCanonical {base : Val} (c : Invocation base) {s child : Cpu}
    (push : child.mem = s.mem.writeSize .q (callLink c.cpu).base (s.rip + 5#64))
    (before : BlsFp12Mul.isCanonical (byteView s.mem) (resultRegion c.cpu).base) :
    BlsFp12Mul.isCanonical (byteView child.mem) (resultRegion c.cpu).base := by
  intro j
  have frame (p : Val) (h : (resultRegion c.cpu).Contains p) : (byteView child.mem).cells p = (byteView s.mem).cells p := by
    apply byteView_cells
    rw [push]
    apply Crypto.HMACSHA256.X86_64.store64_outside
    apply Crypto.ARM64.Imported.caller_outside_delta _ (linkSliceValid c) p
    exact fun written => c.stackResult p ⟨linkInside c p written, h⟩
  have eq := BlsFp12Mul.fp6_bytes_agree _ _ (BlsFp12Mul.coefficient_valid c.resultValid j)
    (fun p h => frame p (BlsFp12Mul.coefficient_inside c.resultValid j p h))
  change BlsFp6Neg.readFp6 (byteView child.mem) (BlsFp12Mul.coefficientAt (resultRegion c.cpu).base j) = _ at eq
  rw [eq]
  exact before j

structure ChildLaunched (initial args child : Cpu) (kind : Child) : Prop where
  loc : child.rip = kind.image.address initial
  facts : ChildContext initial child
  saved : ∀ i : Fin 6, child.regs.get (savedReg i) = args.regs.get (savedReg i)
  resultValue : element (byteView child.mem) (resultRegion initial).base =
    element (byteView args.mem) (resultRegion initial).base
  right : child.regs.get .rdx = args.regs.get .rdx
  continuation : child.mem.readSize .q (callLink initial).base = initial.rip + BitVec.ofNat 64 kind.resume
  context : Context initial child

theorem launch {base : Val} (c : Invocation base) (args : Cpu) (kind : Child)
    (ctx : Context c.cpu args) (live : args.ms = none) (sp : args.regs.get .rsp = c.cpu.regs.get .rsp - 56#64)
    (pc : args.rip = c.cpu.rip + BitVec.ofNat 64 kind.offset)
    (dst : args.regs.get .rdi = (resultRegion c.cpu).base) (src : args.regs.get .rsi = (resultRegion c.cpu).base)
    (canonicalResult : BlsFp12Mul.isCanonical (byteView args.mem) (resultRegion c.cpu).base) :
    let child := step kind.site args
    Path c.cpu c.authority args [(args.rip, kind.site, [⟨true, (callLink c.cpu).base, 8⟩])] child ∧
      ChildLaunched c.cpu args child kind := by
  let child := step kind.site args
  have run := call_replay c args kind (ctx.placed c) live sp pc
  obtain ⟨target, regs, push, ret, childLive⟩ :=
    child_call_link c.cpu args kind sp pc live (child_canonical c kind)
  have context := callFrame c ctx push
  have resume : child.mem.readSize .q (callLink c.cpu).base = c.cpu.rip + BitVec.ofNat 64 kind.resume := by
    rw [ret, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  refine ⟨by simpa using Path.wrapper run (.nil _), ⟨target,
    ⟨childLive, ?_, ?_, ?_, ?_, callKeepsCanonical c push canonicalResult, ?_, ?_⟩,
    ?_, callKeepsResult c push, ?_, resume, context⟩⟩
  · change child.regs.get .rsp = _
    rw [regs]
    simp
  · change child.regs.get .rdi = _
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide)]
    exact dst
  · change child.regs.get .rsi = _
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide)]
    exact src
  · change canonical (child.mem.readSize .q (callLink c.cpu).base) = true
    rw [resume]
    exact wrapper_canonical (ctx.placed c) kind.resume (by cases kind <;> decide +kernel)
  · intro k h
    cases k with
    | one => exact (h rfl).elim
    | squarePool => exact context.modulus c true
    | multiplyPool => exact context.modulus c false
  · intro k h
    cases k with
    | one => exact (h rfl).elim
    | squarePool => exact context.inverse c true
    | multiplyPool => exact context.inverse c false
  · intro i
    change child.regs.get (savedReg i) = _
    rw [regs]
    fin_cases i <;> simp (config := {decide := true}) [savedReg, Regs.get_set_ne]
  · change child.regs.get .rdx = _
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide)]

end Crypto.BlsFp12CyclotomicPow.X86_64
