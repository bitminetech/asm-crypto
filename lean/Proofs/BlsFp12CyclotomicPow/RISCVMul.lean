import Proofs.BlsFp12CyclotomicPow.RISCVChildContext

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 9500000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restrict_reads restrict_writes shifted_read shifted_write
  restricted_scope restricted_read64 default_view_read_words view_read_coefficients)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp12Mul (whole isCanonical coefficientAt)

noncomputable def multiply_invocation {base : Addr} (c : Invocation base) {s : CPU}
    (placed : Placed c.cpu s) (pc : s.pc = (multiplyAnchor c.cpu).pc) (ctx : ChildContext c.cpu s) (right : s.reg 12#5 = (baseRegion c.cpu).base)
    (canonicalRight : isCanonical s.mem (baseRegion c.cpu).base) :
    BlsFp12Mul.RISCV64.Invocation (multiplyAnchor c.cpu).pc := by
  let sc := BlsFp12Mul.RISCV64.parameters s
  let child := view sc s
  let l := BlsFp12Mul.RISCV64.layout child
  let childStack := BlsFp12Mul.RISCV64.stack child
  let pool := BlsFp12Mul.RISCV64.constants child
  have out : (whole l.result) = resultRegion c.cpu := congrArg (fun p => Region.mk p 576) ctx.dst
  have inp : (whole l.left) = resultRegion c.cpu := congrArg (fun p => Region.mk p 576) ctx.left
  have rhs : (whole l.right) = baseRegion c.cpu := congrArg (fun p => Region.mk p 576) right
  have stk : childStack = slice (stack c.cpu) 0 2528 := multiplyStack_slice (child := s) ctx.sp
  have poolEq : pool = constantRegion c.cpu .multiplyPool := by
    change BlsFp12Mul.RISCV64.constants s = _
    change (⟨s.pc + BitVec.ofInt 64 (BlsFp12Mul.Callee.rvDelta .multiply) +
      BitVec.ofInt 64 BlsFp6Mul.riscvMulDelta + 34520#64, 56⟩ : Region) = _
    rw [pc]
    rfl
  have image (i : BlsFp12Mul.RISCV64.Image) :
      i.addr child = (Image.multiply i).address c.cpu := multiply_image c.cpu s pc i
  have room (i : BlsFp12Mul.RISCV64.Image) :
      BlsFp12Mul.RISCV64.text child i = text c.cpu (.multiply i) := by
    change (⟨i.addr child, _⟩ : Region) = ⟨(Image.multiply i).address c.cpu, _⟩
    rw [image i]
    rfl
  have held (i : BlsFp12Mul.RISCV64.Image) (p : Addr)
      (h : (text c.cpu (.multiply i)).Contains p) : sc.protected p :=
    .inl (.inl ⟨i, (room i).symm ▸ h⟩)
  have sValid : childStack.Valid := by
    rw [stk]
    exact slice_valid _ 0 2528 c.stackValid (by change 0 + 2528 ≤ 2640; decide) (by decide)
  have sInside (p : Addr) : childStack.Contains p → (stack c.cpu).Contains p := by
    rw [stk]
    exact slice_inside _ 0 2528 c.stackValid (by change 0 + 2528 ≤ 2640; decide) (by decide) p
  have stackRead : ReadWindow childStack s.mem := by
    rw [stk]
    exact shifted_read (transfer_read ctx c.readStack) 0 2528 (by decide)
      (by change 0 + 2528 ≤ 2640; decide)
  have stackWrite : WriteWindow childStack s.mem := by
    rw [stk]
    exact shifted_write (transfer_write ctx c.writeStack) 0 2528 (by decide)
      (by change 0 + 2528 ≤ 2640; decide)
  have outValid : (whole l.result).Valid := out.symm ▸ c.resultValid
  have inpValid : (whole l.left).Valid := inp.symm ▸ c.resultValid
  have rhsValid : (whole l.right).Valid := rhs.symm ▸ c.baseValid
  have rhsRead : ReadWindow (whole l.right) s.mem := rhs.symm ▸ transfer_read ctx c.readBase
  have poolValid : pool.Valid := poolEq.symm ▸ c.constantsValid .multiplyPool
  have outRead : ReadWindow (whole l.result) s.mem := out.symm ▸ transfer_read ctx c.readResult
  have inpRead : ReadWindow (whole l.left) s.mem := inp.symm ▸ transfer_read ctx c.readResult
  have poolRead : ReadWindow pool s.mem := poolEq.symm ▸ transfer_read ctx (c.readConstants .multiplyPool)
  refine {
    cpu := child
    pc := pc
    placed := ⟨?_, ?_, ?_⟩
    permissions := restricted_scope sc s.mem
    codeValid := fun i => (room i).symm ▸ c.codeValid (.multiply i)
    stackValid := sValid
    poolValid := poolValid
    leftValid := inpValid
    rightValid := rhsValid
    resultValid := outValid
    stackCode := ?_
    stackLeft := ?_
    stackRight := ?_
    stackResult := ?_
    stackPool := ?_
    resultCode := ?_
    resultPool := ?_
    aliasLeft := .inl (ctx.dst.trans ctx.left.symm)
    aliasRight := .inr (by change (whole l.result).Disjoint (whole l.right); rw [out, rhs]; exact c.resultBase)
    canonicalLeft := ?_
    canonicalRight := ?_
    grantsLeft := restrict_reads inpValid inpRead (fun _ h => .inr (.inl (out.symm ▸ (inp ▸ h))))
    grantsRight := restrict_reads rhsValid rhsRead (fun p h => .inl (.inr (.inr
      ⟨.inr h, fun hit => c.resultBase p ⟨out ▸ hit, rhs ▸ h⟩⟩)))
    grantsResult := restrict_writes outValid (out.symm ▸ transfer_write ctx c.writeResult) (fun _ h => .inl h)
    grantsPool := restrict_reads poolValid poolRead (fun _ h => .inl (.inr (.inl h)))
    readStack := restrict_reads sValid stackRead (fun _ h => .inr (.inr h))
    writeStack := restrict_writes sValid stackWrite (fun _ h => .inr h)
    alignedStack := child_aligned c (s := s) ctx
    alignedReturn := ctx.ret
    alignedLeft := by change (s.reg 11#5).toNat % 8 = 0; rw [ctx.left]; exact c.alignedResult
    alignedOutput := by change (s.reg 10#5).toNat % 8 = 0; rw [ctx.dst]; exact c.alignedResult
    alignedRight := by change (s.reg 12#5).toNat % 8 = 0; rw [right]; exact c.alignedBase
    modulus := ?_
    inverse := ?_
  }
  · intro i
    rw [image i]
    exact (child_code c placed (.multiply i) sc (held i)).1
  · intro i
    rw [image i]
    exact (child_code c placed (.multiply i) sc (held i)).2
  · intro i; rw [image i]; exact placed.even (.multiply i)
  · intro i p h
    exact c.stackCode (.multiply i) p ⟨sInside p h.1, room i ▸ h.2⟩
  · intro p h
    exact c.stackResult p ⟨sInside p h.1, inp ▸ h.2⟩
  · intro p h
    exact c.stackBase p ⟨sInside p h.1, rhs ▸ h.2⟩
  · intro p h
    exact c.stackResult p ⟨sInside p h.1, out ▸ h.2⟩
  · intro p h
    exact c.stackConstants .multiplyPool p ⟨sInside p h.1, poolEq ▸ h.2⟩
  · intro i p h
    exact c.resultCode (.multiply i) p ⟨out ▸ h.1, room i ▸ h.2⟩
  · intro p h
    exact c.resultConstants .multiplyPool p ⟨out ▸ h.1, poolEq ▸ h.2⟩
  · intro i
    change (readFp6 (restrictMem sc s.mem) (coefficientAt (s.reg 11#5) i)).canonical
    rw [ctx.left, BlsFp12Mul.RISCV64.view_fp6]
    exact ctx.canonical i
  · intro i
    change (readFp6 (restrictMem sc s.mem) (coefficientAt (s.reg 12#5) i)).canonical
    rw [right, BlsFp12Mul.RISCV64.view_fp6]
    exact canonicalRight i
  · change BlsFpNeg.ARM64.readWords (restrictMem sc s.mem) pool.base = _
    rw [default_view_read_words, poolEq]
    exact ctx.modulus false
  · change (restrictMem sc s.mem).read64 (pool.base + 48#64) = _
    rw [restricted_read64, poolEq]
    exact ctx.inverse false

end Crypto.BlsFp12CyclotomicPow.RISCV64
