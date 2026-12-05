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
open Crypto.BlsFp6Neg (readFp2)

noncomputable def square_invocation {base : Addr} (c : Invocation base) {s : CPU}
    (placed : Placed c.cpu s) (pc : s.pc = (squareAnchor c.cpu).pc) (ctx : ChildContext c.cpu s) :
    BlsFp12CyclotomicSquare.RISCV64.Invocation (squareAnchor c.cpu).pc := by
  let sc := BlsFp12CyclotomicSquare.RISCV64.parameters s
  let child := view sc s
  let l := BlsFp12CyclotomicSquare.RISCV64.layout child
  let childStack := BlsFp12CyclotomicSquare.RISCV64.stack child
  let pool := BlsFp12CyclotomicSquare.RISCV64.constants child
  have out : l.resultRegion = resultRegion c.cpu := congrArg (fun p => Region.mk p 576) ctx.dst
  have inp : l.inputRegion = resultRegion c.cpu := congrArg (fun p => Region.mk p 576) ctx.left
  have stk : childStack = slice (stack c.cpu) 1264 1264 := squareStack_slice (child := s) ctx.sp
  have poolEq : pool = constantRegion c.cpu .squarePool := by
    change BlsFp12CyclotomicSquare.RISCV64.constants s = _
    unfold BlsFp12CyclotomicSquare.RISCV64.constants
    rw [pc]
    rfl
  have image (i : BlsFp12CyclotomicSquare.RISCV64.Image) :
      i.addr child = (Image.square i).address c.cpu := square_image c.cpu s pc i
  have room (i : BlsFp12CyclotomicSquare.RISCV64.Image) :
      BlsFp12CyclotomicSquare.RISCV64.text child i = text c.cpu (.square i) := by
    change (⟨i.addr child, _⟩ : Region) = ⟨(Image.square i).address c.cpu, _⟩
    rw [image i]
    rfl
  have held (i : BlsFp12CyclotomicSquare.RISCV64.Image) (p : Addr)
      (h : (text c.cpu (.square i)).Contains p) : sc.protected p :=
    .inl (.inl ⟨i, (room i).symm ▸ h⟩)
  have sValid : childStack.Valid := by
    rw [stk]
    exact slice_valid _ 1264 1264 c.stackValid (by change 1264 + 1264 ≤ 2640; decide) (by decide)
  have sInside (p : Addr) : childStack.Contains p → (stack c.cpu).Contains p := by
    rw [stk]
    exact slice_inside _ 1264 1264 c.stackValid (by change 1264 + 1264 ≤ 2640; decide) (by decide) p
  have stackRead : ReadWindow childStack s.mem := by
    rw [stk]
    exact shifted_read (transfer_read ctx c.readStack) 1264 1264 (by decide)
      (by change 1264 + 1264 ≤ 2640; decide)
  have stackWrite : WriteWindow childStack s.mem := by
    rw [stk]
    exact shifted_write (transfer_write ctx c.writeStack) 1264 1264 (by decide)
      (by change 1264 + 1264 ≤ 2640; decide)
  have outValid : l.resultRegion.Valid := out.symm ▸ c.resultValid
  have inpValid : l.inputRegion.Valid := inp.symm ▸ c.resultValid
  have poolValid : pool.Valid := poolEq.symm ▸ c.constantsValid .squarePool
  have outRead : ReadWindow l.resultRegion s.mem := out.symm ▸ transfer_read ctx c.readResult
  have inpRead : ReadWindow l.inputRegion s.mem := inp.symm ▸ transfer_read ctx c.readResult
  have poolRead : ReadWindow pool s.mem := poolEq.symm ▸ transfer_read ctx (c.readConstants .squarePool)
  refine {
    cpu := child
    pc := pc
    placed := ⟨?_, ?_, ?_⟩
    permissions := restricted_scope sc s.mem
    codeValid := fun i => (room i).symm ▸ c.codeValid (.square i)
    stackValid := sValid
    poolValid := poolValid
    inputValid := inpValid
    resultValid := outValid
    stackCode := ?_
    stackInput := ?_
    stackResult := ?_
    stackPool := ?_
    resultCode := ?_
    resultPool := ?_
    compatible := .inl (ctx.dst.trans ctx.left.symm)
    inputCanonical := ?_
    readResult := restrict_reads outValid outRead (fun _ h => .inr (.inl h))
    readInput := restrict_reads inpValid inpRead (fun _ h => .inr (.inl (out.symm ▸ (inp ▸ h))))
    writeResult := restrict_writes outValid (out.symm ▸ transfer_write ctx c.writeResult) (fun _ h => .inl h)
    grantsPool := restrict_reads poolValid poolRead (fun _ h => .inl (.inr (.inl h)))
    readStack := restrict_reads sValid stackRead (fun _ h => .inr (.inr h))
    writeStack := restrict_writes sValid stackWrite (fun _ h => .inr h)
    alignedStack := child_aligned c (s := s) ctx
    alignedReturn := ctx.ret
    inputAligned := by change (s.reg 11#5).toNat % 8 = 0; rw [ctx.left]; exact c.alignedResult
    resultAligned := by change (s.reg 10#5).toNat % 8 = 0; rw [ctx.dst]; exact c.alignedResult
    modulus := ?_
    inverse := ?_
  }
  · intro i
    rw [image i]
    exact (child_code c placed (.square i) sc (held i)).1
  · intro i
    rw [image i]
    exact (child_code c placed (.square i) sc (held i)).2
  · intro i; rw [image i]; exact placed.even (.square i)
  · intro i p h
    exact c.stackCode (.square i) p ⟨sInside p h.1, room i ▸ h.2⟩
  · intro p h
    exact c.stackResult p ⟨sInside p h.1, inp ▸ h.2⟩
  · intro p h
    exact c.stackResult p ⟨sInside p h.1, out ▸ h.2⟩
  · intro p h
    exact c.stackConstants .squarePool p ⟨sInside p h.1, poolEq ▸ h.2⟩
  · intro i p h
    exact c.resultCode (.square i) p ⟨out ▸ h.1, room i ▸ h.2⟩
  · intro p h
    exact c.resultConstants .squarePool p ⟨out ▸ h.1, poolEq ▸ h.2⟩
  · intro i
    change (readFp2 (restrictMem sc s.mem) (s.reg 11#5 + BitVec.ofNat 64 (96 * i.val))).canonical
    rw [ctx.left, view_read_coefficients]
    exact Crypto.BlsFp12CyclotomicPow.X86_64.square_canonical _ _ ctx.canonical i
  · change BlsFpNeg.ARM64.readWords (restrictMem sc s.mem) pool.base = _
    rw [default_view_read_words, poolEq]
    exact ctx.modulus true
  · change (restrictMem sc s.mem).read64 (pool.base + 48#64) = _
    rw [restricted_read64, poolEq]
    exact ctx.inverse true

end Crypto.BlsFp12CyclotomicPow.RISCV64
