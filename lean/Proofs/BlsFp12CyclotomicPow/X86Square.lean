import Proofs.BlsFp12CyclotomicPow.X86ChildContext

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Mul.X86_64 (restrict restricted)
open Crypto.BlsFp12Conjugate (slices_disjoint)
open Crypto.BlsFp6Neg (readFp2 readFp6)
open Crypto.BlsFp12Mul (coefficientAt)

theorem square_canonical (m : Arm64.Memory) (p : Val) (good : BlsFp12Mul.isCanonical m p)
    (i : Fin 6) : (readFp2 m (p + BitVec.ofNat 64 (96 * i.val))).canonical := by
  have lo := good 0
  have hi := good 1
  change (readFp6 m (p + 0#64)).canonical at lo
  rw [BitVec.add_zero] at lo
  fin_cases i
  · have h := lo.1
    change (readFp2 m (p + 0#64)).canonical at h ⊢
    exact h
  · exact lo.2.1
  · exact lo.2.2
  · have h := hi.1
    change (readFp2 m (p + 288#64 + 0#64)).canonical at h
    simpa using h
  · simpa only [BlsFp6Neg.readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.coefficientRegion,
      BlsFp6Neg.coefficientOffset, coefficientAt, BitVec.add_assoc] using hi.2.1
  · simpa only [BlsFp6Neg.readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.coefficientRegion,
      BlsFp6Neg.coefficientOffset, coefficientAt, BitVec.add_assoc] using hi.2.2

theorem square_pool (s child : Cpu) (pc : child.rip = (squareAnchor s).rip) :
    BlsFp12CyclotomicSquare.X86_64.pool child = constantRegion s .squarePool := by
  unfold BlsFp12CyclotomicSquare.X86_64.pool BlsFp2Mul.X86_64.poolRegion
  change (⟨child.rip + BitVec.ofInt 64
    (BlsFp12CyclotomicSquare.Callee.x86Delta .multiply) + 58848#64, 56⟩ : Region) = _
  rw [pc]
  rfl

noncomputable def square_invocation {base : Val} (c : Invocation base) (child : Cpu)
    (pc : child.rip = (squareAnchor c.cpu).rip) (f : ChildContext c.cpu child)
    (placed : Placed c.cpu child c.authority) :
    BlsFp12CyclotomicSquare.X86_64.Invocation (squareAnchor c.cpu).rip := by
  let scope := BlsFp12CyclotomicSquare.X86_64.parameters child
  let mem := BlsFp12CyclotomicSquare.X86_64.layout child
  let childStack := BlsFp12CyclotomicSquare.X86_64.stack child
  let childLink := BlsFp12CyclotomicSquare.X86_64.link child
  let pool := BlsFp12CyclotomicSquare.X86_64.pool child
  have out : mem.resultRegion = resultRegion c.cpu := by
    change (⟨child.regs.get .rdi, 576⟩ : Region) = ⟨(resultRegion c.cpu).base, 576⟩
    rw [f.result]
  have src : mem.inputRegion = resultRegion c.cpu := by
    change (⟨child.regs.get .rsi, 576⟩ : Region) = ⟨(resultRegion c.cpu).base, 576⟩
    rw [f.left]
  have link : childLink = callLink c.cpu := by
    change (⟨child.regs.get .rsp, 8⟩ : Region) = ⟨(callLink c.cpu).base, 8⟩
    rw [f.sp]
  have poolEq : pool = constantRegion c.cpu .squarePool := square_pool c.cpu child pc
  have imageEq (i : BlsFp12CyclotomicSquare.X86_64.Image) :
      BlsFp12CyclotomicSquare.X86_64.text child i = text c.cpu (.square i) := by
    change (⟨i.addr child, _⟩ : Region) = ⟨(Image.square i).address c.cpu, _⟩
    rw [square_image_address c.cpu child pc]
    rfl
  have sValid := sqStackValid c f
  have sInside := sqStackInside c f
  have addresses : mem.result = mem.input := f.result.trans f.left.symm
  have disjointResult : childStack.Disjoint mem.resultRegion := by
    rw [out]
    exact fun p h => c.stackResult p ⟨sInside p h.1, h.2⟩
  have disjointLink : childStack.Disjoint childLink := by
    change (BlsFp12CyclotomicSquare.X86_64.stack child).Disjoint childLink
    rw [link, square_stack_slice f.sp]
    exact slices_disjoint _ 1216 1144 2360 8 c.stackValid
      (by change 1216 + 1144 ≤ 2360; decide) (by change 2360 + 8 ≤ 2424; decide)
      (by decide) (by decide)
  have outHeld (p : Val) (h : mem.resultRegion.Contains p) : scope.exclusive p := .inl h
  have srcHeld (p : Val) (h : mem.inputRegion.Contains p) : scope.protected p := by
    rw [src, ← out] at h
    exact .inr (outHeld p h)
  have stackHeld (p : Val) (h : childStack.Contains p) : scope.exclusive p := .inr h
  refine {
    cpu := child
    authority := restrict c.authority scope
    pc := pc
    live := f.live
    placed := ⟨?_, ?_⟩
    permissions := restricted _ _
    wx := fun p hx hw => c.wx p hx.1 hw.1
    codeValid := fun i => by rw [imageEq i]; exact c.codeValid (.square i)
    resultValid := by change mem.resultRegion.Valid; rw [out]; exact c.resultValid
    inputValid := by change mem.inputRegion.Valid; rw [src]; exact c.resultValid
    stackValid := sValid
    linkValid := by change childLink.Valid; rw [link]; exact linkSliceValid c
    poolValid := by change pool.Valid; rw [poolEq]; exact c.constantsValid .squarePool
    stackCode := ?_
    stackInput := by change childStack.Disjoint mem.inputRegion; rw [src, ← out]; exact disjointResult
    stackResult := disjointResult
    stackLink := disjointLink
    stackPool := ?_
    resultCode := ?_
    resultLink := ?_
    resultPool := ?_
    compatible := .inl addresses
    readInput := read_restricted (by change Read mem.inputRegion c.authority; rw [src]; exact c.readResult) srcHeld
    readStack := read_restricted (fun p h => c.readStack p (sInside p h)) (fun p h => .inr (stackHeld p h))
    writeStack := write_restricted (fun p h => c.writeStack p (sInside p h)) stackHeld
    readLink := read_restricted (by change Read childLink c.authority; rw [link]; exact fun p h => c.readStack p (linkInside c p h)) (fun _ h => .inl (.inr (.inr (.inl h))))
    readPool := read_restricted (by change Read pool c.authority; rw [poolEq]; exact c.readConstants .squarePool) (fun _ h => .inl (.inr (.inl h)))
    writeResult := write_restricted (by change Write mem.resultRegion c.authority; rw [out]; exact c.writeResult) outHeld
    readResult := read_restricted (by change Read mem.resultRegion c.authority; rw [out]; exact c.readResult) (fun p h => .inr (outHeld p h))
    inputCanonical := ?_
    stackAligned := child_stack_aligned c f
    returnCanonical := by change canonical (child.mem.readSize .q childLink.base) = true; rw [link]; exact f.ret
    inputAligned := by change (child.regs.get .rsi).toNat % 8 = 0; rw [f.left]; exact c.resultAligned
    resultAligned := by change (child.regs.get .rdi).toNat % 8 = 0; rw [f.result]; exact c.resultAligned
    modulus := by change BlsFpNeg.ARM64.readWords (byteView child.mem) pool.base = _; rw [poolEq]; exact f.modulus .squarePool (by intro h; cases h)
    inverse := by change child.mem.readSize .q (pool.base + 48#64) = _; rw [poolEq]; exact f.inverse .squarePool (by intro h; cases h)
  }
  · intro i
    rw [square_image_address c.cpu child pc]
    exact placed.image (.square i)
  · intro i
    rw [square_image_address c.cpu child pc]
    apply code_restricted (placed.execute (.square i)) (c.codeValid (.square i))
    intro p hit
    exact .inl (.inl ⟨i, (imageEq i).symm ▸ hit⟩)
  · intro i p h
    exact c.stackCode (.square i) p ⟨sInside p h.1, imageEq i ▸ h.2⟩
  · intro p h
    exact c.stackConstants .squarePool p ⟨sInside p h.1, poolEq ▸ h.2⟩
  · intro i p h
    exact c.resultCode (.square i) p ⟨out ▸ h.1, imageEq i ▸ h.2⟩
  · intro p h
    exact c.stackResult p ⟨linkInside c p (link ▸ h.2), out ▸ h.1⟩
  · intro p h
    exact c.resultConstants .squarePool p ⟨out ▸ h.1, poolEq ▸ h.2⟩
  · intro i
    change (readFp2 (byteView child.mem) (child.regs.get .rsi + BitVec.ofNat 64 (96 * i.val))).canonical
    rw [f.left]
    exact square_canonical _ _ f.canonicalResult i

end Crypto.BlsFp12CyclotomicPow.X86_64
