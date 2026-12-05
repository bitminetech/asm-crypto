import Proofs.BlsFp12CyclotomicPow.X86ChildContext

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Mul.X86_64 (restrict restricted)
open Crypto.BlsFp12Conjugate (slices_disjoint)
open Crypto.BlsFp6Neg (readFp2 readFp6)
open Crypto.BlsFp12Mul (whole)

theorem multiply_pool (s child : Cpu) (pc : child.rip = (multiplyAnchor s).rip) :
    BlsFp12Mul.X86_64.pool child = constantRegion s .multiplyPool := by
  change (⟨child.rip + BitVec.ofInt 64
    (BlsFp12Mul.Callee.x86Delta .multiply) + BitVec.ofInt 64
    (BlsFp6Mul.Callee.x86Delta .multiply) + 58848#64, 56⟩ : Region) = _
  rw [pc]
  rfl

noncomputable def multiply_invocation {base : Val} (c : Invocation base) (child : Cpu)
    (pc : child.rip = (multiplyAnchor c.cpu).rip) (f : ChildContext c.cpu child)
    (rhs : child.regs.get .rdx = (baseRegion c.cpu).base)
    (rhsGood : BlsFp12Mul.isCanonical (byteView child.mem) (baseRegion c.cpu).base)
    (placed : Placed c.cpu child c.authority) :
    BlsFp12Mul.X86_64.Invocation (multiplyAnchor c.cpu).rip := by
  let scope := BlsFp12Mul.X86_64.parameters child
  let mem := BlsFp12Mul.X86_64.layout child
  let childStack := BlsFp12Mul.X86_64.stack child
  let childLink := BlsFp12Mul.X86_64.link child
  let pool := BlsFp12Mul.X86_64.pool child
  have out : whole mem.result = resultRegion c.cpu := by
    change (⟨child.regs.get .rdi, 576⟩ : Region) = ⟨(resultRegion c.cpu).base, 576⟩
    rw [f.result]
  have src : whole mem.left = resultRegion c.cpu := by
    change (⟨child.regs.get .rsi, 576⟩ : Region) = ⟨(resultRegion c.cpu).base, 576⟩
    rw [f.left]
  have right : whole mem.right = baseRegion c.cpu := by
    change (⟨child.regs.get .rdx, 576⟩ : Region) = ⟨(baseRegion c.cpu).base, 576⟩
    rw [rhs]
  have link : childLink = callLink c.cpu := by
    change (⟨child.regs.get .rsp, 8⟩ : Region) = ⟨(callLink c.cpu).base, 8⟩
    rw [f.sp]
  have poolEq : pool = constantRegion c.cpu .multiplyPool := multiply_pool c.cpu child pc
  have imageEq (i : BlsFp12Mul.X86_64.Image) :
      BlsFp12Mul.X86_64.text child i = text c.cpu (.multiply i) := by
    change (⟨i.addr child, _⟩ : Region) = ⟨(Image.multiply i).address c.cpu, _⟩
    rw [multiply_image_address c.cpu child pc]
    rfl
  have sValid := mulStackValid c f
  have sInside := mulStackInside c f
  have addresses : mem.result = mem.left := f.result.trans f.left.symm
  have disjointResult : childStack.Disjoint (whole mem.result) := by
    rw [out]
    exact fun p h => c.stackResult p ⟨sInside p h.1, h.2⟩
  have disjointRight : childStack.Disjoint (whole mem.right) := by
    rw [right]
    exact fun p h => c.stackBase p ⟨sInside p h.1, h.2⟩
  have disjointLink : childStack.Disjoint childLink := by
    change (BlsFp12Mul.X86_64.stack child).Disjoint childLink
    rw [link, multiply_stack_slice f.sp]
    exact slices_disjoint _ 0 2360 2360 8 c.stackValid
      (by change 0 + 2360 ≤ 2360; decide) (by change 2360 + 8 ≤ 2424; decide)
      (by decide) (by decide)
  have outHeld (p : Val) (h : (whole mem.result).Contains p) : scope.exclusive p := .inl h
  have srcHeld (p : Val) (h : (whole mem.left).Contains p) : scope.protected p := by
    rw [src, ← out] at h
    exact .inr (outHeld p h)
  have rightHeld (p : Val) (h : (whole mem.right).Contains p) : scope.protected p := by
    exact .inl (.inr (.inr (.inr ⟨.inr h, fun hit => c.resultBase p ⟨out ▸ hit, right ▸ h⟩⟩)))
  have stackHeld (p : Val) (h : childStack.Contains p) : scope.exclusive p := .inr h
  refine {
    cpu := child
    authority := restrict c.authority scope
    pc := pc
    live := f.live
    placed := ⟨?_, ?_⟩
    permissions := restricted _ _
    wx := fun p hx hw => c.wx p hx.1 hw.1
    codeValid := fun i => by rw [imageEq i]; exact c.codeValid (.multiply i)
    outputValid := by change (whole mem.result).Valid; rw [out]; exact c.resultValid
    leftValid := by change (whole mem.left).Valid; rw [src]; exact c.resultValid
    rightValid := by change (whole mem.right).Valid; rw [right]; exact c.baseValid
    stackValid := sValid
    linkValid := by change childLink.Valid; rw [link]; exact linkSliceValid c
    poolValid := by change pool.Valid; rw [poolEq]; exact c.constantsValid .multiplyPool
    stackCode := ?_
    stackLeft := by change childStack.Disjoint (whole mem.left); rw [src, ← out]; exact disjointResult
    stackRight := disjointRight
    stackOutput := disjointResult
    stackLink := disjointLink
    stackPool := ?_
    outputCode := ?_
    outputLink := ?_
    outputPool := ?_
    leftAlias := .inl addresses
    rightAlias := .inr (by change (whole mem.result).Disjoint (whole mem.right); rw [out, right]; exact c.resultBase)
    readLeft := read_restricted (by change Read (whole mem.left) c.authority; rw [src]; exact c.readResult) srcHeld
    readRight := read_restricted (by change Read (whole mem.right) c.authority; rw [right]; exact c.readBase) rightHeld
    readStack := read_restricted (fun p h => c.readStack p (sInside p h)) (fun p h => .inr (stackHeld p h))
    writeStack := write_restricted (fun p h => c.writeStack p (sInside p h)) stackHeld
    readLink := read_restricted (by change Read childLink c.authority; rw [link]; exact fun p h => c.readStack p (linkInside c p h)) (fun _ h => .inl (.inr (.inr (.inl h))))
    readPool := read_restricted (by change Read pool c.authority; rw [poolEq]; exact c.readConstants .multiplyPool) (fun _ h => .inl (.inr (.inl h)))
    writeOutput := write_restricted (by change Write (whole mem.result) c.authority; rw [out]; exact c.writeResult) outHeld
    readOutput := ?_
    leftCanonical := by
      change BlsFp12Mul.isCanonical (byteView child.mem) (child.regs.get .rsi)
      rw [f.left]
      exact f.canonicalResult
    rightCanonical := by rw [show mem.right = (baseRegion c.cpu).base from rhs]; exact rhsGood
    stackAligned := child_stack_aligned c f
    returnCanonical := by change canonical (child.mem.readSize .q childLink.base) = true; rw [link]; exact f.ret
    leftAligned := by change (child.regs.get .rsi).toNat % 8 = 0; rw [f.left]; exact c.resultAligned
    outputAligned := by change (child.regs.get .rdi).toNat % 8 = 0; rw [f.result]; exact c.resultAligned
    rightAligned := by change (child.regs.get .rdx).toNat % 8 = 0; rw [rhs]; exact c.baseAligned
    modulus := by change BlsFpNeg.ARM64.readWords (byteView child.mem) pool.base = _; rw [poolEq]; exact f.modulus .multiplyPool (by intro h; cases h)
    inverse := by change child.mem.readSize .q (pool.base + 48#64) = _; rw [poolEq]; exact f.inverse .multiplyPool (by intro h; cases h)
  }
  · intro i
    rw [multiply_image_address c.cpu child pc]
    exact placed.image (.multiply i)
  · intro i
    rw [multiply_image_address c.cpu child pc]
    apply code_restricted (placed.execute (.multiply i)) (c.codeValid (.multiply i))
    intro p hit
    exact .inl (.inl ⟨i, (imageEq i).symm ▸ hit⟩)
  · intro i p h
    exact c.stackCode (.multiply i) p ⟨sInside p h.1, imageEq i ▸ h.2⟩
  · intro p h
    exact c.stackConstants .multiplyPool p ⟨sInside p h.1, poolEq ▸ h.2⟩
  · intro i p h
    exact c.resultCode (.multiply i) p ⟨out ▸ h.1, imageEq i ▸ h.2⟩
  · intro p h
    exact c.stackResult p ⟨linkInside c p (link ▸ h.2), out ▸ h.1⟩
  · intro p h
    exact c.resultConstants .multiplyPool p ⟨out ▸ h.1, poolEq ▸ h.2⟩
  · intro p h
    have hit : (whole mem.result).Contains p := ⟨h.1, by
      have small : p.toNat < mem.result.toNat + 288 := h.2
      change p.toNat < mem.result.toNat + 576
      omega⟩
    have g := c.readResult p (out ▸ hit)
    exact ⟨g.1, g.2, .inr (outHeld p hit)⟩

end Crypto.BlsFp12CyclotomicPow.X86_64
