import Proofs.BlsPsi.X86ADXMulWindows
import Proofs.BlsFp6Mul.X86Operands

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice)

structure MultiplyValues {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  left : (Mul.readCoefficients s.mem (Mul.leftRegion s).base).canonical
  right : (Mul.readCoefficients s.mem (Mul.rightRegion s).base).canonical
  modulus : ∀ op, readWords (byteView s.mem) (mulPool base c.cpu op).base = modulusWords
  inverse : s.mem.readSize .q ((mulPool base c.cpu .multiply).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

private theorem multiplier_alignment (p : Val) (y : Bool) (aligned : p.toNat % 8 = 0) :
    (p+BitVec.ofNat 64 (if y then 96 else 0)).toNat % 8 = 0 := by
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  cases y
  · change (p.toNat+0) % 8 = 0
    omega
  · change (p.toNat+96) % 8 = 0
    omega

set_option maxRecDepth 17000 in
def multiply_resources {base : Val} (c : Invocation base) {s : Cpu} {y : Bool}
    (g : MulPlaced c y s) (values : MultiplyValues c s) : Mul.Resources (Child.mulX.base base) := by
  let w := mul_windows c y
  have ri (j : Mul.ImageId) : Crypto.BlsFp2MulStandard.X86_64.imageRegion profileHasADX s j = (Image.multiply j).extent c.cpu base := by
    unfold Crypto.BlsFp2MulStandard.X86_64.imageRegion profileHasADX Image.extent Image.address Image.bytes
    rw [g.pc]
    rfl
  have ra : Mul.leftRegion s = multiplierSlice base y := g.left
  have rb : Mul.rightRegion s = temporary c.cpu := g.right
  have ru : Mul.outputRegion s = workCoordinate c.cpu y := g.target
  have rs : Mul.stackRegion s = multiplyStack c.cpu := g.stack
  have rl : Mul.linkRegion s = callSlot c.cpu := g.link
  have rt (op : BlsFp2MulStandard.Operation) : Crypto.BlsFp2MulStandard.X86_64.poolRegion profileHasADX s op = mulPool base c.cpu op := by
    unfold mulPool
    cases op <;> simpa only [Crypto.BlsFp2MulStandard.X86_64.poolRegion, withCode, g.pc]
  have code (j : Mul.ImageId) : Crypto.BlsFp2MulStandard.X86_64.imageAddress profileHasADX s.rip j = (Image.multiply j).address c.cpu base := by
    rw [g.pc]
    rfl
  have leftRead : Read (Mul.leftRegion s) c.authority := by
    rw [ra]
    exact fun p h => c.readConstants p (.inl (w.leftIn p h))
  have rightRead : Read (Mul.rightRegion s) c.authority := by
    rw [rb]
    exact fun p h => c.readStack p (w.rightIn p h)
  have stackRead : Read (Mul.stackRegion s) c.authority := by
    rw [rs]
    exact fun p h => c.readStack p (w.stackIn p h)
  have stackWrite : Write (Mul.stackRegion s) c.authority := by
    rw [rs]
    exact fun p h => c.writeStack p (w.stackIn p h)
  have outWrite : Write (Mul.outputRegion s) c.authority := by
    rw [ru]
    exact fun p h => c.writeStack p (w.targetIn p h)
  have linkRead : Read (Mul.linkRegion s) c.authority := by
    rw [rl]
    exact fun p h => c.readStack p (callSlot_inside c p h)
  have poolRead (op : BlsFp2MulStandard.Operation) : Read (Crypto.BlsFp2MulStandard.X86_64.poolRegion profileHasADX s op) c.authority := by
    rw [rt]
    exact fun p h => c.readConstants p (.inr (.inr (.inl ⟨op,h⟩)))
  have leftApart (area : Region) (inside : ∀ p, area.Contains p → (frame c.cpu).Contains p) :
      area.Disjoint (multiplierSlice base y) :=
    fun p h => c.separated p (.inr (inside p h.1)) (.inr (.inl (.inl (w.leftIn p h.2))))
  have poolApart (op : BlsFp2MulStandard.Operation) (area : Region)
      (inside : ∀ p, area.Contains p → (frame c.cpu).Contains p) :
      area.Disjoint (mulPool base c.cpu op) :=
    fun p h => c.separated p (.inr (inside p h.1)) (.inr (.inl (.inr (.inr (.inl ⟨op,h.2⟩)))))
  refine {
    cpu := s, authority := c.authority, pc := g.pc, live := g.live
    loaded := fun j => (code j).symm ▸ g.loaded (.multiply j)
    executeCode := fun j => (code j).symm ▸ (c.rights (.multiply j)).code
    codeValid := fun j => (ri j).symm ▸ c.valid (.multiply j)
    leftValid := ra.symm ▸ w.left, rightValid := rb.symm ▸ w.right, outputValid := ru.symm ▸ w.target
    stackValid := rs.symm ▸ w.stack, linkValid := rl.symm ▸ callSlot_valid c,
    poolValid := fun op => (rt op).symm ▸ c.mulPoolValid op
    stackCode := ?_, outputCode := ?_
    stackLeft := by rw [rs,ra]; exact leftApart _ w.stackIn
    stackRight := by rw [rs,rb]; exact w.stackRight
    stackOutput := by rw [rs,ru]; exact w.stackTarget
    stackLink := by rw [rs,rl]; exact w.stackLink
    stackPool := fun op => by rw [rs,rt]; exact poolApart op _ w.stackIn
    outputLink := by rw [ru,rl]; exact w.targetLink
    outputPool := fun op => by rw [ru,rt]; exact poolApart op _ w.targetIn
    outputLeft := by rw [ru,ra]; exact leftApart _ w.targetIn
    outputRight := by rw [ru,rb]; exact w.targetRight
    readLeft := leftRead
    readRight := rightRead
    readStack := stackRead
    writeStack := stackWrite
    readPool := poolRead
    readLink := linkRead
    writeOutput := outWrite
    leftCanonical := values.left, rightCanonical := values.right
    leftAligned := (congrArg (fun r : Region => r.base.toNat % 8) ra).trans
      (multiplier_alignment (multipliersArea base).base y c.multipliersAligned), rightAligned := ?_, outputAligned := ?_, stackAligned := ?_
    returnCanonical := ?_, localCanonical := ?_, calleeCanonical := ?_
    modulusValue := fun op => by rw [rt]; exact values.modulus op
    inverseValue := by rw [rt]; exact values.inverse
  }
  · intro j; rw [rs,ri]
    exact fun p h => c.separated p (.inr (w.stackIn p h.1)) (.inl ⟨.multiply j,h.2⟩)
  · intro j; rw [ru,ri]
    exact fun p h => c.separated p (.inr (w.targetIn p h.1)) (.inl ⟨.multiply j,h.2⟩)
  · rw [rb]
    exact source_stack_aligned c 192 (by decide) (by decide)
  · rw [ru]
    exact source_stack_aligned c (if y then 96 else 0) (by cases y <;> decide) (by cases y <;> decide)
  · exact (congrArg (fun r : Region => r.base.toNat % 16) rl).trans (aligned_call_slot c)
  · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [g.returnAddress]
    exact c.links (mulSite y)
  · intro site
    change canonical (Crypto.BlsFp2MulStandard.X86_64.imageAddress profileHasADX s.rip .wrapper + BitVec.ofNat 64 (site.x86Offset+5)) = true
    rw [code .wrapper]
    exact ((c.rights (.multiply .wrapper)).code _ (by cases site <;> decide +kernel)).1
  · intro site
    rw [Crypto.BlsFp2MulStandard.X86_64.callee_image]
    let image := Crypto.BlsFp2MulStandard.X86_64.operationImage profileHasADX site.op
    change canonical (Crypto.BlsFp2MulStandard.X86_64.imageAddress profileHasADX s.rip image) = true
    rw [code image]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      ((c.rights (.multiply image)).code 0 (by cases site <;> decide +kernel)).1

def multiply_inputs {base : Val} (c : Invocation base) {s : Cpu} {y : Bool}
    (g : MulPlaced c y s) (values : MultiplyValues c s) : Mul.Invocation (Child.mulX.base base) :=
  Crypto.BlsFp2MulStandard.X86_64.clipped (multiply_resources c g values)

end Crypto.BlsPsi.X86_64.ADX
