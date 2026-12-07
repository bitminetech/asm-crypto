import Proofs.BlsPsi.X86MulWindows
import Proofs.BlsFp6Mul.X86Operands

namespace Crypto.BlsPsi.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Mul.X86_64 (restrict restricted local_read local_write transferred_code)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice)

namespace Mul
export Crypto.BlsFp2Mul.X86_64 (parameters Placed Image imageRegion leftRegion rightRegion outputRegion stackRegion
  linkRegion poolRegion readCoefficients operationImage callee_image)
end Mul

structure MultiplyValues {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  left : (Mul.readCoefficients s.mem (Mul.leftRegion s).base).canonical
  right : (Mul.readCoefficients s.mem (Mul.rightRegion s).base).canonical
  modulus : readWords (byteView s.mem) (mulPool base c.cpu).base = modulusWords
  inverse : s.mem.readSize .q ((mulPool base c.cpu).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

private theorem multiplier_alignment (p : Val) (y : Bool) (aligned : p.toNat % 8 = 0) :
    (p+BitVec.ofNat 64 (if y then 96 else 0)).toNat % 8 = 0 := by
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  cases y
  · change (p.toNat+0) % 8 = 0
    omega
  · change (p.toNat+96) % 8 = 0
    omega

set_option maxRecDepth 17000 in
def multiply_inputs {base : Val} (c : Invocation base) {s : Cpu} {y : Bool}
    (g : MulPlaced c y s) (values : MultiplyValues c s) : Mul.Invocation (Child.mulX.base base) := by
  let sc := Mul.parameters s
  let a := restrict c.authority sc
  let w := mul_windows c y
  have ri (j : Mul.Image) : Mul.imageRegion s j = (Image.multiply j).extent c.cpu base := by
    cases j <;> simp only [Mul.imageRegion,Crypto.BlsFp2Mul.X86_64.Image.address,Image.extent,Image.address,
      Image.bytes,withCode,g.pc]
  have ra : Mul.leftRegion s = multiplierSlice base y := g.left
  have rb : Mul.rightRegion s = temporary c.cpu := g.right
  have ru : Mul.outputRegion s = workCoordinate c.cpu y := g.target
  have rs : Mul.stackRegion s = multiplyStack c.cpu := g.stack
  have rl : Mul.linkRegion s = callSlot c.cpu := g.link
  have rt : Mul.poolRegion s = mulPool base c.cpu := by
    unfold Mul.poolRegion mulPool withCode
    rw [g.pc]
    rfl
  have code (j : Mul.Image) : j.address s = (Image.multiply j).address c.cpu base := congrArg Region.base (ri j)
  have placed : Mul.Placed s s a := by
    constructor
    · intro j; rw [code]; exact g.loaded (.multiply j)
    · intro j; rw [code]
      apply transferred_code ⟨(c.rights (.multiply j)).code,c.wx⟩
      intro p fits
      exact .inl (.inl ⟨j,by rw [ri]; exact caller_region_contains_offset _ (c.valid (.multiply j)) p fits⟩)
  have operands (p : Val) (h : (Mul.leftRegion s).Contains p ∨ (Mul.rightRegion s).Contains p) :
      sc.protected p := by
    by_cases output : (Mul.outputRegion s).Contains p
    · exact .inr (.inl output)
    · exact .inl (.inr (.inr (.inr ⟨h,output⟩)))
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
  have poolRead : Read (Mul.poolRegion s) c.authority := by
    rw [rt]
    exact fun p h => c.readConstants p (.inr (.inr (.inl h)))
  have leftApart (area : Region) (inside : ∀ p, area.Contains p → (frame c.cpu).Contains p) :
      area.Disjoint (multiplierSlice base y) :=
    fun p h => c.separated p (.inr (inside p h.1)) (.inr (.inl (.inl (w.leftIn p h.2))))
  have poolApart (area : Region) (inside : ∀ p, area.Contains p → (frame c.cpu).Contains p) :
      area.Disjoint (mulPool base c.cpu) :=
    fun p h => c.separated p (.inr (inside p h.1)) (.inr (.inl (.inr (.inr (.inl h.2)))))
  refine {
    cpu := s, authority := a, pc := g.pc, live := g.live, placed := placed
    scopeAuthority := restricted c.authority sc
    wx := fun p ex wr => c.wx p ex.1 wr.1
    codeValid := fun j => (ri j).symm ▸ c.valid (.multiply j)
    leftValid := ra.symm ▸ w.left, rightValid := rb.symm ▸ w.right, outputValid := ru.symm ▸ w.target
    stackValid := rs.symm ▸ w.stack, linkValid := rl.symm ▸ callSlot_valid c, poolValid := rt.symm ▸ c.mulPoolValid
    stackCode := ?_, outputCode := ?_
    stackLeft := by rw [rs,ra]; exact leftApart _ w.stackIn
    stackRight := by rw [rs,rb]; exact w.stackRight
    stackOutput := by rw [rs,ru]; exact w.stackTarget
    stackLink := by rw [rs,rl]; exact w.stackLink
    stackPool := by rw [rs,rt]; exact poolApart _ w.stackIn
    outputLink := by rw [ru,rl]; exact w.targetLink
    outputPool := by rw [ru,rt]; exact poolApart _ w.targetIn
    aliasLeft := .inr (by rw [ru,ra]; exact leftApart _ w.targetIn)
    aliasRight := .inr (by rw [ru,rb]; exact w.targetRight)
    readLeft := local_read leftRead (fun p h => operands p (.inl h))
    readRight := local_read rightRead (fun p h => operands p (.inr h))
    readStack := local_read stackRead (fun _ h => .inr (.inr h))
    writeStack := local_write stackWrite (fun _ h => .inr h)
    readPool := local_read poolRead (fun _ h => .inl (.inr (.inl h)))
    readLink := local_read linkRead (fun _ h => .inl (.inr (.inr (.inl h))))
    writeOutput := local_write outWrite (fun _ h => .inl h)
    leftCanonical := values.left, rightCanonical := values.right
    leftAligned := (congrArg (fun r : Region => r.base.toNat % 8) ra).trans
      (multiplier_alignment (multipliersArea base).base y c.multipliersAligned), rightAligned := ?_, outputAligned := ?_, stackAligned := ?_
    returnCanonical := ?_, localCanonical := ?_, calleeCanonical := ?_
    modulusValue := by rw [rt]; exact values.modulus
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
    change canonical ((Crypto.BlsFp2Mul.X86_64.Image.wrapper).address s + BitVec.ofNat 64 (site.x86Offset+5)) = true
    exact ((placed.code .wrapper).code _ (by cases site <;> decide +kernel)).1
  · intro site
    rw [Mul.callee_image]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      ((placed.code (Mul.operationImage site.operation)).code 0 (by cases site <;> decide +kernel)).1

end Crypto.BlsPsi.X86_64
