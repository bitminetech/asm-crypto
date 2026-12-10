import Proofs.BlsG1Uncompress.X86CallerMultiplyChild
import Proofs.BlsG1Uncompress.X86CallerBeforeOutput

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read byteView_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

theorem limbs_agree (m n : Mem) (p : Val) (valid : (Region.mk p 48).Valid)
    (same : ∀ q, (Region.mk p 48).Contains q → m.read q = n.read q) :
    readLimbs m p = readLimbs n p := by
  rw [native_limbs, native_limbs]
  apply Crypto.BlsFp12Conjugate.words_agree _ _ valid
  intro q held
  simp only [byteView, Arm64.Memory.ofFn]
  rw [same q held]

theorem write_link_frame (m : Mem) (p link : Val) (valid : (Region.mk p 8).Valid)
    (addr : Val) (outside : ¬(Region.mk p 8).Contains addr) :
    (m.writeSize .q p link).read addr = m.read addr := by
  rw [← byteView_read, byteView_write64, ← byteView_read]
  unfold Arm64.Memory.read8
  rw [write64_cells_outside _ _ _ _ (caller_outside_delta _ valid _ outside)]

private theorem caller_product_inputs {base : Val} {fast : Bool} {rights : Authority}
    {s start entry : Cpu} (res : CallerResources fast base rights s) (site : CallerProduct)
    (sp : start.regs.get .rsp = s.regs.get .rsp - 264#64)
    (edge : MultiplyEntered start entry (CallerProduct.target fast base)
      (base + BitVec.ofNat 64 site.resume) (BitVec.ofNat 64 site.left) 0 (BitVec.ofNat 64 site.out)) :
    readLimbs entry.mem (entry.regs.get .rdi) =
      readLimbs start.mem (start.regs.get .rsp + BitVec.ofNat 64 site.left) ∧
    readLimbs entry.mem (entry.regs.get .rsi) = readLimbs start.mem (start.regs.get .rsp) := by
  have geo := caller_product_geometry site sp edge
  have valid := caller_frame_valid res
  have keep (off : Nat) (range : off + 48 ≤ 1368) (order : 1096 + 8 ≤ off) (p : Val)
      (operand : Region.mk p 48 = regionSlice (callerFrame s) off 48) :
      readLimbs entry.mem p = readLimbs start.mem p := by
    apply limbs_agree
    · rw [operand]; exact regionSlice_valid _ _ _ valid range
    · intro q held
      rw [edge.memory]
      have link : Region.mk (start.regs.get .rsp - 8#64) 8 = regionSlice (callerFrame s) 1096 8 := by
        rw [← geo.2.2.2.2.2, edge.stack]
      apply write_link_frame
      · rw [link]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
      · rw [link, operand] at *
        intro hit
        exact regionSlices_disjoint _ 1096 8 off 48 valid order range q ⟨hit, held⟩
  constructor
  · rw [← edge.operandA]
    exact keep _ (by cases site <;> decide) (by cases site <;> decide) _ geo.1
  · rw [← show entry.regs.get .rsi = start.regs.get .rsp by simpa only [show (0 : Val) = 0#64 by rfl, BitVec.add_zero] using edge.operandB]
    exact keep _ (by decide) (by decide) _ geo.2.1

structure CallerProductFacts (base : Val) (site : CallerProduct) (s out : Cpu) (x left : Nat) : Prop where
  pc : out.rip = base + BitVec.ofNat 64 site.resume
  stack : out.regs.get .rsp = s.regs.get .rsp - 264#64
  live : out.ms = none
  checkpoint : BeforeOutput s out
  retained : (readLimbs out.mem (out.regs.get .rsp)).value = x
  product : (readLimbs out.mem (out.regs.get .rsp + BitVec.ofNat 64 site.out)).value =
    Crypto.BlsFpMul.referenceValue left x

private theorem caller_product_result {base : Val} {fast : Bool} {rights : Authority}
    {s start entry out : Cpu} (res : CallerResources fast base rights s) (site : CallerProduct)
    (sp : start.regs.get .rsp = s.regs.get .rsp - 264#64)
    (edge : MultiplyEntered start entry (CallerProduct.target fast base)
      (base + BitVec.ofNat 64 site.resume) (BitVec.ofNat 64 site.left) 0 (BitVec.ofNat 64 site.out))
    (prior : BeforeOutput s start) {x left : Nat}
    (input : (readLimbs start.mem (start.regs.get .rsp)).value = x)
    (other : (readLimbs start.mem (start.regs.get .rsp + BitVec.ofNat 64 site.left)).value = left)
    (result : ProductResult base site start entry out) : CallerProductFacts base site s out x left := by
  have geo := caller_product_geometry site sp edge
  have valid := caller_frame_valid res
  have xptr : entry.regs.get .rsi = start.regs.get .rsp := by
    simpa only [show (0 : Val) = 0#64 by rfl, BitVec.add_zero] using edge.operandB
  have xframe : readLimbs out.mem (entry.regs.get .rsi) = readLimbs entry.mem (entry.regs.get .rsi) := by
    apply limbs_agree
    · rw [geo.2.1]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
    · intro q held
      rw [geo.2.1] at held
      apply result.frame
      · rw [geo.2.2.2.2.1]
        exact fun hit => regionSlices_disjoint _ 1040 56 1104 48 valid (by decide) (by change _ ≤ 1368; decide) q ⟨hit, held⟩
      · rw [geo.2.2.1]
        exact fun hit => regionSlices_disjoint _ 1104 48 _ 48 valid
          (by cases site <;> decide) (by change _ ≤ 1368; cases site <;> decide) q ⟨held, hit⟩
  obtain ⟨cl, cr⟩ := caller_product_inputs res site sp edge
  refine ⟨result.pc, result.stack.trans sp, result.live, ?_, ?_, ?_⟩
  · refine prior.advance (result.rbp.trans edge.rbp) (result.r12.trans edge.r12) ?_
    intro p safe
    have scratch : ¬(Region.mk (entry.regs.get .rsp - 56#64) 56).Contains p := by
      rw [geo.2.2.2.2.1]
      exact fun hit => safe (caller_local_slice res 1040 56 (by decide) p hit)
    have output : ¬(Region.mk (entry.regs.get .rdx) 48).Contains p := by
      rw [geo.2.2.1]
      exact fun hit => safe (caller_local_slice res _ 48 (by cases site <;> decide) p hit)
    rw [result.frame p scratch output, edge.memory]
    exact caller_local_link res sp _ _ p safe
  · rw [result.stack, ← xptr, xframe, cr, input]
  · rw [result.stack, ← edge.output, result.value, cl, cr, input, other]

theorem caller_product_paired {fast : Bool} {base : Val} {rightsA rightsB : Authority}
    {a b s t : Cpu} {events} (site : CallerProduct)
    (left : CallerResources fast base rightsA a) (right : CallerResources fast base rightsB b)
    (pathA : LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a events s)
    (pathB : LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b events t)
    (pcA : s.rip = base + BitVec.ofNat 64 site.offset) (pcB : t.rip = base + BitVec.ofNat 64 site.offset)
    (liveA : s.ms = none) (liveB : t.ms = none)
    (spA : s.regs.get .rsp = a.regs.get .rsp - 264#64) (spB : t.regs.get .rsp = b.regs.get .rsp - 264#64)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (priorA : BeforeOutput a s) (priorB : BeforeOutput b t) {xA xB lA lB : Nat}
    (inputA : (readLimbs s.mem (s.regs.get .rsp)).value = xA)
    (inputB : (readLimbs t.mem (t.regs.get .rsp)).value = xB)
    (otherA : (readLimbs s.mem (s.regs.get .rsp + BitVec.ofNat 64 site.left)).value = lA)
    (otherB : (readLimbs t.mem (t.regs.get .rsp + BitVec.ofNat 64 site.left)).value = lB)
    (boundA : xA < Crypto.BlsFpNeg.modulus) (boundB : xB < Crypto.BlsFpNeg.modulus) :
    ∃ x y steps,
      LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a steps x ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b steps y ∧
      CallerProductFacts base site a x xA lA ∧ CallerProductFacts base site b y xB lB ∧ steps.length ≤ events.length + 10100 := by
  obtain ⟨entered, ca, cb, ea, eb, setupCount⟩ :=
    caller_product_setup site left right pathA pathB pcA pcB liveA liveB spA spB sameStack
  have readA := (caller_product_inputs left site spA ea).2
  have readB := (caller_product_inputs right site spB eb).2
  have goodA : (readLimbs (site.entry fast s).mem ((site.entry fast s).regs.get .rsi)).value < Crypto.BlsFpNeg.modulus := by
    rw [readA, inputA]
    exact boundA
  have goodB : (readLimbs (site.entry fast t).mem ((site.entry fast t).regs.get .rsi)).value < Crypto.BlsFpNeg.modulus := by
    rw [readB, inputB]
    exact boundB
  have same : s.regs.get .rsp = t.regs.get .rsp := by rw [spA, spB, sameStack]
  have child : ∃ x y steps,
      LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a steps x ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b steps y ∧
      ProductResult base site s (site.entry fast s) x ∧ ProductResult base site t (site.entry fast t) y ∧ steps.length ≤ entered.length + 10000 := by
    cases fast
    · exact caller_standard_product_paired site left right ca cb spA spB same ea eb goodA goodB
    · exact caller_adx_product_paired site left right ca cb spA spB same ea eb goodA goodB
  obtain ⟨x, y, steps, ra, rb, xa, xb, childCount⟩ := child
  exact ⟨x, y, steps, ra, rb, caller_product_result left site spA ea priorA inputA otherA xa,
    caller_product_result right site spB eb priorB inputB otherB xb, by omega⟩

end Crypto.BlsG1Uncompress.X86_64

