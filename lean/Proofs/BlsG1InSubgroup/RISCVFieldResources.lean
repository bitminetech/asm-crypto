import Proofs.BlsG1InSubgroup.RISCVFieldGeometry

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsG1InSubgroup.Image (riscvMulFieldDelta)

set_option maxRecDepth 20000
set_option maxHeartbeats 14000000

structure FieldCallerMemory (base : Addr) (initial s : CPU) : Prop where
  stackPosition : s.reg 2#5 = initial.reg 2#5 - 448#64
  originalPointPointer : s.reg 9#5 = initial.reg 10#5
  stackAligned : (initial.reg 2#5).toNat % 16 = 0
  pointAligned : (initial.reg 10#5).toNat % 8 = 0
  stackValid : (fullStack initial).Valid
  pointValid : (originalPoint initial).Valid
  betaValid : (betaLiteral base).Valid
  pointApart : (fullStack initial).Disjoint (originalPoint initial)
  betaApart : (fullStack initial).Disjoint (betaLiteral base)
  stackRead : ∀ p, (fullStack initial).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (fullStack initial).Contains p → s.mem.canWrite p 1 = true
  pointRead : ∀ p, (originalPoint initial).Contains p → s.mem.canRead p 1 = true
  betaRead : ∀ p, (betaLiteral base).Contains p → s.mem.canRead p 1 = true

theorem field_read_of_caller {base : Addr} {initial s : CPU} (i : Fin 10) (c : FieldCallerMemory base initial s) :
    (∀ p, (fieldRegion ((fieldSite i).left base s)).Contains p → s.mem.canRead p 1 = true) ∧
    (∀ p, (fieldRegion ((fieldSite i).right base s)).Contains p → s.mem.canRead p 1 = true) := by
  have readStack {addr : Addr} (atStack : fieldStackAddress s addr) :
      ∀ p, (fieldRegion addr).Contains p → s.mem.canRead p 1 = true := by
    obtain ⟨offset,fits,_,rfl⟩ := atStack
    rw [work_field_slice c.stackPosition offset]
    intro p inside
    exact c.stackRead p (slice_inside _ _ _ c.stackValid (by change 2048 + offset + 48 ≤ 2496; omega) (by decide) p inside)
  have readInput {addr : Addr} (atPoint : fieldPointAddress s addr) :
      ∀ p, (fieldRegion addr).Contains p → s.mem.canRead p 1 = true := by
    obtain ⟨offset,fits,_,rfl⟩ := atPoint
    rw [point_field_slice c.originalPointPointer offset]
    intro p inside
    exact c.pointRead p (slice_inside _ _ _ c.pointValid fits (by decide) p inside)
  obtain ⟨left,right,_⟩ := field_address_cases i base s
  refine ⟨left.elim readStack readInput,?_⟩
  rcases right with scratch | input | literal
  · exact readStack scratch
  · exact readInput input
  · rw [literal]
    exact c.betaRead

namespace Product

open Crypto.BlsFpMul.RISCV64.StandardCall
  (Call Footprints scope codeRegion leftRegion rightRegion constantRegion poolAddress)

private abbrev baseAt (base : Addr) (initial : CPU) := (productAnchor base initial).pc

structure FixedResources (base : Addr) (initial s : CPU) : Prop where
  codeAligned : base.toNat % 8 = 0
  code : loaded Crypto.BlsFpMul.Standard.riscvInstructions (baseAt base initial) s
  codeValid : (codeRegion (baseAt base initial)).Valid
  executable : s.mem.canExec (baseAt base initial) (codeRegion (baseAt base initial)).bytes = true
  codeApart : (fullStack initial).Disjoint (codeRegion (baseAt base initial))
  poolValid : (constantRegion (productAnchor base initial)).Valid
  poolAligned : (constantRegion (productAnchor base initial)).base.toNat % 8 = 0
  poolApart : (fullStack initial).Disjoint (constantRegion (productAnchor base initial))
  poolRead : ∀ p, (constantRegion (productAnchor base initial)).Contains p → s.mem.canRead p 1 = true
  constants : readLimbs s.mem (poolAddress (productAnchor base initial)) = modulusWords
  inverse : s.mem.read64 (poolAddress (productAnchor base initial) + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def call_of_geometry {base : Addr} {initial s child : CPU} {i : Fin 10}
    (entry : FieldEntry i base s child) (site : i.val < 9)
    (caller : FieldCallerMemory base initial s)
    (fixed : FixedResources base initial s)
    (rightBound : (readLimbs child.mem (child.reg 11#5)).value < modulus) : Call (baseAt base initial) := by
  have position : child.pc = (productAnchor base initial).pc := by
    have target : fieldTarget i = riscvMulFieldDelta := by
      unfold fieldTarget
      rw [if_neg (by omega)]
    exact entry.pc.trans (by rw [target]; rfl)
  have stack : child.reg 2#5 = initial.reg 2#5 - 448#64 := entry.stack.trans caller.stackPosition
  have stackAlign : (child.reg 2#5).toNat % 16 = 0 := by
    have originalAlign := caller.stackAligned
    rw [stack]
    bv_omega
  have stackBeforeAligned : (s.reg 2#5).toNat % 16 = 0 := by
    rw [← show child.reg 2#5 = s.reg 2#5 from entry.stack]
    exact stackAlign
  have pointAligned : (s.reg 9#5).toNat % 8 = 0 := by rw [caller.originalPointPointer]; exact caller.pointAligned
  have codeAlign : (baseAt base initial).toNat % 2 = 0 := by
    change (base + 41056#64).toNat % 2 = 0
    have h := fixed.codeAligned
    bv_omega
  have linkAlign : (child.reg 1).toNat % 2 = 0 := by
    rw [entry.link]
    have aligned := fixed.codeAligned
    have even : (BitVec.ofNat 64 (fieldCallOffset i + 4)).toNat % 2 = 0 := by fin_cases i <;> decide
    bv_omega
  have outReg : child.reg 12 = (fieldSite i).output s := entry.output
  have leftReg : child.reg 10 = (fieldSite i).left base s := entry.left
  have rightReg : child.reg 11 = (fieldSite i).right base s := entry.right
  have l : leftRegion child = fieldRegion ((fieldSite i).left base s) := by unfold leftRegion fieldRegion; rw [leftReg]
  have r : rightRegion child = fieldRegion ((fieldSite i).right base s) := by unfold rightRegion fieldRegion; rw [rightReg]
  have o : Crypto.BlsFpMul.RISCV64.StandardCall.resultRegion child = fieldRegion ((fieldSite i).output s) := by
    unfold Crypto.BlsFpMul.RISCV64.StandardCall.resultRegion fieldRegion
    rw [outReg]
  have pool : constantRegion child = constantRegion (productAnchor base initial) := by simp [constantRegion,poolAddress,position]
  have validity := field_region_valid (i := i) caller.stackPosition
    caller.originalPointPointer caller.stackValid caller.pointValid caller.betaValid
  have alignment := field_region_aligned (i := i) stackBeforeAligned pointAligned fixed.codeAligned
  have outputApart := field_output_separates i caller.stackPosition caller.originalPointPointer
    caller.stackValid caller.pointValid caller.pointApart caller.betaApart
  have stackApart := product_stack_separates entry caller.stackPosition caller.originalPointPointer
    caller.stackValid caller.pointValid caller.pointApart caller.betaApart
  have rights := field_read_of_caller i caller
  have childStack (p) (h : (stackRegion child).Contains p) : (fullStack initial).Contains p :=
    product_stack_inside stack caller.stackValid p h
  have childOutput := (field_operands_embedded caller.stackPosition caller.originalPointPointer entry.toFieldArguments
    caller.stackValid caller.pointValid).2.2
  have footprint : Footprints child := by
    refine ⟨?_,o.symm ▸ validity.2.2,l.symm ▸ validity.1,r.symm ▸ validity.2.1,pool.symm ▸ fixed.poolValid,
      o.symm ▸ stackApart.2.2,l.symm ▸ stackApart.1,r.symm ▸ stackApart.2.1,?_,?_,?_⟩
    · rw [product_stack_slice stack]
      exact slice_valid _ _ _ caller.stackValid (by change 1968 + 80 ≤ 2496; decide) (by decide)
    · intro p h
      exact fixed.poolApart p ⟨childStack p h.1,pool ▸ h.2⟩
    · rw [o,l]; exact outputApart.1
    · rw [o,r]; exact outputApart.2
  have separated (p) (owned : (scope (baseAt base initial) child).exclusive p) :
      ¬ (scope (baseAt base initial) child).shared p := by
    intro shared
    have inside : (fullStack initial).Contains p := owned.elim (childOutput p) (childStack p)
    rcases shared with code | constants | operands
    · exact fixed.codeApart p ⟨inside,code⟩
    · exact fixed.poolApart p ⟨inside,pool ▸ constants⟩
    · rcases owned with out | stk
      · exact operands.2 out
      · exact operands.1.elim
          (fun left => footprint.leftSeparate p ⟨stk,left⟩) (fun right => footprint.rightSeparate p ⟨stk,right⟩)
  refine {
    cpu := child, pc := position, code := ?_, codeValid := fixed.codeValid, codeAlign := codeAlign,
    executable := entry.memory.symm ▸ fixed.executable, regions := footprint, separated := separated,
    stackAlign := stackAlign, linkAlign := linkAlign, leftAlign := ?_, rightAlign := ?_, resultAlign := ?_,
    constantsAlign := pool.symm ▸ fixed.poolAligned, leftRead := ?_, rightRead := ?_,
    constantsRead := ?_, resultWrite := ?_, stackRead := ?_, stackWrite := ?_,
    constants := ?_, inverse := ?_, rightBound := rightBound }
  · unfold loaded
    rw [entry.memory]
    exact fixed.code
  · rw [l]; exact alignment.1
  · rw [r]; exact alignment.2.1
  · rw [o]; exact alignment.2.2
  · rw [entry.memory,l]; exact rights.1
  · rw [entry.memory,r]; exact rights.2
  · rw [entry.memory,pool]; exact fixed.poolRead
  · exact fun p h => entry.memory.symm ▸ caller.stackWrite p (childOutput p h)
  · exact fun p h => entry.memory.symm ▸ caller.stackRead p (childStack p h)
  · exact fun p h => entry.memory.symm ▸ caller.stackWrite p (childStack p h)
  · rw [entry.memory,poolAddress,position]; exact fixed.constants
  · rw [entry.memory,poolAddress,position]; exact fixed.inverse

#print axioms call_of_geometry

end Product

namespace Sum

open Crypto.BlsFpAdd.RISCV64.Standard
  (Call codeRegion entryConstantAddr leftRegion rightRegion modulusRegion Readable)
open Crypto.BlsG1InSubgroup.Image (riscvAddFieldDelta)

structure FixedResources (base : Addr) (initial s : CPU) : Prop where
  codeAligned : base.toNat % 8 = 0
  code : Crypto.P256.ModAdd.RISCV64.Linked.Loaded Crypto.BlsFpAdd.StandardImage.riscvInstructions (sumBase base) s.mem
  codeValid : (codeRegion (sumBase base)).Valid
  executable : s.mem.canExec (sumBase base) (codeRegion (sumBase base)).bytes = true
  codeApart : (fullStack initial).Disjoint (codeRegion (sumBase base))
  poolAligned : (entryConstantAddr (sumBase base)).toNat % 8 = 0
  poolApart : (fullStack initial).Disjoint (modulusRegion (sumBase base))
  pool : Readable (modulusRegion (sumBase base)) s.mem
  constants : readLimbs s.mem (entryConstantAddr (sumBase base)) = modulusWords

def call_of_geometry {base : Addr} {initial s child : CPU} {i : Fin 10}
    (entry : FieldEntry i base s child) (site : i.val = 9)
    (caller : FieldCallerMemory base initial s)
    (fixed : FixedResources base initial s)
    (leftBound : (readLimbs child.mem (child.reg 10#5)).value < modulus)
    (rightBound : (readLimbs child.mem (child.reg 11#5)).value < modulus) : Call (sumBase base) := by
  have position : child.pc = sumBase base := by
    have target : fieldTarget i = riscvAddFieldDelta := by simp [fieldTarget,site]
    exact entry.pc.trans (by rw [target]; rfl)
  have stackAlign : (s.reg 2#5).toNat % 16 = 0 := by
    have originalAlign := caller.stackAligned
    rw [caller.stackPosition]
    bv_omega
  have pointAligned : (s.reg 9#5).toNat % 8 = 0 := by rw [caller.originalPointPointer]; exact caller.pointAligned
  have codeAlign : (sumBase base).toNat % 2 = 0 := by
    change (base + 40112#64).toNat % 2 = 0
    have h := fixed.codeAligned
    bv_omega
  have linkAlign : (child.reg 1#5).toNat % 2 = 0 := by
    rw [show child.reg 1#5 = _ from entry.link]
    have aligned := fixed.codeAligned
    have even : (BitVec.ofNat 64 (fieldCallOffset i + 4)).toNat % 2 = 0 := by fin_cases i <;> decide
    bv_omega
  have l : leftRegion child = fieldRegion ((fieldSite i).left base s) := by
    unfold leftRegion fieldRegion
    rw [show child.reg 10#5 = _ from entry.left]
  have r : rightRegion child = fieldRegion ((fieldSite i).right base s) := by
    unfold rightRegion fieldRegion
    rw [show child.reg 11#5 = _ from entry.right]
  have o : Crypto.BlsFpAdd.RISCV64.Standard.resultRegion child = fieldRegion ((fieldSite i).output s) := by
    unfold Crypto.BlsFpAdd.RISCV64.Standard.resultRegion fieldRegion
    rw [show child.reg 12#5 = _ from entry.output]
  have validity := field_region_valid (i := i) caller.stackPosition
    caller.originalPointPointer caller.stackValid caller.pointValid caller.betaValid
  have alignment := field_region_aligned (i := i) stackAlign pointAligned fixed.codeAligned
  have outputApart := field_output_separates i caller.stackPosition caller.originalPointPointer
    caller.stackValid caller.pointValid caller.pointApart caller.betaApart
  have rights := field_read_of_caller i caller
  have childOutput := (field_operands_embedded caller.stackPosition caller.originalPointPointer entry.toFieldArguments
    caller.stackValid caller.pointValid).2.2
  refine {
    cpu := child, pc := position, code := entry.memory.symm ▸ fixed.code, baseAligned := codeAlign,
    stackAligned := by rw [show child.reg 2#5 = _ from entry.stack]; exact stackAlign,
    returnAligned := linkAlign, resultAligned := ?_, leftAligned := ?_, rightAligned := ?_, modulusAligned := fixed.poolAligned,
    codeValid := fixed.codeValid, resultValid := o.symm ▸ validity.2.2, separateLeft := ?_, separateRight := ?_,
    separateCode := fun p h => fixed.codeApart p ⟨childOutput p h.1,h.2⟩,
    separateModulus := fun p h => fixed.poolApart p ⟨childOutput p h.1,h.2⟩,
    left := ?_, right := ?_, modulus := entry.memory.symm ▸ fixed.pool,
    constantsMatch := entry.memory.symm ▸ fixed.constants, executable := entry.memory.symm ▸ fixed.executable,
    writable := fun p h => entry.memory.symm ▸ caller.stackWrite p (childOutput p h),
    leftBound := leftBound, rightBound := rightBound }
  · rw [show child.reg 12#5 = _ from entry.output]; exact alignment.2.2
  · rw [show child.reg 10#5 = _ from entry.left]; exact alignment.1
  · rw [show child.reg 11#5 = _ from entry.right]; exact alignment.2.1
  · rw [o,l]; exact outputApart.1
  · rw [o,r]; exact outputApart.2
  · rw [entry.memory,l]
    exact ⟨validity.1,rights.1⟩
  · rw [entry.memory,r]
    exact ⟨validity.2.1,rights.2⟩

#print axioms call_of_geometry

end Sum

end Crypto.BlsG1InSubgroup.RISCV64
