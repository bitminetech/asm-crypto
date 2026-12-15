import Proofs.BlsG2Add.X86Context
import Proofs.BlsFp2SubStandard.X86Equal

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Add.X86_64.Sub

open Crypto.BlsG2Double (Callee residue pointRegion)

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 Event savedReg)
open Crypto.BlsFp6Mul (reduced subtract)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (disclosure_region_offset)
open Crypto.BlsFp2SubStandard.X86_64
  (Call Run childBase wrapperRegion scalarRegion pool left right dst frame outerLink native
    lane coefficientValues resultWords build_run events)
open Crypto.Keccak256 (byteLength)

abbrev entry (base : Val) : Val := base + BitVec.ofInt 64 x86DoubleDelta + BitVec.ofInt 64 (BlsG2Double.X86_64.Callee.delta hasADX .sub)

theorem pool_link (base : Val) : pool hasADX (entry base) = arithmeticPool base .subtract := by
  change (⟨childBase hasADX (entry base) +
    BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.x86ModulusOffset, 48⟩ : Region) = _
  have offset (sha : Bool) : BitVec.ofInt 64 (BlsG2Double.X86_64.Callee.delta sha .sub) +
      childBase sha 0#64 + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.x86ModulusOffset =
      62120#64 := by cases sha <;> decide +kernel
  have atBase (sha : Bool) (b : Val) : childBase sha b = b + childBase sha 0#64 := by
    cases sha <;> simp [childBase]
  rw [atBase]
  simp only [entry, arithmeticPool, BlsG2Double.X86_64.arithmeticPool, BitVec.add_assoc] at *
  rw [offset hasADX]

private theorem words_eq (s : Cpu) (b : Val) : memoryWords s b = readWords (byteView s.mem) b := by
  simp only [memoryWords, readWords, byteView_read64]

private theorem spans {base : Val} (c : Invocation base) (image : Image) :
    CanRead (imageRegion c.cpu image) {c.authority with readable := c.authority.executable} := by
  intro p hit
  obtain ⟨i, addr⟩ := disclosure_region_offset _ _ hit
  rw [addr]
  exact (c.codeRights image).code i.val i.isLt

def invocation {base : Val} (c : Invocation base) {s : Cpu}
    (placed : Placed c.cpu s) (ctx : Context base s)
    (i : Fin 11) (a b : Operand) (go : Located base c.cpu s ⟨.sub, i, a, b⟩)
    (fresh : (⟨.sub, i, a, b⟩ : Stage).fresh)
    (aCan : reduced (operandValue (layout c.cpu) (byteView s.mem) a))
    (bCan : reduced (operandValue (layout c.cpu) (byteView s.mem) b)) : Call hasADX (entry base) := by
  have regions := short_regions go 32 (by decide)
  have d : dst s = workSlot (layout c.cpu) i := regions.dest
  have l : left s = operandRegion (layout c.cpu) a := regions.left
  have r : right s = operandRegion (layout c.cpu) b := regions.right (by simp [Stage.callee])
  have f : frame s = shortFrame c.cpu 32 := regions.stack
  have q : outerLink s = callSlot c.cpu := regions.link
  have cp : (BlsG2Double.X86_64.anchor (doubleAnchor c.cpu) .sub).rip = entry base := by simp only [BlsG2Double.X86_64.anchor, doubleAnchor, c.pc, entry]
  have wrap : wrapperRegion (entry base) = imageRegion c.cpu (Image.child (.subtract .wrapper)) := by
    unfold imageRegion Image.addr BlsG2Double.X86_64.Image.addr
    rw [cp]
    unfold wrapperRegion
    congr 1
    exact (Crypto.BlsFp2SubStandard.X86_64.wrapper_code_size hasADX).symm
  have inner : scalarRegion hasADX (entry base) = imageRegion c.cpu (Image.child (.subtract .sub)) := by
    unfold imageRegion Image.addr BlsG2Double.X86_64.Image.addr scalarRegion
    rw [cp]
    rfl
  have onFrame (p : Val) (h : (frame s).Contains p) : (layout c.cpu).spill.Contains p :=
    short_inside c 32 (by decide) (by decide) p (f ▸ h)
  have onDest (p : Val) (h : (dst s).Contains p) : (stackRegion c.cpu).Contains p :=
    work_inside c p (workSlot_inside (layout_valid c) i p (d ▸ h))
  have onLink (p : Val) (h : (outerLink s).Contains p) : (layout c.cpu).spill.Contains p :=
    short_link_inside c p (q ▸ h)
  have safe : 32 ≤ (s.regs.get .rsp).toNat := by
    rw [go.stack]
    have valid := c.stackValid
    change (c.cpu.regs.get .rsp - 2456#64).toNat + 2456 ≤ 2^64 at valid
    have room : (c.cpu.regs.get .rsp - 2456#64).toNat + 1336 < 2^64 := by omega
    change 32 ≤ (c.cpu.regs.get .rsp - 1112#64 - 8#64).toNat
    rw [show c.cpu.regs.get .rsp - 1112#64 - 8#64 = (c.cpu.regs.get .rsp - 2456#64) + 1336#64 by bv_omega,
      BitVec.toNat_add]
    change 32 ≤ ((c.cpu.regs.get .rsp - 2456#64).toNat + 1336) % 2^64
    rw [Nat.mod_eq_of_lt room]
    omega
  refine {
    cpu := s
    authority := c.authority
    pc := (child_pc go)
    live := go.live
    wrapperLoaded := by simpa only [Image.bytes, BlsG2Double.X86_64.Image.bytes, Image.addr, BlsG2Double.X86_64.Image.addr, cp,
      Crypto.BlsFp2SubStandard.X86_64.imageBytes, Crypto.BlsFp2SubStandard.X86_64.imageAddress]
      using placed.images (Image.child (.subtract .wrapper))
    scalarLoaded := by simpa only [Image.bytes, BlsG2Double.X86_64.Image.bytes, Image.addr, BlsG2Double.X86_64.Image.addr, cp,
      Crypto.BlsFp2SubStandard.X86_64.imageBytes, Crypto.BlsFp2SubStandard.X86_64.imageAddress]
      using placed.images (Image.child (.subtract .sub))
    wrapperExtent := wrap.symm ▸ c.codeExtent (Image.child (.subtract .wrapper))
    scalarExtent := inner.symm ▸ c.codeExtent (Image.child (.subtract .sub))
    poolExtent := (pool_link base).symm ▸ c.arithmeticValid .subtract
    stackExtent := f.symm ▸ short_valid c 32 (by decide) (by decide)
    leftExtent := l.symm ▸ (region_operand c a).1
    rightExtent := r.symm ▸ (region_operand c b).1
    dstExtent := d.symm ▸ workSlot_valid (layout_valid c) i
    linkExtent := q.symm ▸ call_slot_valid c
    stackNoWrap := safe
    alignedSP := nested_stack_aligned c go.stack
    alignedLeft := l.symm ▸ operand_aligned c a
    alignedRight := r.symm ▸ operand_aligned c b
    alignedOut := d.symm ▸ operand_aligned c (.temporary i)
    canonicalReturn := go.returnCanonical
    outputLeft := by rw [d, l]; exact operand_disjoint c i a fresh.1
    outputRight := by rw [d, r]; exact operand_disjoint c i b fresh.2
    outputWrapper := fun p h => c.stackCode (Image.child (.subtract .wrapper)) p ⟨onDest p h.1, wrap ▸ h.2⟩
    outputScalar := fun p h => c.stackCode (Image.child (.subtract .sub)) p ⟨onDest p h.1, inner ▸ h.2⟩
    outputPool := fun p h => c.stackArithmetic .subtract p ⟨onDest p h.1, pool_link base ▸ h.2⟩
    outputLink := fun p h => fp2_outside_child c (.temporary i) p ⟨onLink p h.2, show (workSlot (layout c.cpu) i).Contains p from d ▸ h.1⟩
    stackLeft := fun p h => fp2_outside_child c a p ⟨onFrame p h.1, l ▸ h.2⟩
    stackRight := fun p h => fp2_outside_child c b p ⟨onFrame p h.1, r ▸ h.2⟩
    stackDst := fun p h => fp2_outside_child c (.temporary i) p ⟨onFrame p h.1, show (workSlot (layout c.cpu) i).Contains p from d ▸ h.2⟩
    stackWrapper := fun p h => c.stackCode (Image.child (.subtract .wrapper)) p ⟨spill_inside c p (onFrame p h.1), wrap ▸ h.2⟩
    stackScalar := fun p h => c.stackCode (Image.child (.subtract .sub)) p ⟨spill_inside c p (onFrame p h.1), inner ▸ h.2⟩
    stackPool := fun p h => c.stackArithmetic .subtract p ⟨spill_inside c p (onFrame p h.1), pool_link base ▸ h.2⟩
    stackLink := fun p h => shortFrame_link c 32 (by decide) (by decide) p ⟨f ▸ h.1, q ▸ h.2⟩
    execWrapper := fun p h => spans c (Image.child (.subtract .wrapper)) p (wrap ▸ h)
    execScalar := fun p h => spans c (Image.child (.subtract .sub)) p (inner ▸ h)
    readLeft := l.symm ▸ operand_read c a
    readRight := r.symm ▸ operand_read c b
    readPool := (pool_link base).symm ▸ c.readArithmetic .subtract
    readFrame := fun p h => c.readStack p (spill_inside c p (onFrame p h))
    readLink := fun p h => c.readStack p (spill_inside c p (onLink p h))
    writeFrame := fun p h => c.writeStack p (spill_inside c p (onFrame p h))
    writeOut := d.symm ▸ operand_write c i
    modulusMatches := by rw [words_eq, pool_link]; exact ctx.arithmetic .subtract
    canonicalLeft := ?_
    canonicalRight := ?_
  }
  · intro hi
    rw [words_eq, l]
    cases hi
    · change (readWords (byteView s.mem) ((operandRegion (layout c.cpu) a).base + 0#64)).value < _
      rw [BitVec.add_zero]
      exact aCan.1
    · exact aCan.2
  · intro hi
    rw [words_eq, r]
    cases hi
    · change (readWords (byteView s.mem) ((operandRegion (layout c.cpu) b).base + 0#64)).value < _
      rw [BitVec.add_zero]
      exact bCan.1
    · exact bCan.2

theorem execute {base : Val} (c : Invocation base) {s : Cpu}
    (placed : Placed c.cpu s) (ctx : Context base s)
    (i : Fin 11) (a b : Operand) (go : Located base c.cpu s ⟨.sub, i, a, b⟩)
    (fresh : (⟨.sub, i, a, b⟩ : Stage).fresh)
    (aCan : reduced (operandValue (layout c.cpu) (byteView s.mem) a))
    (bCan : reduced (operandValue (layout c.cpu) (byteView s.mem) b)) :
    let child := invocation c placed ctx i a b go fresh aCan bCan
    let out := native hasADX (entry base) s
    ∃ head low middle high tail, Run child head low middle high tail ∧
      Path c.cpu c.authority s (events child head low middle high tail) out ∧
      StageEffect (layout c.cpu) ⟨.sub, i, a, b⟩ (byteView s.mem) (byteView out.mem) ∧
      out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = (layout c.cpu).work ∧
      out.ms = none ∧ (∀ k : Fin 6, out.regs.get (savedReg k) = s.regs.get (savedReg k)) := by
  let child := invocation c placed ctx i a b go fresh aCan bCan
  let out := native hasADX (entry base) s
  have cpu : child.cpu = s := rfl
  have auth : child.authority = c.authority := rfl
  obtain ⟨head, low, middle, high, tail, run⟩ := build_run child
  have serial := run.serial
  have verified := run.verified_result out.mem (by simp only [cpu]; exact fun _ _ => rfl)
  have pc : (entry base) = (BlsG2Double.X86_64.anchor (doubleAnchor c.cpu) .sub).rip := by simp only [entry, BlsG2Double.X86_64.anchor, doubleAnchor, c.pc]
  have route : Path c.cpu c.authority s (events child head low middle high tail) out := by
    have replay := serial.1
    rw [cpu, auth] at replay
    have step := BlsG2Double.X86_64.Path.subtract (child := {s with rip := entry base}) pc replay (.nil _)
    simpa only [List.append_nil] using Path.childSegment step (.nil _)
  have regions := short_regions go 32 (by decide)
  have d : dst s = workSlot (layout c.cpu) i := regions.dest
  have l : left s = operandRegion (layout c.cpu) a := regions.left
  have r : right s = operandRegion (layout c.cpu) b := regions.right (by simp [Stage.callee])
  have f : frame s = shortFrame c.cpu 32 := regions.stack
  refine ⟨head, low, middle, high, tail, run, route, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have values := verified.value
    rw [cpu, d, l, r] at values
    change coefficientValues out (workSlot (layout c.cpu) i) = _ at values
    have e (region : Region) :
        coefficientValues out region = (Crypto.BlsFp6Neg.readFp2 (byteView out.mem) region.base).values := by
      unfold coefficientValues
      simp only [words_eq, lane, Crypto.HMACSHA256.regionSlice,
        Crypto.BlsFp2SubStandard.X86_64.offset, if_pos rfl, Bool.false_eq_true, if_false]
      simp [Crypto.BlsFp6Neg.readFp2, Crypto.BlsFp2Add.Coefficients.values]
    have words (region : Region) :
        resultWords s region = (Crypto.BlsFp6Neg.readFp2 (byteView s.mem) region.base).bytes := by
      unfold resultWords
      simp only [words_eq, lane, Crypto.HMACSHA256.regionSlice,
        Crypto.BlsFp2SubStandard.X86_64.offset, if_pos rfl, Bool.false_eq_true, if_false]
      simp [Crypto.BlsFp6Neg.readFp2, Crypto.BlsFp2Add.Coefficients.bytes]
    rw [e, words, words] at values
    rw [Crypto.BlsFp2SubStandard.ethlib_agreement _ _
      (by rw [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words]; exact aCan.1)
      (by rw [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words]; exact aCan.2)
      (by rw [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words]; exact bCan.1)
      (by rw [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words]; exact bCan.2)] at values
    change (Crypto.BlsFp6Neg.readFp2 (byteView out.mem) (workSlot (layout c.cpu) i).base).values = _
    change _ = subtract (operandValue (layout c.cpu) (byteView s.mem) a)
      (operandValue (layout c.cpu) (byteView s.mem) b)
    change _ = Crypto.BlsFp2Sub.reference _ _ at values
    simp only [Crypto.BlsFp2Sub.reference, Crypto.BlsFpSub.reference,
      Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] at values
    exact values
  · intro p awayChild away
    have same := serial.2 p (by
      change ¬((frame child.cpu).Contains p ∨ (dst child.cpu).Contains p)
      rw [cpu, f, d]
      exact fun hit => hit.elim (fun h => awayChild (short_inside c 32 (by decide) (by decide) p h)) away)
    rw [cpu] at same
    exact congrArg (fun value => some (none, value)) same
  · simpa only [cpu, outerLink] using verified.returns
  · have sp := verified.stack
    rw [cpu] at sp
    change out.regs.get .rsp = s.regs.get .rsp + 8#64 at sp
    rw [sp, go.stack, BitVec.sub_add_cancel]
  · simpa only [cpu] using verified.live
  · intro k
    simpa only [cpu] using verified.saved k

end Crypto.BlsG2Add.X86_64.Sub
