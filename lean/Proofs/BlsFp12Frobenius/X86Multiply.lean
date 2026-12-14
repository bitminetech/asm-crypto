import Proofs.BlsFp12Frobenius.X86CallGrants
import Proofs.BlsFp2MulStandard.X86Equal

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp6Mul (product product_reference)
open Crypto.BlsFp6Mul.X86_64 (representative_words)
open Crypto.BlsFp2MulStandard.X86_64 (imageAddress imageBytes ImageId clipped clipped_subset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg.ARM64 (readWords)

structure MultiplyReady (base : Val) (initial : Cpu) (s : Cpu) (i : Fin 6) : Prop where
  pc : s.rip = multiplySite base
  live : s.ms = none
  src : s.regs.get .rdi = scratch initial
  dst : s.regs.get .rdx = laneAddr (output initial) i
  factor : s.regs.get .rsi = laneAddr (powers base) (degree i)
  stack : s.regs.get .rsp = scratch initial - 8#64
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  code : ∀ im : Image, loaded im.bytes (im.base base) s
  tempCanonical : (readFp2 (byteView s.mem) (scratch initial)).canonical
  powerValue : readFp2 (byteView s.mem) (laneAddr (powers base) (degree i)) = table (degree i)
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  modulus : ∀ op, readWords (byteView s.mem) (Table.region base (.pool op)).base = BlsFpNeg.modulusWords
  inverse : s.mem.readSize .q ((Table.region base (.pool .multiply)).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

private theorem aligned_lane {p : Val} (h : p.toNat % 8 = 0) (i : Fin 6) :
    (laneAddr p i).toNat % 8 = 0 := by
  rw [laneAddr, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), BitVec.toNat_ofNat,
    Nat.add_mod _ _ 8, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), h]
  have multiple : (96 * i.val) % 8 = 0 := by omega
  simp [multiple]

private theorem aligned_temp {base : Val} (c : Invocation base) : (scratch c.cpu).toNat % 8 = 0 := by
  have orig : (c.cpu.regs.get .rsp).toNat % 8 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), c.stackAligned]
  rw [scratch, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, orig]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
def multiply_inputs {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 6)
    (ready : MultiplyReady base c.cpu s i) : BlsFp2MulStandard.X86_64.Resources hasADX (multiplySite base) := by
  have ri (j : ImageId) : BlsFp2MulStandard.X86_64.imageRegion hasADX s j = (Image.multiply j).region base := by
    simp only [BlsFp2MulStandard.X86_64.imageRegion, Image.region, Image.base, Image.bytes, ready.pc]
  have ru : BlsFp2MulStandard.X86_64.outputRegion s = fp2Region (laneAddr (output c.cpu) i) := by
    simp only [BlsFp2MulStandard.X86_64.outputRegion, fp2Region, ready.dst]
  have ra : BlsFp2MulStandard.X86_64.leftRegion s = temporary c.cpu := by
    simp only [BlsFp2MulStandard.X86_64.leftRegion, temporary_region, fp2Region, ready.src]
  have rb : BlsFp2MulStandard.X86_64.rightRegion s = fp2Region (laneAddr (powers base) (degree i)) := by
    simp only [BlsFp2MulStandard.X86_64.rightRegion, fp2Region, ready.factor]
  have rs := callee_stack ready.stack
  have rl := callee_link ready.stack
  have rt (op) : BlsFp2MulStandard.X86_64.poolRegion hasADX s op = Table.region base (.pool op) := by
    cases op <;> simp only [BlsFp2MulStandard.X86_64.poolRegion, Table.region, ready.pc]
  have sValid := slice_valid (child c.cpu) 0 312 (child_valid c) (by change 312 ≤ 320; decide) (by decide)
  have lValid := slice_valid (child c.cpu) 312 8 (child_valid c) (by change 320 ≤ 320; decide) (by decide)
  have st (p : Val) : (slice (child c.cpu) 0 312).Contains p → (child c.cpu).Contains p :=
    slice_inside _ 0 312 (child_valid c) (by change 312 ≤ 320; decide) (by decide) p
  have ln (p : Val) : (slice (child c.cpu) 312 8).Contains p → (child c.cpu).Contains p :=
    slice_inside _ 312 8 (child_valid c) (by change 320 ≤ 320; decide) (by decide) p
  have dstHeld := lane_inside c.outputValid i
  have pFit : (BlsFp12Mul.whole (powers base)).Valid := c.tableValid .powers
  have factorHeld := lane_inside pFit (degree i)
  have addrAt (id : ImageId) : imageAddress hasADX s.rip id = (Image.multiply id).base base := congrArg Region.base (ri id)
  have executable (id : ImageId) (j : Nat) (fit : j < byteLength (imageBytes hasADX id)) :
      canonical (imageAddress hasADX s.rip id + BitVec.ofNat 64 j) = true ∧
        c.authority.executable (imageAddress hasADX s.rip id + BitVec.ofNat 64 j) := by
    rw [addrAt]; exact (c.executeImage (.multiply id)).code j fit
  refine {
    cpu := s
    authority := c.authority
    pc := ready.pc
    live := ready.live
    loaded := fun id => (addrAt id).symm ▸ ready.code (.multiply id)
    executeCode := executable
    codeValid := fun j => (ri j).symm ▸ c.codeValid (.multiply j)
    leftValid := ra.symm ▸ temporary_valid c
    rightValid := rb.symm ▸ lane_valid pFit _
    outputValid := ru.symm ▸ lane_valid c.outputValid _
    stackValid := rs.symm ▸ sValid
    linkValid := rl.symm ▸ lValid
    poolValid := fun op => (rt op).symm ▸ c.tableValid (.pool op)
    stackCode := by intro j; rw [rs, ri]; exact fun p h => c.stackCode (.multiply j) p ⟨child_inside c p (st p h.1), h.2⟩
    outputCode := by intro j; rw [ru, ri]; exact fun p h => c.outputCode (.multiply j) p ⟨dstHeld p h.1, h.2⟩
    stackLeft := by rw [rs, ra]; exact fun p h => temporary_child c p ⟨st p h.1, h.2⟩
    stackRight := by rw [rs, rb]; exact fun p h => c.stackTable .powers p ⟨child_inside c p (st p h.1), factorHeld p h.2⟩
    stackOutput := by rw [rs, ru]; exact fun p h => c.stackOutput p ⟨child_inside c p (st p h.1), dstHeld p h.2⟩
    stackLink := by
      rw [rs, rl]
      exact slices_disjoint _ 0 312 312 8 (child_valid c)
        (by decide) (by change 320 ≤ 320; decide) (by decide) (by decide)
    stackPool := by intro op; rw [rs, rt]; exact fun p h => c.stackTable (.pool op) p ⟨child_inside c p (st p h.1), h.2⟩
    outputLink := by rw [ru, rl]; exact fun p h => c.stackOutput p ⟨child_inside c p (ln p h.2), dstHeld p h.1⟩
    outputPool := by intro op; rw [ru, rt]; exact fun p h => c.outputTable (.pool op) p ⟨dstHeld p h.1, h.2⟩
    outputLeft := (by rw [ru, ra]; exact fun p h => c.stackOutput p ⟨temporary_inside c p h.2, dstHeld p h.1⟩)
    outputRight := (by rw [ru, rb]; exact fun p h => c.outputTable .powers p ⟨dstHeld p h.1, factorHeld p h.2⟩)
    readLeft := ra.symm ▸ fun p h => c.stackRead p (temporary_inside c p h)
    readRight := rb.symm ▸ fun p h => c.tableRead .powers p (factorHeld p h)
    readStack := rs.symm ▸ fun p h => c.stackRead p (child_inside c p (st p h))
    writeStack := rs.symm ▸ fun p h => c.stackWrite p (child_inside c p (st p h))
    readPool := fun op => (rt op).symm ▸ c.tableRead (.pool op)
    readLink := rl.symm ▸ fun p h => c.stackRead p (child_inside c p (ln p h))
    writeOutput := ru.symm ▸ fun p h => c.outputWrite p (dstHeld p h)
    leftCanonical := by rw [ra, temporary_base]; exact ready.tempCanonical
    rightCanonical := by
      rw [rb]
      change (readFp2 (byteView s.mem) (laneAddr (powers base) (degree i))).canonical
      rw [ready.powerValue]
      exact table_canonical (degree i)
    leftAligned := by rw [ra, temporary_base]; exact aligned_temp c
    rightAligned := by rw [rb]; exact aligned_lane c.powersAligned _
    outputAligned := by rw [ru]; exact aligned_lane c.outputAligned _
    stackAligned := ready.stackAligned
    returnCanonical := ready.returnCanonical
    localCanonical := ?_
    calleeCanonical := ?_
    modulusValue := by intro op; rw [rt]; exact ready.modulus op
    inverseValue := by rw [rt]; exact ready.inverse
  }
  · intro site
    have bound : site.x86Offset + 5 < byteLength (imageBytes hasADX .wrapper) := by
      cases mode : hasADX <;> cases site <;> (try simp only [mode]) <;> decide +kernel
    exact (executable .wrapper _ bound).1
  · have image_zero (id : ImageId) (fit : 0 < byteLength (imageBytes hasADX id)) :
        canonical (imageAddress hasADX s.rip id) = true := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (executable id 0 fit).1
    have scalar : canonical (Crypto.BlsFp2MulStandard.X86_64.callee hasADX .cross s.rip) = true := by
      cases mode : hasADX
      · have fit : 0 < byteLength (imageBytes hasADX .mul) := by
          simp only [imageBytes, Crypto.BlsFp2SquareStandard.X86_64.imageBytes, mode, if_false, if_true]
          have firstByte : Crypto.BlsFpMul.Standard.x86Instructions =
              #[0x53] :: Crypto.BlsFpMul.Standard.x86Instructions.tail := rfl
          rw [firstByte]
          change 0 < (0x53 :: List.flatMap Array.toList Crypto.BlsFpMul.Standard.x86Instructions.tail).length
          exact Nat.zero_lt_succ _
        have atImage := image_zero .mul fit
        simpa only [imageAddress, mode] using atImage
      · have fit : 0 < byteLength (imageBytes hasADX .adx) := by
          simp only [imageBytes, Crypto.BlsFp2SquareStandard.X86_64.imageBytes, mode, if_false, if_true]
          have firstByte : Crypto.BlsFpMul.Standard.x86ADXInstructions =
              #[0x53] :: Crypto.BlsFpMul.Standard.x86ADXInstructions.tail := rfl
          rw [firstByte]
          change 0 < (0x53 :: List.flatMap Array.toList Crypto.BlsFpMul.Standard.x86ADXInstructions.tail).length
          exact Nat.zero_lt_succ _
        have atImage := image_zero .adx fit
        simpa only [imageAddress, mode] using atImage
    intro site
    cases site with
      | leftSum | rightSum => exact image_zero .add (by change 0 < Nat.succ _; omega)
      | crossMinusLow | imaginary | real => exact image_zero .sub (by change 0 < Nat.succ _; omega)
      | cross | low | high => exact scalar

def childAuthority (a : Authority) (s : Cpu) : Authority :=
  ⟨fun p => a.readable p ∧ (BlsFp2MulStandard.X86_64.parameters hasADX s).protected p,
    fun p => a.writable p ∧ (BlsFp2MulStandard.X86_64.parameters hasADX s).exclusive p,
    fun p => a.executable p ∧ ∃ id : ImageId, (BlsFp2MulStandard.X86_64.imageRegion hasADX s id).Contains p⟩

structure MultiplyEffect (s out : Cpu) : Prop where
  value : (readFp2 (byteView out.mem) (s.regs.get .rdx)).values =
    product (readFp2 (byteView s.mem) (s.regs.get .rdi)).values (readFp2 (byteView s.mem) (s.regs.get .rsi)).values
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  frame : ∀ p, ¬(BlsFp2MulStandard.X86_64.outputRegion s).Contains p → ¬(BlsFp2MulStandard.X86_64.stackRegion s).Contains p →
    (byteView out.mem).cells p = (byteView s.mem).cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem multiply_effect {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 6)
    (ready : MultiplyReady base c.cpu s i) :
    let out := BlsFp2MulStandard.X86_64.complete hasADX s
    ∃ events, Path base c.authority s events out ∧ MultiplyEffect s out ∧
      BlsFp2MulStandard.X86_64.CallObservation hasADX s (childAuthority c.authority s) events := by
  let inputCall := multiply_inputs c i ready
  let inner := clipped inputCall
  have cpu : inner.cpu = s := rfl
  obtain ⟨events, native, result, seen⟩ := BlsFp2MulStandard.X86_64.full_execution inner
  have head := BlsFp2MulStandard.X86_64.widen_serial (clipped_subset inputCall) native
  rw [cpu] at head seen
  have actual : Path base c.authority s events (BlsFp2MulStandard.X86_64.complete hasADX s) := by
    simpa only [List.append_nil] using Path.multiply ready.pc head (.nil _)
  refine ⟨events, actual, ⟨?_, result.returns, result.stack, result.live, result.status, result.saved, ?_⟩, seen⟩
  · have numeric := result.value
    rw [cpu] at numeric
    have src : (readFp2 (byteView s.mem) (s.regs.get .rdi)).canonical := by rw [ready.src]; exact ready.tempCanonical
    have factor : (readFp2 (byteView s.mem) (s.regs.get .rsi)).canonical := by
      rw [ready.factor, ready.powerValue]; exact table_canonical _

    change (readFp2 (byteView (BlsFp2MulStandard.X86_64.complete hasADX s).mem) (s.regs.get .rdx)).values =
      BlsFp2MulStandard.ethlibReference (readFp2 (byteView s.mem) (s.regs.get .rdi)).bytes
        (readFp2 (byteView s.mem) (s.regs.get .rsi)).bytes at numeric
    rw [BlsFp2MulStandard.ethlib_agreement _ _
       (by rw [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words]; exact src.1)
       (by rw [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words]; exact src.2)
       (by rw [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words]; exact factor.1)
       (by rw [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words]; exact factor.2),
      ← product_reference, representative_words, representative_words] at numeric
    exact numeric
  · intro p out stk
    apply BlsFp2MulStandard.X86_64.outer_frame native inner.scopeAuthority p
    exact fun held => held.elim out stk


end Crypto.BlsFp12Frobenius.X86_64
