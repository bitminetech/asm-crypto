import Proofs.BlsFp12Frobenius.X86CallGrants
import Proofs.BlsFp2Mul.X86OuterFrame

namespace Crypto.BlsFp12Frobenius.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp6Mul (product product_reference)
open Crypto.BlsFp6Mul.X86_64 (restrict restricted restriction_subset transferred_code local_read local_write multiply_weaken representative_words)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg.ARM64 (readWords)

structure MultiplyReady (base : Val) (initial : Cpu) (s : Cpu) (i : Fin 6) : Prop where
  pc : s.rip = multiplySite base
  live : s.ms = none
  src : s.regs.get .rsi = scratch initial
  dst : s.regs.get .rdi = laneAddr (output initial) i
  factor : s.regs.get .rdx = laneAddr (powers base) (degree i)
  stack : s.regs.get .rsp = scratch initial - 8#64
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  code : ∀ im : Image, loaded im.bytes (im.base base) s
  tempCanonical : (readFp2 (byteView s.mem) (scratch initial)).canonical
  powerValue : readFp2 (byteView s.mem) (laneAddr (powers base) (degree i)) = table (degree i)
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  modulus : readWords (byteView s.mem) (Table.region base .pool).base = BlsFpNeg.modulusWords
  inverse : s.mem.readSize .q ((Table.region base .pool).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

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
    (ready : MultiplyReady base c.cpu s i) : BlsFp2Mul.X86_64.Invocation (multiplySite base) := by
  let sc := BlsFp2Mul.X86_64.parameters s
  let auth := restrict c.authority sc
  have ri (j : BlsFp2Mul.X86_64.Image) : BlsFp2Mul.X86_64.imageRegion s j = (Image.multiply j).region base := by
    cases j <;> simp only [BlsFp2Mul.X86_64.imageRegion, Image.region, Image.base, Image.bytes,
      BlsFp2Mul.X86_64.Image.address, ready.pc]
  have ru : BlsFp2Mul.X86_64.outputRegion s = fp2Region (laneAddr (output c.cpu) i) := by
    simp only [BlsFp2Mul.X86_64.outputRegion, fp2Region, ready.dst]
  have ra : BlsFp2Mul.X86_64.leftRegion s = temporary c.cpu := by
    simp only [BlsFp2Mul.X86_64.leftRegion, temporary_region, fp2Region, ready.src]
  have rb : BlsFp2Mul.X86_64.rightRegion s = fp2Region (laneAddr (powers base) (degree i)) := by
    simp only [BlsFp2Mul.X86_64.rightRegion, fp2Region, ready.factor]
  have rs := callee_stack ready.stack
  have rl := callee_link ready.stack
  have rt : BlsFp2Mul.X86_64.poolRegion s = Table.region base .pool := by
    simp only [BlsFp2Mul.X86_64.poolRegion, Table.region, ready.pc]
  have sValid := slice_valid (child c.cpu) 0 312 (child_valid c) (by change 312 ≤ 320; decide) (by decide)
  have lValid := slice_valid (child c.cpu) 312 8 (child_valid c) (by change 320 ≤ 320; decide) (by decide)
  have st (p : Val) : (slice (child c.cpu) 0 312).Contains p → (child c.cpu).Contains p :=
    slice_inside _ 0 312 (child_valid c) (by change 312 ≤ 320; decide) (by decide) p
  have ln (p : Val) : (slice (child c.cpu) 312 8).Contains p → (child c.cpu).Contains p :=
    slice_inside _ 312 8 (child_valid c) (by change 320 ≤ 320; decide) (by decide) p
  have dstHeld := lane_inside c.outputValid i
  have pFit : (BlsFp12Mul.whole (powers base)).Valid := c.tableValid .powers
  have factorHeld := lane_inside pFit (degree i)
  have operand {p : Val}
      (h : (BlsFp2Mul.X86_64.leftRegion s).Contains p ∨ (BlsFp2Mul.X86_64.rightRegion s).Contains p) :
      sc.protected p := by
    by_cases out : (BlsFp2Mul.X86_64.outputRegion s).Contains p
    · exact .inr (.inl out)
    · exact .inl (.inr (.inr (.inr ⟨h, out⟩)))
  have img (j : BlsFp2Mul.X86_64.Image) : j.address s = (Image.multiply j).base base := congrArg Region.base (ri j)
  have innerPlace : BlsFp2Mul.X86_64.Placed s s auth := by
    constructor
    · intro j; rw [img]; exact ready.code (.multiply j)
    · intro j
      rw [img]
      apply transferred_code (c.executeImage (.multiply j))
      intro p fits
      exact .inl (.inl ⟨j, by rw [ri]; exact caller_region_contains_offset _ (c.codeValid (.multiply j)) p fits⟩)
  refine {
    cpu := s
    authority := auth
    pc := ready.pc
    live := ready.live
    placed := innerPlace
    scopeAuthority := restricted c.authority sc
    wx := fun p ex wr => c.wx p ex.1 wr.1
    codeValid := fun j => (ri j).symm ▸ c.codeValid (.multiply j)
    leftValid := ra.symm ▸ temporary_valid c
    rightValid := rb.symm ▸ lane_valid pFit _
    outputValid := ru.symm ▸ lane_valid c.outputValid _
    stackValid := rs.symm ▸ sValid
    linkValid := rl.symm ▸ lValid
    poolValid := rt.symm ▸ c.tableValid .pool
    stackCode := by intro j; rw [rs, ri]; exact fun p h => c.stackCode (.multiply j) p ⟨child_inside c p (st p h.1), h.2⟩
    outputCode := by intro j; rw [ru, ri]; exact fun p h => c.outputCode (.multiply j) p ⟨dstHeld p h.1, h.2⟩
    stackLeft := by rw [rs, ra]; exact fun p h => temporary_child c p ⟨st p h.1, h.2⟩
    stackRight := by rw [rs, rb]; exact fun p h => c.stackTable .powers p ⟨child_inside c p (st p h.1), factorHeld p h.2⟩
    stackOutput := by rw [rs, ru]; exact fun p h => c.stackOutput p ⟨child_inside c p (st p h.1), dstHeld p h.2⟩
    stackLink := by
      rw [rs, rl]
      exact slices_disjoint _ 0 312 312 8 (child_valid c)
        (by decide) (by change 320 ≤ 320; decide) (by decide) (by decide)
    stackPool := by rw [rs, rt]; exact fun p h => c.stackTable .pool p ⟨child_inside c p (st p h.1), h.2⟩
    outputLink := by rw [ru, rl]; exact fun p h => c.stackOutput p ⟨child_inside c p (ln p h.2), dstHeld p h.1⟩
    outputPool := by rw [ru, rt]; exact fun p h => c.outputTable .pool p ⟨dstHeld p h.1, h.2⟩
    aliasLeft := Or.inr (by rw [ru, ra]; exact fun p h => c.stackOutput p ⟨temporary_inside c p h.2, dstHeld p h.1⟩)
    aliasRight := Or.inr (by rw [ru, rb]; exact fun p h => c.outputTable .powers p ⟨dstHeld p h.1, factorHeld p h.2⟩)
    readLeft := local_read (ra.symm ▸ fun p h => c.stackRead p (temporary_inside c p h)) (fun _ h => operand (.inl h))
    readRight := local_read (rb.symm ▸ fun p h => c.tableRead .powers p (factorHeld p h)) (fun _ h => operand (.inr h))
    readStack := local_read (rs.symm ▸ fun p h => c.stackRead p (child_inside c p (st p h))) (fun _ h => .inr (.inr h))
    writeStack := local_write (rs.symm ▸ fun p h => c.stackWrite p (child_inside c p (st p h))) (fun _ h => .inr h)
    readPool := local_read (rt.symm ▸ c.tableRead .pool) (fun _ h => .inl (.inr (.inl h)))
    readLink := local_read (rl.symm ▸ fun p h => c.stackRead p (child_inside c p (ln p h))) (fun _ h => .inl (.inr (.inr (.inl h))))
    writeOutput := local_write (ru.symm ▸ fun p h => c.outputWrite p (dstHeld p h)) (fun _ h => .inl h)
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
    modulusValue := by rw [rt]; exact ready.modulus
    inverseValue := by rw [rt]; exact ready.inverse
  }
  · intro site
    change X86.canonical (BlsFp2Mul.X86_64.Image.wrapper.address s + BitVec.ofNat 64 (site.x86Offset + 5)) = true
    exact ((innerPlace.code .wrapper).code _ (by cases site <;> decide +kernel)).1
  · intro site
    rw [BlsFp2Mul.X86_64.callee_image]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      ((innerPlace.code (BlsFp2Mul.X86_64.operationImage site.operation)).code 0
        (by cases site <;> decide +kernel)).1

structure MultiplyEffect (s out : Cpu) : Prop where
  value : (readFp2 (byteView out.mem) (s.regs.get .rdi)).values =
    product (readFp2 (byteView s.mem) (s.regs.get .rsi)).values (readFp2 (byteView s.mem) (s.regs.get .rdx)).values
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  frame : ∀ p, ¬(BlsFp2Mul.X86_64.outputRegion s).Contains p → ¬(BlsFp2Mul.X86_64.stackRegion s).Contains p →
    (byteView out.mem).cells p = (byteView s.mem).cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem multiply_effect {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 6)
    (ready : MultiplyReady base c.cpu s i) :
    let out := BlsFp2Mul.X86_64.complete s
    ∃ events, Path base c.authority s events out ∧ MultiplyEffect s out ∧
      BlsFp2Mul.X86_64.CallObservation s (restrict c.authority (BlsFp2Mul.X86_64.parameters s)) events := by
  let inner := multiply_inputs c i ready
  obtain ⟨events, native, result, seen⟩ := BlsFp2Mul.X86_64.full_execution inner
  have head := multiply_weaken (restriction_subset c.authority (BlsFp2Mul.X86_64.parameters s)) native
  have actual : Path base c.authority s events (BlsFp2Mul.X86_64.complete s) := by
    simpa only [List.append_nil] using Path.multiply ready.pc head (.nil _)
  refine ⟨events, actual, ⟨?_, result.returns, result.stack, result.live, result.saved, ?_⟩, seen⟩
  · have numeric := result.value
    change (readFp2 (byteView (BlsFp2Mul.X86_64.complete s).mem) (s.regs.get .rdi)).values =
      BlsFp2Mul.reference (readFp2 (byteView s.mem) (s.regs.get .rsi)).bytes
        (readFp2 (byteView s.mem) (s.regs.get .rdx)).bytes at numeric
    rw [← product_reference, representative_words, representative_words] at numeric
    exact numeric
  · intro p out stk
    apply native.outer_frame (restricted c.authority (BlsFp2Mul.X86_64.parameters s)) p
    exact fun held => held.elim out stk


end Crypto.BlsFp12Frobenius.X86_64
