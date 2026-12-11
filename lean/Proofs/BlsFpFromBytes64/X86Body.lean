import Proofs.BlsFpFromBytes64.X86MulMemory
import Proofs.BlsFpFromBytes64.X86AddExecute
import Proofs.BlsFpFromBytes64.X86InitialPath

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpAdd (addResidues)
open Crypto.BlsFpMul.X86_64.StandardCall (readLimbs)
open Crypto.BlsFp2Mul (read_field_agree read_field_written fieldRegion FieldWrite written_twice)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrFromDigest.X86_64 (observe)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_valid regionSlice_inside)

def afterLow (profile : Profile) (s : Cpu) : Cpu := execute profile.mulCode (entered .low (initialized s))
def afterHigh (profile : Profile) (s : Cpu) : Cpu := execute profile.mulCode (entered .high (afterLow profile s))
def afterSum (profile : Profile) (s : Cpu) : Cpu := execute addCode (entered .sum (afterHigh profile s))

theorem input_operands {base : Val} (c : Invocation profile base) :
    readLimbs (initialized c.cpu).mem (childLeft c.cpu .low).base =
      lowWords (byteView (captured c.cpu).mem) (input c.cpu).base ∧
    readLimbs (initialized c.cpu).mem (childLeft c.cpu .high).base =
      highWords (byteView (captured c.cpu).mem) (input c.cpu).base := by
  have low : (childLeft c.cpu .low).base = (localArea c.cpu).base := rfl
  have high : (childLeft c.cpu .high).base = (localArea c.cpu).base + 48#64 := by
    unfold childLeft localArea Crypto.HMACSHA256.regionSlice
    rw [BitVec.add_assoc]
    rfl
  constructor
  · rw [native_readLimbs, (initialized_facts c).memory, low, local_area_base]
    exact encoded_low _ _ _
  · rw [native_readLimbs, (initialized_facts c).memory, high, local_area_base]
    exact encoded_high _ _ _

theorem products_preserve_left {base : Val} (c : Invocation profile base) {t u v : Cpu} {i j : Stage}
    (fixed : Pointers c.cpu t) {words : Words} (run : MultiplyPath c i t u v words)
    (apart : (childOutput c.cpu i).Disjoint (childLeft c.cpu j)) :
    readLimbs v.mem (childLeft c.cpu j).base = readLimbs t.mem (childLeft c.cpu j).base := by
  rw [native_readLimbs, native_readLimbs]
  have same : fieldRegion (childLeft c.cpu j).base = childLeft c.cpu j := by cases j <;> rfl
  apply read_field_agree _ (by rw [same]; exact child_left_valid c j)
  intro p present
  rw [same] at present
  exact multiplication_preserves c fixed run p
    (fun h => child_frame_left c j p ⟨h, present⟩) (fun h => apart p ⟨h, present⟩)

structure BodyResult {base : Val} (c : Invocation profile base) (s : Cpu) : Prop where
  value : (readWords (byteView s.mem) (output c.cpu).base).value =
    representative (reference (inputAt (byteView c.cpu.mem) (input c.cpu).base))
  status : s.regs.get .rax = 0
  pc : s.rip = base + 208#64
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 200#64
  live : s.ms = none
  frame : ∀ p, (saved c.cpu).Contains p → (byteView s.mem).cells p = (byteView (captured c.cpu).mem).cells p

private theorem saved_after_load {base : Val} (c : Invocation profile base) {p : Val} (held : (saved c.cpu).Contains p) :
    (byteView (initialized c.cpu).mem).cells p = (byteView (captured c.cpu).mem).cells p := by
  let used := Crypto.HMACSHA256.regionSlice (stack c.cpu) 64 96
  have valid : used.Valid := regionSlice_valid _ 64 96 c.stackValid (by change _ ≤ 264; decide)
  have apart : used.Disjoint (saved c.cpu) :=
    regionSlices_disjoint _ 64 96 216 48 c.stackValid (by decide) (by change _ ≤ 264; decide)
  have delta := Crypto.ARM64.Imported.caller_outside_delta used valid p (fun h => apart p ⟨h, held⟩)
  change 96 ≤ (p - (localArea c.cpu).base).toNat at delta
  rw [local_area_base] at delta
  rw [(initialized_facts c).memory]
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 12 _ delta

private theorem saved_after_mul {base : Val} (c : Invocation profile base) {t u v : Cpu} {words : Words}
    (i : Stage) (mul : i.callee = .mul) (fixed : Pointers c.cpu t)
    (run : MultiplyPath c i t u v words) {p : Val} (held : (saved c.cpu).Contains p) :
    (byteView v.mem).cells p = (byteView t.mem).cells p := by
  apply multiplication_preserves c fixed run p
  · intro h
    exact regionSlices_disjoint _ 0 64 216 48 c.stackValid (by decide) (by change _ ≤ 264; decide) p ⟨h, held⟩
  · intro h
    cases i
    · exact regionSlices_disjoint _ 160 48 216 48 c.stackValid (by decide) (by change _ ≤ 264; decide) p ⟨h, held⟩
    · exact regionSlices_disjoint _ 64 48 216 48 c.stackValid (by decide) (by change _ ≤ 264; decide) p ⟨h, held⟩
    · cases mul

structure MulObservation (profile : Profile) (base : Val) (i : Stage) (s : Cpu) (events : List Event) : Prop where
  observed : ∃ head tail, DispatchTrace i s head ∧
    tail = profile.observeMul profile.mulCode (entered i s) ∧ events = head ++ tail
  inputs : MontgomeryInputs profile (entered i s) (Image.mul.address base)

structure BodyObservation {base : Val} (c : Invocation profile base) (events : List Event) : Prop where
  observed : ∃ head low high reached addition,
    observe (capture ++ loadInput) c.cpu = some head ∧
      MulObservation profile base .low (initialized c.cpu) low ∧
      MulObservation profile base .high (afterLow profile c.cpu) high ∧ DispatchTrace .sum (afterHigh profile c.cpu) reached ∧
      Crypto.P256.ModAdd.X86_64.Replay (Image.add.bytes profile) (Image.add.address base) c.authority
        (entered .sum (afterHigh profile c.cpu)) addCode addition (afterSum profile c.cpu) ∧
      events = (((head ++ low) ++ high) ++ reached) ++ addition
  lowPC : (afterLow profile c.cpu).rip = base + 170#64
  highPC : (afterHigh profile c.cpu).rip = base + 191#64
  lowPointers : Pointers c.cpu (afterLow profile c.cpu)
  highPointers : Pointers c.cpu (afterHigh profile c.cpu)
  lowLive : (afterLow profile c.cpu).ms = none
  highLive : (afterHigh profile c.cpu).ms = none

attribute [local irreducible] initialized entered execute byteView

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
theorem body_run {base : Val} (c : Invocation profile base) :
    ∃ events, LinkedReplay (family profile base) c.authority c.cpu events (afterSum profile c.cpu) ∧ BodyResult c (afterSum profile c.cpu) ∧ BodyObservation c events := by
  let t := initialized c.cpu
  let v := afterLow profile c.cpu
  let w := afterHigh profile c.cpu
  let sumEntry := entered .sum w
  let out := afterSum profile c.cpu
  have initial := initialized_facts c
  obtain ⟨_, prelim, observedInit⟩ := initialized_path c
  have ptr : Pointers c.cpu t := ⟨initial.stack, initial.destination⟩
  have live0 := initial.live.trans c.live
  have pc0 : t.rip = base + BitVec.ofNat 64 Stage.low.setupOffset := by rw [initial.pc, c.pc]; rfl
  obtain ⟨_, _, _, lo, first, loEq, loHead, loTail, low⟩ := multiply_path c .low rfl prelim ptr pc0 live0
  change LinkedReplay (family profile base) c.authority t _ v at first
  change MultiplyPath c .low t (entered .low t) v lo at low
  have start0 := prelim.append first
  have pc1 : v.rip = base + BitVec.ofNat 64 Stage.high.setupOffset := low.pc
  obtain ⟨_, _, _, hi, second, hiEq, hiHead, hiTail, high⟩ := multiply_path c .high rfl start0 low.pointers pc1 low.native.live
  change LinkedReplay (family profile base) c.authority v _ w at second
  change MultiplyPath c .high v (entered .high v) w hi at high
  have start1 := start0.append second
  have apartHigh : (childOutput c.cpu .low).Disjoint (childLeft c.cpu .high) :=
    fun p h => regionSlices_disjoint _ 112 48 160 48 c.stackValid (by decide) (by change _ ≤ 264; decide) p h.symm
  have apartLow : (childOutput c.cpu .high).Disjoint (childLeft c.cpu .sum) :=
    regionSlices_disjoint _ 64 48 160 48 c.stackValid (by decide) (by change _ ≤ 264; decide)
  have highSource := products_preserve_left c ptr low apartHigh
  have lowProduct := (multiplication_store c ptr low).result
  have highProduct := (multiplication_store c low.pointers high).result
  have leftWord : readLimbs w.mem (childLeft c.cpu .sum).base = lo := by
    rw [products_preserve_left c low.pointers high apartLow, native_readLimbs]
    exact lowProduct
  have rightWord : readLimbs w.mem (childRight base c.cpu .sum).base = hi := by
    rw [native_readLimbs]
    exact highProduct
  have wrapper : Crypto.X86_64.Linked.CodeAuthority x86Instructions base c.authority :=
    ⟨(c.codeAuthority .wrapper).code, (c.codeAuthority .wrapper).separate⟩
  have pc2 : w.rip = base + BitVec.ofNat 64 Stage.sum.setupOffset := high.pc
  obtain ⟨_, addHead, addCall, addSeen⟩ := route_call c .sum high.pointers pc2 high.native.live
    (start1.keeps_code wrapper (c.loaded .wrapper))
  change LinkedReplay (family profile base) c.authority w _ sumEntry at addHead
  have beforeSum := start1.append addHead
  obtain ⟨dst, src1, src2⟩ := child_pointers high.pointers addCall
  have initWords := input_operands c
  have leftOperand := (left_call_preserves c ptr low.call).trans initWords.1
  have rightOperand := (left_call_preserves c low.pointers high.call).trans (highSource.trans initWords.2)
  have lowRadix : (readLimbs (entered .low t).mem (childRight base c.cpu .low).base).value = radixSquared := by
    change (readLimbs (entered .low t).mem (tableRegion base .radixSquared profile).base).value = radixSquared
    obtain ⟨_, path, _, _⟩ := route_call c .low ptr pc0 live0 (prelim.keeps_code wrapper (c.loaded .wrapper))
    rw [native_readLimbs, table_words c (prelim.append path) .radixSquared]
    exact c.squaredValue
  have highRadix : (readLimbs (entered .high v).mem (childRight base c.cpu .high).base).value = radixCubed := by
    change (readLimbs (entered .high v).mem (tableRegion base .radixCubed profile).base).value = radixCubed
    obtain ⟨_, path, _, _⟩ := route_call c .high low.pointers pc1 low.native.live
      (start0.keeps_code wrapper (c.loaded .wrapper))
    rw [native_readLimbs, table_words c (start0.append path) .radixCubed]
    exact c.cubedValue
  have lowValue := low.value
  rw [leftOperand, lowRadix] at lowValue
  have highValue := high.value
  rw [rightOperand, highRadix] at highValue
  have al : lo.value < modulus := by rw [lowValue]; exact Nat.mod_lt _ (by decide +kernel)
  have bl : hi.value < modulus := by rw [highValue]; exact Nat.mod_lt _ (by decide +kernel)
  have word (r : Region) (outside : (nestedLink c.cpu).Disjoint r) (size : r.bytes = 48) (valid : r.Valid) :
      readLimbs sumEntry.mem r.base = readLimbs w.mem r.base := by
    rw [native_readLimbs, native_readLimbs]
    have same : fieldRegion r.base = r := by rcases r with ⟨base, bytes⟩; simp [fieldRegion, ← size]
    apply read_field_agree _ (by rwa [same])
    rw [same]
    exact fun p hp => call_preserves c high.pointers addCall p (fun hit => outside p ⟨hit, hp⟩)
  have a : memoryWords sumEntry (sumEntry.regs.get .rdi) = lo := by
    rw [src1]
    change readLimbs sumEntry.mem (childLeft c.cpu .sum).base = lo
    rw [word _ (fun p h => child_frame_left c .sum p ⟨link_inside_child c p h.1, h.2⟩)
      (child_left_size c.cpu .sum) (child_left_valid c .sum)]
    exact leftWord
  have b : memoryWords sumEntry (sumEntry.regs.get .rsi) = hi := by
    rw [src2]
    change readLimbs sumEntry.mem (childRight base c.cpu .sum).base = hi
    rw [word _ (fun p h => child_frame_right c .sum p ⟨link_inside_child c p h.1, h.2⟩)
      (child_right_size base c.cpu .sum) (child_right_valid c .sum)]
    exact rightWord
  have pool : memoryWords sumEntry (tableRegion base .addModulus profile).base = Crypto.BlsFpNeg.modulusWords := by
    change readLimbs sumEntry.mem (tableRegion base .addModulus profile).base = _
    exact (native_readLimbs _ _).trans ((table_words c beforeSum .addModulus).trans c.addModulus)
  have leftBound : (memoryWords sumEntry (sumEntry.regs.get .rdi)).value < modulus := by
    rw [a]
    exact al
  have rightBound : (memoryWords sumEntry (sumEntry.regs.get .rsi)).value < modulus := by
    rw [b]
    exact bl
  have boundary := child_add_boundary c high.pointers addCall leftBound rightBound pool
  have addAuthority : Crypto.X86_64.Linked.CodeAuthority (Image.add.bytes profile) (Image.add.address base) c.authority :=
    ⟨(c.codeAuthority .add).code, (c.codeAuthority .add).separate⟩
  obtain ⟨_, addRun, observedAdd⟩ := execute_add c addCall.pc addCall.live
    (beforeSum.keeps_code addAuthority (c.loaded .add)) (child_add_grants c high.pointers addCall)
  obtain ⟨mem, live, ret, stackAt, status⟩ := Crypto.BlsFpAdd.X86_64.Standard.entry_serial sumEntry addCall.live boundary
  have store : FieldWrite (byteView sumEntry.mem) (byteView out.mem) (output c.cpu).base (addResidues lo hi) := by
    rw [show byteView out.mem = _ from mem, dst, a, b]
    exact written_twice _ _ _ _ c.outputValid
  have value : (readWords (byteView out.mem) (output c.cpu).base).value =
      representative (reference (inputAt (byteView c.cpu.mem) (input c.cpu).base)) := by
    rw [store.result, Crypto.BlsFpAdd.residues_reference _ _ al bl, Crypto.BlsFpAdd.reference,
      Crypto.BlsFpNeg.ofLE_words, Crypto.BlsFpNeg.ofLE_words, lowValue, highValue, ← captured_input c]
    exact words_correct _ _
  have frame (p : Val) (held : (saved c.cpu).Contains p) :
      (byteView out.mem).cells p = (byteView (captured c.cpu).mem).cells p := by
    have outside : ¬(output c.cpu).Contains p := fun hit =>
      c.stackOutput p ⟨regionSlice_inside _ 216 48 c.stackValid (by change _ ≤ 264; decide) p held, hit⟩
    have separate : ¬(nestedLink c.cpu).Contains p := fun hit =>
      regionSlices_disjoint _ 56 8 216 48 c.stackValid (by decide) (by change _ ≤ 264; decide) p ⟨hit, held⟩
    exact (store.outside p outside).trans ((call_preserves c high.pointers addCall p separate).trans
      ((saved_after_mul c .high rfl low.pointers high held).trans
        ((saved_after_mul c .low rfl ptr low held).trans (saved_after_load c held))))
  have stackOut : out.regs.get .rsp = c.cpu.regs.get .rsp - 200#64 := by
    change (execute addCode sumEntry).regs.get .rsp = _
    rw [stackAt, addCall.rsp, BitVec.sub_add_cancel, high.pointers.stack]
  refine ⟨_, beforeSum.append addRun, ⟨value, status, ret.trans (return_word c addCall), stackOut, live, frame⟩, ?_⟩
  exact ⟨⟨_, _, _, _, _, observedInit, ⟨⟨_, _, loHead, loTail, loEq⟩, low.input⟩,
    ⟨⟨_, _, hiHead, hiTail, hiEq⟩, high.input⟩, addSeen, observedAdd, rfl⟩,
    low.pc, high.pc, low.pointers, high.pointers, low.native.live, high.native.live⟩

end Crypto.BlsFpFromBytes64.X86_64
