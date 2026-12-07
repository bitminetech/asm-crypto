import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMNormalizeSetup
import Proofs.BlsPsi2.ARMThroughX

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.BlsFp12Conjugate (copiedRegion)

def lowZ (s : State) : Region := Crypto.HMACSHA256.regionSlice (pointArea s) 192 48
def highZ (s : State) : Region := Crypto.HMACSHA256.regionSlice (pointArea s) 240 48

theorem lowZ_valid {base : Address} (c : Invocation base) : (lowZ c.cpu).Valid :=
  Crypto.HMACSHA256.regionSlice_valid _ _ _ c.pointValid (by change 192+48 ≤ 288; decide)

theorem highZ_valid {base : Address} (c : Invocation base) : (highZ c.cpu).Valid :=
  Crypto.HMACSHA256.regionSlice_valid _ _ _ c.pointValid (by change 240+48 ≤ 288; decide)

theorem lowZ_inside {base : Address} (c : Invocation base) {p : Address} :
    (lowZ c.cpu).Contains p → (temporary (pointAddr c.cpu)).Contains p := by
  have shape : lowZ c.cpu = Crypto.HMACSHA256.regionSlice (temporary (pointAddr c.cpu)) 0 48 := by
    change (⟨_,48⟩ : Region) = ⟨_+0#64,48⟩
    rw [BitVec.add_zero]
    rfl
  rw [shape]
  exact Crypto.HMACSHA256.regionSlice_inside _ _ _ (coordinate_valid c.pointValid 2)
    (by change 0+48 ≤ 96; decide) p

theorem highZ_inside {base : Address} (c : Invocation base) {p : Address} :
    (highZ c.cpu).Contains p → (temporary (pointAddr c.cpu)).Contains p := by
  have shape : highZ c.cpu = Crypto.HMACSHA256.regionSlice (temporary (pointAddr c.cpu)) 48 48 := by
    change (⟨(pointAddr c.cpu)+240#64,48⟩ : Region) = ⟨(pointAddr c.cpu)+192#64+48#64,48⟩
    rw [BitVec.add_assoc]
    rfl
  rw [shape]
  exact Crypto.HMACSHA256.regionSlice_inside _ _ _ (coordinate_valid c.pointValid 2)
    (by change 48+48 ≤ 96; decide) p

def zEventSchedule (base sp point : Address) : List InstructionObservation :=
  oneSetupEvents (base+276#64) sp ++
    (normEvents (base+288#64) sp (oneArea base).base (point+192#64) 3 ++
      ([⟨base+336#64,base+340#64,sp,sp,[]⟩] ++ zeroStoreEvents (base+340#64) sp (point+240#64) 3))

structure Normalized {base : Address} (c : Invocation base) (s t : State) (finite : Bool) : Prop where
  pc : t.pc = base+352#64
  stack : t.sp = s.sp
  live : t.status = .Running
  platform : PlatformFrame s t
  value : readCoordinate t.mem (temporary (pointAddr c.cpu)).base =
    if finite then (montgomeryOne,0) else (0,0)
  outside : ∀ p, ¬(temporary (pointAddr c.cpu)).Contains p → t.mem.cells p = s.mem.cells p

private theorem stored_field_value (m : Arm64.Memory) (p : Address) (f : Nat → Address) (w : Words)
    (raw : ∀ i : Fin 6, f i.val = nthWord w i.val) :
    readWords (Crypto.HMACSHA256.ARM64.writeWords m p f 6) p = w := by
  apply words_from_read
  intro i
  exact (writeWords_word _ _ _ _ _ i.isLt (by decide)).trans (raw i)

private theorem words_same (m : Arm64.Memory) (p : Address) (i : Fin 6) :
    m.read64 (p+BitVec.ofNat 64 (8 * i.val)) = nthWord (readWords m p) i.val := by
  fin_cases i <;> simp [readWords,nthWord,BitVec.add_zero]

def zeroWords : Words := ⟨0,0,0,0,0,0⟩

private theorem masked_words (s : State) (finite : Bool) (mask : s.readReg64 .x20 = finiteMask finite) :
    ∀ i : Fin 6, normWord s i.val = nthWord (if finite then readWords s.mem (s.readReg64 .x11) else zeroWords) i.val := by
  intro i
  unfold normWord
  rw [mask,mask_word,words_same s.mem _ i]
  cases finite
  · fin_cases i <;> rfl
  · rfl

attribute [local irreducible] normMany storeZeros oneReady zeroReady in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem normalize_stage {base : Address} (c : Invocation base) {s : State} {past}
    (prior : LinkedExecution (imageAt base) c.cpu past s)
    (pc : s.pc = base+276#64) (live : s.status = .Running)
    (point : s.readReg64 .x19 = c.cpu.readReg64 .x0) (finite : Bool)
    (mask : s.readReg64 .x20 = finiteMask finite)
    (constants : ∀ p, (oneArea base).Contains p → s.mem.cells p = c.cpu.mem.cells p) :
    ∃ t, LinkedExecution (imageAt base) s (zEventSchedule base s.sp (pointAddr c.cpu)) t ∧ Normalized c s t finite := by
  let ready := oneReady s
  let lo := normMany ready 3
  let zeros := zeroReady lo
  let out := storeZeros zeros 3
  have prep := one_setup s pc
  have path := one_setup_linked pc (prior.keeps_code (c.loaded .wrapper)) live
  have dst : copiedRegion (ready.readReg64 .x12) 6 = lowZ c.cpu := by
    change (⟨ready.readReg64 .x12,48⟩ : Region) = _
    rw [prep.output,point]
    rfl
  have src : copiedRegion (ready.readReg64 .x11) 6 = oneArea base := by
    change (⟨ready.readReg64 .x11,48⟩ : Region) = _
    rw [prep.constant]
    rfl
  have readRights : NormRights ready := by
    refine ⟨src.symm ▸ c.oneValid,dst.symm ▸ lowZ_valid c,?_,?_,?_⟩
    · intro p h
      exact c.noConstantWrite p (.inl (coordinate_inside c.pointValid 2 p (lowZ_inside c (dst ▸ h.1))))
        (.inr (.inl (src ▸ h.2)))
    · intro i fits
      exact caller_region_read _ _ (src.symm ▸ c.oneValid)
        (fun p h => keeps_read (prior.append path) p 1 (c.readConstants p (.inr (.inl (src ▸ h)))))
        _ _ (by change 8 * i+8 ≤ 48; omega)
    · intro i fits
      exact caller_region_write _ _ (dst.symm ▸ lowZ_valid c)
        (fun p h => keeps_write (prior.append path) p 1 (c.writePoint p
          (coordinate_inside c.pointValid 2 p (lowZ_inside c (dst ▸ h)))))
        _ _ (by change 8 * i+8 ≤ 48; omega)
  have normalized := normalize_many ready readRights 3 (by decide)
  have loPath := norm_linked prep.pc (path.keeps_code (prior.keeps_code (c.loaded .wrapper)))
    (prep.live.trans live) readRights 3 (by decide)
  have atZero : lo.pc = base+336#64 := by
    rw [normalized.pc,prep.pc,BitVec.add_assoc]
    rfl
  have zero := zero_setup lo atZero
  have zeroPath := zero_setup_linked atZero (loPath.keeps_code (path.keeps_code (prior.keeps_code (c.loaded .wrapper))))
    (normalized.live.trans (prep.live.trans live))
  have readyPoint : zeros.readReg64 .x12 = (highZ c.cpu).base := by
    rw [zero.output,normalized.point,prep.point,point]
    rfl
  have zeroRights (i : Nat) (fit : i < 6) : zeros.mem.canWrite (zeros.readReg64 .x12+BitVec.ofNat 64 (8 * i)) 8 = true := by
    rw [readyPoint]
    exact caller_region_write _ (highZ c.cpu) (highZ_valid c)
      (fun p h => keeps_write (prior.append (path.append (loPath.append zeroPath))) p 1
        (c.writePoint p (coordinate_inside c.pointValid 2 p (highZ_inside c h)))) _ _ (by change 8 * i+8 ≤ 48; omega)
  have zeroRun := zero_linked zero.pc (zeroPath.keeps_code (loPath.keeps_code (path.keeps_code (prior.keeps_code (c.loaded .wrapper)))))
    (zero.live.trans (normalized.live.trans (prep.live.trans live))) zeroRights 3 (by decide)
  have effects := zero_many zeros zeroRights 3 (by decide)
  have compareLow (p : Address) (h : ¬(lowZ c.cpu).Contains p) : lo.mem.cells p = s.mem.cells p := by
    have hit : ¬(copiedRegion (ready.readReg64 .x12) 6).Contains p := dst.symm ▸ h
    rw [normalized.memory]
    exact (writeWords_outside _ _ _ 6 p (caller_outside_delta _ readRights.output p hit)).trans
      (congrArg (fun m => m.cells p) prep.mem)
  have compareHigh (p : Address) (h : ¬(highZ c.cpu).Contains p) : out.mem.cells p = lo.mem.cells p := by
    rw [effects.memory,readyPoint]
    exact (writeWords_outside _ _ _ 6 p (caller_outside_delta _ (highZ_valid c) p h)).trans
      (congrArg (fun m => m.cells p) zero.mem)
  have field0 : readWords out.mem (lowZ c.cpu).base = readWords lo.mem (lowZ c.cpu).base :=
    read_field_agree (lowZ c.cpu).base (lowZ_valid c) (fun p h => compareHigh p (fun hh =>
      Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.pointValid (by change 192+48 ≤ 240; decide)
        (by change 240+48 ≤ 288; decide) p ⟨h,hh⟩))
  have field0Value : (readWords lo.mem (lowZ c.cpu).base).value = if finite then montgomeryOne else 0 := by
    have baseEq := congrArg Region.base dst
    change ready.readReg64 .x12 = (lowZ c.cpu).base at baseEq
    rw [normalized.memory,← baseEq,stored_field_value _ _ (normWord ready)
      (if finite then readWords ready.mem (ready.readReg64 .x11) else zeroWords)
      (masked_words ready finite (prep.mask.trans mask))]
    have one : readWords ready.mem (ready.readReg64 .x11) = readWords c.cpu.mem (oneArea base).base := by
      rw [prep.constant,prep.mem]
      exact read_field_agree (oneArea base).base c.oneValid constants
    cases finite
    · rfl
    · rw [if_pos rfl,if_pos rfl,one]
      exact c.oneValue
  have field1 : readWords out.mem (highZ c.cpu).base = zeroWords := by
    rw [effects.memory,readyPoint]
    exact stored_field_value _ _ _ _ (by intro i; fin_cases i <;> rfl)
  have finish : out.pc = base+352#64 := by
    rw [effects.pc,zero.pc,BitVec.add_assoc]
    rfl
  have value : readCoordinate out.mem (temporary (pointAddr c.cpu)).base =
      if finite then (montgomeryOne,0) else (0,0) := by
    have low : (temporary (pointAddr c.cpu)).base = (lowZ c.cpu).base := rfl
    have high : (temporary (pointAddr c.cpu)).base+48#64 = (highZ c.cpu).base := by
      change (pointAddr c.cpu)+192#64+48#64 = (pointAddr c.cpu)+240#64
      rw [BitVec.add_assoc]; rfl
    change ((readWords out.mem (temporary (pointAddr c.cpu)).base).value,
      (readWords out.mem ((temporary (pointAddr c.cpu)).base+48#64)).value) = _
    rw [← high] at field1
    rw [field1,low,field0,field0Value]
    cases finite <;> rfl
  have untouched (p : Address) (h : ¬(temporary (pointAddr c.cpu)).Contains p) :
      out.mem.cells p = s.mem.cells p :=
    (compareHigh p (fun v => h (highZ_inside c v))).trans (compareLow p (fun v => h (lowZ_inside c v)))
  rw [prep.pc,prep.stack,prep.constant,prep.output,point] at loPath
  rw [atZero,normalized.stack,prep.stack] at zeroPath
  have jump : base+336#64+4#64 = base+340#64 := by rw [BitVec.add_assoc]; rfl
  rw [jump] at zeroPath
  rw [zero.pc,zero.stack,normalized.stack,prep.stack,readyPoint] at zeroRun
  rw [pc] at path
  refine ⟨out,?_ ,⟨finish,effects.sp.trans (zero.stack.trans (normalized.stack.trans prep.stack)),
    effects.live.trans (zero.live.trans (normalized.live.trans (prep.live.trans live))),
    prep.platform.trans (normalized.platform.trans (zero.platform.trans effects.platform)),value,untouched⟩⟩
  exact path.append (loPath.append (zeroPath.append zeroRun))

end Crypto.BlsPsi2.ARM64
