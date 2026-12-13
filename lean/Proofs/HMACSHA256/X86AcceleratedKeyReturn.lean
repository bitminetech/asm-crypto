import Proofs.HMACSHA256.X86AcceleratedKeyPrelude

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open KeyProfile

private theorem return_decode (fast : Bool) (os : System) :
    decodeRange (x86Key os fast) 0x44 8 = some (returnCode 8 4) := by cases fast <;> cases os <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5200000 in
theorem profile_key_return (fast : Bool) (os : System) (base : Val) (s after : Cpu) (input : ByteList)
    (extent : Nat) (authority : Authority) (caller : ProfileKeyCaller fast os base s input extent authority)
    (afterPC : after.rip = base + 0x44#64) (afterSP : after.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : after.ms = none) (direction : after.flags.df = false) (status : after.regs.get .rax = 0)
    (loaded : (x86Key os fast).Loaded base after.mem.read)
    (saved : ∀ p, (regionSlice (profileKeyFrame fast s) (profileKeySpillOffset fast) 48).Contains p →
      after.mem.read p = (enteredFrame .key s).mem.read p)
    (keep : ∀ p, ¬ (profileKeyFrame fast s).Contains p → ¬ (keyOutput s).Contains p →
      after.mem.read p = s.mem.read p) :
    ∃ out, ProfileRoutineSteps (x86Key os fast) base (profileKeyAuthority fast os base s extent authority)
      after (frameReturnEvents .key (base + 0x44#64) (s.regs.get .rsp - 56#64)) out ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.ms = none ∧ out.flags.df = s.flags.df ∧ out.regs.get .rax = 0 ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧ out.mem = after.mem := by
  let work := profileKeyFrame fast s
  let saves := regionSlice work (profileKeySpillOffset fast) 48
  let auth := profileKeyAuthority fast os base s extent authority
  let sp := s.regs.get .rsp
  let model := acceleratedKeyModelBase base
  have actual := accelerated_key_model_base base
  have sizeEq : key.image.size = (x86Key os fast).image.size := by cases fast <;> cases os <;> decide +kernel
  have profileBase : routineAddress base (x86Key os fast) = base := BitVec.add_zero _
  have geometry : routineAddress model key = routineAddress base (x86Key os fast) := actual.trans profileBase.symm
  have valid : work.Valid := stackRegion_valid sp (profileKeyFrameBytes fast) caller.available
  have savesFit : (profileKeySpillOffset fast) + 48 ≤ work.bytes := profileKeySpillFits fast
  have savesValid := regionSlice_valid work (profileKeySpillOffset fast) 48 valid savesFit
  have saveBase : saves.base = savedBase s := by
    cases fast
    · exact congrArg Region.base (stackRegion_slice sp 568 520 48 (by decide))
    · exact congrArg Region.base (stackRegion_slice sp 200 152 48 (by decide))
  have keyByte (i : Nat) (h : i < (x86Key os fast).image.size) :
      (profileKeyText fast os base).Contains (base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ caller.keyValid i h
  have text : KeyCodeRights model auth := by
    intro i hi
    rw [actual]
    have hit := keyByte i (sizeEq ▸ hi)
    exact ⟨(caller.keyExecute _ hit).1, (caller.keyExecute _ hit).2, .inl (.inr (.inl hit))⟩
  have immutable (i : Nat) (hi : i < (x86Key os fast).image.size) :
      ¬ auth.writable (base + BitVec.ofNat 64 i) := by
    intro writes
    have hit := keyByte i hi
    exact writes.2.elim (fun h => caller.stackKey _ ⟨h, hit⟩) (fun h => caller.outputKey _ ⟨h, hit⟩)
  have returnSlot : after.regs.get .rsp + 56#64 = sp := by rw [afterSP, BitVec.sub_add_cancel]
  have link : after.mem.readSize .q (after.regs.get .rsp + 56#64) = s.mem.readSize .q sp := by
    rw [returnSlot]
    apply Mem.readN_congr
    intro i hi
    let p := sp + BitVec.ofNat 64 i
    have hit := caller_region_contains_offset (keyReturn s) caller.returnValid i hi
    have off : ¬ work.Contains p := by
      intro held
      have bound := frame_base_end sp (profileKeyFrameBytes fast) caller.available
      change (sp - BitVec.ofNat 64 (profileKeyFrameBytes fast)).toNat ≤ p.toNat ∧ p.toNat < (sp - BitVec.ofNat 64 (profileKeyFrameBytes fast)).toNat + (profileKeyFrameBytes fast) at held
      change sp.toNat ≤ p.toNat ∧ p.toNat < sp.toNat + 8 at hit
      omega
    exact keep p off (fun other => caller.returnOutput _ ⟨hit, other⟩)
  have atSave : after.regs.get .rsp + 8#64 = savedBase s := by
    rw [afterSP, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have savedValues (i : Fin 6) : after.mem.readSize .q
      (after.regs.get .rsp + 8#64 + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
    rw [atSave]
    refine (Mem.readN_congr _ _ _ 8 ?_).trans (frame_saved_word .key s i)
    intro j hj
    apply saved
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← saveBase]
    exact caller_region_contains_offset saves savesValid _ (by
      change savedOffset i + j < 48
      have hi := i.isLt
      unfold savedOffset
      omega)
  have readRestored (j : Nat) (hj : j < 56) :
      canonical (after.regs.get .rsp + 8#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (after.regs.get .rsp + 8#64 + BitVec.ofNat 64 j) := by
    rw [atSave]
    by_cases inFrame : j < 48
    · have hit := regionSlice_inside work (profileKeySpillOffset fast) 48 valid savesFit (savedBase s + BitVec.ofNat 64 j) (by
        rw [← saveBase]
        exact caller_region_contains_offset saves savesValid j inFrame)
      exact ⟨(caller.stackRead _ hit).1, (caller.stackRead _ hit).2, .inr (.inl hit)⟩
    · have split : savedBase s + BitVec.ofNat 64 j = sp + BitVec.ofNat 64 (j - 48) := by
        have sum : j = 48 + (j - 48) := by omega
        nth_rw 1 [sum]
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        exact congrArg (· + BitVec.ofNat 64 (j - 48)) (BitVec.sub_add_cancel _ _)
      rw [split]
      have hit := caller_region_contains_offset (keyReturn s) caller.returnValid (j - 48) (by change j - 48 < 8; omega)
      exact ⟨(caller.returnRead _ hit).1, (caller.returnRead _ hit).2, .inl (.inr (.inr (.inr hit)))⟩
  let out := restoredState after 8#64 4
  obtain ⟨outSp, outLink, memory⟩ := restored_stack_and_link after 8#64 4
  have epilogue := (returns after live).2.1 (by rw [link]; exact caller.returnCanonical)
  have pc : after.rip = routineAddress model key + 0x44#64 := by rw [actual]; exact afterPC
  have ready := frame_epilogue_ready .key model auth after pc live direction text readRestored
  have steps := profile_ready_range_executes _ _ _ _ _ _ profileBase loaded immutable
    (ready.rebind geometry sizeEq (return_decode fast os))
  have value : X86.run (returnCode 8 4) after = out := by
    simpa only [runRange, key_return_decoded, Option.map_some, Option.some.injEq] using epilogue
  change ProfileRoutineSteps _ _ _ _ (rangeEvents (returnCode 8 4) after) (X86.run (returnCode 8 4) after) at steps
  rw [value] at steps
  have retEvents := frame_return_events .key after live
  rw [afterPC, afterSP] at retEvents
  have finalLink : out.rip = s.mem.readSize .q sp := by
    rw [outLink, BitVec.add_assoc]
    exact link
  refine ⟨out, ?_, ?_, finalLink, (restored_live _ _ _).trans live,
    (restored_direction _ _ _).trans (direction.trans caller.direction.symm),
    (restored_status _ _ _).trans status, ?_, memory⟩
  · change rangeEvents (returnCode 8 4) after = _ at retEvents
    exact retEvents ▸ steps
  · rw [outSp, afterSP, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro i
    exact (restored_register after 8#64 4 i).trans (savedValues i)

abbrev accelerated_key_return := profile_key_return true

end Crypto.HMACSHA256.X86_64
