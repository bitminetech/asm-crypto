import Proofs.HKDFSHA256.ARM64ExpandKey

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Reference Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside regionSlice_subset)
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution CopySite copySource copyDestination copyCount copyWidth
  copyRoutine copyOffset copyPayloadEvents copy_payload_routine frameMem routineAddress rangeEvents runRange
  GrantsPreserved localBodies CopyCompatible)

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

structure ExpandInfoResult (base : Addr) (b : ExpandBuffers) (s out : Arm64.State)
    (prk info : ByteList) (length : Nat) : Prop where
  pc : out.pc = routineAddress base expand + 0xb8#64
  sp : out.sp = localStack s
  live : out.status = .Running
  params : ExpandParameters b out length
  count : out.readReg64 .x25 = BitVec.ofNat 64 info.bytes.size
  block : ∀ i : Fin 64, out.mem.read8 (localStack s + 96#64 + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec
  infoAt : ∀ i : Fin info.bytes.size, out.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
    info.bytes[i.val]!.toBitVec
  spills : ∀ p, (savedFrame s).Contains p → out.mem.cells p = (frameMem s 192#64).cells p
  frame : ∀ p, ¬ b.stack.Contains p → ¬ (regionSlice b.scratch 128 info.bytes.size).Contains p →
    out.mem.cells p = s.mem.cells p

theorem ExpandLocalMemory.copy_info {base s b prk info length ready code}
    (c : ExpandLocalMemory base s b prk info length code)
    (room : ExpandRoom b info length) (grants : GrantsPreserved s.mem ready.mem)
    (loaded : (expandProgram base).CodeLoaded ready.mem)
    (state : ExpandKeyResult base b s ready prk info length) :
    ∃ out obs, ProfileExpandLocal base ready obs out ∧
      obs.length ≤ 7 + 6 * (info.bytes.size / 8) + 5 * (info.bytes.size % 8) ∧
      ExpandInfoResult base b s out prk info length ∧
      obs = rangeEvents expand 0x7c 4 ready ++ copyPayloadEvents
        (routineAddress base expand + 0x8c#64) (localStack s)
        (b.info.base + BitVec.ofNat 64 info.offset) (b.scratch.base + 128#64) info.bytes.size ∧
      runRange expand 0x7c 4 ready = some (infoCopyArguments ready) := by
  let copyRegion := regionSlice b.scratch 128 info.bytes.size
  let copyState := infoCopyArguments ready
  have infoHeader : 24 ≤ b.info.bytes := by
    have fits := c.data.infoFits
    have offset := c.data.infoLayout.1
    have well := c.data.infoLayout.2.2.1
    omega
  have typedInfo : EncodedByteList ready.mem b.info.base info := by
    apply c.data.infoBytes.preserved c.data.infoLayout c.data.infoFits c.valid.info
    intro p inside
    exact state.frame p (fun stack => c.valid.stackInput.2.1 p ⟨stack, inside⟩)
  have offsetRead : ready.mem.canRead (ready.readReg64 .x20 + 8#64) 8 = true := by
    rw [state.params.info]
    exact grants.read _ _ (caller_region_read _ b.info c.valid.info c.infoRead 8 8 (by omega))
  have setup := profile_expand_range state.pc (by decide) loaded
    (by decide +kernel) (expand_info_copy_arguments ready offsetRead) state.live
  have position : copyState.pc = routineAddress base (copyRoutine .hkdfInfo) + BitVec.ofNat 64 (copyOffset .hkdfInfo true) := by
    change ready.pc + 16#64 = routineAddress base expand + 0x8c#64
    rw [state.pc, BitVec.add_assoc]
    rfl
  have source : copyState.readReg64 (copySource .hkdfInfo) = b.info.base + BitVec.ofNat 64 info.offset := by
    change ready.readReg64 .x20 + ready.mem.read64 (ready.readReg64 .x20 + 8#64) = _
    rw [state.params.info, typedInfo.offset]
  have dest : copyState.readReg64 (copyDestination .hkdfInfo) = copyRegion.base :=
    congrArg (· + 128#64) state.params.scratch
  have count : copyState.readReg64 (copyCount .hkdfInfo) = BitVec.ofNat 64 info.bytes.size := state.count
  have copyFits : 128 + info.bytes.size ≤ b.scratch.bytes := by
    have capacity := room.scratch
    unfold hkdfExpandScratchRequired at capacity
    omega
  have validCopy : copyRegion.Valid := regionSlice_valid _ _ _ c.valid.scratch copyFits
  have dir (p : Addr) (hit : copyRegion.Contains p) : b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch copyFits p hit
  have enough : info.offset + info.bytes.size ≤ b.info.bytes := by
    have fits := c.data.infoFits
    have left := c.data.infoLayout.2.2.1
    have right := c.data.infoLayout.2.2.2
    omega
  have countBound : info.bytes.size < 2 ^ 64 := by have := c.data.infoLength; omega
  have granted := grants.trans setup.1.entry_grants
  obtain ⟨out, copy, steps, endPC, _, bytes, mem, nv, preserved, _, _⟩ :=
    copy_payload_routine .hkdfInfo expand (routineAddress base expand) (CopyCompatible.refl .hkdfInfo)
      copyState info.bytes.size position (setup.1.keeps_code loaded) state.live
      count countBound
      (by
        intro i hi
        rw [source, dest, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_outside_delta copyRegion validCopy _
          (fun hit => c.valid.scratchInput.2.1 _ ⟨dir _ hit,
            caller_region_contains_offset _ c.valid.info _ (by omega)⟩))
      (by
        intro w i fits
        rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact granted.read _ _
          (caller_region_read _ b.info c.valid.info c.infoRead _ _ (by omega)))
      (by
        intro w i fits
        rw [dest, granted.write]
        change s.mem.canWrite (b.scratch.base + 128#64 + BitVec.ofNat 64 i) _ = true
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_write _ b.scratch c.valid.scratch c.scratchWrite _ _ (by omega))
  have sameReg (i : Fin 13) :
      out.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
      ready.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) := by
    have eq := congrFun nv i
    change out.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
      copyState.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) at eq
    have below := i.isLt
    have away (k : Nat) (small : k < 18) :
        BitVec.ofNat 5 (18 + i.val) ≠ BitVec.ofNat 5 k := by
      intro same
      have vals := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 18 + i.val < 2^5),
        Nat.mod_eq_of_lt (by omega : k < 2^5)] at vals
      omega
    have nz : BitVec.ofNat 5 (18 + i.val) ≠ 31#5 := by
      intro same
      have vals := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 18 + i.val < 2^5)] at vals
      change 18 + i.val = 31 at vals
      omega
    exact eq.trans (by simp [copyState, infoCopyArguments, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, nz,
      away 6 (by decide), away 7 (by decide), away 8 (by decide)])
  have outputPC : out.pc = routineAddress base expand + 0xb8#64 := by
    rw [endPC, position]
    simp only [BitVec.add_assoc]
    rfl
  have noChange (p : Addr) (outside : ¬ copyRegion.Contains p) : out.mem.cells p = ready.mem.cells p :=
    mem p (by rw [dest]; exact caller_outside_delta copyRegion validCopy p outside)
  refine ⟨out, _, setup.1.append copy, ?_, ⟨outputPC, (congrArg Arm64.State.sp preserved).trans state.sp,
    (congrArg Arm64.State.status preserved).trans state.live,
    ⟨(sameReg ⟨1, by decide⟩).trans state.params.prk, (sameReg ⟨2, by decide⟩).trans state.params.info,
      (sameReg ⟨3, by decide⟩).trans state.params.scratch, (sameReg ⟨4, by decide⟩).trans state.params.output,
      (sameReg ⟨5, by decide⟩).trans state.params.length⟩, (sameReg ⟨7, by decide⟩).trans state.count,
    ?_, ?_, ?_, ?_⟩, ?_, expand_info_copy_arguments ready offsetRead⟩
  · rw [List.length_append, setup.2, steps]
    omega
  · intro i
    have p : b.stack.Contains (localStack s + 96#64 + BitVec.ofNat 64 i.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.local_contains (96 + i.val) (by have := i.isLt; omega)
    unfold Arm64.Memory.read8
    rw [noChange _ (fun overlap => c.valid.stackScratch _ ⟨p, dir _ overlap⟩)]
    exact state.block i
  · intro i
    have byte := bytes i.val i.isLt
    rw [dest, source, BitVec.add_assoc, ← BitVec.ofNat_add] at byte
    change out.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
      ready.mem.read8 (b.info.base + BitVec.ofNat 64 (info.offset + i.val)) at byte
    exact byte.trans (typedInfo.bytes i)
  · intro p inside
    exact (noChange p (fun hit => c.valid.stackScratch p ⟨c.saved_inside p inside, dir p hit⟩)).trans
      (state.spills p inside)
  · intro p stackOff copyOff
    exact (noChange p copyOff).trans (state.frame p stackOff)
  · have place : copyState.pc = routineAddress base expand + 0x8c#64 := position
    rw [place, show copyState.sp = localStack s from state.sp, source, dest]
    rfl

theorem ExpandCall.copy_info {base s b prk info length ready events} (c : ExpandCall base s b prk info length)
    (room : ExpandRoom b info length) (prior : LinkedExecution base s events ready)
    (state : ExpandKeyResult base b s ready prk info length) :
    ∃ out obs, LinkedExecution base ready obs out ∧
      obs.length ≤ 7 + 6 * (info.bytes.size / 8) + 5 * (info.bytes.size % 8) ∧
      ExpandInfoResult base b s out prk info length ∧
      obs = rangeEvents expand 0x7c 4 ready ++ copyPayloadEvents
        (routineAddress base expand + 0x8c#64) (localStack s)
        (b.info.base + BitVec.ofNat 64 info.offset) (b.scratch.base + 128#64) info.bytes.size ∧
      runRange expand 0x7c 4 ready = some (infoCopyArguments ready) := by
  obtain ⟨out, obs, ran, result⟩ :=
    c.localMemory.copy_info room prior.grants (prior.keeps_code _ c.executable) state
  exact ⟨out, obs, ran.to_linked (by simp [localBodies]), result⟩

end Crypto.HKDFSHA256.ARM64
