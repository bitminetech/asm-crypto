import Proofs.HMACSHA256.ARM64FinishProfileBody
import Proofs.HMACSHA256.ARM64AcceleratedKeyPrelude

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference FinishProfile
open KeyProfile (System)
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.CallFrame (State)

set_option maxRecDepth 8192
set_option maxHeartbeats 7500000

def profileFinishWorkspace (fast : Bool) (s : Arm64.State) : Region :=
  stackRegion s.sp (finishSHALower fast + 224)

def profileFinishText (fast : Bool) (os : System) (base : Addr) : Region :=
  ⟨base, (armFinish os fast).image.size⟩

structure ProfileFinishCaller (fast : Bool) (os : System) (base : Addr) (s : Arm64.State)
    (input : ByteList) (k0 : HmacKeyBlock) (extent : Nat) (authority : Authority) : Prop where
  layout : input.WellFormed
  accessible : input.size ≤ extent
  sizeBound : input.size < 2 ^ 64
  lengthBound : input.bytes.size < 2 ^ 61
  typed : EncodedByteList s.mem (s.readReg64 .x0) input
  keyAt : ∀ i : Fin 64, s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) = k0[i.val].toBitVec
  pc : s.pc = base
  live : s.status = .Running
  loaded : (programAt (armFinish os fast) base).CodeLoaded s.mem
  shaLoaded : (finishSHAProgram fast (armSHATarget os fast base)).CodeLoaded s.mem
  available : finishSHALower fast + 224 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  inputAligned : (s.readReg64 .x0).toNat % 8 = 0
  keyAligned : (s.readReg64 .x1).toNat % 8 = 0
  outputAligned : (s.readReg64 .x2).toNat % 8 = 0
  inputValid : (finishInput s extent).Valid
  keyValid : (finishKey s).Valid
  macValid : (finishMac s).Valid
  imageValid : (finishSHAImage fast (armSHATarget os fast base)).Valid
  helperValid : (profileFinishText fast os base).Valid
  stackInput : (profileFinishWorkspace fast s).Disjoint (finishInput s extent)
  stackKey : (profileFinishWorkspace fast s).Disjoint (finishKey s)
  stackMac : (profileFinishWorkspace fast s).Disjoint (finishMac s)
  stackImage : (profileFinishWorkspace fast s).Disjoint (finishSHAImage fast (armSHATarget os fast base))
  stackHelper : (profileFinishWorkspace fast s).Disjoint (profileFinishText fast os base)
  macInput : (finishMac s).Disjoint (finishInput s extent)
  macKey : (finishMac s).Disjoint (finishKey s)
  macImage : (finishMac s).Disjoint (finishSHAImage fast (armSHATarget os fast base))
  macHelper : (finishMac s).Disjoint (profileFinishText fast os base)
  inputRead : ∀ p, (finishInput s extent).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  keyRead : ∀ p, (finishKey s).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  macWrite : ∀ p, (finishMac s).Contains p → authority.writable p ∧ s.mem.canWrite p 1 = true
  stackRead : ∀ p, (profileFinishWorkspace fast s).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  stackWrite : ∀ p, (profileFinishWorkspace fast s).Contains p → authority.writable p ∧ s.mem.canWrite p 1 = true
  shaRead : ∀ p, (finishSHAImage fast (armSHATarget os fast base)).Contains p →
    authority.readable p ∧ s.mem.canRead p 1 = true
  helperExecute : ∀ p, (profileFinishText fast os base).Contains p → authority.executable p
  shaExecute : ∀ p, (finishSHAImage fast (armSHATarget os fast base)).Contains p → authority.executable p

private theorem finish_sha_code_cell (fast : Bool) (base : Addr) (valid : (finishSHAImage fast base).Valid)
    (j : Nat) (hj : j < (finishSHAProgram fast base).code.length) :
    (finishSHAImage fast base).Contains ((finishSHAProgram fast base).base + BitVec.ofNat 64 j) := by
  cases fast
  · exact caller_region_contains_offset _ valid j (Nat.lt_of_lt_of_le hj (by change (program base).code.length ≤ 896; rfl))
  · exact caller_region_contains_offset _ valid j hj

structure ProfileFinishReady (fast : Bool) (os : System) (base : Addr) (begin bodyOut : State)
    (inner : ByteList) (k0 : HmacKeyBlock) where
  body : ProfileFinishBody fast os base ⟨enteredState begin.cpu 224#64, begin.fpcr⟩ bodyOut inner k0
  pc : (enteredState begin.cpu 224#64).pc = base + 0x1c#64
  preloaded : (programAt (armFinish os fast) base).CodeLoaded (enteredState begin.cpu 224#64).mem
  betweenLoaded : (programAt (armFinish os fast) base).CodeLoaded body.afterInner.cpu.mem
  postloaded : (programAt (armFinish os fast) base).CodeLoaded bodyOut.cpu.mem
  aligned : begin.cpu.spAligned = true
  localAligned : (begin.cpu.sp - 224#64) &&& 15#64 = 0#64
  saveWrite : ∀ i : Fin 12, begin.cpu.mem.canWrite (begin.cpu.sp - 224#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  saveRead : ∀ i : Fin 12, bodyOut.cpu.mem.canRead (bodyOut.cpu.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
  saveOut : ∀ i : Fin 96, 32 ≤
    (begin.cpu.sp - 224#64 + BitVec.ofNat 64 i.val - begin.cpu.readReg64 .x2).toNat
  frame : ∀ p, ¬ (profileFinishWorkspace fast begin.cpu).Contains p → ¬ (finishMac begin.cpu).Contains p →
    bodyOut.cpu.mem.cells p = begin.cpu.mem.cells p

theorem profile_finish_start_body (fast : Bool) (os : System) (base : Addr) (begin : State)
    (inner : ByteList) (k0 : HmacKeyBlock) (extent : Nat) (authority : Authority)
    (g : ProfileFinishCaller fast os base begin.cpu inner k0 extent authority) :
    ∃ bodyOut trace, RoutineLocalSteps (programAt (armFinish os fast) base) begin.cpu trace (enteredState begin.cpu 224#64) ∧
      trace.length = 7 ∧
      ∃ body : ProfileFinishBody fast os base ⟨enteredState begin.cpu 224#64, begin.fpcr⟩ bodyOut inner k0,
        body.extent = extent ∧ body.authority = authority := by
  have layout := g.layout
  have accessible := g.accessible
  have sizeBound := g.sizeBound
  have lengthBound := g.lengthBound
  have typed := g.typed
  have keyAt := g.keyAt
  have pc := g.pc
  have live := g.live
  have loaded := g.loaded
  have shaLoaded := g.shaLoaded
  let s := begin.cpu
  let whole := profileFinishWorkspace fast s
  let start := enteredState s 224#64
  let nested := regionSlice whole 0 (finishSHALower fast)
  let innerOutput := regionSlice whole (finishSHALower fast + 184) 32
  let outerInput := regionSlice whole (finishSHALower fast + 96) 120
  let spill := regionSlice whole (finishSHALower fast) 96
  have wholeValid : whole.Valid := stackRegion_valid _ _ g.available
  have availableSmall : 224 ≤ s.sp.toNat := by have available : finishSHALower fast + 224 ≤ s.sp.toNat := g.available; omega
  have frameAlign : (s.sp - 224#64).toNat % 16 = 0 :=
    stackRegion_aligned _ 224 g.aligned (by decide) availableSmall
  have startAligned : start.sp.toNat % 16 = 0 := frameAlign
  have aligned : s.spAligned = true := by
    change (s.sp &&& 15#64 == 0#64) = true
    rw [stack_mask s.sp g.aligned]
    rfl
  have localAligned : (s.sp - 224#64) &&& 15#64 = 0#64 := stack_mask _ frameAlign
  have startSP : start.sp = s.sp - 224#64 := rfl
  have low : finishSHALower fast ≤ start.sp.toNat := by
    have left := frame_base_end s.sp 224 availableSmall
    have total : finishSHALower fast + 224 ≤ s.sp.toNat := g.available
    change finishSHALower fast ≤ (s.sp - BitVec.ofNat 64 224).toNat
    omega
  have startPC : start.pc = base + 0x1c#64 := by
    change s.pc + 28#64 = _
    rw [pc]
  have startRunning : start.status = .Running := live
  have startReg (r : Arm64.Reg) (gpr : ∃ j : BitVec 5, r = .gpr j ∧ j ≠ 29#5) :
      start.readReg64 r = s.readReg64 r := by
    obtain ⟨j, rfl, ne⟩ := gpr
    by_cases zero : j = 31#5
    · subst j
      rfl
    · simp only [start, enteredState, Arm64.State.setPC, Arm64.State.setMem]
      simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read,
        Arm64.RegFile.write, Arm64.Reg.x29, zero, ne]
  have atInput : start.readReg64 .x0 = s.readReg64 .x0 := startReg _ ⟨0, rfl, by decide⟩
  have atKey : start.readReg64 .x1 = s.readReg64 .x1 := startReg _ ⟨1, rfl, by decide⟩
  have atMac : start.readReg64 .x2 = s.readReg64 .x2 := startReg _ ⟨2, rfl, by decide⟩
  have addr (off bytes : Nat) :
      (regionSlice whole (finishSHALower fast + off) bytes).base = start.sp + BitVec.ofNat 64 off := by
    change whole.base + BitVec.ofNat 64 (finishSHALower fast + off) = _
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have root := congrArg Region.base (stackRegion_slice s.sp (finishSHALower fast + 224) (finishSHALower fast) bytes (by omega))
    have subtract : finishSHALower fast + 224 - finishSHALower fast = 224 := by omega
    rw [subtract] at root
    change whole.base + BitVec.ofNat 64 (finishSHALower fast) = s.sp - 224#64 at root
    rw [root, startSP]
  have span (off bytes : Nat) (fits : finishSHALower fast + off + bytes ≤ (finishSHALower fast + 224)) :
      (⟨start.sp + BitVec.ofNat 64 off, bytes⟩ : Region) = regionSlice whole (finishSHALower fast + off) bytes := by
    change (⟨start.sp + BitVec.ofNat 64 off, bytes⟩ : Region) =
      ⟨(regionSlice whole (finishSHALower fast + off) bytes).base, bytes⟩
    rw [addr off bytes]
  have sliceFits (off n : Nat) (fits : off + n ≤ 224) : finishSHALower fast + off + n ≤ whole.bytes := by
    change _ ≤ (finishSHALower fast + 224)
    omega
  have stackRead (off n : Nat) (fits : off + n ≤ 224) :
      s.mem.canRead (start.sp + BitVec.ofNat 64 off) n = true := by
    rw [← addr off n]
    exact caller_region_read _ whole wholeValid (fun p h => (g.stackRead p h).2) (finishSHALower fast + off) n (sliceFits off n fits)
  have stackWrite (off n : Nat) (fits : off + n ≤ 224) :
      s.mem.canWrite (start.sp + BitVec.ofNat 64 off) n = true := by
    rw [← addr off n]
    exact caller_region_write _ whole wholeValid (fun p h => (g.stackWrite p h).2) (finishSHALower fast + off) n (sliceFits off n fits)
  have enterWrites (i : Fin 12) :
      s.mem.canWrite (s.sp - 224#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    stackWrite _ 8 (by have := i.isLt; omega)
  have enter := enter_finish s aligned localAligned enterWrites
  have firstRun : runRange (armFinish os fast) 0 7 s = some start := by
    rw [finish_local_run os fast .prologue]
    exact enter
  have supported : rangeSupported (armFinish os fast) 0 7 = true := by cases fast <;> cases os <;> decide +kernel
  obtain ⟨pro, proCount⟩ := routine_range_observes (by simpa only [BitVec.add_zero] using pc)
    (by decide) loaded supported firstRun startRunning
  have initial := run_range_grants supported firstRun
  have prologueImage := pro.keeps_code shaLoaded
  have leavingSp : (profileInnerCall os fast base start).sp = start.sp := (inner_call_registers start).2.2.2.2.2.1
  obtain ⟨inPtr, digestPtr, keySaved, macSaved, _, _, callMem⟩ := inner_call_registers start
  change (profileInnerCall os fast base start).readReg64 .x0 = _ at inPtr
  change (profileInnerCall os fast base start).readReg64 .x1 = _ at digestPtr
  change (profileInnerCall os fast base start).readReg64 .x19 = _ at keySaved
  change (profileInnerCall os fast base start).readReg64 .x20 = _ at macSaved
  change (profileInnerCall os fast base start).mem = _ at callMem
  have inputRegion : callerInput (profileInnerCall os fast base start) extent = finishInput s extent := by
    simp only [callerInput, finishInput, inPtr, atInput]
  have nestedStack : (finishSHAMemory fast (armSHATarget os fast base) (profileInnerCall os fast base start) extent).frame = nested := by
    change (⟨(profileInnerCall os fast base start).sp - BitVec.ofNat 64 (finishSHALower fast), finishSHALower fast⟩ : Region) = _
    rw [leavingSp, startSP, BitVec.sub_sub, BitVec.add_comm 224#64, ← show BitVec.ofNat 64 224 = 224#64 from rfl, ← BitVec.ofNat_add]
    change (⟨s.sp - BitVec.ofNat 64 (finishSHALower fast + 224), finishSHALower fast⟩ : Region) = _
    exact (stackRegion_slice _ (finishSHALower fast + 224) 0 (finishSHALower fast) (by omega)).symm
  have localDigest : callerOutput (profileInnerCall os fast base start) = innerOutput := by
    change (⟨(profileInnerCall os fast base start).readReg64 .x1, 32⟩ : Region) = _
    rw [digestPtr]
    exact span 184 32 (by omega)
  have innerFits : (finishSHALower fast + 184) + 32 ≤ whole.bytes := by change (finishSHALower fast + 184) + 32 ≤ (finishSHALower fast + 224); omega
  have nestedFits : 0 + finishSHALower fast ≤ whole.bytes := by change 0 + finishSHALower fast ≤ (finishSHALower fast + 224); omega
  have outerFits : (finishSHALower fast + 96) + 120 ≤ whole.bytes := by change (finishSHALower fast + 96) + 120 ≤ (finishSHALower fast + 224); omega
  have spillFits : finishSHALower fast + 96 ≤ whole.bytes := by change finishSHALower fast + 96 ≤ (finishSHALower fast + 224); omega
  have nestedValid : nested.Valid := regionSlice_valid _ _ _ wholeValid nestedFits
  have localValid : innerOutput.Valid := regionSlice_valid _ _ _ wholeValid innerFits
  have outerValid : outerInput.Valid := regionSlice_valid _ _ _ wholeValid outerFits
  have inNested (p : Addr) (h : nested.Contains p) : whole.Contains p :=
    regionSlice_inside _ _ _ wholeValid nestedFits p h
  have inLocal (p : Addr) (h : innerOutput.Contains p) : whole.Contains p :=
    regionSlice_inside _ _ _ wholeValid innerFits p h
  have inOuter (p : Addr) (h : outerInput.Contains p) : whole.Contains p :=
    regionSlice_inside _ _ _ wholeValid outerFits p h
  have startKeep (p : Addr) (outside : ¬ whole.Contains p) : start.mem.cells p = s.mem.cells p := by
    have valid : spill.Valid := regionSlice_valid _ _ _ wholeValid spillFits
    have off : ¬ spill.Contains p := fun h => outside (regionSlice_inside _ _ _ wholeValid spillFits p h)
    have delta := caller_outside_delta spill valid p off
    change 96 ≤ (p - (regionSlice whole (finishSHALower fast + 0) 96).base).toNat at delta
    rw [addr 0 96, BitVec.add_zero, startSP] at delta
    exact writeWords_outside _ _ _ 12 _ delta
  have value : EncodedByteList (profileInnerCall os fast base start).mem ((profileInnerCall os fast base start).readReg64 .x0) inner := by
    rw [callMem, inPtr, atInput]
    exact typed.preserved layout accessible g.inputValid
      (fun p h => startKeep p (fun held => g.stackInput p ⟨held, h⟩))
  have firstSha : FinishSHAResources fast (armSHATarget os fast base) (profileInnerCall os fast base start) extent authority := {
    loaded := by rw [callMem]; exact prologueImage
    messageAligned := by change ((profileInnerCall os fast base start).readReg64 .x0).toNat % 8 = 0; rw [inPtr, atInput]; exact g.inputAligned
    digestAligned := by
      change ((profileInnerCall os fast base start).readReg64 .x1).toNat % 8 = 0
      rw [digestPtr, BitVec.toNat_add]
      change ((start.sp.toNat + 184) % 2 ^ 64) % 8 = 0
      omega
    stackAligned := leavingSp.symm ▸ startAligned
    stackAvailable := leavingSp.symm ▸ low
    inputValid := by change (callerInput (profileInnerCall os fast base start) extent).Valid; rw [inputRegion]; exact g.inputValid
    outputValid := by change (callerOutput (profileInnerCall os fast base start)).Valid; rw [localDigest]; exact localValid
    stackValid := nestedStack.symm ▸ nestedValid
    imageValid := g.imageValid
    outputInput := fun p h => g.stackInput p ⟨inLocal p (localDigest ▸ h.1), inputRegion ▸ h.2⟩
    outputStack := by
      rw [localDigest, nestedStack]
      intro p h
      exact regionSlices_disjoint whole 0 (finishSHALower fast) (finishSHALower fast + 184) 32 wholeValid (by omega) innerFits p ⟨h.2, h.1⟩
    outputImage := fun p h => g.stackImage p ⟨inLocal p (localDigest ▸ h.1), h.2⟩
    stackInput := fun p h => g.stackInput p ⟨inNested p (nestedStack ▸ h.1), inputRegion ▸ h.2⟩
    stackImage := fun p h => g.stackImage p ⟨inNested p (nestedStack ▸ h.1), h.2⟩
    inputRead := fun p h => by
      rw [callMem]
      exact ⟨(g.inputRead p (inputRegion ▸ h)).1, initial.read _ _ (g.inputRead p (inputRegion ▸ h)).2⟩
    stackRead := fun p h => by
      rw [callMem]
      exact ⟨(g.stackRead p (inNested p (nestedStack ▸ h))).1, initial.read _ _ (g.stackRead p (inNested p (nestedStack ▸ h))).2⟩
    stackWrite := fun p h => by rw [callMem, initial.write]; exact g.stackWrite p (inNested p (nestedStack ▸ h))
    outputWrite := fun p h => by rw [callMem, initial.write]; exact g.stackWrite p (inLocal p (localDigest ▸ h))
    imageRead := fun p h => by
      rw [callMem]
      exact ⟨(g.shaRead p h).1, initial.read _ _ (g.shaRead p h).2⟩
    execute := g.shaExecute
  }
  have firstEntry := finish_sha_entry firstSha layout accessible sizeBound lengthBound value rfl
    (show (profileInnerCall os fast base start).status = .Running from startRunning)
  have actualKey (i : Fin 64) : start.mem.read8 (start.readReg64 .x1 + BitVec.ofNat 64 i.val) =
      k0[i.val].toBitVec := by
    rw [atKey]
    have inside := caller_region_contains_offset _ g.keyValid i.val i.isLt
    exact (read8_of_cell _ (startKeep _ (fun hit => g.stackKey _ ⟨hit, inside⟩))).trans (keyAt i)
  have offKey (i : Fin 64) {off n : Nat} (fit : off + n ≤ 224) :
      n ≤ (start.readReg64 .x1 + BitVec.ofNat 64 i.val - (start.sp + BitVec.ofNat 64 off)).toNat := by
    let slice := regionSlice whole (finishSHALower fast + off) n
    have valid : slice.Valid := regionSlice_valid _ _ _ wholeValid (sliceFits _ _ fit)
    have h := caller_outside_delta slice valid (start.readReg64 .x1 + BitVec.ofNat 64 i.val) (by
      intro hit
      apply g.stackKey _
      refine ⟨regionSlice_inside _ _ _ wholeValid (sliceFits _ _ fit) _ hit, ?_⟩
      rw [atKey]
      exact caller_region_contains_offset _ g.keyValid i.val i.isLt)
    change n ≤ (start.readReg64 .x1 + BitVec.ofNat 64 i.val -
      (regionSlice whole (finishSHALower fast + off) n).base).toNat at h
    rwa [addr] at h
  have keyNested (i : Fin 64) :
      finishSHALower fast ≤ (start.readReg64 .x1 + BitVec.ofNat 64 i.val - finishSHAStart fast start).toNat := by
    have h := caller_outside_delta nested nestedValid (start.readReg64 .x1 + BitVec.ofNat 64 i.val) (by
      intro hit
      apply g.stackKey _
      refine ⟨inNested _ hit, ?_⟩
      rw [atKey]
      exact caller_region_contains_offset _ g.keyValid i.val i.isLt)
    have relation : nested.base = finishSHAStart fast start :=
      (congrArg Region.base nestedStack).symm
    change finishSHALower fast ≤ (_ - nested.base).toNat at h
    rwa [relation] at h
  have bodyResult := profile_finish_body fast os base ⟨start, begin.fpcr⟩ inner k0 extent authority startPC lengthBound firstEntry
    (by simp [Arm64.State.spAligned, startSP, localAligned]) actualKey keyNested
    (fun i => offKey i (off := 184) (n := 32) (by decide))
    (fun i => offKey i (off := 96) (n := 24) (by decide))
    (fun i => offKey i (off := 120) (n := 64) (by decide))
  obtain ⟨bodyOut, body, bodyExtent, bodyAuthority⟩ := bodyResult (by
    intro mid call
    have actualSP := call.sp.trans leavingSp
    have savedKey : mid.cpu.readReg64 .x19 = s.readReg64 .x1 := by
      have h := congrFun call.saved (⟨1, by decide⟩ : Fin 13)
      exact h.trans (keySaved.trans atKey)
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [actualSP, call.grants.write, callMem, initial.write, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact stackWrite _ _ (by have := i.isLt; omega)
    · intro i
      rw [actualSP, call.grants.write, callMem, initial.write, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact stackWrite _ _ (by have := i.isLt; omega)
    · intro i
      rw [savedKey]
      apply call.grants.read
      rw [callMem]
      apply initial.read
      exact caller_region_read _ _ g.keyValid (fun p h => (g.keyRead p h).2) (8 * i.val) 8 (by have := i.isLt; change _ ≤ 64; omega)) (by
    intro mid observations header mask outer innerRun hashed headerRun maskRun padRun outerSP outerMac
    have localA := run_range_grants (by decide +kernel) headerRun
    have localB := run_range_grants (by decide +kernel) maskRun
    have localC := run_range_grants (by decide +kernel) padRun
    have afterSha : GrantsPreserved start.mem mid.cpu.mem := by
      have kept := hashed.grants
      rwa [callMem] at kept
    have stage := initial.trans (afterSha.trans (localA.trans (localB.trans localC)))
    obtain ⟨ptr, mac, _, rsp, memory⟩ := outer_call_registers outer
    change (profileOuterCall os fast base outer).readReg64 .x0 = _ at ptr
    change (profileOuterCall os fast base outer).readReg64 .x1 = _ at mac
    change (profileOuterCall os fast base outer).sp = _ at rsp
    change (profileOuterCall os fast base outer).mem = _ at memory
    have iRegion : callerInput (profileOuterCall os fast base outer) 120 = outerInput := by
      change (⟨(profileOuterCall os fast base outer).readReg64 .x0, 120⟩ : Region) = _
      rw [ptr, outerSP]
      exact span 96 120 (by omega)
    have oRegion : callerOutput (profileOuterCall os fast base outer) = finishMac s := by
      simp only [callerOutput, finishMac, mac, outerMac, atMac]
    have sRegion : (finishSHAMemory fast (armSHATarget os fast base) (profileOuterCall os fast base outer) 120).frame = nested := by
      change (⟨(profileOuterCall os fast base outer).sp - BitVec.ofNat 64 (finishSHALower fast), finishSHALower fast⟩ : Region) = _
      rw [rsp, outerSP, ← leavingSp]
      exact nestedStack
    have loadedMid : (finishSHAProgram fast (armSHATarget os fast base)).CodeLoaded mid.cpu.mem := by
      apply codeLoaded_of_cells prologueImage
      intro j hj
      have inImage := finish_sha_code_cell fast _ g.imageValid j hj
      have offNested : ¬ nested.Contains _ := fun h => g.stackImage _ ⟨inNested _ h, inImage⟩
      have offDigest : ¬ innerOutput.Contains _ := fun h => g.stackImage _ ⟨inLocal _ h, inImage⟩
      have first := caller_outside_delta nested nestedValid _ offNested
      have second := caller_outside_delta innerOutput localValid _ offDigest
      change finishSHALower fast ≤ (_ - nested.base).toNat at first
      change 32 ≤ (_ - innerOutput.base).toNat at second
      rw [← congrArg Region.base nestedStack] at first
      rw [← congrArg Region.base localDigest] at second
      exact (hashed.frame _ first second).trans (congrArg (fun m : Arm64.Memory => m.cells _) callMem)
    have loadedHeader := run_range_keeps_code (by decide +kernel) headerRun loadedMid
    have loadedMask := run_range_keeps_code (by decide +kernel) maskRun loadedHeader
    have loadedOuter := run_range_keeps_code (by decide +kernel) padRun loadedMask
    exact {
      loaded := by
        rw [memory]
        exact loadedOuter
      messageAligned := by
        change ((profileOuterCall os fast base outer).readReg64 .x0).toNat % 8 = 0
        rw [ptr, outerSP, BitVec.toNat_add]
        change ((start.sp.toNat + 96) % 2 ^ 64) % 8 = 0
        omega
      digestAligned := by
        change ((profileOuterCall os fast base outer).readReg64 .x1).toNat % 8 = 0
        rw [mac, outerMac, atMac]; exact g.outputAligned
      stackAligned := by rw [rsp, outerSP]; exact startAligned
      stackAvailable := by rw [rsp, outerSP]; exact low
      inputValid := by change (callerInput (profileOuterCall os fast base outer) 120).Valid; rw [iRegion]; exact outerValid
      outputValid := by change (callerOutput (profileOuterCall os fast base outer)).Valid; rw [oRegion]; exact g.macValid
      stackValid := sRegion.symm ▸ nestedValid
      imageValid := g.imageValid
      outputInput := fun p h => g.stackMac p ⟨inOuter p (iRegion ▸ h.2), oRegion ▸ h.1⟩
      outputStack := fun p h => g.stackMac p ⟨inNested p (sRegion ▸ h.2), oRegion ▸ h.1⟩
      outputImage := fun p h => g.macImage p ⟨oRegion ▸ h.1, h.2⟩
      stackInput := by
        rw [sRegion, iRegion]
        exact regionSlices_disjoint whole 0 (finishSHALower fast) (finishSHALower fast + 96) 120 wholeValid (by omega) outerFits
      stackImage := fun p h => g.stackImage p ⟨inNested p (sRegion ▸ h.1), h.2⟩
      inputRead := fun p h => by
        rw [memory]
        exact ⟨(g.stackRead p (inOuter p (iRegion ▸ h))).1, stage.read _ _ (g.stackRead p (inOuter p (iRegion ▸ h))).2⟩
      stackRead := fun p h => by
        rw [memory]
        exact ⟨(g.stackRead p (inNested p (sRegion ▸ h))).1, stage.read _ _ (g.stackRead p (inNested p (sRegion ▸ h))).2⟩
      stackWrite := fun p h => by rw [memory, stage.write]; exact g.stackWrite p (inNested p (sRegion ▸ h))
      outputWrite := fun p h => by rw [memory, stage.write]; exact g.macWrite p (oRegion ▸ h)
      imageRead := fun p h => by
        rw [memory]
        exact ⟨(g.shaRead p h).1, stage.read _ _ (g.shaRead p h).2⟩
      execute := g.shaExecute
    })
  exact ⟨bodyOut, _, pro, proCount, body, bodyExtent, bodyAuthority⟩

set_option maxHeartbeats 15000000 in
set_option diagnostics true in
theorem profile_finish_ready {fast : Bool} {os : System} {base : Addr} {begin bodyOut : State}
    {inner : ByteList} {k0 : HmacKeyBlock} {extent : Nat} {authority : Authority}
    (g : ProfileFinishCaller fast os base begin.cpu inner k0 extent authority)
    (body : ProfileFinishBody fast os base ⟨enteredState begin.cpu 224#64, begin.fpcr⟩ bodyOut inner k0)
    {trace : List InstructionObservation}
    (pro : RoutineLocalSteps (programAt (armFinish os fast) base) begin.cpu trace (enteredState begin.cpu 224#64)) :
    ∃ ready : ProfileFinishReady fast os base begin bodyOut inner k0, ready.body = body := by
  let s := begin.cpu
  let whole := profileFinishWorkspace fast s
  let start := enteredState s 224#64
  let nested := regionSlice whole 0 (finishSHALower fast)
  let innerOutput := regionSlice whole (finishSHALower fast + 184) 32
  let spill := regionSlice whole (finishSHALower fast) 96
  have loaded := g.loaded
  have wholeValid : whole.Valid := stackRegion_valid _ _ g.available
  have size : finishSHALower fast + 224 ≤ s.sp.toNat := g.available
  have availableSmall : 224 ≤ s.sp.toNat := by omega
  have frameAlign : (s.sp - 224#64).toNat % 16 = 0 :=
    stackRegion_aligned _ 224 g.aligned (by decide) availableSmall
  have aligned : s.spAligned = true := by
    change (s.sp &&& 15#64 == 0#64) = true
    rw [stack_mask s.sp g.aligned]
    rfl
  have localAligned : (s.sp - 224#64) &&& 15#64 = 0#64 := stack_mask _ frameAlign
  have startSP : start.sp = s.sp - 224#64 := rfl
  have startPC : start.pc = base + 0x1c#64 := by
    change s.pc + 28#64 = _
    rw [g.pc]
  have addr (off bytes : Nat) :
      (regionSlice whole (finishSHALower fast + off) bytes).base = start.sp + BitVec.ofNat 64 off := by
    change whole.base + BitVec.ofNat 64 (finishSHALower fast + off) = _
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have root := congrArg Region.base (stackRegion_slice s.sp (finishSHALower fast + 224) (finishSHALower fast) bytes (by omega))
    have subtract : finishSHALower fast + 224 - finishSHALower fast = 224 := by omega
    rw [subtract] at root
    change whole.base + BitVec.ofNat 64 (finishSHALower fast) = s.sp - 224#64 at root
    rw [root, startSP]
  have sliceFits (off n : Nat) (fits : off + n ≤ 224) : finishSHALower fast + off + n ≤ whole.bytes := by
    change _ ≤ (finishSHALower fast + 224)
    omega
  have stackRead (off n : Nat) (fits : off + n ≤ 224) :
      s.mem.canRead (start.sp + BitVec.ofNat 64 off) n = true := by
    rw [← addr off n]
    exact caller_region_read _ whole wholeValid (fun p h => (g.stackRead p h).2) (finishSHALower fast + off) n (sliceFits off n fits)
  have stackWrite (off n : Nat) (fits : off + n ≤ 224) :
      s.mem.canWrite (start.sp + BitVec.ofNat 64 off) n = true := by
    rw [← addr off n]
    exact caller_region_write _ whole wholeValid (fun p h => (g.stackWrite p h).2) (finishSHALower fast + off) n (sliceFits off n fits)
  have enterWrites (i : Fin 12) :
      s.mem.canWrite (s.sp - 224#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    stackWrite _ 8 (by have := i.isLt; omega)
  have initial := run_range_grants (by decide +kernel) (enter_finish s aligned localAligned enterWrites)
  have atMac : start.readReg64 .x2 = s.readReg64 .x2 := by
    simp (config := {decide := true}) [start, enteredState, reg_write_gpr, Arm64.Reg.x2, Arm64.Reg.x29]
  have callMem : (profileInnerCall os fast base start).mem = start.mem := (inner_call_registers start).2.2.2.2.2.2
  have nestedBase : nested.base = finishSHAStart fast start := by
    change (regionSlice (stackRegion s.sp (finishSHALower fast + 224)) 0 (finishSHALower fast)).base =
      start.sp - BitVec.ofNat 64 (finishSHALower fast)
    rw [stackRegion_slice _ (finishSHALower fast + 224) 0 _ (by omega), startSP,
      BitVec.sub_sub, BitVec.add_comm 224#64, ← show BitVec.ofNat 64 224 = 224#64 from rfl,
      ← BitVec.ofNat_add]
    rfl
  have digestBase : innerOutput.base = (profileInnerCall os fast base start).readReg64 .x1 :=
    (addr 184 32).trans (inner_call_registers start).2.1.symm
  have nestedFits : 0 + finishSHALower fast ≤ whole.bytes := by change 0 + finishSHALower fast ≤ finishSHALower fast + 224; omega
  have localFits := sliceFits 184 32 (by decide)
  have spillFits := sliceFits 0 96 (by decide)
  have nestedValid : nested.Valid := regionSlice_valid _ _ _ wholeValid nestedFits
  have localValid : innerOutput.Valid := regionSlice_valid _ _ _ wholeValid localFits
  have inNested (p : Addr) (h : nested.Contains p) : whole.Contains p :=
    regionSlice_inside _ _ _ wholeValid nestedFits p h
  have inLocal (p : Addr) (h : innerOutput.Contains p) : whole.Contains p :=
    regionSlice_inside _ _ _ wholeValid localFits p h
  have startKeep (p : Addr) (outside : ¬ whole.Contains p) : start.mem.cells p = s.mem.cells p := by
    have valid : spill.Valid := regionSlice_valid _ _ _ wholeValid spillFits
    have off : ¬ spill.Contains p := fun h => outside (regionSlice_inside _ _ _ wholeValid spillFits p h)
    have delta := caller_outside_delta spill valid p off
    change 96 ≤ (p - (regionSlice whole (finishSHALower fast + 0) 96).base).toNat at delta
    rw [addr 0 96, BitVec.add_zero, startSP] at delta
    exact writeWords_outside _ _ _ 12 _ delta
  have spillRead (i : Fin 12) :
      bodyOut.cpu.mem.canRead (bodyOut.cpu.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [body.sp]
    have middle := body.innerResult.grants.trans
      ((run_range_grants (by decide +kernel) body.writeHeader).trans
        ((run_range_grants (by decide +kernel) body.preparePad).trans
          (run_range_grants (by decide +kernel) body.writePad)))
    apply body.outerResult.grants.read
    change body.outerList.mem.canRead (start.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
    apply middle.read
    rw [callMem]
    exact initial.read _ _ (stackRead _ 8 (by have := i.isLt; omega))
  have macOffSpills (i : Fin 96) :
      32 ≤ (s.sp - 224#64 + BitVec.ofNat 64 i.val - s.readReg64 .x2).toNat := by
    have valid : spill.Valid := regionSlice_valid _ _ _ wholeValid spillFits
    have before : spill.base = s.sp - 224#64 := by
      have addr0 := addr 0 96
      rw [BitVec.add_zero, startSP] at addr0
      exact addr0
    have inside := caller_region_contains_offset spill valid i.val i.isLt
    rw [before] at inside
    exact caller_outside_delta _ g.macValid _ (fun hit =>
      g.stackMac _ ⟨regionSlice_inside _ _ _ wholeValid spillFits _ inside, hit⟩)
  have outsideNested (p : Addr) (offStack : ¬ whole.Contains p) :
      finishSHALower fast ≤ (p - finishSHAStart fast start).toNat := by
    have h := caller_outside_delta nested nestedValid p (fun hit => offStack (inNested p hit))
    change finishSHALower fast ≤ (p - nested.base).toNat at h
    rwa [nestedBase] at h
  have frame (p : Addr) (offStack : ¬ whole.Contains p) (offMac : ¬ (finishMac s).Contains p) :
      bodyOut.cpu.mem.cells p = s.mem.cells p := by
    have away (off n : Nat) (fits : off + n ≤ 224) :
        n ≤ (p - (start.sp + BitVec.ofNat 64 off)).toNat := by
      rw [← addr off n]
      exact caller_outside_delta (regionSlice whole (finishSHALower fast + off) n)
        (regionSlice_valid _ _ _ wholeValid (sliceFits off n fits)) p
        (fun hit => offStack (regionSlice_inside _ _ _ wholeValid (sliceFits off n fits) _ hit))
    exact (body.frame p (outsideNested p offStack) (away 96 24 (by decide)) (away 120 64 (by decide))
      (away 184 32 (by decide)) (by rw [atMac]; exact caller_outside_delta _ g.macValid p offMac)).trans
      (startKeep p offStack)
  have helperByte (i : Nat) (lim : i < (programAt (armFinish os fast) base).code.length) :
      (profileFinishText fast os base).Contains (base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ g.helperValid i lim
  have between : (programAt (armFinish os fast) base).CodeLoaded body.afterInner.cpu.mem := by
    apply codeLoaded_of_cells loaded
    intro i hi
    let p := base + BitVec.ofNat 64 i
    have inHelper := helperByte i hi
    have offStack : ¬ whole.Contains p := fun h => g.stackHelper p ⟨h, inHelper⟩
    have offLocal : ¬ innerOutput.Contains p := fun h => offStack (inLocal p h)
    have delta := caller_outside_delta innerOutput localValid p offLocal
    change 32 ≤ (p - innerOutput.base).toNat at delta
    rw [digestBase] at delta
    exact (body.innerResult.frame p (outsideNested p offStack) delta).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) callMem).trans (startKeep p offStack))
  have after : (programAt (armFinish os fast) base).CodeLoaded bodyOut.cpu.mem := by
    apply codeLoaded_of_cells loaded
    intro i hi
    have inHelper := helperByte i hi
    exact frame _ (fun h => g.stackHelper _ ⟨h, inHelper⟩) (fun h => g.macHelper _ ⟨h, inHelper⟩)
  exact ⟨{
    body := body
    pc := startPC
    preloaded := pro.keeps_code loaded
    betweenLoaded := between
    postloaded := after
    aligned := aligned
    localAligned := localAligned
    saveWrite := enterWrites
    saveRead := spillRead
    saveOut := macOffSpills
    frame := frame
  }, rfl⟩

end Crypto.HMACSHA256.ARM64
