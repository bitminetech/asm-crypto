import Proofs.P256PointAdd.X86Caller

namespace Crypto.P256.PointAdd.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint disjoint_subsets stackRegion)
open Crypto.HMACSHA256.X86_64 (saveSlots savedBase frame_saved_outside frame_saved_memory)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.X86_64 (data_grants_append DataGrants data_grants_of_events pushData writeWord)
open Crypto.P256.PointLoad.X86_64 (permits_read permits_write)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem input_source (s : Cpu) (live : s.ms = none) : RCX.source copyIn (openFrame s) = inputRegion s := by
  unfold RCX.source copyIn inputRegion
  rw [(open_frame_effect s live).input]
  simp

theorem input_destination (s : Cpu) (live : s.ms = none) :
    RCX.destination copyIn (openFrame s) = regionSlice (reserved s) 56 96 := by
  unfold RCX.destination copyIn reserved
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide), (open_frame_effect s live).stack]
  simp

private theorem saved_offsets (s : Cpu) :
    pushData saveSlots (s.regs.get .rsp) =
      [552, 544, 536, 528, 520, 512].map (fun off : Nat => writeWord ((reserved s).base + BitVec.ofNat 64 off)) := by
  simp only [pushData, saveSlots, List.map_cons, List.map_nil, BitVec.sub_sub]
  unfold reserved stackRegion
  change [writeWord (s.regs.get .rsp - 8#64), writeWord (s.regs.get .rsp - 16#64),
      writeWord (s.regs.get .rsp - 24#64), writeWord (s.regs.get .rsp - 32#64),
      writeWord (s.regs.get .rsp - 40#64), writeWord (s.regs.get .rsp - 48#64)] =
    [writeWord (s.regs.get .rsp - 560#64 + 552#64), writeWord (s.regs.get .rsp - 560#64 + 544#64),
      writeWord (s.regs.get .rsp - 560#64 + 536#64), writeWord (s.regs.get .rsp - 560#64 + 528#64),
      writeWord (s.regs.get .rsp - 560#64 + 520#64), writeWord (s.regs.get .rsp - 560#64 + 512#64)]
  have offset (p i : Val) : p - 560#64 + i = p - (560#64 - i) := by bv_omega
  simp only [offset, BitVec.reduceSub]

private theorem save_grants {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    DataGrants a (enter ++ setup) s := by
  apply data_grants_of_events (open_data s c.live)
  rw [saved_offsets]
  intro access present
  obtain ⟨off, bounded, rfl⟩ := List.mem_map.mp present
  have fits : ∀ i ∈ [552, 544, 536, 528, 520, 512], i + 8 ≤ 560 := by decide +kernel
  exact permits_write c.stackWrite off 8 (fits off bounded)

theorem second_source (s : Cpu) (live : s.ms = none) :
    RCX.source copyInSecond (openFrame s) = secondRegion s := by
  unfold RCX.source copyInSecond secondRegion
  rw [(open_frame_effect s live).second]
  simp

theorem second_destination (s : Cpu) (live : s.ms = none) :
    RCX.destination copyInSecond (openFrame s) = regionSlice (reserved s) 152 96 := by
  unfold RCX.destination copyInSecond reserved
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide), (open_frame_effect s live).stack]
  congr 1
  bv_omega

private theorem input_grants {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s)
    (copy : InputsCopied s) : DataGrants a copyInput (openFrame s) := by
  rw [copyInput, data_grants_append]
  change _ ∧ DataGrants a copySecond (loadFirst s)
  constructor
  · rw [← input_copy_shape]
    apply RCX.copy_grants _ _ (open_frame_effect s c.live).live
    · intro i bounded
      rw [input_source s c.live]
      exact permits_read c.input (8 * i) 8 (by change _ ≤ 96; omega)
    · intro i bounded
      rw [input_destination s c.live]
      change Crypto.Poly1305.X86_64.DataPermitted a
        ⟨true, (reserved s).base + BitVec.ofNat 64 56 + BitVec.ofNat 64 (8 * i), 8⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact permits_write c.stackWrite _ _ (by change _ ≤ 560; omega)
  · rw [← second_copy_shape]
    apply RCX.copy_grants _ _ copy.first.live
    · intro i bounded
      rw [copy.secondSource, second_source s c.live]
      exact permits_read c.second (8 * i) 8 (by change _ ≤ 96; omega)
    · intro i bounded
      rw [copy.secondDestination, second_destination s c.live]
      change Crypto.Poly1305.X86_64.DataPermitted a
        ⟨true, (reserved s).base + BitVec.ofNat 64 152 + BitVec.ofNat 64 (8 * i), 8⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact permits_write c.stackWrite _ _ (by change _ ≤ 560; omega)

private theorem loaded_coordinates {base : Val} {a : Authority} {s : Cpu}
    (c : Invocation base a s) (copy : InputsCopied s) (geometry : InputGeometry s)
    (saved : (savedRegion s).Valid) :
    ((⟨values (loadPoint s) 0, values (loadPoint s) 1, values (loadPoint s) 2⟩ : Point Nat) =
      pointAt s (s.regs.get .rdi)) ∧
    ((⟨values (loadPoint s) 3, values (loadPoint s) 4, values (loadPoint s) 5⟩ : Point Nat) =
      pointAt s (s.regs.get .rsi)) := by
  have keepOpen (r : Region) (apart : (frameSpan s).Disjoint r) (p : Val) (inside : r.Contains p) :
      (byteView (openFrame s).mem).cells p = (byteView s.mem).cells p := by
    have savedInside := regionSlice_inside (frameSpan s) 512 56 c.frameValid (by change _ ≤ 568; decide)
    have outsideSave : ¬(savedRegion s).Contains p := by
      rw [saved_slice]
      exact fun hit => apart p ⟨savedInside p hit, inside⟩
    have far := caller_outside_delta _ saved p outsideSave
    have outside := frame_saved_outside .finish s p (by change 56 ≤ (p - savedBase s).toNat at far; omega)
    rw [(open_frame_effect s c.live).memory, ← frame_saved_memory .finish s]
    change (Arm64.Memory.ofFn (Crypto.HMACSHA256.X86_64.enteredFrame .finish s).mem.read).cells p =
      (Arm64.Memory.ofFn s.mem.read).cells p
    simp [Arm64.Memory.ofFn, outside]
  have keepFirstTarget p (hit : (RCX.destination copyIn (openFrame s)).Contains p) :
      (byteView (loadPoint s).mem).cells p = (byteView (loadFirst s).mem).cells p := by
    apply RCX.copied_outside copy.second (copy.secondDestination.symm ▸ geometry.secondDestination)
    rw [copy.secondDestination, second_destination s c.live]
    have first : (regionSlice (reserved s) 56 96).Contains p := by simpa only [input_destination s c.live] using hit
    exact fun other => regionSlices_disjoint _ _ _ _ _ c.stackWrite.valid
      (by decide : 56 + 96 ≤ 152) (by change 152 + 96 ≤ 560; decide) p ⟨first, other⟩
  have keepSecondSource p (hit : (secondRegion s).Contains p) :
      (byteView (loadFirst s).mem).cells p = (byteView s.mem).cells p := by
    apply Eq.trans (RCX.copied_outside copy.first geometry.firstDestination ?_) (keepOpen _ c.frameSecond p hit)
    rw [input_destination s c.live]
    exact fun other => c.frameSecond p ⟨stack_in_frame s c.frameValid p
      (regionSlice_inside _ _ _ c.stackWrite.valid (by change 56 + 96 ≤ 560; decide) p other), hit⟩
  have stackFirst := copy.first.registers .rsp (by decide)
  have stackFinal := copy.registers .rsp (by decide)
  have first (i : Fin 3) :
      readLimbs (byteView (loadPoint s).mem) ((loadPoint s).regs.get .rsp + BitVec.ofNat 64 (32 * i.val)) =
      readLimbs (byteView s.mem) (s.regs.get .rdi + BitVec.ofNat 64 (32 * i.val)) := by
    have bounds : 32 * i.val + 32 ≤ 96 := by omega
    have stays := Crypto.P256.PointLoad.read_limbs_on geometry.firstDestination keepFirstTarget
      (32 * i.val) bounds
    have destOpen : (RCX.destination copyIn (openFrame s)).base = (openFrame s).regs.get .rsp := by
      change (openFrame s).regs.get .rsp + 0#64 = _
      exact BitVec.add_zero _
    have destFirst : (RCX.destination copyIn (loadFirst s)).base = (openFrame s).regs.get .rsp := by
      change (loadFirst s).regs.get .rsp + 0#64 = _
      rw [BitVec.add_zero, stackFirst]
    rw [destOpen] at stays
    have copied := RCX.copied_limbs copyIn (openFrame s) (loadFirst s) copy.first i
    rw [input_source s c.live, destFirst] at copied
    have unchanged := Crypto.P256.PointLoad.read_limbs_on c.input.valid (keepOpen _ c.frameInput)
      (32 * i.val) bounds
    rw [stackFinal]
    exact stays.trans (copied.trans unchanged)
  have second (i : Fin 3) :
      readLimbs (byteView (loadPoint s).mem) ((loadPoint s).regs.get .rsp + BitVec.ofNat 64 (96 + 32 * i.val)) =
      readLimbs (byteView s.mem) (s.regs.get .rsi + BitVec.ofNat 64 (32 * i.val)) := by
    have copied := RCX.copied_limbs copyInSecond (loadFirst s) (loadPoint s) copy.second i
    rw [copy.secondSource, second_source s c.live] at copied
    have unchanged := Crypto.P256.PointLoad.read_limbs_on c.second.valid keepSecondSource (32 * i.val)
      (by change _ ≤ 96; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact copied.trans unchanged
  constructor
  · have x := congrArg Crypto.P256.ModAdd.Words.value (first 0)
    have y := congrArg Crypto.P256.ModAdd.Words.value (first 1)
    have z := congrArg Crypto.P256.ModAdd.Words.value (first 2)
    change values (loadPoint s) 0 =
      (readLimbs (byteView s.mem) (s.regs.get .rdi + 0#64)).value at x
    rw [BitVec.add_zero] at x
    change values (loadPoint s) 1 =
      (readLimbs (byteView s.mem) (s.regs.get .rdi + 32#64)).value at y
    change values (loadPoint s) 2 =
      (readLimbs (byteView s.mem) (s.regs.get .rdi + 64#64)).value at z
    unfold pointAt
    rw [x, y, z]
  · have x := congrArg Crypto.P256.ModAdd.Words.value (second 0)
    have y := congrArg Crypto.P256.ModAdd.Words.value (second 1)
    have z := congrArg Crypto.P256.ModAdd.Words.value (second 2)
    change values (loadPoint s) 3 =
      (readLimbs (byteView s.mem) (s.regs.get .rsi + 0#64)).value at x
    rw [BitVec.add_zero] at x
    change values (loadPoint s) 4 =
      (readLimbs (byteView s.mem) (s.regs.get .rsi + 32#64)).value at y
    change values (loadPoint s) 5 =
      (readLimbs (byteView s.mem) (s.regs.get .rsi + 64#64)).value at z
    unfold pointAt
    rw [x, y, z]

structure PreparedInvocation (base : Val) (a : Authority) (s : Cpu) : Prop where
  copy : InputsCopied s
  geometry : InputGeometry s
  view : CallerWords base s (loadPoint s)
  work : Resources base a (loadPoint s)
  coefficient : values (loadPoint s) 14 = coefficient.raw.val
  savedValid : (savedRegion s).Valid
  inputSeparate : (RCX.destination copyIn (openFrame s)).Disjoint (savedRegion s)
  secondSeparate : (RCX.destination copyInSecond (openFrame s)).Disjoint (savedRegion s)
  coordinates : (⟨values (loadPoint s) 0, values (loadPoint s) 1, values (loadPoint s) 2⟩ : Point Nat) =
    pointAt s (s.regs.get .rdi)
  secondCoordinates : (⟨values (loadPoint s) 3, values (loadPoint s) 4, values (loadPoint s) 5⟩ : Point Nat) =
    pointAt s (s.regs.get .rsi)

theorem prepare_invocation {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    LinkedReplay (family base) a s
      (parentTrace (enter ++ setup) s ++ parentTrace copyInput (openFrame s)) (loadPoint s) ∧
      PreparedInvocation base a s := by
  have opened := open_frame_effect s c.live
  have saved : (savedRegion s).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ _ _ c.frameValid (by change _ ≤ 568; decide)
  have inputValid : (RCX.source copyIn (openFrame s)).Valid := by rw [input_source s c.live]; exact c.input.valid
  have locals : (RCX.destination copyIn (openFrame s)).Valid := by
    rw [input_destination s c.live]
    exact regionSlice_valid _ _ _ c.stackWrite.valid (by change _ ≤ 560; decide)
  have localInside := regionSlice_inside (reserved s) 56 96 c.stackWrite.valid (by change _ ≤ 560; decide)
  have saveInside := regionSlice_inside (frameSpan s) 512 56 c.frameValid (by change _ ≤ 568; decide)
  have apart : (RCX.destination copyIn (openFrame s)).Disjoint (RCX.source copyIn (openFrame s)) := by
    rw [input_destination s c.live, input_source s c.live]
    exact disjoint_subsets c.frameInput (fun p h => stack_in_frame s c.frameValid p (localInside p h)) (fun _ h => h)
  have savesApart : (savedRegion s).Disjoint (inputRegion s) := by
    rw [saved_slice]
    exact disjoint_subsets c.frameInput saveInside (fun _ h => h)
  have saveSeparation : (RCX.destination copyIn (openFrame s)).Disjoint (savedRegion s) := by
    rw [input_destination s c.live, saved_slice]
    have sliceEq : regionSlice (reserved s) 56 96 = regionSlice (frameSpan s) 56 96 := rfl
    rw [sliceEq]
    exact regionSlices_disjoint _ _ _ _ _ c.frameValid (by decide) (by change _ ≤ 568; decide)
  have secondValid : (RCX.source copyInSecond (openFrame s)).Valid := by
    rw [second_source s c.live]
    exact c.second.valid
  have secondLocals : (RCX.destination copyInSecond (openFrame s)).Valid := by
    rw [second_destination s c.live]
    exact regionSlice_valid _ _ _ c.stackWrite.valid (by change _ ≤ 560; decide)
  have secondApart : (RCX.destination copyInSecond (openFrame s)).Disjoint (RCX.source copyInSecond (openFrame s)) := by
    rw [second_destination s c.live, second_source s c.live]
    exact disjoint_subsets c.frameSecond (fun p h => stack_in_frame s c.frameValid p
      (regionSlice_inside _ _ _ c.stackWrite.valid (by change 152 + 96 ≤ 560; decide) p h)) (fun _ h => h)
  have secondSave : (RCX.destination copyInSecond (openFrame s)).Disjoint (savedRegion s) := by
    rw [second_destination s c.live, saved_slice]
    have sliceEq : regionSlice (reserved s) 152 96 = regionSlice (frameSpan s) 152 96 := rfl
    rw [sliceEq]
    exact regionSlices_disjoint _ _ _ _ _ c.frameValid (by decide) (by change _ ≤ 568; decide)
  have geometry : InputGeometry s := ⟨inputValid, locals, apart, secondValid, secondLocals, secondApart⟩
  have copy := load_point_effect s opened.live geometry
  obtain ⟨_, starts⟩ := entry_replay c.pc c.parentImage c.parentExec (save_grants c) opened.live
  have executable : CodeAuthority image base a := ⟨c.parentExec.code, c.parentExec.separate⟩
  have imagePrefix := (parent_linked starts).keeps_code executable c.parentImage
  have atCopy : (openFrame s).rip = base + 34#64 := opened.pc.trans (congrArg (· + 34#64) c.pc)
  obtain ⟨_, loads⟩ := input_replay atCopy imagePrefix c.parentExec (input_grants c copy) copy.second.live
  have both := (parent_linked starts).append (parent_linked loads)
  have parentImage := both.keeps_code executable c.parentImage
  have childImage (k : Crypto.P256.PointLoad.ARM64.FieldOp) := both.keeps_code
    (⟨(c.childExec k).code, (c.childExec k).separate⟩ : CodeAuthority (fieldImage k) _ a) (c.childImage k)
  have kept (p : Val) (inside : (tableAt base).Contains p) :
      (byteView (loadPoint s).mem).cells p = (byteView s.mem).cells p :=
    byte_cells _ _ _ (both.keeps_unwritable p (c.tableReadonly p inside))
  have pre := Crypto.P256.PointLoad.read_limbs_on c.tableRead.valid kept 0 (by change _ ≤ 304; decide)
  have inv := Crypto.P256.PointLoad.read_word_on c.tableRead.valid kept 32 (by change _ ≤ 304; decide)
  have coef := Crypto.P256.PointLoad.read_limbs_on c.tableRead.valid kept 272 (by change _ ≤ 304; decide)
  have primeWord : (readLimbs (byteView (loadPoint s).mem) (tableAt base).base).value = prime := by
    have same : readLimbs (byteView (loadPoint s).mem) (tableAt base).base =
        readLimbs (byteView s.mem) (tableAt base).base := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using pre
    exact (congrArg Crypto.P256.ModAdd.Words.value same).trans c.primeWord
  have inverse : ((loadPoint s).mem.readSize .q ((tableAt base).base + 32#64)).toNat = 1 := by
    rw [byteView_read64]
    change (byteView (loadPoint s).mem).read64 ((tableAt base).base + 32#64) = _ at inv
    rw [inv, ← byteView_read64]
    exact c.inverseWord
  have curve : (loadPoint s).regs.get .r14 = (tableAt base).base + 272#64 := by
    rw [copy.registers .r14 (by decide), opened.coefficient, c.pc]
    change base + 0x1248#64 = base + 0x1138#64 + 272#64
    bv_omega
  have view : CallerWords base s (loadPoint s) :=
    ⟨(copy.registers .rsp (by decide)).trans opened.stack, (copy.registers .rbx (by decide)).trans opened.output,
      (copy.registers .r15 (by decide)).trans (opened.pool.trans (congrArg (· + 0x1138#64) c.pc)), curve⟩
  have coefValue : values (loadPoint s) 14 = coefficient.raw.val := by
    unfold values argumentAddress
    rw [if_pos (by decide), curve]
    exact (congrArg Crypto.P256.ModAdd.Words.value coef).trans c.coefficientWord
  have bothCoordinates := loaded_coordinates c copy geometry saved
  refine ⟨?_, copy, geometry, view, workspace_resources c view primeWord inverse parentImage childImage,
    coefValue, saved, saveSeparation, secondSave, bothCoordinates.1, bothCoordinates.2⟩
  rw [← parent_trace starts, ← parent_trace loads]
  exact both

end Crypto.P256.PointAdd.X86_64
