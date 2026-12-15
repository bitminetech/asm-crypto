import Proofs.Secp256k1PointDouble.X86Caller

namespace Crypto.Secp256k1.PointDouble.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint disjoint_subsets stackRegion)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_of_events pushData writeWord)
open Crypto.P256.PointLoad.X86_64 (permits_read permits_write)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem input_source (s : Cpu) (live : s.ms = none) : source copyIn (openFrame s) = inputRegion s := by
  unfold source copyIn inputRegion
  rw [(open_frame_effect s live).input]
  simp

theorem input_destination (s : Cpu) (live : s.ms = none) :
    destination copyIn (openFrame s) = regionSlice (reserved s) 56 96 := by
  unfold destination copyIn reserved
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide), (open_frame_effect s live).stack]
  simp

private theorem saved_offsets (s : Cpu) :
    pushData saveSlots (s.regs.get .rsp) =
      [392, 384, 376, 368, 360, 352].map (fun off : Nat => writeWord ((reserved s).base + BitVec.ofNat 64 off)) := by
  simp only [pushData, saveSlots, List.map_cons, List.map_nil, BitVec.sub_sub]
  unfold reserved stackRegion
  change [writeWord (s.regs.get .rsp - 8#64), writeWord (s.regs.get .rsp - 16#64),
      writeWord (s.regs.get .rsp - 24#64), writeWord (s.regs.get .rsp - 32#64),
      writeWord (s.regs.get .rsp - 40#64), writeWord (s.regs.get .rsp - 48#64)] =
    [writeWord (s.regs.get .rsp - 400#64 + 392#64), writeWord (s.regs.get .rsp - 400#64 + 384#64),
      writeWord (s.regs.get .rsp - 400#64 + 376#64), writeWord (s.regs.get .rsp - 400#64 + 368#64),
      writeWord (s.regs.get .rsp - 400#64 + 360#64), writeWord (s.regs.get .rsp - 400#64 + 352#64)]
  have offset (p i : Val) : p - 400#64 + i = p - (400#64 - i) := by bv_omega
  simp only [offset, BitVec.reduceSub]

private theorem save_grants {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    DataGrants a (enter ++ setup) s := by
  apply data_grants_of_events (open_data s c.live)
  rw [saved_offsets]
  intro access present
  obtain ⟨off, bounded, rfl⟩ := List.mem_map.mp present
  have fits : ∀ i ∈ [392, 384, 376, 368, 360, 352], i + 8 ≤ 400 := by decide +kernel
  exact permits_write c.stackWrite off 8 (fits off bounded)

private theorem input_grants {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    DataGrants a copyInput (openFrame s) := by
  rw [← input_copy_shape]
  apply copy_grants _ _ (open_frame_effect s c.live).live
  · intro i bounded
    rw [input_source s c.live]
    exact permits_read c.input (8 * i) 8 (by change 8 * i + 8 ≤ 96; omega)
  · intro i bounded
    rw [input_destination s c.live]
    change Crypto.Poly1305.X86_64.DataPermitted a
      ⟨true, (reserved s).base + BitVec.ofNat 64 56 + BitVec.ofNat 64 (8 * i), 8⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact permits_write c.stackWrite _ _ (by change _ ≤ 400; omega)

structure PreparedInvocation (base : Val) (a : Authority) (s : Cpu) : Prop where
  copy : Copied copyIn (openFrame s) (loadPoint s) 12
  view : CallerWords base s (loadPoint s)
  work : Resources base a (loadPoint s)
  coefficient : values (loadPoint s) 9 = coefficient.raw.val
  savedValid : (savedRegion s).Valid
  inputValid : (destination copyIn (openFrame s)).Valid
  inputSeparate : (destination copyIn (openFrame s)).Disjoint (savedRegion s)
  coordinates : (⟨values (loadPoint s) 0, values (loadPoint s) 1, values (loadPoint s) 2⟩ : Point Nat) =
    pointAt s (s.regs.get .rdi)

theorem prepare_invocation {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    LinkedReplay (family base) a s
      (parentTrace (enter ++ setup) s ++ parentTrace copyInput (openFrame s)) (loadPoint s) ∧
      PreparedInvocation base a s := by
  have opened := open_frame_effect s c.live
  have saved : (savedRegion s).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ _ _ c.frameValid (by change _ ≤ 408; decide)
  have inputValid : (source copyIn (openFrame s)).Valid := by rw [input_source s c.live]; exact c.input.valid
  have locals : (destination copyIn (openFrame s)).Valid := by
    rw [input_destination s c.live]
    exact regionSlice_valid _ _ _ c.stackWrite.valid (by change _ ≤ 400; decide)
  have localInside := regionSlice_inside (reserved s) 56 96 c.stackWrite.valid (by change _ ≤ 400; decide)
  have saveInside := regionSlice_inside (frameSpan s) 352 56 c.frameValid (by change _ ≤ 408; decide)
  have apart : (destination copyIn (openFrame s)).Disjoint (source copyIn (openFrame s)) := by
    rw [input_destination s c.live, input_source s c.live]
    exact disjoint_subsets c.frameInput (fun p h => stack_in_frame s c.frameValid p (localInside p h)) (fun _ h => h)
  have savesApart : (savedRegion s).Disjoint (inputRegion s) := by
    rw [saved_slice]
    exact disjoint_subsets c.frameInput saveInside (fun _ h => h)
  have saveSeparation : (destination copyIn (openFrame s)).Disjoint (savedRegion s) := by
    rw [input_destination s c.live, saved_slice]
    have sliceEq : regionSlice (reserved s) 56 96 = regionSlice (frameSpan s) 56 96 := rfl
    rw [sliceEq]
    exact regionSlices_disjoint _ _ _ _ _ c.frameValid (by decide) (by change _ ≤ 408; decide)
  have copy : Copied copyIn (openFrame s) (loadPoint s) 12 := by
    unfold loadPoint
    rw [← input_copy_shape]
    exact copy_prefix _ _ _ (by decide) opened.live inputValid locals apart
  obtain ⟨_, starts⟩ := entry_replay c.pc c.parentImage c.parentExec (save_grants c) opened.live
  have executable : CodeAuthority image base a := ⟨c.parentExec.code, c.parentExec.separate⟩
  have imagePrefix := (parent_linked starts).keeps_code executable c.parentImage
  have atCopy : (openFrame s).rip = base + 34#64 := opened.pc.trans (congrArg (· + 34#64) c.pc)
  obtain ⟨_, loads⟩ := input_replay atCopy imagePrefix c.parentExec (input_grants c) copy.live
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
  have inverse : ((loadPoint s).mem.readSize .q ((tableAt base).base + 32#64)).toNat = 0xd838091dd2253531 := by
    rw [byteView_read64]
    change (byteView (loadPoint s).mem).read64 ((tableAt base).base + 32#64) = _ at inv
    rw [inv, ← byteView_read64]
    exact c.inverseWord
  have curve : (loadPoint s).regs.get .r14 = (tableAt base).base + 272#64 := by
    rw [copy.registers .r14 (by decide), opened.coefficient, c.pc]
    change base + 0xa98#64 = base + 0x988#64 + 272#64
    bv_omega
  have view : CallerWords base s (loadPoint s) :=
    ⟨(copy.registers .rsp (by decide)).trans opened.stack, (copy.registers .rbx (by decide)).trans opened.output,
      (copy.registers .r15 (by decide)).trans (opened.pool.trans (congrArg (· + 0x988#64) c.pc)), curve⟩
  have coefValue : values (loadPoint s) 9 = coefficient.raw.val := by
    unfold values argumentAddress
    rw [if_pos (by decide), curve]
    exact (congrArg Crypto.P256.ModAdd.Words.value coef).trans c.coefficientWord
  refine ⟨?_, copy, view, workspace_resources c view primeWord inverse parentImage childImage,
    coefValue, saved, locals, saveSeparation, loaded_coordinates s c.live copy c.input.valid saved savesApart⟩
  rw [← parent_trace starts, ← parent_trace loads]
  exact both

end Crypto.Secp256k1.PointDouble.X86_64
