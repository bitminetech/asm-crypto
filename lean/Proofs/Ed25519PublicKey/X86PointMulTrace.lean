import Proofs.Ed25519PublicKey.X86PointMulRoundTrace
import Proofs.Ed25519PublicKey.X86PointMulReference
import Proofs.Ed25519PublicKey.X86PointMaskTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)

structure PointRoundAddressMatch (s t : Cpu) : Prop where
  rip : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp

private theorem nativePointOffsets (windows : Bool) (base : Val) :
    imageBase windows base .pointMul + 1504#64 = imageBase windows base .pointDouble ∧
    imageBase windows base .pointMul + 640#64 = imageBase windows base .pointAdd := by
  cases windows <;> simp [imageBase, x86Profile, routineExtent, BitVec.add_assoc]

private def decodedPointMul := Crypto.Keccak256.decodeSequence pointDecode Instr.len
  (Crypto.Keccak256.byteLength pointMulImage) 0 pointMulImage

private theorem pointMulShiftUnique :
    decodedPointMul.map (fun code => code.filter (fun item => item.2 == mulScalarShift) |>.map Prod.fst) =
      some [416] := by decide +kernel

private theorem pointMulShiftAt (off : Nat)
    (h : Crypto.X86_64.FieldReplay.decodeAt pointDecode pointMulImage off = some mulScalarShift) : off = 416 := by
  change Crypto.Keccak256.instructionAt decodedPointMul off = some mulScalarShift at h
  unfold Crypto.Keccak256.instructionAt at h
  obtain ⟨code, loaded, lookup⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entry, found, equal⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry.1 = off := by simpa using List.find?_some found
  have op : entry.2 = mulScalarShift := Option.some.inj equal
  have held : entry ∈ code.filter (fun item => item.2 == mulScalarShift) :=
    List.mem_filter.mpr ⟨List.mem_of_find?_eq_some found, by rw [op]; decide⟩
  have pick : entry.1 ∈ (code.filter (fun item => item.2 == mulScalarShift)).map Prod.fst :=
    List.mem_map.mpr ⟨entry, held, rfl⟩
  have filter := pointMulShiftUnique
  rw [loaded] at filter
  have filtered : (code.filter (fun item => item.2 == mulScalarShift)).map Prod.fst = [416] := Option.some.inj filter
  rw [filtered] at pick
  exact site.symm.trans (List.mem_singleton.mp pick)

theorem mulAdded_pc {base authority s} (place : MulMaskAccess base authority s) (live : s.ms = none) :
    s.rip = base + 398#64 := by
  obtain ⟨off, _, address, decoded⟩ := place.shift.site
  have cursor := (mulMaskLoaded_effect s live).pc.symm.trans address
  rw [pointMulShiftAt off decoded] at cursor
  have positioned : s.rip + 18#64 = (base + 398#64) + 18#64 := by
    rw [cursor, BitVec.add_assoc]
    rfl
  exact (BitVec.add_left_inj 18#64).mp positioned

set_option maxRecDepth 8192 in
private theorem doubleRoundTrace_count {windows base a b s t} {q r : Crypto.Ed25519.PublicKey.ExtendedPoint}
    (ps : MulRoundPlacement (imageBase windows base .pointMul) a s)
    (pt : MulRoundPlacement (imageBase windows base .pointMul) b t)
    (ds : MulRoundData a s q) (dt : MulRoundData b t r)
    (matched : PointRoundAddressMatch s t) (liveS : s.ms = none) (liveT : t.ms = none) :
    ∃ events, LinkedReplay windows base a s events (mulDoubled s) ∧ LinkedReplay windows base b t events (mulDoubled t) ∧ events.length ≤ 131344 := by
  have addr := (nativePointOffsets windows base).1
  have coreS : PointCorePlacement .doubling (imageBase windows base (pointRoutine .doubling)) a (mulDoubleEntry s) :=
    addr ▸ ps.doubleCore
  have coreT : PointCorePlacement .doubling (imageBase windows base (pointRoutine .doubling)) b (mulDoubleEntry t) :=
    addr ▸ pt.doubleCore
  exact mulPointCall_linkedTracePublic_count .doubling ps.doubleArgs pt.doubleArgs ps.doubleCall pt.doubleCall
    coreS coreT ds.doubleAccess dt.doubleAccess liveS liveT matched.rip matched.stack

set_option maxRecDepth 8192 in
private theorem addRoundTrace_count {windows base a b s t} {q r : Crypto.Ed25519.PublicKey.ExtendedPoint}
    (ps : MulRoundPlacement (imageBase windows base .pointMul) a s)
    (pt : MulRoundPlacement (imageBase windows base .pointMul) b t)
    (ds : MulRoundData a s q) (dt : MulRoundData b t r)
    (matched : PointRoundAddressMatch (mulDoubled s) (mulDoubled t))
    (liveS : (mulDoubled s).ms = none) (liveT : (mulDoubled t).ms = none) :
    ∃ events, LinkedReplay windows base a (mulDoubled s) events (mulAdded s) ∧
      LinkedReplay windows base b (mulDoubled t) events (mulAdded t) ∧ events.length ≤ 131344 := by
  have addr := (nativePointOffsets windows base).2
  have coreS : PointCorePlacement .addition (imageBase windows base (pointRoutine .addition)) a (mulAddEntry s) :=
    addr ▸ ps.addCore
  have coreT : PointCorePlacement .addition (imageBase windows base (pointRoutine .addition)) b (mulAddEntry t) :=
    addr ▸ pt.addCore
  exact mulPointCall_linkedTracePublic_count .addition ps.addArgs pt.addArgs ps.addCall pt.addCall coreS coreT
    ds.addAccess dt.addAccess liveS liveT matched.rip matched.stack

private theorem callAndReturnStack (entry ready before : Val)
    (called : entry = ready - 8#64) (passed : ready = before) :
    entry + 8#64 = before := by
  rw [called, BitVec.sub_add_cancel, passed]

set_option maxRecDepth 8192 in
theorem mulDoubled_stack {base authority s} {q : Crypto.Ed25519.PublicKey.ExtendedPoint}
    (place : MulRoundPlacement base authority s) (data : MulRoundData authority s q) (live : s.ms = none) :
    (mulDoubled s).regs.get .rsp = s.regs.get .rsp := by
  have native := (mulRound_replays place).doubleCall
  have args := mulSetup_view .doubling s live
  have restore := pointCore_returnStack place.doubleCore data.doubleAccess native.live data.doubleLive data.doubleReturn
  exact restore.trans (callAndReturnStack _ _ _ native.stack args.stack)

set_option maxRecDepth 8192 in
theorem mulAdded_stack {base authority s} {q : Crypto.Ed25519.PublicKey.ExtendedPoint}
    (place : MulRoundPlacement base authority s) (data : MulRoundData authority s q)
    (live : (mulDoubled s).ms = none) :
    (mulAdded s).regs.get .rsp = (mulDoubled s).regs.get .rsp := by
  have native := (mulRound_replays place).addCall
  have args := mulSetup_view .addition (mulDoubled s) live
  have restore := pointCore_returnStack place.addCore data.addAccess native.live data.addLive data.addReturn
  exact restore.trans (callAndReturnStack _ _ _ native.stack args.stack)

theorem mulDoubled_pc {base authority s} (place : MulRoundPlacement base authority s)
    (live : (mulDoubled s).ms = none) : (mulDoubled s).rip = base + 374#64 := by
  have view := mulSetup_view .addition (mulDoubled s) live
  have pc := view.pc.symm.trans place.addCall.site
  have formed : (mulDoubled s).rip + 19#64 = (base + 374#64) + 19#64 := by
    rw [pc, BitVec.add_assoc]
    rfl
  exact (BitVec.add_left_inj 19#64).mp formed

private theorem nonemptyPointMulLive {base authority s i is}
    (place : PointMulAccess base authority s (i :: is)) : s.ms = none := by
  cases place with
  | next first _ => exact first.live

theorem mulDoubleArgs_live {base authority s} (place : MulRoundPlacement base authority s) : s.ms = none :=
  nonemptyPointMulLive place.doubleArgs

theorem mulAddArgs_live {base authority s} (place : MulRoundPlacement base authority s) : (mulDoubled s).ms = none :=
  nonemptyPointMulLive place.addArgs

theorem mulRound_pc {base authority s} (place : MulRoundPlacement base authority s) :
    s.rip = base + 363#64 := by
  have setup := mulSetup_view .doubling s (mulDoubleArgs_live place)
  have tcp := setup.pc.symm.trans place.doubleCall.site
  have formed : s.rip + 6#64 = (base + 363#64) + 6#64 := by
    rw [tcp, BitVec.add_assoc]
    rfl
  exact (BitVec.add_left_inj 6#64).mp formed

set_option maxRecDepth 8192 in
theorem mulRound_stack {base authority s} {q : Crypto.Ed25519.PublicKey.ExtendedPoint}
    (place : MulRoundPlacement base authority s) (data : MulRoundData authority s q) :
    (mulRound s).regs.get .rsp = s.regs.get .rsp := by
  have mask := mulMasked_effect (mulAdded s) data.addedLive
  have ready : SelectLoopPlacement (mulMasked (mulAdded s)) (scalarSelected (mulAdded s)) :=
    ⟨mask.live, data.selectCanon, mask.cursor, mask.mask⟩
  have selected := selectPrefix_effect _ _ ready 16 (by decide)
  have latch := latchStack (mulSelected s) (show (mulSelected s).ms = none from selected.live) data.latchCanon
  exact latch.trans (selected.stack.trans (mask.stack.trans
    ((mulAdded_stack place data (mulAddArgs_live place)).trans (mulDoubled_stack place data (mulDoubleArgs_live place)))))

set_option maxRecDepth 8192 in
theorem mulRound_linkedTracePublic_count {windows base a b s t} {q r : Crypto.Ed25519.PublicKey.ExtendedPoint}
    (i : Fin 256)
    (ps : MulRoundPlacement (imageBase windows base .pointMul) a s)
    (pt : MulRoundPlacement (imageBase windows base .pointMul) b t)
    (ds : MulRoundData a s q) (dt : MulRoundData b t r)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (scalar : (mulAdded s).regs.get .rbp = (mulAdded t).regs.get .rbp)
    (indexS : (mulAdded s).regs.get .r12 = BitVec.ofNat 64 i.val)
    (indexT : (mulAdded t).regs.get .r12 = BitVec.ofNat 64 i.val) :
    ∃ events, LinkedReplay windows base a s events (mulRound s) ∧ LinkedReplay windows base b t events (mulRound t) ∧ events.length ≤ 262848 := by
  have matched : PointRoundAddressMatch s t := ⟨(mulRound_pc ps).trans (mulRound_pc pt).symm, sp⟩
  have liveS := mulDoubleArgs_live ps
  have liveT := mulDoubleArgs_live pt
  have doubledLiveS := mulAddArgs_live ps
  have doubledLiveT := mulAddArgs_live pt
  have stackD := (mulDoubled_stack ps ds liveS).trans (matched.stack.trans (mulDoubled_stack pt dt liveT).symm)
  have pcD := (mulDoubled_pc ps doubledLiveS).trans (mulDoubled_pc pt doubledLiveT).symm
  have doubled : PointRoundAddressMatch (mulDoubled s) (mulDoubled t) := ⟨pcD, stackD⟩
  have stackA := (mulAdded_stack ps ds doubledLiveS).trans (stackD.trans (mulAdded_stack pt dt doubledLiveT).symm)
  have pcA := (mulAdded_pc ps.mask ds.addedLive).trans (mulAdded_pc pt.mask dt.addedLive).symm
  have added : PointRoundAddressMatch (mulAdded s) (mulAdded t) := ⟨pcA, stackA⟩
  obtain ⟨_, doubleS, doubleT, doubledCount⟩ := doubleRoundTrace_count ps pt ds dt matched liveS liveT
  obtain ⟨_, addS, addT, addedCount⟩ := addRoundTrace_count ps pt ds dt doubled doubledLiveS doubledLiveT
  obtain ⟨_, finishS, finishT, selectedCount⟩ := selectAndLatch_linkedTracePublic_count i ps.mask pt.mask ps.select pt.select ps.latch pt.latch
    ds.addedLive dt.addedLive added.rip added.stack scalar indexS indexT ds.selectCanon dt.selectCanon
  refine ⟨_, (doubleS.append addS).append finishS, (doubleT.append addT).append finishT, ?_⟩
  simp only [List.length_append]
  omega

set_option maxRecDepth 8192 in
theorem mulRound_linkedTracePublic {windows base a b s t} {q r : Crypto.Ed25519.PublicKey.ExtendedPoint}
    (i : Fin 256)
    (ps : MulRoundPlacement (imageBase windows base .pointMul) a s)
    (pt : MulRoundPlacement (imageBase windows base .pointMul) b t)
    (ds : MulRoundData a s q) (dt : MulRoundData b t r)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (scalar : (mulAdded s).regs.get .rbp = (mulAdded t).regs.get .rbp)
    (indexS : (mulAdded s).regs.get .r12 = BitVec.ofNat 64 i.val)
    (indexT : (mulAdded t).regs.get .r12 = BitVec.ofNat 64 i.val) :
    ∃ events, LinkedReplay windows base a s events (mulRound s) ∧ LinkedReplay windows base b t events (mulRound t) := by
  obtain ⟨es, first, second, _⟩ := mulRound_linkedTracePublic_count i ps pt ds dt sp scalar indexS indexT
  exact ⟨es, first, second⟩

set_option maxRecDepth 8192 in
theorem mulPrefix_linkedTracePublic_count {windows base a b s t} {q r : Crypto.Ed25519.PublicKey.ExtendedPoint} {scalarS scalarT : Nat}
    (placeS : PointMulPlacement (imageBase windows base .pointMul) a s)
    (placeT : PointMulPlacement (imageBase windows base .pointMul) b t)
    (dataS : MulReferencePlacement a s q scalarS) (dataT : MulReferencePlacement b t r scalarT)
    (stack : (mulEntered s).regs.get .rsp = (mulEntered t).regs.get .rsp)
    (scalar : ∀ n < 256, (mulAdded (mulPrefix s n)).regs.get .rbp = (mulAdded (mulPrefix t n)).regs.get .rbp)
    (n : Nat) (bound : n ≤ 256) :
    (∃ events, LinkedReplay windows base a (mulEntered s) events (mulPrefix s n) ∧
      LinkedReplay windows base b (mulEntered t) events (mulPrefix t n) ∧ events.length ≤ n * 262848) ∧
    (mulPrefix s n).regs.get .rsp = (mulPrefix t n).regs.get .rsp := by
  induction n with
  | zero => exact ⟨⟨[], .nil _, .nil _, Nat.le_refl 0⟩, stack⟩
  | succ n ih =>
    have fits : n < 256 := by omega
    let round : Fin 256 := ⟨n, fits⟩
    obtain ⟨⟨_, prevS, prevT, before⟩, sp⟩ := ih (by omega)
    have ps := placeS.round round
    have pt := placeT.round round
    have ds := dataS.data n fits
    have dt := dataT.data n fits
    obtain ⟨_, nextS, nextT, after⟩ := mulRound_linkedTracePublic_count ⟨255 - n, by omega⟩ ps pt ds dt sp
      (scalar n fits) (dataS.counter n fits) (dataT.counter n fits)
    exact ⟨⟨_, prevS.append nextS, prevT.append nextT, by simp only [List.length_append]; omega⟩,
      (mulRound_stack ps ds).trans (sp.trans (mulRound_stack pt dt).symm)⟩

set_option maxRecDepth 8192 in
theorem mulPrefix_linkedTracePublic {windows base a b s t} {q r : Crypto.Ed25519.PublicKey.ExtendedPoint} {scalarS scalarT : Nat}
    (placeS : PointMulPlacement (imageBase windows base .pointMul) a s)
    (placeT : PointMulPlacement (imageBase windows base .pointMul) b t)
    (dataS : MulReferencePlacement a s q scalarS) (dataT : MulReferencePlacement b t r scalarT)
    (stack : (mulEntered s).regs.get .rsp = (mulEntered t).regs.get .rsp)
    (scalar : ∀ n < 256, (mulAdded (mulPrefix s n)).regs.get .rbp = (mulAdded (mulPrefix t n)).regs.get .rbp)
    (n : Nat) (bound : n ≤ 256) :
    (∃ events, LinkedReplay windows base a (mulEntered s) events (mulPrefix s n) ∧
      LinkedReplay windows base b (mulEntered t) events (mulPrefix t n)) ∧
    (mulPrefix s n).regs.get .rsp = (mulPrefix t n).regs.get .rsp := by
  obtain ⟨⟨es, ps, pt, _⟩, eq⟩ := mulPrefix_linkedTracePublic_count placeS placeT dataS dataT stack scalar n bound
  exact ⟨⟨es, ps, pt⟩, eq⟩

end Crypto.Ed25519.PublicKey.X86_64
