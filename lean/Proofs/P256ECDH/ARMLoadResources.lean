import Proofs.P256ECDH.ARMStart

namespace Crypto.P256.ECDH.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint disjoint_subsets
  frame_base_end stackRegion_aligned stackRegion)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.P256.PointLoad (read_limbs_on read_word_on bytesAt primeWords oneWords encodingWords coefficientWords)
open Crypto.P256.PointLoad.ARM64 (Resources inputAt outputAt stackAt tableAt codeAt protectedInputs
  initialKey)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

structure LoaderTable (base : BitVec 64) (s : State) : Prop where
  programs : ∀ r ∈ codeAt (loadBase base), (frame s).Disjoint r
  prime : readLimbs s.mem (constants base).base = primeWords
  inverse : s.mem.read64 ((constants base).base + 32#64) = 1#64
  one : readLimbs s.mem ((constants base).base + 40#64) = oneWords
  encoding : readLimbs s.mem ((constants base).base + 72#64) = encodingWords
  coefficient : readLimbs s.mem ((constants base).base + 272#64) = coefficientWords

theorem load_regions {base : BitVec 64} {s : State} (c : Initial base s) :
    stackAt (loadStart s) = regionSlice (frame s) 704 224 ∧
    outputAt (loadStart s) = regionSlice (frame s) 960 96 ∧
    inputAt (loadStart s) = peerInput s ∧
    tableAt (loadBase base) = regionSlice (constants base) 0 304 := by
  have e := load_started c
  refine ⟨?_,?_,?_,?_⟩
  · unfold stackAt stackRegion regionSlice frame
    rw [e.stack]
    apply congrArg (fun z => (⟨z,224⟩ : Region))
    unfold stackRegion
    bv_omega
  · unfold outputAt
    rw [e.target,← e.stack]
    exact congrArg (fun z => (⟨z,96⟩ : Region)) (local_address e.stack 32)
  · unfold inputAt peerInput
    rw [e.peer]
  · unfold tableAt loadBase constants regionSlice
    simp only [ECDHImage.ARM64.loadTarget, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero, BitVec.add_assoc]
    rfl

theorem load_key_same {base : BitVec 64} {s : State} (c : Initial base s) :
    initialKey (loadStart s) = initialKey s := by
  unfold initialKey inputAt
  simp only [(load_started c).peer,(load_started c).memory]
  have eq : AES128GHASH.RV64.octets (framed s).mem (s.readReg64 .x0) 65 =
      AES128GHASH.RV64.octets s.mem (s.readReg64 .x0) 65 := by
    unfold AES128GHASH.RV64.octets
    apply List.map_congr_left
    intro i hi
    have h := Crypto.ARM64.Imported.caller_region_contains_offset (peerInput s) c.peerRead.valid i
      (List.mem_range.mp hi)
    have held := framed_outside c _ (fun hit => c.framePeer _ ⟨hit,h⟩)
    exact congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ held)
  simp only [bytesAt,eq]

theorem resources {base : BitVec 64} {s : State} (c : Initial base s) (placement : Placement base s)
    (tab : LoaderTable base s) : ∃ a : Resources (loadBase base), a.cpu = loadStart s := by
  have path := start_replay c
  have e := load_started c
  have rights := run_keeps_rights path
  obtain ⟨fr,dst,src,tbl⟩ := load_regions c
  have capacity : 384 ≤ s.sp.toNat := Nat.le_trans (by decide) placement.stackAvailable
  have firstAlignment : s.sp.toNat % 16 = 0 := by
    have sp := congrArg BitVec.toNat (beq_iff_eq.mp c.aligned)
    change (s.sp &&& 15#64).toNat = 0 at sp
    rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at sp
    exact sp
  have a16 : (loadStart s).sp.toNat % 16 = 0 := by
    rw [e.stack]
    exact stackRegion_aligned _ 384 firstAlignment (by decide) capacity
  have a8 : (loadStart s).sp.toNat % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_of_mod_eq_zero a16))
  have frFit : 704 + 224 ≤ (frame s).bytes := by change 928 ≤ 1312; decide
  have oFit : 960 + 96 ≤ (frame s).bytes := by change 1056 ≤ 1312; decide
  have tabFit : 0 + 304 ≤ (constants base).bytes := by change 304 ≤ 336; decide
  have safe (r : Region) (mem : r ∈ protectedInputs (loadBase base) (loadStart s)) :
      (frame s).Disjoint r := by
    simp only [protectedInputs,List.mem_cons] at mem
    rcases mem with h|h|h
    · rw [h,src]; exact c.framePeer
    · rw [h,tbl]
      exact disjoint_subsets c.frameTable (fun _ a => a) (regionSlice_inside _ _ _ c.table.valid tabFit)
    · exact tab.programs r h
  have tabBase : (tableAt (loadBase base)).base = (constants base).base := by
    rw [tbl]
    change (constants base).base + 0#64 = _
    rw [BitVec.add_zero]
  have held q (inside : (constants base).Contains q) : (loadStart s).mem.cells q = s.mem.cells q := by
    rw [e.memory]
    exact framed_outside c _ (fun near => c.frameTable q ⟨near,inside⟩)
  have lit (off : Nat) (fits : off + 32 ≤ 336) :
      readLimbs (loadStart s).mem ((constants base).base + BitVec.ofNat 64 off) =
        readLimbs s.mem ((constants base).base + BitVec.ofNat 64 off) :=
    read_limbs_on c.table.valid held off fits
  have prime := lit 0 (by decide)
  change readLimbs (loadStart s).mem ((constants base).base + 0#64) =
    readLimbs s.mem ((constants base).base + 0#64) at prime
  rw [BitVec.add_zero] at prime
  have inverse := read_word_on c.table.valid held 32 (by change 40 ≤ 336; decide)
  refine ⟨{ cpu := loadStart s
            entry := e.pc
            live := e.live
            callerCode := path.keeps_code (c.loaded (.load .parent))
            calleeCode := fun op => path.keeps_code (c.loaded (.load (.arithmetic op)))
            stackReserved := ?_
            stackAligned := a16
            returnAligned := ?_
            inputAligned := by rw [src]; exact c.peerAligned
            outputAligned := ?_
            input := by rw [src]; exact ⟨c.peerRead.valid, fun p h => rights.read _ _ (c.peerRead.read p h)⟩
            targets := by rw [dst]; exact write_slice rights c.frameWrite _ _ oFit
            targetReads := by rw [dst]; exact read_slice rights c.frameRead _ _ oFit
            localReads := by rw [fr]; exact read_slice rights c.frameRead _ _ frFit
            localWrites := by rw [fr]; exact write_slice rights c.frameWrite _ _ frFit
            constants := by rw [tbl]; exact read_slice rights c.table _ _ tabFit
            stackOutput := by rw [fr,dst]; exact regionSlices_disjoint _ _ _ _ _ c.frameRead.valid (by decide) oFit
            stackShared := fun r h => by rw [fr]; exact disjoint_subsets (safe r h) (regionSlice_inside _ _ _ c.frameRead.valid frFit) (fun _ a => a)
            outputShared := fun r h => by rw [dst]; exact disjoint_subsets (safe r h) (regionSlice_inside _ _ _ c.frameRead.valid oFit) (fun _ a => a)
            prime := by rw [tabBase]; exact prime.trans tab.prime
            inverse := by rw [tabBase]; exact inverse.trans tab.inverse
            one := by rw [tabBase]; exact (lit 40 (by decide)).trans tab.one
            encoding := by rw [tabBase]; exact (lit 72 (by decide)).trans tab.encoding
            coefficient := by rw [tabBase]; exact (lit 272 (by decide)).trans tab.coefficient },rfl⟩
  · have bound := frame_base_end s.sp 384 capacity
    change (s.sp - 384#64).toNat + 384 = s.sp.toNat at bound
    rw [e.stack]; have := placement.stackAvailable; omega
  · rw [e.link, BitVec.toNat_add]
    have := placement.textAligned
    change (base.toNat + 56) % 2 ^ 64 % 4 = 0
    omega
  · change ((loadStart s).readReg64 .x1).toNat % 8 = 0
    rw [e.target,← e.stack]
    exact aligned_add _ _ a8 (by decide)

end Crypto.P256.ECDH.ARM64
