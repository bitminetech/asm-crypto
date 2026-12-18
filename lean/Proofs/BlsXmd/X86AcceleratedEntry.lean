import Proofs.BlsXmd.X86Window

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (NativeSerial SameContext byteView ReportedAccess ScheduledExecution)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (authorized_event ScopedAuthority)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsXmd (packet)

variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

variable {off : Nat} {ops : List Instr} {j : Bool}

open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint EncodedByteList)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_aligned)
open Crypto.X86_64 (byteView_read byteView_read64)

variable {w : Region} {sp : Val} {site : HashSite}

open Crypto.X86_64.SHA

theorem Prepared.fast (abi : Prepared c sp w s site a) (win : Window c sp w)
    (ready : Loaded c s) (fast : c.image.accelerated = true) :
    ∃ out log, HashRun c a s out log ∧ digestAt (byteView out.mem) (s.regs.get .rsi) =
      (Crypto.Reference.sha256 (packet a)).2 := by
  let addr := c.sha
  let m := callMemory addr s (packet a).size
  let stack := stackRegion sp 512
  have f := stackRegion_valid _ _ win.available
  have text : m.image = c.hashRegion := by
    simp [m, callMemory, addr, Context.hashRegion, hashBytes, fast]
  have h : m.image.Valid := text.symm ▸ win.code
  have input : m.input = regionSlice w 344 (packet a).size := abi.src
  have output : m.digest = regionSlice w site.outOff 32 := abi.dst
  have frame : m.frame = regionSlice stack 368 136 := by
    change (⟨s.regs.get .rsp - 136#64, 136⟩ : Region) = ⟨sp - 512#64 + 368#64, 136⟩
    rw [abi.stack]
    congr 1
    bv_omega
  have link : returnSlot s = regionSlice stack 504 8 := by
    change (⟨s.regs.get .rsp, 8⟩ : Region) = ⟨sp - 512#64 + 504#64, 8⟩
    rw [abi.stack]
    congr 1
    bv_omega
  have iSub (p : Val) (hit : m.input.Contains p) : w.Contains p := by
    rw [input] at hit
    exact regionSlice_inside _ _ _ win.valid abi.fit.extent p hit
  have oSub (p : Val) (hit : m.digest.Contains p) : w.Contains p := by
    rw [output] at hit
    exact regionSlice_inside _ _ _ win.valid abi.outBound p hit
  have fSub (p : Val) (hit : m.frame.Contains p) : stack.Contains p := by
    rw [frame] at hit
    exact regionSlice_inside _ _ _ f (by change _ ≤ 512; decide) p hit
  have lSub (p : Val) (hit : (returnSlot s).Contains p) : stack.Contains p := by
    rw [link] at hit
    exact regionSlice_inside _ _ _ f (by change _ ≤ 512; decide) p hit
  have stores : ∀ p, (borrowScope addr s (packet a).size).exclusive p → c.sc.exclusive p := by
    rintro p (data | saved)
    · exact win.workHeld _ (oSub p data)
    · exact win.stackHeld _ (fSub p saved)
  have holds : ∀ p, protectedBytes addr s (packet a).size p → c.sc.protected p := by
    rintro p (((data | code) | owned) | slot)
    · exact .inr (win.workHeld _ (iSub p data))
    · exact .inl (win.textHeld _ (text ▸ code))
    · exact .inr (stores p owned)
    · exact .inr (win.stackHeld _ (lSub p slot))

  have memory : m.Valid (packet a) c.auth := {
    layout := abi.fit.layout
    sizeFits := abi.size
    extent := Nat.le_refl _
    inputValid := by rw [input]; exact regionSlice_valid _ _ _ win.valid abi.fit.extent
    digestValid := by rw [output]; exact regionSlice_valid _ _ _ win.valid abi.outBound
    frameValid := by rw [frame]; exact regionSlice_valid _ _ _ f (by change _ ≤ 512; decide)
    imageValid := h
    inputAligned := by
      change (s.regs.get .rdi).toNat % 8 = 0
      rw [abi.input]; exact addr_aligned _ _ win.aligned (by decide)
    digestAligned := by
      change (s.regs.get .rsi).toNat % 8 = 0
      rw [abi.output]; exact addr_aligned _ _ win.aligned (out_position site).1
    digestInput := by
      rw [input,output]
      exact regionSlices_disjoint w _ _ _ _ win.valid (out_position site).2 abi.fit.extent
    digestFrame := fun p v => win.workStack p ⟨oSub p v.1, fSub p v.2⟩
    digestImage := fun p v => win.workCode p ⟨oSub p v.1, text ▸ v.2⟩
    frameInput := fun p v => win.workStack p ⟨iSub p v.2, fSub p v.1⟩
    frameImage := fun p v => win.stackCode p ⟨fSub p v.1, text ▸ v.2⟩
    inputRead := fun p hit => c.readable p (holds p (.inl (.inl (.inl hit))))
    frameRead := fun p hit => c.readable p (holds p (.inl (.inr (.inr hit))))
    imageRead := fun p hit => c.readable p (holds p (.inl (.inl (.inr hit))))
    frameWrite := fun p hit => c.writable p (stores p (.inr hit))
    digestWrite := fun p hit => c.writable p (stores p (.inl hit)) }

  have encoded := abi.encoded
  suffices entry : CallerEntry c.sha s (packet a) (packet a).size c.auth by
    obtain ⟨out,log,ran⟩ := Accelerated.execute entry
    exact ⟨out,_,.sha fast ran holds stores,ran.digest⟩
  refine {
    memory := memory
    baseAligned := win.hashAlignment fast
    stackAligned := (abi.space win).1
    stackAvailable := (Nat.le_trans (by decide : 136 ≤ 504) (abi.space win).2)
    limit := abi.fit.bounded
    loaded := by simpa only [Context.hashLoaded, hashBytes, fast, if_true, ImageLoaded] using ready.sha
    live := by simp [Cpu.stopped, abi.live]
    pc := abi.pc
    canonical := fun p hp => c.canonicalData p (holds p (.inl hp))
    execute := ?_
    slotValid := by rw [link]; exact regionSlice_valid _ _ _ f (by change _ ≤ 512; decide)
    slotOutput := fun p hp => win.workStack p ⟨oSub p hp.2, lSub p hp.1⟩
    slotRead := fun p hp => ⟨c.readable p (holds p (.inr hp)), c.canonicalData p (holds p (.inr hp))⟩
    returnCanonical := abi.ret
    size := (byteView_read64 _ _).trans encoded.size
    offset := (byteView_read64 _ _).trans encoded.offset
    count := ?_
    bytes := ?_ }
  · intro j hj
    have within : j < Crypto.X86_64.SHA.image.size := hj.trans_le (by decide +kernel)
    apply ready.exec
    simpa only [hashBytes,fast,if_true] using within
  · rw [byteView_read64]
    change ((byteView s.mem).read64 (s.regs.get .rdi + 16#64)).toNat = _
    rw [encoded.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (packet a).bytes.size < 2^64 from
      Nat.lt_trans abi.fit.bounded (by decide : 2^61 < 2^64))]
  · intro i
    have arr (a : ByteArray) (n : Nat) : a.get! n = a.data[n]! := by cases a; rfl
    have value := encoded.bytes i
    rw [arr, getElem!_pos _ i.val i.isLt]
    rw [byteView_read, getElem!_pos _ i.val i.isLt] at value
    exact value

#print axioms Prepared.fast

end Crypto.BlsXmd.X86_64
