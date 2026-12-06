import Proofs.AES128GCMAE.X86InitialCipher
import Proofs.AES128CTR.X86CtrGeometry
import Proofs.AES128CTR.X86CtrFrameRegions

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.AES128CTR.X86_64 (ctrXorPC ctrModeWord ctrStackAllocation ctrXorStack ctrCounterRegion ctrScheduleRegion
  ctrSourceRegion ctrTargetRegion CtrXorRegions CtrXorLayout)
open Crypto.Reference (ByteList gcmRequired)

def inputPayload {base : Val} (call : Invocation base) : Region :=
  regionSlice (inputBuffer call.cpu call.inputExtent) call.plaintext.offset call.plaintext.bytes.size

def ciphertextPayload {base : Val} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 24 call.plaintext.bytes.size

def aadPayload {base : Val} (call : Invocation base) : Region :=
  regionSlice (aadBuffer call.cpu call.aadExtent) call.associated.offset call.associated.bytes.size

private theorem payload_fits (data : ByteList) (layout : data.WellFormed) (n : Nat) (fits : data.size ≤ n) :
    data.offset + data.bytes.size ≤ n := by
  obtain ⟨_, _, _, room⟩ := layout
  omega

theorem input_payload_geometry {base : Val} (call : Invocation base) : (inputPayload call).Valid ∧
    ∀ p, (inputPayload call).Contains p → (inputBuffer call.cpu call.inputExtent).Contains p := by
  have fit := payload_fits call.plaintext call.inputLayout _ call.inputSize
  exact ⟨regionSlice_valid _ _ _ call.inputAccess.valid fit, regionSlice_inside _ _ _ call.inputAccess.valid fit⟩

theorem aad_payload_geometry {base : Val} (call : Invocation base) : (aadPayload call).Valid ∧
    ∀ p, (aadPayload call).Contains p → (aadBuffer call.cpu call.aadExtent).Contains p := by
  have fit := payload_fits call.associated call.aadLayout _ call.aadSize
  exact ⟨regionSlice_valid _ _ _ call.aadAccess.valid fit, regionSlice_inside _ _ _ call.aadAccess.valid fit⟩

theorem ciphertext_payload_geometry {base : Val} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) : (ciphertextPayload call).Valid ∧
    ∀ p, (ciphertextPayload call).Contains p → (outputBuffer call.cpu call.outputExtent).Contains p := by
  have bound := room.trans call.capacity
  unfold gcmRequired at bound
  have fits : 24 + call.plaintext.bytes.size ≤ call.outputExtent := by omega
  exact ⟨regionSlice_valid _ _ _ call.outputAccess.valid fits, regionSlice_inside _ _ _ call.outputAccess.valid fits⟩

structure PlacedCiphertext {base : Val} (call : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = ctrXorPC (aesBase base) 0
  live : s.ms = none
  rsp : s.regs.get .rsp = wrapperStack call.cpu - 8#64
  schedule : s.regs.get .rdi = wrapperStack call.cpu
  counter : s.regs.get .rsi = wrapperStack call.cpu + 800#64
  input : s.regs.get .rdx = (inputPayload call).base
  output : s.regs.get .rcx = (ciphertextPayload call).base
  count : (s.regs.get .r8).toNat = call.plaintext.bytes.size
  mode : s.regs.get .r9 = ctrModeWord .low32
  resume : s.mem.readSize .q (s.regs.get .rsp) = wrapperPC base 0x133
  work : WorkRegisters call.cpu s

set_option maxRecDepth 11500 in
theorem ciphertext_regions {base : Val} (call : Invocation base) {s : Cpu} (placed : PlacedCiphertext call s)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    CtrXorRegions call.authority s ∧ CtrXorLayout (aesBase base) s := by
  have stack : ctrStackAllocation s = regionSlice (callStack call.cpu) 112 552 := by
    rw [ctrStackAllocation, ctrXorStack, callerStack, placed.rsp, workspace_address]
    simp [regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have counter : ctrCounterRegion s = regionSlice (callStack call.cpu) 1464 16 := by
    rw [ctrCounterRegion, placed.counter, workspace_address, BitVec.add_assoc]
    rfl
  have schedule : ctrScheduleRegion s = regionSlice (callStack call.cpu) 664 704 := by
    rw [ctrScheduleRegion, placed.schedule, workspace_address]
    rfl
  have source : ctrSourceRegion s = inputPayload call := by rw [ctrSourceRegion, placed.input, placed.count]; rfl
  have target : ctrTargetRegion s = ciphertextPayload call := by rw [ctrTargetRegion, placed.output, placed.count]; rfl
  have st := stack_slot call 112 552 (by decide)
  have ct := stack_slot call 1464 16 (by decide)
  have ks := stack_slot call 664 704 (by decide)
  have src := input_payload_geometry call
  have dst := ciphertext_payload_geometry call room
  have inStack (p : Val) (hit : (ctrStackAllocation s).Contains p) := st.2 p (stack ▸ hit)
  have inKeys (p : Val) (hit : (ctrScheduleRegion s).Contains p) := ks.2 p (schedule ▸ hit)
  have readSrc (p : Val) (hit : (ctrSourceRegion s).Contains p) := src.2 p (source ▸ hit)
  have writeDst (p : Val) (hit : (ctrTargetRegion s).Contains p) := dst.2 p (target ▸ hit)
  have rights : CtrXorRegions call.authority s := ⟨stack ▸ st.1,
    fun p hit => call.stackAccess.read p (inStack p hit), fun p hit => call.stackAccess.write p (inStack p hit),
    counter ▸ ct.1, fun p hit => call.stackAccess.read p (ct.2 p (counter ▸ hit)), schedule ▸ ks.1,
    fun p hit => call.stackAccess.read p (inKeys p hit), source ▸ src.1, fun p hit => call.inputAccess.read p (readSrc p hit),
    target ▸ dst.1, fun p hit => call.outputAccess.write p (writeDst p hit)⟩
  refine ⟨rights, ⟨rights.stackValid, rights.counterValid, rights.scheduleValid, rights.sourceValid, rights.targetValid,
    call.literalsAllowed.valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [stack, schedule]
    exact regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid (by decide) (by change 664 + 704 ≤ 1536; decide)
  · rw [stack, counter]
    exact regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid (by decide) (by change 1464 + 16 ≤ 1536; decide)
  · intro p hit
    exact call.separate p (.inl (inStack p hit.1)) (.inr (.inr (.inl (readSrc p hit.2))))
  · intro p hit
    exact call.stackOutput p ⟨inStack p hit.1, writeDst p hit.2⟩
  · intro p hit
    exact call.separate p (.inl (inStack p hit.1)) (.inr (.inr (.inr (.inr (.inr (.inl hit.2))))))
  · intro p hit
    exact call.separate p (.inr (writeDst p hit.2)) (.inr (.inr (.inl (readSrc p hit.1))))
  · intro p hit
    exact call.stackOutput p ⟨inKeys p hit.1, writeDst p hit.2⟩
  · intro p hit
    exact call.separate p (.inr (writeDst p hit.2)) (.inr (.inr (.inr (.inr (.inr (.inl hit.1))))))

end Crypto.AES128GCMAE.X86_64
