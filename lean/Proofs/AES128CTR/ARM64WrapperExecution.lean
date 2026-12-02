import Proofs.AES128CTR.ARM64WrapperCalls

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded canRead_cells_eq read8_of_cell)
open Crypto.ChaCha20 (atByte atByte_add)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells savedRegister writeWords_canRead writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (callerLeave)
open Crypto.Reference (AES128Key aes128Expand aes128CtrXor)
open EthLib.Cryptography.Aes (Block)

def wrapperCipher (s : Arm64.State) : Arm64.State := executeCtrXor (wrapperXorSite s)
def wrapperExit (s : Arm64.State) : Arm64.State := runDecoded [ctrSuccessStatus] (wrapperCipher s)
def executeCtrSuccess (s : Arm64.State) : Arm64.State := runDecoded (callerLeave ctrLocals) (wrapperExit s)

structure OutsideHelperWrites (s : Arm64.State) (p : BitVec 64) : Prop where
  saved : 96 ≤ (p - savedFrame s).toNat
  stack : OutsideCtrBatch (ctrXorEntry s) p
  output : (s.readReg64 .x4).toNat ≤ (p - s.readReg64 .x3).toNat

structure WrapperSuccessAccess (s : Arm64.State) : Prop where
  calls : WrapperCallAccess s
  xor : CtrXorCallAccess (wrapperXorSite s)
  savedDuringSetup : ∀ (i : Fin 12) (j : Fin 8),
    OutsideWrapperCalls s (atByte (atByte (savedFrame s) (8 * i.val)) j.val)
  savedDuringXor : ∀ (i : Fin 12) (j : Fin 8),
    OutsideHelperWrites (wrapperXorSite s) (atByte (atByte (savedFrame s) (8 * i.val)) j.val)

private theorem wrapper_xor_access (s : Arm64.State) (key : AES128Key) (access : WrapperSuccessAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (keyBytes : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec) :
    CtrXorAccess (wrapperXorSite s) (aes128Expand key) :=
  ⟨access.xor, wrapper_helper_schedule s key access.calls room keyBytes access.xor.entry⟩

attribute [local irreducible] wrapperXorSite wrapperCipher wrapperExit executeCtrXor

private theorem wrapper_cipher_cells (s : Arm64.State) (key : AES128Key) (access : WrapperSuccessAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (keyBytes : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (p : BitVec 64) (outside : OutsideHelperWrites (wrapperXorSite s) p) :
    (wrapperCipher s).mem.cells p = (wrapperXorSite s).mem.cells p := by
  unfold wrapperCipher
  exact ctr_xor_cells _ _ (wrapper_xor_access s key access room keyBytes) p outside.saved outside.stack outside.output

set_option maxRecDepth 8192 in
theorem ctr_success_registers (s : Arm64.State) (key : AES128Key) (access : WrapperSuccessAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (keyBytes : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec) :
    let out := executeCtrSuccess s
    out.readReg64 .x0 = 0#64 ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧
    out.mem = (wrapperCipher s).mem ∧
    (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) := by
  let called := wrapperXorSite s
  let cipher := wrapperCipher s
  let exit := wrapperExit s
  have cipherEq : cipher = executeCtrXor called := by unfold cipher wrapperCipher called; rfl
  have exitEq : exit = runDecoded [ctrSuccessStatus] cipher := by unfold exit wrapperExit cipher; rfl
  obtain ⟨_, _, _, _, _, _, stack, live, _, _⟩ := wrapper_call_effect s key access.calls room keyBytes
  obtain ⟨_, savedSP, running, _, _⟩ := ctr_xor_registers called _ (wrapper_xor_access s key access room keyBytes)
  rw [← cipherEq] at savedSP running
  obtain ⟨ok, unchanged, _, exitSP, exitLive⟩ := ctr_status_effect cipher
  rw [← exitEq] at ok unchanged exitSP exitLive
  have sp : exit.sp = savedFrame s - ctrLocals.zeroExtend 64 := exitSP.trans (savedSP.trans stack)
  have status : exit.status = s.status := exitLive.trans (running.trans live)
  have saved (i : Fin 12) (j : Fin 8) : exit.mem.cells (atByte (atByte (savedFrame s) (8 * i.val)) j.val) =
      (frameMem s 96#64).cells (atByte (atByte (savedFrame s) (8 * i.val)) j.val) := by
    rw [unchanged]
    exact (wrapper_cipher_cells s key access room keyBytes _ (access.savedDuringXor i j)).trans
      (wrapper_setup_frame s key access.calls room keyBytes _ (access.savedDuringSetup i j))
  have grant (i : Fin 12) : exit.mem.canRead (atByte (savedFrame s) (8 * i.val)) 8 = true := by
    rw [canRead_cells_eq exit.mem (frameMem s 96#64) _ _ (fun j hj => saved i ⟨j, hj⟩)]
    exact writeWords_canRead _ _ _ _ _ _ (access.calls.entry.frameRead i)
  have values (i : Fin 12) : exit.mem.read64 (atByte (savedFrame s) (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    rw [read64_eq_of_cells _ (saved i)]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  obtain ⟨pc, outSP, outStatus, mem, regs⟩ := caller_restores s exit ctrLocals access.calls.entry.frameAligned grant values sp status
  have aligned : ((exit.sp + ctrLocals.zeroExtend 64) &&& 15#64 == 0#64) = true := by
    rw [sp, BitVec.sub_add_cancel, access.calls.entry.frameAligned]
    rfl
  have allowed (i : Fin 12) : exit.mem.canRead
      (exit.sp + ctrLocals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [sp, BitVec.sub_add_cancel]
    exact grant i
  refine ⟨?_, pc, outSP, outStatus, mem.trans unchanged, regs⟩
  change (runDecoded (callerLeave ctrLocals) exit).readReg64 .x0 = _
  rw [Crypto.Poly1305.ARM64.leave_caller exit ctrLocals aligned allowed]
  exact ok

structure WrapperInput (s : Arm64.State) (counter : Block) (input : ByteArray) : Prop where
  size : input.size = (inputCount s).toNat
  offset : ∀ j : Fin 8,
    let p := atByte (s.readReg64 .x2 + 8#64) j.val
    96 ≤ (p - savedFrame s).toNat ∧ OutsideWrapperCalls s p
  payload : ∀ (i : Nat) (inside : i < input.size),
    let p := atByte (s.readReg64 .x2 + s.mem.read64 (s.readReg64 .x2 + 8#64)) i
    s.mem.read8 p = input[i].toBitVec ∧ 96 ≤ (p - savedFrame s).toNat ∧ OutsideWrapperCalls s p
  counter : ∀ i : Fin 16,
    let p := atByte (s.readReg64 .x1) i.val
    s.mem.read8 p = counter[i].toBitVec ∧ 96 ≤ (p - savedFrame s).toNat ∧ OutsideWrapperCalls s p

theorem ctr_success_payload_ref (s : Arm64.State) (key : AES128Key) (counter : Block) (input : ByteArray)
    (access : WrapperSuccessAccess s) (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (keyBytes : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (inputBytes : WrapperInput s counter input) (i : Nat) (inside : i < input.size) :
    (executeCtrSuccess s).mem.read8 (atByte (s.readReg64 .x3 + 24#64) i) =
      ((aes128CtrXor (aes128Expand key) counter input .full)[i]'(by rwa [Crypto.Reference.aes128CtrXor_size])).toBitVec := by
  let called := wrapperXorSite s
  obtain ⟨_, block, src, dst, count, mode, _, _, _, _⟩ := wrapper_call_effect s key access.calls room keyBytes
  have frame (p : BitVec 64) (apart : 96 ≤ (p - savedFrame s).toNat) (outside : OutsideWrapperCalls s p) :
      called.mem.cells p = s.mem.cells p :=
    (wrapper_setup_frame s key access.calls room keyBytes p outside).trans (writeWords_outside _ _ _ _ _ apart)
  have offset : (wrapperHeader s).mem.read64 (s.readReg64 .x2 + 8#64) = s.mem.read64 (s.readReg64 .x2 + 8#64) := by
    rw [← wrapper_xor_site_memory s access.calls]
    exact read64_eq_of_cells _ (fun j => frame _ (inputBytes.offset j).1 (inputBytes.offset j).2)
  have encoded (j : Nat) (bound : j < input.size) : called.mem.read8 (atByte (called.readReg64 .x2) j) = input[j].toBitVec := by
    change called.readReg64 .x2 = _ at src
    rw [src, offset]
    obtain ⟨v, keep, away⟩ := inputBytes.payload j bound
    exact (read8_of_cell _ (frame _ keep away)).trans v
  have ctr : (readCounter called.mem (called.readReg64 .x1)).block = counter := by
    rw [readCounter_block]
    apply Vector.ext
    intro j bound
    simp only [Vector.getElem_ofFn]
    apply UInt8.toBitVec_inj.mp
    rw [UInt8.toBitVec_ofBitVec, show called.readReg64 .x1 = _ from block]
    obtain ⟨v, keep, away⟩ := inputBytes.counter ⟨j, bound⟩
    exact (read8_of_cell _ (frame _ keep away)).trans v
  have size : input.size = (called.readReg64 .x4).toNat := by
    rw [show called.readReg64 .x4 = _ from count]
    exact inputBytes.size
  have proof := ctr_xor_payload_ref called (aes128Expand key) input
    (wrapper_xor_access s key access room keyBytes) size encoded i inside
  rw [show called.readReg64 .x3 = _ from dst, ctr, xorModeArgument, show called.readReg64 .x5 = 0#64 from mode, if_pos rfl] at proof
  rw [(ctr_success_registers s key access room keyBytes).2.2.2.2.1, wrapperCipher]
  exact proof

theorem ctr_success_preserves_cell (s : Arm64.State) (key : AES128Key) (access : WrapperSuccessAccess s)
    (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (keyBytes : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (p : BitVec 64) (outsideSave : 96 ≤ (p - savedFrame s).toNat)
    (outsideSetup : OutsideWrapperCalls s p) (outsideCipher : OutsideHelperWrites (wrapperXorSite s) p) :
    (executeCtrSuccess s).mem.cells p = s.mem.cells p := by
  rw [(ctr_success_registers s key access room keyBytes).2.2.2.2.1]
  exact (wrapper_cipher_cells s key access room keyBytes p outsideCipher).trans
    ((wrapper_setup_frame s key access.calls room keyBytes p outsideSetup).trans (writeWords_outside _ _ _ _ _ outsideSave))

structure WrapperHeaderAccess (s : Arm64.State) : Prop where
  capacity : ∀ i : Fin 8,
    let p := atByte (s.readReg64 .x3) i.val
    96 ≤ (p - savedFrame s).toNat ∧ OutsideWrapperCalls s p
  helper : ∀ i : Fin 24, OutsideHelperWrites (wrapperXorSite s) (atByte (s.readReg64 .x3) i.val)

theorem ctr_success_headers (s : Arm64.State) (key : AES128Key) (access : WrapperSuccessAccess s)
    (header : WrapperHeaderAccess s) (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (keyBytes : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec) :
    let out := executeCtrSuccess s
    out.mem.read64 (s.readReg64 .x3) = outputCapacity s ∧
    out.mem.read64 (s.readReg64 .x3 + 8#64) = 24#64 ∧
    out.mem.read64 (s.readReg64 .x3 + 16#64) = inputCount s := by
  let cipher := wrapperCipher s
  let called := wrapperXorSite s
  let dest := s.readReg64 .x3
  have copied (w : Fin 3) : cipher.mem.read64 (atByte dest (8 * w.val)) = called.mem.read64 (atByte dest (8 * w.val)) := by
    apply read64_eq_of_cells
    intro j
    change cipher.mem.cells (atByte (atByte dest (8 * w.val)) j.val) =
      called.mem.cells (atByte (atByte dest (8 * w.val)) j.val)
    simp only [atByte_add]
    exact wrapper_cipher_cells s key access room keyBytes _ (header.helper ⟨8 * w.val + j.val, by have := w.isLt; have := j.isLt; omega⟩)
  have capacity : called.mem.read64 dest = s.mem.read64 dest := by
    apply read64_eq_of_cells
    intro j
    exact (wrapper_setup_frame s key access.calls room keyBytes _ (header.capacity j).2).trans
      (writeWords_outside _ _ _ _ _ (header.capacity j).1)
  obtain ⟨offset, count⟩ := wrapper_output_headers s key access.calls room keyBytes
  have zero : cipher.mem.read64 dest = called.mem.read64 dest := by
    have same := copied 0
    change cipher.mem.read64 (dest + 0#64) = called.mem.read64 (dest + 0#64) at same
    simpa only [BitVec.add_zero] using same
  have one : cipher.mem.read64 (dest + 8#64) = called.mem.read64 (dest + 8#64) := copied 1
  have two : cipher.mem.read64 (dest + 16#64) = called.mem.read64 (dest + 16#64) := copied 2
  dsimp only
  rw [(ctr_success_registers s key access room keyBytes).2.2.2.2.1]
  exact ⟨zero.trans capacity, one.trans offset, two.trans count⟩

end Crypto.AES128CTR.ARM64
