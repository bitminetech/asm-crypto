import Proofs.AES128GCMAE.X86CipherRegions
import Proofs.AES128GCMAE.X86PayloadArgs

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList regionSlice)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses)
open Crypto.Poly1305.X86_64 (DataPermitted move_effect lea_word_effect load_word_effect loadWord)
open Crypto.X86_64 (Event byteView byteView_read64 read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (CtrRoutine DataGrants observations ctrAccesses ctrXorPC data_read_of_region)

theorem input_encoding_kept {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (run : LinkedReplay (family base) call.authority call.cpu prior s) :
    EncodedByteList (byteView s.mem) (call.cpu.regs.get .rdx) call.plaintext := by
  apply call.inputEncoding.preserved call.inputLayout call.inputSize call.inputAccess.valid
  intro p hit
  have readonly : ¬call.authority.writable p := fun permission =>
    call.separate p (call.permissions.write p permission) (.inr (.inr (.inl hit)))
  have agree := run.keeps_unwritable p readonly
  change some ((none : Option Arm64.Perm), s.mem.read p) = some (none, call.cpu.mem.read p)
  rw [agree]

theorem aad_encoding_kept {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (run : LinkedReplay (family base) call.authority call.cpu prior s) :
    EncodedByteList (byteView s.mem) (call.cpu.regs.get .rcx) call.associated := by
  apply call.aadEncoding.preserved call.aadLayout call.aadSize call.aadAccess.valid
  intro p hit
  have readonly : ¬call.authority.writable p := fun permission =>
    call.separate p (call.permissions.write p permission) (.inr (.inr (.inr (.inl hit))))
  have agree := run.keeps_unwritable p readonly
  change some ((none : Option Arm64.Perm), s.mem.read p) = some (none, call.cpu.mem.read p)
  rw [agree]

set_option maxRecDepth 9200 in
private theorem cipher_setup_data {base : Val} (call : Invocation base) {s : Cpu}
    (live : s.ms = none) (input : s.regs.get .r12 = call.cpu.regs.get .rdx) : DataGrants call.authority ciphertextArgs s := by
  rw [x86_payload_code.1]
  simp only [DataGrants]
  have grant : DataPermitted call.authority ⟨false, call.cpu.regs.get .rdx + 8#64, 8⟩ :=
    data_read_of_region _ _ call.inputAccess.valid call.inputAccess.read 8 8 (by have := input_header call; change 8 + 8 ≤ call.inputExtent; omega)
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨_, ?_, only_access grant⟩, ⟨[], rfl, by simp⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  rw [move_effect _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
  change some [(⟨false, (fromReg .r12 8#64).addr _ _, 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
  simp (config := {decide := true}) [fromReg, Ea.addr, Ea.offset, Regs.get_set_ne, input, BitVec.add_comm]

def ciphertextSetupEvents (base workspace input : Val) : List Event :=
  staticEvents (wrapperPC base 0x10e) ciphertextArgs [[], [], [⟨false, input + 8#64, 8⟩], [], [], [], []] ++
    [(wrapperPC base 0x12e, CallSite.ciphertext.instruction, [⟨true, workspace - 8#64, 8⟩])]

private theorem ciphertext_setup_trace (s : Cpu) (live : s.ms = none) :
    observations ciphertextArgs s =
      staticEvents s.rip ciphertextArgs [[], [], [⟨false, s.regs.get .r12 + 8#64, 8⟩], [], [], [], []] := by
  have loads (u : Cpu) : ctrAccesses u (loadWord .rdx .r12 8#64 5) = some [⟨false, u.regs.get .r12 + 8#64, 8⟩] := by
    change some [(⟨false, (fromReg .r12 8#64).addr u (u.rip + 5#64), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
    simp [fromReg, Ea.addr, Ea.offset, BitVec.add_comm]
  have copy (u : Cpu) (a b : GPR) : ctrAccesses u (Crypto.Poly1305.X86_64.move a b) = some [] := rfl
  have addr (u : Cpu) (a b : GPR) (off : Val) (len : Nat) :
      ctrAccesses u (Crypto.Poly1305.X86_64.leaWord a b off len) = some [] := rfl
  have addition (u : Cpu) : ctrAccesses u (addRegisters .rdx .r12) = some [] := rfl
  have counter (u : Cpu) : ctrAccesses u ctrMode = some [] := rfl
  rw [x86_payload_code.1]
  simp (config := {decide := true}) only [observations, loads, copy, addr, addition, counter, Option.getD_some,
    load_word_effect, move_effect, lea_word_effect, ctr_mode_effect, add_registers_effect, live,
    Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd, staticEvents, rangeAddresses, List.zip_cons_cons, List.zip_nil_left]
  rfl

theorem mode_call_canonical {base : Val} (call : Invocation base) : canonical (wrapperPC base CallSite.ciphertext.target) = true := by
  have same : wrapperPC base CallSite.ciphertext.target = (Image.cipher .xor).address base + BitVec.ofNat 64 0 := by
    simp [wrapperPC, CallSite.target, Image.address, aesBase, CtrRoutine.address, CtrRoutine.offset,
      Crypto.AES128CTR.X86_64.ctrXorOffset, ctrOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [same]
  exact (call.imagesAllowed (.cipher .xor)).code 0 (by decide +kernel) |>.1

set_option maxRecDepth 11000 in
set_option maxHeartbeats 4300000 in
theorem place_ciphertext {base : Val} (call : Invocation base) {before s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (initial : InitialCipherResult call before s) :
    let child := step CallSite.ciphertext.instruction (execute ciphertextArgs s)
    ∃ obs, LinkedReplay (family base) call.authority s obs child ∧ PlacedCiphertext call child ∧ obs.length = 8 ∧
      child.mem = s.mem.writeSize .q (wrapperStack call.cpu - 8#64) (wrapperPC base 0x133) ∧
      obs = ciphertextSetupEvents base (wrapperStack call.cpu) (call.cpu.regs.get .rdx) := by
  let p := execute ciphertextArgs s
  let child := step CallSite.ciphertext.instruction p
  have placement := place_ciphertext_arguments s initial.live
  have active : p.ms = none := placement.live.trans initial.live
  have rsp : p.regs.get .rsp = wrapperStack call.cpu :=
    (placement.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans initial.rsp
  have pc : p.rip = wrapperPC base CallSite.ciphertext.offset := by
    rw [show p.rip = _ from placement.pc, initial.returns, wrapper_pc_plus]
    rfl
  have args := wrapper_fragment checked_fragments.2.2.2.2.2.1 initial.returns
    ((call.images.kept call.imagesAllowed start) .wrapper) (call.imagesAllowed .wrapper)
    (cipher_setup_data call initial.live initial.work.plaintext) active
  have native := CallSite.ciphertext.native pc ((call.images.kept call.imagesAllowed (start.append args)) .wrapper)
    (call.imagesAllowed .wrapper) active (mode_call_canonical call) (call_slot_write call rsp)
  have effect := CallSite.ciphertext.entered pc active (mode_call_canonical call)
  have get (r : GPR) (h : r ≠ .rsp) : child.regs.get r = p.regs.get r := by
    rw [show child = _ from effect, Regs.get_set_ne _ _ _ _ h.symm]
  have kept (r : GPR) (h : r ≠ .rsp) (a : r ≠ .rdi) (b : r ≠ .rsi) (c : r ≠ .rdx) (d : r ≠ .rcx)
      (e : r ≠ .r8) (f : r ≠ .r9) : child.regs.get r = s.regs.get r :=
    (get r h).trans (placement.kept r a b c d e f)
  have input := input_encoding_kept call start
  have source : p.regs.get .rdx = (inputPayload call).base := by
    rw [show p.regs.get .rdx = _ from placement.input, initial.work.plaintext, byteView_read64, input.offset]
    rfl
  have target : p.regs.get .rcx = (ciphertextPayload call).base := by
    rw [show p.regs.get .rcx = _ from placement.output, initial.work.output]
    rfl
  have ready : PlacedCiphertext call child := by
    refine ⟨?_, (congrArg Cpu.ms effect).trans active, ?_, (get _ (by decide)).trans (placement.schedule.trans initial.rsp),
      (get _ (by decide)).trans (placement.counter.trans (congrArg (· + 800#64) initial.rsp)), (get _ (by decide)).trans source,
      (get _ (by decide)).trans target, ?_, (get _ (by decide)).trans placement.mode, ?_, ?_⟩
    · rw [show child = _ from effect]
      simp [wrapperPC, CallSite.target, ctrXorPC, aesBase, Crypto.AES128CTR.X86_64.ctrXorOffset, ctrOffset,
        BitVec.sub_eq_add_neg, BitVec.add_assoc]
    · rw [show child = _ from effect, Regs.get_set_same, rsp]
    · rw [get .r8 (by decide), show p.regs.get .r8 = _ from placement.count, initial.work.count, input_count call]
    · rw [show child = _ from effect, Regs.get_set_same, read64_write64]
      rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exacts [initial.work.key, initial.work.iv, initial.work.plaintext, initial.work.associated, initial.work.output, initial.work.count]
  refine ⟨_, args.append native, ready, ?_, ?_, ?_⟩
  · simp only [List.length_append, Crypto.AES128CTR.X86_64.observations_length, List.length_singleton]
    decide +kernel
  · change child.mem = _
    rw [show child = _ from effect, show p.mem = _ from placement.memory, rsp]
    rfl
  · rw [ciphertext_setup_trace s initial.live, initial.returns, initial.work.plaintext]
    simp only [ciphertextSetupEvents, CallSite.event, pc, rsp]
    rfl

end Crypto.AES128GCMAE.X86_64
