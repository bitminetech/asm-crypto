import Proofs.AES128GCMAD.X86HashEntry
import Proofs.AES128GCMAE.X86HashSetup

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataPermitted loadWord load_word_effect move move_effect leaWord lea_word_effect)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (DataGrants observations ctrAccesses data_read_of_region)
open AES128GHASH.X86_64 (inputRegion count)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapper_pc_plus wrapperStack callStack aadBuffer inputBuffer
  HashSetup place_associated_arguments addRegisters add_registers_effect x86_payload_code)
open Crypto.Reference (ByteList)
open Crypto.AES128GCMAE.X86_64 (associatedAccesses)

def aadPayload {base : Val} (call : Invocation base) : Region :=
  regionSlice (aadBuffer call.cpu call.aadExtent) call.associated.offset call.associated.bytes.size

def ciphertextPayload {base : Val} (call : Invocation base) : Region :=
  regionSlice (inputBuffer call.cpu call.inputExtent) call.sealed.offset (call.sealed.bytes.size - 16)

private theorem payload_fits (data : ByteList) (layout : data.WellFormed) (n : Nat) (fits : data.size ≤ n) :
    data.offset + data.bytes.size ≤ n := by
  obtain ⟨_, _, _, room⟩ := layout
  omega

theorem ciphertext_payload_geometry {base : Val} (call : Invocation base) : (ciphertextPayload call).Valid ∧
    ∀ p, (ciphertextPayload call).Contains p → (inputBuffer call.cpu call.inputExtent).Contains p := by
  have fit := payload_fits call.sealed call.inputLayout _ call.inputSize
  have within : call.sealed.offset + (call.sealed.bytes.size - 16) ≤ call.inputExtent := by omega
  exact ⟨regionSlice_valid _ _ _ call.inputAccess.valid within, regionSlice_inside _ _ _ call.inputAccess.valid within⟩

theorem aad_payload_geometry {base : Val} (call : Invocation base) : (aadPayload call).Valid ∧
    ∀ p, (aadPayload call).Contains p → (aadBuffer call.cpu call.aadExtent).Contains p := by
  have fit := payload_fits call.associated call.aadLayout _ call.aadSize
  exact ⟨regionSlice_valid _ _ _ call.aadAccess.valid fit, regionSlice_inside _ _ _ call.aadAccess.valid fit⟩

theorem input_encoding_kept {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (run : LinkedReplay (family base) call.authority call.cpu prior s) :
    EncodedByteList (byteView s.mem) (call.cpu.regs.get .rdx) call.sealed := by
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

private theorem load_access (s : Cpu) (dst src : GPR) (off : Val) (len : Nat) :
    ctrAccesses s (loadWord dst src off len) = some [⟨false, s.regs.get src + off, 8⟩] := by
  change some [(⟨false, (fromReg src off).addr s (s.rip + BitVec.ofNat 64 len), 8⟩ : DataAccess)] = _
  simp [Ea.addr, Ea.offset, fromReg, BitVec.add_comm]

private theorem associated_same : associatedArgs = Crypto.AES128GCMAE.X86_64.associatedArgs := by
  decide +kernel

theorem associated_trace (s : Cpu) (live : s.ms = none) :
    observations associatedArgs s = staticEvents s.rip associatedArgs (associatedAccesses (s.regs.get .r13)) := by
  simpa only [associated_same] using Crypto.AES128GCMAE.X86_64.associated_trace s live

private theorem associated_grants {base : Val} (call : Invocation base) {s : Cpu} (live : s.ms = none)
    (source : s.regs.get .r13 = call.cpu.regs.get .rcx) : DataGrants call.authority associatedArgs s := by
  rw [associated_same, x86_payload_code.2.1]
  simp only [DataGrants]
  have read (off : Nat) (fit : off + 8 ≤ call.aadExtent) :
      DataPermitted call.authority ⟨false, call.cpu.regs.get .rcx + BitVec.ofNat 64 off, 8⟩ :=
    data_read_of_region _ _ call.aadAccess.valid call.aadAccess.read off 8 fit
  refine ⟨⟨_, load_access _ _ _ _ _, ?_⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
    ⟨_, load_access _ _ _ _ _, ?_⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · rw [source]
    exact only_access (read 8 (by have := aad_header call; omega))
  · simp (config := {decide := true}) only [move_effect, add_registers_effect, load_word_effect, live, Regs.get_set_ne, source]
    exact only_access (read 16 (by have := aad_header call; omega))

theorem setup_work {base : Val} {call : Invocation base} {s out : Cpu} {p n : Val} {off : Nat}
    (prior : WorkRegisters call s) (placed : HashSetup s out p n off) : WorkRegisters call out := by
  constructor
  · apply prior.arguments.kept
    intro r held
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl <;> exact placed.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [placed.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact prior.count

theorem aad_count {base : Val} (call : Invocation base) :
    (BitVec.ofNat 64 call.associated.bytes.size).toNat = call.associated.bytes.size := by
  have valid := call.aadAccess.valid
  have fits := call.aadSize
  obtain ⟨_, _, _, count⟩ := call.aadLayout
  have bound : call.associated.bytes.size < 2 ^ 64 := by
    have header := aad_header call
    change _ + call.aadExtent ≤ 2 ^ 64 at valid
    have minimum : 24 ≤ call.associated.offset := call.aadLayout.1
    omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

set_option maxRecDepth 11000 in
theorem place_aad_hash {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s)
    (pc : s.rip = wrapperPC base 0x11d) (live : s.ms = none)
    (stack : s.regs.get .rsp = wrapperStack call.cpu) (work : WorkRegisters call s) :
    let out := execute associatedArgs s
    LinkedReplay (family base) call.authority s
      (staticEvents (wrapperPC base 0x11d) associatedArgs (associatedAccesses (call.cpu.regs.get .rcx))) out ∧
      HashArguments call out ∧ out.rip = wrapperPC base HashSite.aad.call.offset ∧
      inputRegion out = aadPayload call := by
  let out := execute associatedArgs s
  have placed : HashSetup s out (s.regs.get .r13 + s.mem.readSize .q (s.regs.get .r13 + 8#64))
      (s.mem.readSize .q (s.regs.get .r13 + 16#64)) 30 := by
    simpa only [out, associated_same] using place_associated_arguments s live
  have source := aad_encoding_kept call start
  have region : inputRegion out = aadPayload call := by
    rw [inputRegion, count, show out.regs.get .rdx = _ from placed.input, show out.regs.get .rcx = _ from placed.count,
      work.arguments.associated, byteView_read64, byteView_read64, source.offset, source.count, aad_count]
    rfl
  have atSite : out.rip = wrapperPC base HashSite.aad.call.offset := by
    rw [show out.rip = _ from placed.pc, pc, wrapper_pc_plus]
    rfl
  have go := wrapper_fragment checked_fragments.2.2.2.2.2.2.1 pc
    ((call.images.kept call.imagesAllowed start) .wrapper) (call.imagesAllowed .wrapper)
    (associated_grants call live work.arguments.associated) (placed.live.trans live)
  rw [associated_trace s live, pc, work.arguments.associated] at go
  have area := aad_payload_geometry call
  have clear (off len : Nat) (fits : off + len ≤ 1536) : (regionSlice (callStack call.cpu) off len).Disjoint (inputRegion out) := by
    rw [region]
    intro p hit
    exact call.separate p (.inl ((stack_slot call off len fits).2 p hit.1)) (.inr (.inr (.inr (.inl (area.2 p hit.2)))))
  refine ⟨go, ⟨placed.live.trans live, (placed.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans stack,
    placed.state.trans (congrArg (· + 768#64) stack), placed.key.trans (congrArg (· + 704#64) stack),
    ?_, clear 584 72 (by decide), clear 1432 16 (by decide), setup_work work placed⟩, atSite, region⟩
  rw [region]
  exact ⟨area.1, fun p hit => call.aadAccess.read p (area.2 p hit)⟩

private theorem ciphertext_args_code : authenticationArgs =
    [loadWord .rax .r12 8#64 5, addRegisters .rax .r12, move .rdx .rax, move .rcx .r15,
      leaWord .rdi .rsp 768#64 8, leaWord .rsi .rsp 704#64 8] := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3600000 in
private theorem ciphertext_arguments (s : Cpu) (live : s.ms = none) :
    HashSetup s (execute authenticationArgs s) (s.regs.get .r12 + s.mem.readSize .q (s.regs.get .r12 + 8#64))
      (s.regs.get .r15) 30 := by
  rw [ciphertext_args_code]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [move_effect, lea_word_effect, load_word_effect, add_registers_effect, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨rfl, live.symm, rfl, rfl, rfl, BitVec.add_comm _ _, rfl, ?_⟩
  intro r a b c d e
  simp only [Regs.get_set_ne _ _ _ _ a.symm, Regs.get_set_ne _ _ _ _ b.symm,
    Regs.get_set_ne _ _ _ _ c.symm, Regs.get_set_ne _ _ _ _ d.symm, Regs.get_set_ne _ _ _ _ e.symm]

def authenticationAccesses (sealed : Val) : List (List DataAccess) :=
  [[⟨false, sealed + 8#64, 8⟩], [], [], [], [], []]

private theorem authentication_trace (s : Cpu) (live : s.ms = none) :
    observations authenticationArgs s = staticEvents s.rip authenticationArgs (authenticationAccesses (s.regs.get .r12)) := by
  rw [ciphertext_args_code]
  simp (config := {decide := true}) only [authenticationAccesses, observations, load_access, load_word_effect,
    add_registers_effect, move_effect, lea_word_effect, live, Regs.get_set_ne]
  rfl

private theorem ciphertext_grants {base : Val} (call : Invocation base) {s : Cpu}
    (source : s.regs.get .r12 = call.cpu.regs.get .rdx) : DataGrants call.authority authenticationArgs s := by
  rw [ciphertext_args_code]
  have read : DataPermitted call.authority ⟨false, call.cpu.regs.get .rdx + 8#64, 8⟩ :=
    data_read_of_region _ _ call.inputAccess.valid call.inputAccess.read 8 8 (by change 16 ≤ call.inputExtent; have := input_header call; omega)
  refine ⟨⟨_, load_access _ _ _ _ _, ?_⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  rw [source]
  exact only_access read

set_option maxRecDepth 11000 in
theorem place_ciphertext_hash {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s)
    (pc : s.rip = wrapperPC base 0x140) (live : s.ms = none)
    (stack : s.regs.get .rsp = wrapperStack call.cpu) (work : WorkRegisters call s) :
    let out := execute authenticationArgs s
    LinkedReplay (family base) call.authority s
      (staticEvents (wrapperPC base 0x140) authenticationArgs (authenticationAccesses (call.cpu.regs.get .rdx))) out ∧
      HashArguments call out ∧ out.rip = wrapperPC base HashSite.ciphertext.call.offset ∧
      inputRegion out = ciphertextPayload call := by
  let out := execute authenticationArgs s
  have placed := ciphertext_arguments s live
  have encoding := input_encoding_kept call start
  have region : inputRegion out = ciphertextPayload call := by
    rw [inputRegion, count, show out.regs.get .rdx = _ from placed.input, show out.regs.get .rcx = _ from placed.count,
      work.arguments.sealed, byteView_read64, encoding.offset, work.count]
    rfl
  have atSite : out.rip = wrapperPC base HashSite.ciphertext.call.offset := by
    rw [show out.rip = _ from placed.pc, pc, wrapper_pc_plus]
    rfl
  have go := wrapper_fragment checked_fragments.2.2.2.2.2.2.2.1 pc
    ((call.images.kept call.imagesAllowed start) .wrapper) (call.imagesAllowed .wrapper)
    (ciphertext_grants call work.arguments.sealed) (placed.live.trans live)
  rw [authentication_trace s live, pc, work.arguments.sealed] at go
  have area := ciphertext_payload_geometry call
  have clear (off len : Nat) (fits : off + len ≤ 1536) : (regionSlice (callStack call.cpu) off len).Disjoint (inputRegion out) := by
    rw [region]
    intro p hit
    exact call.separate p (.inl ((stack_slot call off len fits).2 p hit.1)) (.inr (.inr (.inl (area.2 p hit.2))))
  refine ⟨go, ⟨placed.live.trans live, (placed.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans stack,
    placed.state.trans (congrArg (· + 768#64) stack), placed.key.trans (congrArg (· + 704#64) stack),
    ?_, clear 584 72 (by decide), clear 1432 16 (by decide), setup_work work placed⟩, atSite, region⟩
  rw [region]
  exact ⟨area.1, fun p hit => call.inputAccess.read p (area.2 p hit)⟩

theorem associated_args_memory (s : Cpu) (live : s.ms = none) : (execute associatedArgs s).mem = s.mem := by
  rw [associated_same]
  exact (place_associated_arguments s live).memory

theorem authentication_args_memory (s : Cpu) (live : s.ms = none) : (execute authenticationArgs s).mem = s.mem :=
  (ciphertext_arguments s live).memory

end Crypto.AES128GCMAD.X86_64
