import Proofs.AES128GCMAE.X86HashEntry
import Proofs.AES128GCMAE.X86CipherRun

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataPermitted loadWord load_word_effect move_effect lea_word_effect)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses)
open Crypto.X86_64 (Event byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (DataGrants observations ctrAccesses data_read_of_region)
open AES128GHASH.X86_64 (inputRegion count)
open Crypto.Reference (gcmRequired)

def associatedAccesses (p : Val) : List (List DataAccess) :=
  [[⟨false, p + 8#64, 8⟩], [], [], [⟨false, p + 16#64, 8⟩], [], []]

private theorem load_access (s : Cpu) (dst src : GPR) (off : Val) (len : Nat) :
    ctrAccesses s (loadWord dst src off len) = some [⟨false, s.regs.get src + off, 8⟩] := by
  change some [(⟨false, (fromReg src off).addr s (s.rip + BitVec.ofNat 64 len), 8⟩ : DataAccess)] = _
  simp [Ea.addr, Ea.offset, fromReg, BitVec.add_comm]

theorem associated_trace (s : Cpu) (live : s.ms = none) :
    observations associatedArgs s = staticEvents s.rip associatedArgs (associatedAccesses (s.regs.get .r13)) := by
  rw [x86_payload_code.2.1]
  simp (config := {decide := true}) only [associatedAccesses, observations, load_access, load_word_effect,
    add_registers_effect, move_effect, lea_word_effect, live, Regs.get_set_ne]
  rfl

theorem authentication_trace (s : Cpu) (live : s.ms = none) :
    observations authenticationArgs s = staticEvents s.rip authenticationArgs [[], [], [], [], []] := by
  rw [x86_payload_code.2.2]
  simp (config := {decide := true}) only [observations, move_effect, lea_word_effect, live, Regs.get_set_ne]
  rfl

private theorem associated_grants {base : Val} (call : Invocation base) {s : Cpu} (live : s.ms = none)
    (source : s.regs.get .r13 = call.cpu.regs.get .rcx) : DataGrants call.authority associatedArgs s := by
  rw [x86_payload_code.2.1]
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

private theorem ciphertext_grants {base : Val} (call : Invocation base) (s : Cpu) : DataGrants call.authority authenticationArgs s := by
  rw [x86_payload_code.2.2]
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem setup_work {base : Val} {call : Invocation base} {s out : Cpu} {p n : Val} {off : Nat}
    (prior : WorkRegisters call.cpu s) (placed : HashSetup s out p n off) : WorkRegisters call.cpu out := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [placed.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  exacts [prior.key, prior.iv, prior.plaintext, prior.associated, prior.output, prior.count]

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
    (pc : s.rip = wrapperPC base 0x133) (live : s.ms = none)
    (stack : s.regs.get .rsp = wrapperStack call.cpu) (work : WorkRegisters call.cpu s) :
    let out := execute associatedArgs s
    LinkedReplay (family base) call.authority s
      (staticEvents (wrapperPC base 0x133) associatedArgs (associatedAccesses (call.cpu.regs.get .rcx))) out ∧
      HashArguments call out ∧ out.rip = wrapperPC base HashSite.aad.call.offset ∧
      inputRegion out = aadPayload call := by
  let out := execute associatedArgs s
  have placed := place_associated_arguments s live
  have source := aad_encoding_kept call start
  have region : inputRegion out = aadPayload call := by
    rw [inputRegion, count, show out.regs.get .rdx = _ from placed.input, show out.regs.get .rcx = _ from placed.count,
      work.associated, byteView_read64, byteView_read64, source.offset, source.count, aad_count]
    rfl
  have atSite : out.rip = wrapperPC base HashSite.aad.call.offset := by
    rw [show out.rip = _ from placed.pc, pc, wrapper_pc_plus]
    rfl
  have go := wrapper_fragment checked_fragments.2.2.2.2.2.2.1 pc
    ((call.images.kept call.imagesAllowed start) .wrapper) (call.imagesAllowed .wrapper)
    (associated_grants call live work.associated) (placed.live.trans live)
  rw [associated_trace s live, pc, work.associated] at go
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

set_option maxRecDepth 11000 in
theorem place_ciphertext_hash {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s)
    (pc : s.rip = wrapperPC base 0x156) (live : s.ms = none)
    (stack : s.regs.get .rsp = wrapperStack call.cpu) (work : WorkRegisters call.cpu s)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    let out := execute authenticationArgs s
    LinkedReplay (family base) call.authority s (staticEvents (wrapperPC base 0x156) authenticationArgs [[], [], [], [], []]) out ∧
      HashArguments call out ∧ out.rip = wrapperPC base HashSite.ciphertext.call.offset ∧
      inputRegion out = ciphertextPayload call := by
  let out := execute authenticationArgs s
  have placed := place_authentication_arguments s live
  have region : inputRegion out = ciphertextPayload call := by
    rw [inputRegion, count, show out.regs.get .rdx = _ from placed.input, show out.regs.get .rcx = _ from placed.count,
      work.output, work.count, input_count call]
    rfl
  have atSite : out.rip = wrapperPC base HashSite.ciphertext.call.offset := by
    rw [show out.rip = _ from placed.pc, pc, wrapper_pc_plus]
    rfl
  have go := wrapper_fragment checked_fragments.2.2.2.2.2.2.2.1 pc
    ((call.images.kept call.imagesAllowed start) .wrapper) (call.imagesAllowed .wrapper)
    (ciphertext_grants call s) (placed.live.trans live)
  rw [authentication_trace s live, pc] at go
  have area := ciphertext_payload_geometry call room
  have clear (off len : Nat) (fits : off + len ≤ 1536) : (regionSlice (callStack call.cpu) off len).Disjoint (inputRegion out) := by
    rw [region]
    intro p hit
    exact call.stackOutput p ⟨(stack_slot call off len fits).2 p hit.1, area.2 p hit.2⟩
  refine ⟨go, ⟨placed.live.trans live, (placed.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans stack,
    placed.state.trans (congrArg (· + 768#64) stack), placed.key.trans (congrArg (· + 704#64) stack),
    ?_, clear 584 72 (by decide), clear 1432 16 (by decide), setup_work work placed⟩, atSite, region⟩
  rw [region]
  exact ⟨area.1, fun p hit => call.outputAccess.read p (area.2 p hit)⟩

end Crypto.AES128GCMAE.X86_64
