import Proofs.AES128GCMAD.RISCVHashData
import Proofs.AES128GCMAD.RISCVCiphertextCursor

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperStack full_words_value block_message padded_block)
open Crypto.AES128GCMAE.ARM64 (blockAt)
open Crypto.Reference (gcmBlockValue gcmEncryptedPayload gcmLengths)
open AES128GHASH.RV64 (fullWords message runCall)

def associatedValue {base : Addr} (call : Invocation base) :=
  AES128GHASH.ethUpdate 0 (referenceHashKey call) call.associated.bytes

def encryptedValue {base : Addr} (call : Invocation base) :=
  AES128GHASH.ethUpdate (associatedValue call) (referenceHashKey call) (gcmEncryptedPayload call.sealed.bytes)

def authLengths {base : Addr} (call : Invocation base) :=
  gcmLengths call.associated.bytes.size (call.sealed.bytes.size - 16)

def authenticationValue {base : Addr} (call : Invocation base) :=
  AES128GHASH.mul (encryptedValue call ^^^ gcmBlockValue (authLengths call)) (referenceHashKey call)

def lengthPayload {base : Addr} (call : Invocation base) : ByteArray := ⟨(authLengths call).toArray⟩

private theorem length_update {base : Addr} (call : Invocation base) :
    AES128GHASH.ethUpdate (encryptedValue call) (referenceHashKey call) (lengthPayload call) = authenticationValue call := by
  have size : (lengthPayload call).size = 16 := Vector.size_toArray _
  unfold AES128GHASH.ethUpdate
  rw [size]
  change AES128GHASH.mul (encryptedValue call ^^^ AES128GHASH.ethPaddedBlock (lengthPayload call) 0)
    (referenceHashKey call) = _
  rw [show AES128GHASH.ethPaddedBlock (lengthPayload call) 0 = gcmBlockValue (authLengths call) from padded_block _]
  rfl

structure HashPhase {base : Addr} (call : Invocation base) (src : Region) (resume : Nat) (s out : CPU)
    (setup events : List (List Access)) : Prop where
  child : ∃ entry, PlacedHash call src resume entry ∧ out = runCall entry ∧ events = setup ++ hashEvents entry
  frame : ∀ p, ¬(workingRegion call.cpu).Contains p → out.mem.cells p = s.mem.cells p

theorem HashState.move {base : Addr} {call : Invocation base} {s t : CPU} {value : AES128GHASH.Block}
    (old : HashState call s value) (stack : t.reg 2#5 = wrapperStack call.cpu) (work : WorkRegisters call t)
    (payload : t.reg 23#5 = (ciphertextPayload call).base) (memory : t.mem = s.mem) : HashState call t value := by
  refine ⟨stack, work, payload, ?_, ?_, ?_, ?_⟩
  · rw [memory]; exact old.value
  · rw [memory]; exact old.key
  · rw [memory]; exact old.mask
  · exact old.material.kept (fun p _ => congrArg (·.cells p) memory)

theorem first_hash_state {base : Addr} (call : Invocation base) {s t : CPU} (first : FirstMaterial call s)
    (stack : t.reg 2#5 = wrapperStack call.cpu) (work : WorkRegisters call t)
    (payload : t.reg 23#5 = (ciphertextPayload call).base) (memory : t.mem = s.mem) : HashState call t 0#128 := by
  refine ⟨stack, work, payload, ?_, ?_, ?_, ?_⟩
  · rw [memory, full_words_value,
      show (workSlot call.cpu 768 16).base = wrapperStack call.cpu + 768#64 from rfl, first.accum]
    simp only [gcmBlockValue, EthLib.Base.ByteOrder.ofBE_toBE, Nat.zero_mod]
  · rw [memory, full_words_value,
      show (workSlot call.cpu 704 16).base = wrapperStack call.cpu + 704#64 from rfl, first.h]
    rfl
  · rw [memory]; exact first.mask
  · exact (PayloadMaterial.mk first.counter first.keys).kept (fun p _ => congrArg (·.cells p) memory)

private theorem hash_work_frame {base : Addr} {call : Invocation base} {s out : CPU} {src : Region} {resume : Nat}
    (done : HashResult call src resume s out) (p : Addr) (outside : ¬(workingRegion call.cpu).Contains p) :
    out.mem.cells p = s.mem.cells p :=
  done.frame p (outside_work call p outside 640 32 (by decide)) (outside_work_slot call p outside 768 16 (by decide))

attribute [local irreducible] runDecoded runCall

set_option maxRecDepth 11000 in
theorem authenticate_associated {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (pc : s.pc = wrapperPC base 0xd8) (state : HashState call s 0#128) :
    ∃ out events, NativePath call s events out ∧ out.pc = wrapperPC base 0xee ∧ HashState call out (associatedValue call) ∧
      HashPhase call (aadPayload call) 0xee s out (observations associatedArgs s) events := by
  let entry := runDecoded associatedArgs s
  obtain ⟨args, ready⟩ := associated_entry call path pc state.stack state.work state.payload
  have fromRoot := path.add_wrapper args
  obtain ⟨replay, result⟩ := hash_run call fromRoot ready (associated_source call) (by decide)
  have memory : entry.mem = s.mem := (associated_args_effect s).mem
  have prepared := state.move ready.stack ready.work ready.payload memory
  have localRun : NativePath call s (observations associatedArgs s) entry := by
    have checked := NativePath.wrapper args (call.permissions.preserved path.keeps_permission) (.done entry)
    simpa only [List.append_nil] using checked
  refine ⟨runCall entry, _, localRun.append replay, result.returns,
    prepared.updated result (associated_message call fromRoot), ⟨⟨entry, ready, rfl, rfl⟩, ?_⟩⟩
  intro p outside
  exact (hash_work_frame result p outside).trans (congrArg (·.cells p) memory)

set_option maxRecDepth 11000 in
theorem authenticate_encrypted {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (pc : s.pc = wrapperPC base 0xee) (state : HashState call s (associatedValue call)) :
    ∃ out events, NativePath call s events out ∧ out.pc = wrapperPC base 0xfa ∧ HashState call out (encryptedValue call) ∧
      HashPhase call (ciphertextPayload call) 0xfa s out (observations authenticationArgs s) events := by
  let entry := runDecoded authenticationArgs s
  obtain ⟨args, ready⟩ := authentication_entry call path pc state.stack state.work state.payload
  have fromRoot := path.add_wrapper args
  obtain ⟨replay, result⟩ := hash_run call fromRoot ready (ciphertext_source call) (by decide)
  have memory : entry.mem = s.mem := (authentication_args_effect s).mem
  have prepared := state.move ready.stack ready.work ready.payload memory
  have localRun : NativePath call s (observations authenticationArgs s) entry := by
    have checked := NativePath.wrapper args (call.permissions.preserved path.keeps_permission) (.done entry)
    simpa only [List.append_nil] using checked
  refine ⟨runCall entry, _, localRun.append replay, result.returns,
    prepared.updated result (ciphertext_message call fromRoot), ⟨⟨entry, ready, rfl, rfl⟩, ?_⟩⟩
  intro p outside
  exact (hash_work_frame result p outside).trans (congrArg (·.cells p) memory)

private theorem length_slot_kept {base : Addr} (call : Invocation base) {s : CPU} (sp : s.reg 2#5 = wrapperStack call.cpu)
    (off len : Nat) (fit : off + len ≤ 928) (apart : off + len ≤ 784 ∨ 800 ≤ off) (p : Addr)
    (inside : (workSlot call.cpu off len).Contains p) : (lengthBody s).mem.cells p = s.mem.cells p := by
  apply length_body_frame call sp
  intro inLength
  exact apart.elim
    (fun left => workspace_disjoint call off len 784 16 left (by decide) p ⟨inside, inLength⟩)
    (fun right => workspace_disjoint call 784 16 off len right fit p ⟨inLength, inside⟩)

private theorem length_hash_state {base : Addr} (call : Invocation base) {s : CPU} (state : HashState call s (encryptedValue call))
    (placed : PlacedHash call (workSlot call.cpu 784 16) 0x198 (runDecoded lengthArgs (lengthBody s))) :
    HashState call (runDecoded lengthArgs (lengthBody s)) (encryptedValue call) := by
  have memory := (length_args_effect (lengthBody s)).mem
  have keepsBlock (off : Nat) (fits : off + 16 ≤ 784) :
      blockAt (lengthBody s).mem (wrapperStack call.cpu + BitVec.ofNat 64 off) =
        blockAt s.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) :=
    block_cells (out := lengthBody s) call off (by omega) (length_slot_kept call state.stack off 16 (by omega) (.inl fits))
  refine ⟨placed.stack, placed.work, placed.payload, ?_, ?_, ?_, ?_⟩
  · rw [memory, full_words_value, show (workSlot call.cpu 768 16).base = wrapperStack call.cpu + 768#64 from rfl,
      keepsBlock 768 (by decide)]
    exact (full_words_value _ _).symm.trans state.value
  · rw [memory, full_words_value, show (workSlot call.cpu 704 16).base = wrapperStack call.cpu + 704#64 from rfl,
      keepsBlock 704 (by decide)]
    exact (full_words_value _ _).symm.trans state.key
  · rw [memory, keepsBlock 720 (by decide)]
    exact state.mask
  · apply state.material.kept
    intro p hit
    rw [memory]
    exact hit.elim
      (length_slot_kept call state.stack 0 704 (by decide) (.inl (by decide)) p)
      (length_slot_kept call state.stack 800 16 (by decide) (.inr (by decide)) p)

set_option maxRecDepth 11000 in
theorem authenticate_lengths {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (pc : s.pc = wrapperPC base 0xfa) (state : HashState call s (encryptedValue call)) :
    ∃ out events, NativePath call s events out ∧ out.pc = wrapperPC base 0x198 ∧ HashState call out (authenticationValue call) ∧
      HashPhase call (workSlot call.cpu 784 16) 0x198 s out (lengthsEvents s) events := by
  let entry := runDecoded lengthArgs (lengthBody s)
  obtain ⟨args, ready⟩ := lengths_entry call path pc state.stack state.work state.payload
  have fromRoot := path.add_wrapper args
  obtain ⟨replay, result⟩ := hash_run call fromRoot ready (lengths_source call) (by decide)
  have memory : entry.mem = (lengthBody s).mem := (length_args_effect (lengthBody s)).mem
  have prepared := length_hash_state call state ready
  have msg : message entry.mem (workSlot call.cpu 784 16).base (workSlot call.cpu 784 16).bytes = lengthPayload call := by
    rw [memory]
    change message (lengthBody s).mem (wrapperStack call.cpu + 784#64) 16 = _
    rw [block_message, length_words call path state.stack state.work]
    rfl
  have final := prepared.updated result msg
  rw [length_update] at final
  have localRun : NativePath call s (lengthsEvents s) entry := by
    have checked := NativePath.wrapper args (call.permissions.preserved path.keeps_permission) (.done entry)
    simpa only [List.append_nil] using checked
  refine ⟨runCall entry, _, localRun.append replay, result.returns, final, ⟨⟨entry, ready, rfl, rfl⟩, ?_⟩⟩
  intro p outside
  exact (hash_work_frame result p outside).trans ((congrArg (·.cells p) memory).trans
    (length_body_frame call state.stack p (outside_work_slot call p outside 784 16 (by decide))))

end Crypto.AES128GCMAD.RISCV64
