import Proofs.AES128GCMAE.RISCVHashCompose

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations expandEvents executeExpand expandBudget expandStackRegion expandScheduleRegion)
open Crypto.Reference (gcmRequired)

def expansionFront (s : CPU) := guardEvents s ++ observations expansionArgs (wrapperGuard s)

theorem expansion_frame {base : Addr} (call : Invocation base) {s t : CPU} (placed : PlacedExpansion call s)
    (ready : ExpansionResult call s t) (p : Addr) (outside : ¬(workingRegion call.cpu).Contains p) :
    t.mem.cells p = (wrapperSavedMemory call.cpu).cells p := by
  rw [← placed.memory]
  exact ready.frame p (by rw [expansion_stack_region call placed]; exact outside_work call p outside 0 672 (by decide))
    (by rw [expansion_schedule_region call placed]; exact outside_work call p outside 672 704 (by decide))

structure ExpansionTrace {base : Addr} (call : Invocation base) (expanded : CPU) (events : List (List Access)) : Prop where
  entry : ∃ s, Serial base call.cpu (expansionFront call.cpu) s ∧ PlacedExpansion call s ∧
    ExpansionResult call s expanded ∧ expanded = executeExpand s ∧ events = expansionFront call.cpu ++ expandEvents s ∧ (expandEvents s).length ≤ expandBudget

structure BodyTrace {base : Addr} (call : Invocation base) (out : CPU) (events : List (List Access)) : Prop where
  stages : ∃ (expanded ctr encrypted a c : CPU) (front gcm aad ciphertext sizes : List (List Access)),
    ExpansionTrace call expanded front ∧ EncryptPrefixTrace call expanded gcm ∧
    CiphertextResult call ctr encrypted ∧ a.pc = wrapperPC base 0xf6 ∧ c.pc = wrapperPC base 0x102 ∧
    HashState call a (aadValue call) ∧ HashState call c (ciphertextValue call) ∧
    HashPhase call (aadPayload call) 0xf6 encrypted a (observations associatedArgs encrypted) aad ∧
    HashPhase call (ciphertextPayload call) 0x102 a c (observations authenticationArgs a) ciphertext ∧
    HashPhase call (workSlot call.cpu 784 16) 0x1a0 c out (lengthsEvents c) sizes ∧
    events = (((front ++ gcm) ++ aad) ++ ciphertext) ++ sizes

structure AcceptedBody {base : Addr} (call : Invocation base) (s : CPU) : Prop where
  pc : s.pc = wrapperPC base 0x1a0
  state : HashState call s (authenticationValue call)
  frame : ∀ p, ¬(workingRegion call.cpu).Contains p → ¬(ciphertextPayload call).Contains p →
    s.mem.cells p = (wrapperSavedMemory call.cpu).cells p

set_option maxRecDepth 11500 in
theorem accepted_body {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ events out, NativePath call call.cpu events out ∧ AcceptedBody call out ∧ BodyTrace call out events := by
  obtain ⟨args, placement⟩ := expand_entry call room
  have start : NativePath call call.cpu (expansionFront call.cpu) (runDecoded expansionArgs (wrapperGuard call.cpu)) := by
    simpa only [List.nil_append] using (NativePath.done call.cpu).add_wrapper args
  obtain ⟨expand, expandCount, expandedKeys⟩ := run_expansion call args placement
  have expanded := start.add_cipher expand
  obtain ⟨ctr, encrypted, cipherEvents, cipher, correct, values, cipherInfo, cipherFrame⟩ :=
    encrypt_prefix call expanded expandedKeys room
  have encryptedPath := expanded.append cipher
  obtain ⟨a, aEvents, authA, pcA, stateA, traceA⟩ :=
    authenticate_aad call encryptedPath correct (initial_hash_state call correct values) room
  have afterAAD := encryptedPath.append authA
  obtain ⟨c, cEvents, authC, pcC, stateC, traceC⟩ := authenticate_ciphertext call afterAAD pcA stateA room
  have afterCiphertext := afterAAD.append authC
  obtain ⟨out, lEvents, authL, pcL, result, traceL⟩ := authenticate_lengths call afterCiphertext pcC stateC room
  have native := afterCiphertext.append authL
  refine ⟨_, out, native, ⟨pcL, result, ?_⟩, ⟨_, ctr, encrypted, a, c, _, cipherEvents, aEvents, cEvents, lEvents,
    ⟨_, args, placement, expandedKeys, rfl, rfl, expandCount⟩, cipherInfo, correct, pcA, pcC, stateA, stateC,
    traceA, traceC, traceL, rfl⟩⟩
  intro p outside offCiphertext
  exact (traceL.frame p outside).trans ((traceC.frame p outside).trans ((traceA.frame p outside).trans
    ((cipherFrame p outside offCiphertext).trans (expansion_frame call placement expandedKeys p outside))))

end Crypto.AES128GCMAE.RISCV64
