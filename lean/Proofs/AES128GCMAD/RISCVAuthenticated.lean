import Proofs.AES128GCMAD.RISCVCheckTag

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations expandEvents executeExpand expandBudget)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperSavedMemory wrapperOutputCapacity)
open Crypto.Reference (aes128Expand gcmBlockValue gcmEncryptedPayload gcmTag)

def expansionFront (s : CPU) := guardEvents s ++ observations expansionArgs (afterGuards s)

structure ExpansionTrace {base : Addr} (call : Invocation base) (expanded : CPU) (events : List (List Access)) : Prop where
  entry : ∃ s, Serial base call.cpu (expansionFront call.cpu) s ∧ PlacedExpansion call s ∧
    ExpansionResult call s expanded ∧ expanded = executeExpand s ∧ events = expansionFront call.cpu ++ expandEvents s ∧
    (expandEvents s).length ≤ expandBudget

structure AuthenticationTrace {base : Addr} (call : Invocation base) (out : CPU) (events : List (List Access)) : Prop where
  stages : ∃ (expanded material cursor a c : CPU) (front first aad cipher lengths : List (List Access)),
    ExpansionTrace call expanded front ∧ FirstMaterial call material ∧ FirstMaterialTrace call expanded first ∧
    first.length ≤ 26 + Crypto.AES128CTR.RISCV64.encrypt4Budget ∧ cursor = runDecoded cursorArgs material ∧
    cursor.pc = wrapperPC base 0xd8 ∧ HashState call cursor 0#128 ∧
    a.pc = wrapperPC base 0xee ∧ c.pc = wrapperPC base 0xfa ∧
    HashState call a (associatedValue call) ∧ HashState call c (encryptedValue call) ∧
    HashPhase call (aadPayload call) 0xee cursor a (observations associatedArgs cursor) aad ∧
    HashPhase call (ciphertextPayload call) 0xfa a c (observations authenticationArgs a) cipher ∧
    HashPhase call (workSlot call.cpu 784 16) 0x198 c out (lengthsEvents c) lengths ∧
    events = ((((front ++ first) ++ observations cursorArgs material) ++ aad) ++ cipher) ++ lengths

structure Authenticated {base : Addr} (call : Invocation base) (s : CPU) : Prop where
  pc : s.pc = wrapperPC base 0x198
  state : HashState call s (authenticationValue call)
  frame : ∀ p, ¬(workingRegion call.cpu).Contains p → s.mem.cells p = (wrapperSavedMemory call.cpu).cells p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4600000 in
theorem authenticate_native {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ events out, NativePath call call.cpu events out ∧ Authenticated call out ∧ AuthenticationTrace call out events := by
  obtain ⟨guards, ready⟩ := ready_for_auth call hasTag room
  obtain ⟨arguments, placed⟩ := expand_entry call guards ready
  have start : NativePath call call.cpu (expansionFront call.cpu) (runDecoded expansionArgs (afterGuards call.cpu)) := by
    simpa only [List.nil_append] using (NativePath.done call.cpu).add_wrapper arguments
  obtain ⟨run, expandedCount, expandedKeys⟩ := run_expansion call arguments placed
  have expanded := NativePath.aes run (call.permissions.preserved start.keeps_permission) (start.keeps_cipher call)
    (fun r => start.keeps_placement (call.cipherPlacement r)) (.done _)
  have intoKeys := start.append (by simpa only [List.append_nil] using expanded)
  obtain ⟨material, firstEvents, initialized, keys, firstCount, firstTrace⟩ := first_material call intoKeys placed expandedKeys
  have fromKeys := intoKeys.append initialized
  obtain ⟨capture, cursorPc, payload, stack, work, cursorMem⟩ := capture_cursor call fromKeys keys
  have fromCursor := fromKeys.add_wrapper capture
  have cursorState := first_hash_state call keys stack work payload cursorMem
  obtain ⟨a, aEvents, aadRun, pcA, stateA, traceA⟩ := authenticate_associated call fromCursor cursorPc cursorState
  have afterA := fromCursor.append aadRun
  obtain ⟨c, cEvents, cipherRun, pcC, stateC, traceC⟩ := authenticate_encrypted call afterA pcA stateA
  have afterC := afterA.append cipherRun
  obtain ⟨out, outEvents, lengthsRun, pcOut, stateOut, traceOut⟩ := authenticate_lengths call afterC pcC stateC
  have outPath := afterC.append lengthsRun
  refine ⟨_, out, outPath, ⟨pcOut, stateOut, ?_⟩, ⟨_, material, _, a, c, _, firstEvents, aEvents, cEvents, outEvents,
    ⟨_, arguments, placed, expandedKeys, rfl, rfl, expandedCount⟩, keys, firstTrace, firstCount, rfl,
    cursorPc, cursorState, pcA, pcC, stateA, stateC, traceA, traceC, traceOut, rfl⟩⟩
  intro p outside
  exact (traceOut.frame p outside).trans ((traceC.frame p outside).trans ((traceA.frame p outside).trans
    ((congrArg (·.cells p) cursorMem).trans (keys.frame p outside))))

structure CheckedTrace {base : Addr} (call : Invocation base) (out : CPU) (events : List (List Access)) : Prop where
  parts : ∃ (hashed prepared : CPU) (auth : List (List Access)),
    Authenticated call hashed ∧ AuthenticationTrace call hashed auth ∧ prepared = runDecoded expectedTagOps hashed ∧
    out = runDecoded tagCompareCode prepared ∧ events = (auth ++ observations expectedTagOps hashed) ++ observations tagCompareCode prepared

private theorem single (op : Crypto.AES128CTR.RISCV64.Op) (state : CPU) :
    runDecoded [op] state = op.step state := rfl

attribute [local irreducible] runDecoded

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3800000 in
theorem check_native {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ events out, NativePath call call.cpu events out ∧ TagChecked call out ∧ CheckedTrace call out events ∧
      ∀ p, ¬(workingRegion call.cpu).Contains p → out.mem.cells p = (wrapperSavedMemory call.cpu).cells p := by
  obtain ⟨auth, hashed, path, ready, trace⟩ := authenticate_native call hasTag room
  obtain ⟨setup, setupPc, loaded, expected⟩ := expected_tag_native call path ready.pc ready.state
  have into := path.add_wrapper setup
  obtain ⟨compare, checked⟩ := compare_tag_native call into setupPc hasTag ready.state loaded expected
  refine ⟨_, _, into.add_wrapper compare, checked, ⟨hashed, _, auth, ready, trace, rfl, rfl, rfl⟩, ?_⟩
  intro p outside
  have gate := tag_gate_effect (runDecoded expectedTagOps hashed)
  have outMemory : (runDecoded tagCompareCode (runDecoded expectedTagOps hashed)).mem = hashed.mem := by
    rw [tagCompareCode, Crypto.AES128CTR.RISCV64.run_append, single]
    exact gate.2.2.1.trans loaded.memory
  exact (congrArg (·.cells p) outMemory).trans (ready.frame p outside)

end Crypto.AES128GCMAD.RISCV64
