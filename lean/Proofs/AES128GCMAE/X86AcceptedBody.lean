import Proofs.AES128GCMAE.X86HashCompose
import Proofs.AES128GCMAE.X86EncryptTiming
import Proofs.AES128GCMAE.X86BoundaryTiming

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (expandStackRegion expandStack expandScheduleRegion expandEvents executeExpand expandBudget
  expand_public_trace expandPublicRegisters expand_access_of_regions PublicRegisters encrypt4Budget)
open Crypto.Reference (gcmRequired)
open EthLib.Base.ByteOrder (ofBE_toBE)

def bodyBudget {base : Val} (call : Invocation base) :=
  22 + expandBudget + (21 + encrypt4Budget + 8 + ctrBudget call.plaintext.bytes.size) + hashBudget call

structure BodyTrace {base : Val} (call : Invocation base) (s : Cpu) (events : List Event) : Prop where
  stages : ∃ (expansion : Cpu) (front encrypted authenticated : List Event),
    LinkedReplay (family base) call.authority call.cpu front expansion ∧ PlacedExpansion call expansion ∧
    EncryptPrefixTrace call encrypted ∧ AuthenticationTrace call s authenticated ∧
    events = ((expansionSetupEvents call ++ expandEvents expansion) ++ encrypted) ++ authenticated

theorem BodyTrace.same_observations {base : Val} {a b : Invocation base} {s t : Cpu} {left right : List Event}
    (same : SamePublic a b) (f : BodyTrace a s left) (g : BodyTrace b t right)
    (roomA : gcmRequired a.plaintext ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : gcmRequired b.plaintext ≤ (wrapperOutputCapacity b.cpu).toNat) : left = right := by
  obtain ⟨startA, _, _, _, goA, argsA, encA, hashA, eqA⟩ := f.stages
  obtain ⟨startB, _, _, _, goB, argsB, encB, hashB, eqB⟩ := g.stages
  have encodedA := expansion_key_bytes a goA argsA
  have encodedB := expansion_key_bytes b goB argsB
  have accessA := expand_access_of_regions (aesBase base) startA a.key (expansion_geometry a argsA).2
    argsA.live argsA.pc a.aesSpan (literals_kept a goA) encodedA
  have accessB := expand_access_of_regions (aesBase base) startB b.key (expansion_geometry b argsB).2
    argsB.live argsB.pc b.aesSpan (literals_kept b goB) encodedB
  have publicArgs : PublicRegisters expandPublicRegisters startA startB := by
    refine ⟨argsA.pc.trans argsB.pc.symm, ?_⟩
    intro r hit
    simp only [expandPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · rw [argsA.rsp, argsB.rsp, common_workspace same]
    · rw [argsA.key, argsB.key, same.registers .rdi (by simp)]
    · rw [argsA.schedule, argsB.schedule, common_workspace same]
  have sameExpansion := expand_public_trace (aesBase base) publicArgs argsA.pc argsA.live argsB.live
    a.key b.key accessA.work accessB.work encodedA encodedB
  rw [eqA, eqB, sameExpansion, encA.same_observations same encB roomA roomB, hashA.same_observations same hashB]
  simp only [expansionSetupEvents, entry_same_observations same, common_workspace same]

private theorem expand_regions_at {base : Val} (call : Invocation base) {s : Cpu} (placed : PlacedExpansion call s) :
    expandStackRegion s = regionSlice (callStack call.cpu) 0 664 ∧
    expandScheduleRegion s = regionSlice (callStack call.cpu) 664 704 := by
  constructor
  · rw [expandStackRegion, expandStack, Crypto.Poly1305.X86_64.callerStack, placed.rsp, workspace_address]
    simp [Crypto.HMACSHA256.stackRegion, regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · rw [expandScheduleRegion, placed.schedule, workspace_address]
    rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4200000 in
theorem accepted_body {base : Val} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ s events, LinkedReplay (family base) call.authority call.cpu events s ∧
      HashState call s (authenticationValue call) ∧ s.rip = wrapperPC base 0x1c1 ∧ BodyTrace call s events ∧
      events.length ≤ bodyBudget call ∧
      (∀ p, ¬(workingRegion call.cpu).Contains p → ¬(ciphertextPayload call).Contains p →
        s.mem.read p = (pushedMemory call.cpu 6).read p) := by
  obtain ⟨front, setup, args, sizeSetup, setupTrace, setupMem⟩ := place_expansion call room
  obtain ⟨expand, expandCost, expanded⟩ := expand_key call setup args
  obtain ⟨ctr, sealed, encrypted, stream, cipher, initial, trace, sealCost, sealFrame⟩ :=
    encrypt_prefix call (setup.append expand) expanded room
  have init : HashState call sealed 0 := by
    refine ⟨cipher.rsp, cipher.live, cipher.work, ?_, initial.h, initial.mask, cipher.bytes⟩
    simp only [accumulator, initial.accum, Crypto.Reference.gcmBlockValue, ofBE_toBE, Nat.zero_mod]
    rfl
  obtain ⟨out, checks, authentication, endPC, result, authTrace, authCost, authFrame⟩ :=
    authenticate call ((setup.append expand).append stream) init cipher.returns room
  refine ⟨out, _, ((setup.append expand).append stream).append authentication, result, endPC, ?_, ?_, ?_⟩
  · exact ⟨_, front, encrypted, checks, setup, args, trace, authTrace, by rw [setupTrace]⟩
  · simp only [List.length_append, bodyBudget]
    omega
  · intro p workspace target
    have outside (off size : Nat) (fit : off + size ≤ 1488) := outside_work call p workspace off size fit
    have spot : ¬(lengthRegion call.cpu).Contains p := outside 1448 16 (by decide)
    have hashMemo := authFrame p (outside 1432 16 (by decide)) (outside 584 80 (by decide)) spot
    have encMemo := sealFrame p workspace target
    obtain ⟨st, data⟩ := expand_regions_at call args
    have setupMemo := hash_link_frame call (pushedMemory call.cpu 6) (wrapperPC base 0x4b) p (outside 656 8 (by decide))
    have scheduleMemo := expanded.frame p (fun hit => outside 0 664 (by decide) (st ▸ hit))
      (fun hit => outside 664 704 (by decide) (data ▸ hit))
    exact hashMemo.trans (encMemo.trans (scheduleMemo.trans (by rw [setupMem]; exact setupMemo)))

end Crypto.AES128GCMAE.X86_64
