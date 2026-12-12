import Proofs.Ed25519Hash.X86Calls
import Proofs.Ed25519Hash.X86PrefixCopy

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Block.X86_64 (seedDecode blockObservation seedReplay_observed seedReplay_matched)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsText
  fragmentDataGrants_fromObservations observedDataGrants)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem copyWord_observation (s : Cpu) (live : s.ms = none) :
    blockObservation copyBody s =
      [(s.rip, copyLoad, [⟨false, s.regs.get .rdi + s.regs.get .rcx, 8⟩]),
       (s.rip + 4#64, copyStore, [⟨true, s.regs.get .rsp + s.regs.get .rcx + 232#64, 8⟩]),
       (s.rip + 12#64, copyAdvance, []), (s.rip + 15#64, copyCompare, []), (s.rip + 17#64, copyBranch, [])] := by
  simp (config := {decide := true}) [copyBody, blockObservation, copyLoad, copyStore, copyAdvance, copyCompare,
    copyBranch, localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Cpu.readMem, Cpu.writeMem, Cpu.setFlags, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q,
    BitVec.add_assoc, Scale.toVal, Regs.get_set_ne, Regs.get_set_same]

private theorem copyWord_granted {authority s} (live : s.ms = none)
    (readable : ∀ p, DataByte ⟨false, s.regs.get .rdi + s.regs.get .rcx, 8⟩ p →
      canonical p = true ∧ authority.readable p)
    (writable : ∀ p, DataByte ⟨true, s.regs.get .rsp + s.regs.get .rcx + 232#64, 8⟩ p →
      canonical p = true ∧ authority.writable p) :
    observedDataGrants authority copyBody s := by
  apply fragmentDataGrants_fromObservations
  · intro i present u
    simp only [copyBody, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro e hit a seen p byte
    rw [copyWord_observation s live] at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl
    · obtain rfl := List.mem_singleton.mp seen
      exact readable p byte
    · obtain rfl := List.mem_singleton.mp seen
      exact writable p byte
    all_goals cases seen

structure PrefixRights (s : Cpu) (words : Nat) (authority : Authority) : Prop where
  source : ∀ j < 8 * words, canonical (prefixSource s + BitVec.ofNat 64 j) = true ∧
    authority.readable (prefixSource s + BitVec.ofNat 64 j)
  destination : ∀ j < 8 * words, canonical (prefixDestination s + BitVec.ofNat 64 j) = true ∧
    authority.writable (prefixDestination s + BitVec.ofNat 64 j)

private theorem copyWord_ready {profile base s words authority} (n : Nat) (more : n < words)
    (place : PrefixPlacement s words) (rights : PrefixRights s words authority)
    (text : CodeAuthority (image profile).toList base authority)
    (code : loaded (image profile).toList base (copyPrefix s n)) (pc : s.rip = base + 52#64) :
    Crypto.SHA512Block.X86_64.MachineSeedAccess seedDecode (image profile).toList base authority (copyPrefix s n) copyBody := by
  have prev := prefix_effect s words place n (by omega)
  have next := prefix_effect s words place (n + 1) (by omega)
  refine fragmentPlacement_fromText (show checkedFragment seedDecode (image profile).toList 52 copyBody = true by
    cases profile <;> decide +kernel) (by rw [prev.pc, if_pos more, pc]) code text
    (copyWord_granted prev.live ?_ ?_) next.live
  · rintro p ⟨j, fits, rfl⟩
    change j < 8 at fits
    rw [prev.sourceReg, prev.indexReg, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rights.source _ (by omega)
  · rintro p ⟨j, fits, rfl⟩
    change j < 8 at fits
    rw [prev.stackReg, prev.indexReg]
    have addr : (s.regs.get .rsp + BitVec.ofNat 64 (8 * n) + 232#64) =
        prefixDestination s + BitVec.ofNat 64 (8 * n) := by unfold prefixDestination; ac_rfl
    rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rights.destination _ (by omega)

theorem copyPrefix_matched {profile base s t words authA authB} (n : Nat) (fit : n ≤ words)
    (a : PrefixPlacement s words) (b : PrefixPlacement t words)
    (ra : PrefixRights s words authA) (rb : PrefixRights t words authB)
    (ca : CodeAuthority (image profile).toList base authA) (cb : CodeAuthority (image profile).toList base authB)
    (textA : loaded (image profile).toList base s) (textB : loaded (image profile).toList base t)
    (pcA : s.rip = base + 52#64) (pcB : t.rip = base + 52#64)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (prefixPtr : s.regs.get .rdi = t.regs.get .rdi) :
    ∃ events, Replay profile base authA s events (copyPrefix s n) ∧
      Replay profile base authB t events (copyPrefix t n) ∧
      loaded (image profile).toList base (copyPrefix s n) ∧ loaded (image profile).toList base (copyPrefix t n) ∧
      events.length = 5 * n := by
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, textA, textB, rfl⟩
  | succ n ih =>
    obtain ⟨events, ps, pt, codeA, codeB, count⟩ := ih (by omega)
    have xv := prefix_effect s words a n (by omega)
    have yv := prefix_effect t words b n (by omega)
    have xs := copyWord_ready n (by omega) a ra ca codeA pcA
    have ys := copyWord_ready n (by omega) b rb cb codeB pcB
    have same : blockObservation copyBody (copyPrefix s n) = blockObservation copyBody (copyPrefix t n) := by
      rw [copyWord_observation _ xv.live, copyWord_observation _ yv.live, xv.pc, yv.pc, pcA, pcB,
        xv.sourceReg, yv.sourceReg, prefixPtr, xv.stackReg, yv.stackReg, stack, xv.indexReg, yv.indexReg]
    obtain ⟨chunk, r, z⟩ := seedReplay_matched xs ys same
    refine ⟨events ++ chunk, ps.append (Replay.fromLocal r), pt.append (Replay.fromLocal z),
      fragment_keepsText xs ca codeA, fragment_keepsText ys cb codeB, ?_⟩
    have length := r.event_count
    change chunk.length = 5 at length
    rw [List.length_append, count, length]
    omega

end Crypto.Ed25519.Hash.X86_64
