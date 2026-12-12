import Proofs.Ed25519Hash.X86PrefixReplay
import Proofs.Ed25519Hash.X86Frame
import Proofs.Ed25519Expand.X86HashEntryData

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Block.X86_64 (seedDecode blockObservation seedReplay_observed seedReplay_matched SeedCallPlacement)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsText
  fragmentDataGrants_fromObservations observedDataGrants)
open Crypto.HMACSHA256.X86_64 (store64_outside)

def entered (s : Cpu) := run wrapperEnter s
def described (s : Cpu) := run wrapperHeader (entered s)
def copied (s : Cpu) (words : Nat) := copyPrefix (described s) words

def enterEvents (pc sp : Val) : List Event :=
  [(pc, wrapperEnter[0]!, [⟨true, sp - 8#64, 8⟩]),
   (pc + 1#64, wrapperEnter[1]!, [⟨true, sp - 16#64, 8⟩]),
   (pc + 2#64, wrapperEnter[2]!, [])]

def headerEvents (pc sp count : Val) : List Event :=
  [(pc, wrapperHeader[0]!, []), (pc + 3#64, wrapperHeader[1]!, []),
   (pc + 6#64, wrapperHeader[2]!, [⟨false, count, 8⟩]),
   (pc + 9#64, wrapperHeader[3]!, [⟨true, sp + 208#64, 8⟩]),
   (pc + 21#64, wrapperHeader[4]!, [⟨true, sp + 216#64, 8⟩]),
   (pc + 33#64, wrapperHeader[5]!, [⟨true, sp + 224#64, 8⟩]),
   (pc + 41#64, wrapperHeader[6]!, [])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2600000 in
theorem wrapperEnter_events (s : Cpu) (live : s.ms = none) :
    blockObservation wrapperEnter s = enterEvents s.rip (s.regs.get .rsp) := by
  simp (config := {decide := true}) [wrapperEnter, enterEvents, blockObservation, localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step, Cpu.stopped, live, Cpu.push, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.readMem, Cpu.writeMem, Value.writeView, Value.trunc_q,
    BitVec.add_assoc, BitVec.sub_sub, Regs.get_set_ne, Regs.get_set_same]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2600000 in
theorem wrapperHeader_events (s : Cpu) (live : s.ms = none) :
    blockObservation wrapperHeader s = headerEvents s.rip (s.regs.get .rsp) (s.regs.get .rsi) := by
  simp (config := {decide := true}) [wrapperHeader, headerEvents, blockObservation, localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip,
    Cpu.setReg, Cpu.getReg, Cpu.readMem, Cpu.writeMem, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q,
    BitVec.add_assoc, Regs.get_set_ne, Regs.get_set_same]

theorem lengthUnchanged (s : Cpu) (p : Val)
    (away : ∀ j < 8, 8 ≤ (p + BitVec.ofNat 64 j - (s.regs.get .rsp - 8#64)).toNat ∧
      8 ≤ (p + BitVec.ofNat 64 j - (s.regs.get .rsp - 16#64)).toNat) :
    (savedMemory s).readSize .q p = s.mem.readSize .q p := by
  apply Mem.readN_congr
  intro j small
  change j < 8 at small
  rw [savedMemory, store64_outside _ _ _ _ (away j small).2, store64_outside _ _ _ _ (away j small).1]

structure OpeningPlacement (profile : LinkProfile) (base : Val) (authority : Authority) (s : Cpu) (words : Nat) : Prop where
  start : s.rip = base
  live : s.ms = none
  text : loaded (image profile).toList base s
  code : CodeAuthority (image profile).toList base authority
  enter : observedDataGrants authority wrapperEnter s
  header : observedDataGrants authority wrapperHeader (entered s)
  copy : PrefixPlacement (described s) words
  rights : PrefixRights (described s) words authority
  initGrants : observedDataGrants authority initArgs (copied s words)
  initCall : SeedCallPlacement (image profile).toList base authority
    (run initArgs (copied s words)) HashCall.init.offset (HashCall.init.displacement profile)

structure OpeningResult (profile : LinkProfile) (base : Val) (authority : Authority) (s : Cpu) (words : Nat)
    (events : List Event) : Prop where
  trace : Replay profile base authority s events (HashCall.init.entry profile (copied s words))
  work : events.length = 12 + 5 * words
  call : Called profile base .init (copied s words) (HashCall.init.entry profile (copied s words))

private theorem described_at {profile base authority s words}
    (c : OpeningPlacement profile base authority s words) : (described s).rip = base + 52#64 := by
  have a := enter_effect s c.live
  have b := header_effect (entered s) a.1
  change (run wrapperHeader (entered s)).rip = _
  rw [b.1, show (entered s).rip = _ from a.2.1, c.start, BitVec.add_assoc]
  rfl

private theorem openingHead {profile base authority s words} (c : OpeningPlacement profile base authority s words) :
    Replay profile base authority s
      (blockObservation wrapperEnter s ++ blockObservation wrapperHeader (entered s)) (described s) ∧
        loaded (image profile).toList base (described s) := by
  have a := enter_effect s c.live
  have b := header_effect (entered s) a.1
  have entry := fragmentPlacement_fromText (show checkedFragment seedDecode (image profile).toList 0 wrapperEnter = true by
    cases profile <;> decide +kernel) (by simpa using c.start) c.text c.code c.enter a.1
  have text := fragment_keepsText entry c.code c.text
  have header := fragmentPlacement_fromText (show checkedFragment seedDecode (image profile).toList 9 wrapperHeader = true by
    cases profile <;> decide +kernel) (a.2.1.trans (congrArg (· + 9#64) c.start)) text c.code c.header b.2.1
  exact ⟨(Replay.fromLocal (seedReplay_observed entry)).append (Replay.fromLocal (seedReplay_observed header)),
    fragment_keepsText header c.code text⟩

theorem prepareInit {profile base authority s words} (c : OpeningPlacement profile base authority s words)
    (text : loaded (image profile).toList base (copied s words)) :
    Crypto.SHA512Block.X86_64.MachineSeedAccess seedDecode (image profile).toList base authority
      (copied s words) HashCall.init.arguments := by
  have copiedView := prefix_effect (described s) words c.copy words le_rfl
  have pos : (copied s words).rip = base + 71#64 := by
    rw [copied, copiedView.pc, if_neg (Nat.lt_irrefl words), described_at c, BitVec.add_assoc]
    rfl
  exact fragmentPlacement_fromText (HashCall.init.checked profile) pos text c.code c.initGrants
    (HashCall.init.argument_effect _ copiedView.live).2.1

set_option maxRecDepth 12000 in
theorem opening_matched {profile base authA authB s t words}
    (a : OpeningPlacement profile base authA s words) (b : OpeningPlacement profile base authB t words)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (prefixPtr : s.regs.get .rdi = t.regs.get .rdi)
    (lengthPtr : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ events, OpeningResult profile base authA s words events ∧ OpeningResult profile base authB t words events := by
  have x := enter_effect s a.live
  have y := enter_effect t b.live
  have xs := header_effect (entered s) x.1
  have ys := header_effect (entered t) y.1
  have pc := a.start.trans b.start.symm
  have enteredPC : (entered s).rip = (entered t).rip := x.2.1.trans ((congrArg (· + 9#64) pc).trans y.2.1.symm)
  have reg {u : Cpu} (live : u.ms = none) (r : GPR) (ne : r ≠ .rsp) :
      (entered u).regs.get r = u.regs.get r := by
    rw [show (entered u).regs = _ from (enter_effect u live).2.2.1]
    simp [Regs.get_set_ne, Ne.symm ne]
  have enteredSP : (entered s).regs.get .rsp = (entered t).regs.get .rsp := by
    rw [show (entered s).regs = _ from x.2.2.1, show (entered t).regs = _ from y.2.2.1,
      Regs.get_set_same, Regs.get_set_same, sp]
  have enteredLength := (reg a.live .rsi (by decide)).trans (lengthPtr.trans (reg b.live .rsi (by decide)).symm)
  have enteredPrefix := (reg a.live .rdi (by decide)).trans (prefixPtr.trans (reg b.live .rdi (by decide)).symm)
  have first := openingHead a
  have second := openingHead b
  have equalHead : blockObservation wrapperEnter s ++ blockObservation wrapperHeader (entered s) =
      blockObservation wrapperEnter t ++ blockObservation wrapperHeader (entered t) := by
    rw [wrapperEnter_events _ a.live, wrapperEnter_events _ b.live, pc, sp,
      wrapperHeader_events (entered s) x.1, wrapperHeader_events (entered t) y.1, enteredPC, enteredSP, enteredLength]
  have stack := xs.2.2.1.trans (enteredSP.trans ys.2.2.1.symm)
  have source := xs.2.2.2.1.trans (enteredPrefix.trans ys.2.2.2.1.symm)
  obtain ⟨copies, copyA, copyB, textA, textB, copyCount⟩ := copyPrefix_matched words le_rfl a.copy b.copy a.rights b.rights
    a.code b.code first.2 second.2 (described_at a) (described_at b) stack source
  have viewA := prefix_effect (described s) words a.copy words le_rfl
  have viewB := prefix_effect (described t) words b.copy words le_rfl
  have lastPC : (copied s words).rip = (copied t words).rip := by
    change (copyPrefix (described s) words).rip = (copyPrefix (described t) words).rip
    rw [viewA.pc, viewB.pc, described_at a, described_at b]
  obtain ⟨handoff, endA, endB, ca, cb, handoffCount⟩ := HashCall.init.handoff_matched _ _
    (prepareInit a textA) (prepareInit b textB) a.initCall b.initCall
    (viewA.stackReg.trans (stack.trans viewB.stackReg.symm)) lastPC viewA.live viewB.live
  let front := blockObservation wrapperEnter s ++ blockObservation wrapperHeader (entered s)
  have frontCost : front.length = 10 := by
    dsimp only [front]
    rw [wrapperEnter_events _ a.live, wrapperHeader_events (entered s) x.1]
    rfl
  have total : ((front ++ copies) ++ handoff).length = 12 + 5 * words := by
    change handoff.length = 2 at handoffCount
    rw [List.length_append, List.length_append, frontCost, copyCount, handoffCount]
    omega
  exact ⟨(front ++ copies) ++ handoff, ⟨(first.1.append copyA).append endA, total, ca⟩,
    ⟨((equalHead.symm ▸ second.1).append copyB).append endB, total, cb⟩⟩

end Crypto.Ed25519.Hash.X86_64
