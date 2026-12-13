import Proofs.Ed25519Verify.X86EarlyExit

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment byteView byteView_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.Ed25519.PointDecode.X86_64 (inputBytes)
open Crypto.SHA512Block.X86_64 (blockObservation)
open EthLib.Base.ByteOrder (ofLE)
open Native (Replay Schedule platformState)

structure SamePublic (a : EntryInput profile base scope root) (b : EntryInput profile base scope other) : Prop where
  stack : root.regs.get .rsp = other.regs.get .rsp
  key : root.regs.get .rdi = other.regs.get .rdi
  signature : root.regs.get .rdx = other.regs.get .rdx
  descriptor : root.regs.get .rsi = other.regs.get .rsi
  output : root.regs.get .rcx = other.regs.get .rcx
  keyBytes : inputBytes root = inputBytes other
  scalarBytes : signatureS root = signatureS other
  messageOffset : a.message.offset = b.message.offset
  messageSize : a.message.bytes.size = b.message.bytes.size

structure PairedSerial (a : EntryInput profile base scope root)
    (b : EntryInput profile base scope other) (bound : Nat) : Prop where
  result : ∃ l r events, Replay scope root events l ∧ Replay scope other events r ∧
    SerialResult root l (expected a) ∧ SerialResult other r (expected b) ∧ events.length ≤ bound

private theorem observation_length (code : List Instr) (s : Cpu) :
    (blockObservation code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [blockObservation, List.length_cons, ih]

theorem invalidKey_pair {profile base scope root other} {a : EntryInput profile base scope root}
    {b : EntryInput profile base scope other} (matching : SamePublic a b)
    (bad : decodeCalls (inputBytes root) = none) :
    PairedSerial a b (26 + Crypto.Ed25519.PointDecode.X86_64.instructionBound) := by
  obtain ⟨l, r, front, left, right, cost, dl, dr⟩ :=
    a.decode_pair_from_root b matching.stack matching.key matching.keyBytes
  have badR : decodeCalls (inputBytes other) = none := matching.keyBytes ▸ bad
  obtain ⟨el, ll, ltrace, lc, lr⟩ := a.invalidKeyFromDecode left dl bad
  obtain ⟨er, rr, rtrace, _, rrResult⟩ := b.invalidKeyFromDecode right dr badR
  have zeroL : l.regs.get .rax ≠ 0#64 := by rw [dl.status, a.rootDecodeBytes, bad]; decide
  have zeroR : r.regs.get .rax ≠ 0#64 := by rw [dr.status, b.rootDecodeBytes, badR]; decide
  obtain ⟨_, lregs, lLive, lPC, _, _⟩ := a.keyGateRun left (a.decodedRegisters dl) dl.pc dl.live
  obtain ⟨_, rregs, rLive, rPC, _, _⟩ := b.keyGateRun right (b.decodedRegisters dr) dr.pc dr.live
  simp only [zeroL, if_false] at lPC
  simp only [zeroR, if_false] at rPC
  have sp := lregs.stack.trans (matching.stack ▸ rregs.stack.symm)
  have trace := restoredTrace (lPC.trans rPC.symm) sp lLive rLive
  have matched : el = er := by rw [ltrace, rtrace, trace]
  refine ⟨⟨_, _, front ++ el, left.append ll, right.append (matched.symm ▸ rr), lr, rrResult, ?_⟩⟩
  rw [List.length_append, lc]
  omega

theorem noncanonical_pair {profile base scope root other} {a : EntryInput profile base scope root}
    {b : EntryInput profile base scope other} (matching : SamePublic a b)
    {point} (good : decodeCalls (inputBytes root) = some point)
    (high : ScalarAdd.order ≤ ofLE (signatureS root)) :
    PairedSerial a b (36 + Crypto.Ed25519.PointDecode.X86_64.instructionBound) := by
  obtain ⟨l, r, front, left, right, cost, dl, dr⟩ :=
    a.decode_pair_from_root b matching.stack matching.key matching.keyBytes
  have goodR : decodeCalls (inputBytes other) = some point := matching.keyBytes ▸ good
  have highR : ScalarAdd.order ≤ ofLE (signatureS other) := matching.scalarBytes ▸ high
  obtain ⟨el, ll, ltrace, lr⟩ := a.noncanonicalFromDecode left dl good high
  obtain ⟨er, rr, rtrace, resultR⟩ := b.noncanonicalFromDecode right dr goodR highR
  have zeroL : l.regs.get .rax = 0#64 := by rw [dl.status, a.rootDecodeBytes, good]; rfl
  have zeroR : r.regs.get .rax = 0#64 := by rw [dr.status, b.rootDecodeBytes, goodR]; rfl
  obtain ⟨keyL, lregs, lLive, lPC, _, _⟩ := a.keyGateRun left (a.decodedRegisters dl) dl.pc dl.live
  obtain ⟨keyR, rregs, rLive, rPC, _, _⟩ := b.keyGateRun right (b.decodedRegisters dr) dr.pc dr.live
  simp only [zeroL, if_true] at lPC
  simp only [zeroR, if_true] at rPC
  have sameScalar := scalar_gate_public lLive rLive (lPC.trans rPC.symm)
    (lregs.signature.trans (matching.signature ▸ rregs.signature.symm))
  obtain ⟨gateL, scRegsL, scLiveL, scPcL, _⟩ := a.scalarGateRun (left.append keyL) lregs lPC lLive
  obtain ⟨gateR, scRegsR, scLiveR, scPcR, _⟩ := b.scalarGateRun (right.append keyR) rregs rPC rLive
  rw [if_neg (Nat.not_lt.mpr high)] at scPcL
  rw [if_neg (Nat.not_lt.mpr highR)] at scPcR
  obtain ⟨_, zRegsL, zPcL, _, zLiveL, _⟩ := a.zeroFlagRun ((left.append keyL).append gateL) scRegsL scPcL scLiveL
  obtain ⟨_, zRegsR, zPcR, _, zLiveR, _⟩ := b.zeroFlagRun ((right.append keyR).append gateR) scRegsR scPcR scLiveR
  have sameReturn := restoredTrace (zPcL.trans zPcR.symm)
    (zRegsL.stack.trans (matching.stack ▸ zRegsR.stack.symm)) zLiveL zLiveR
  have matched : el = er := by rw [ltrace, rtrace, sameScalar, matching.output, sameReturn]
  refine ⟨⟨_, _, front ++ el, left.append ll, right.append (matched.symm ▸ rr), lr, resultR, ?_⟩⟩
  rw [List.length_append, ltrace]
  simp only [List.length_append, observation_length]
  change front.length + (2 + 10 + 2 + 8) ≤ _
  omega

theorem PairedSerial.scheduled {profile base scope root other bound} {a : EntryInput profile base scope root}
    {b : EntryInput profile base scope other} (paired : PairedSerial a b bound) (ea eb : Environment scope) :
    ∃ l r events, Schedule ea 0 root events l ∧ Schedule eb 0 other events r ∧
      Returned root l (expected a).status.toBitVec ∧ Returned other r (expected b).status.toBitVec ∧
      l.mem.readSize .q (root.regs.get .rcx) = flagWord root (expected a) ∧
      r.mem.readSize .q (other.regs.get .rcx) = flagWord other (expected b) ∧
      platformState l = platformState root ∧ platformState r = platformState other ∧
      (∀ p, scope.protected p → ¬(flagRegion root).Contains p → ¬(frame root).Contains p →
        l.mem.read p = root.mem.read p) ∧
      (∀ p, scope.protected p → ¬(flagRegion other).Contains p → ¬(frame other).Contains p →
        r.mem.read p = other.mem.read p) ∧ events.length ≤ bound := by
  obtain ⟨l, r, events, left, right, la, rb, fuel⟩ := paired.result
  obtain ⟨memL, sa, pa⟩ := left.scheduled ea 0 root.mem (fun _ _ => rfl)
  obtain ⟨memR, sb, pb⟩ := right.scheduled eb 0 other.mem (fun _ _ => rfl)
  have flag {root out} (c : EntryInput profile base scope root) (ok : SerialResult root out (expected c))
      (m : Mem) (held : KeepsBorrowed scope out.mem.read m.read) :
      m.readSize .q (root.regs.get .rcx) = flagWord root (expected c) := by
    rw [← ok.flag, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro i
    have w := caller_region_contains_offset (flagRegion root) c.flagValid i.val i.isLt
    have h : out.mem.read (root.regs.get .rcx + BitVec.ofNat 64 i.val) =
        m.read (root.regs.get .rcx + BitVec.ofNat 64 i.val) := (held _ (.inr (c.flagOwned _ w))).symm
    simp only [byteView, Arm64.Memory.ofFn, h]
  exact ⟨_, _, events, sa, sb, ⟨la.returned.live, la.returned.stack, la.returned.pc, la.returned.regs, la.returned.status⟩,
    ⟨rb.returned.live, rb.returned.stack, rb.returned.pc, rb.returned.regs, rb.returned.status⟩, flag a la _ pa, flag b rb _ pb, sa.platform, sb.platform,
    fun p held flag stack => (pa p held).trans (la.frame p flag stack),
    fun p held flag stack => (pb p held).trans (rb.frame p flag stack), fuel⟩

#print axioms invalidKey_pair
#print axioms noncanonical_pair
#print axioms PairedSerial.scheduled

end Crypto.Ed25519.Verify.X86_64
