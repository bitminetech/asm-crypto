import Proofs.Ed25519Verify.X86ScalarGateReplay

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointAdd.X86_64 (memoryWordsAgrees)
open Crypto.Ed25519.PointDecode.X86_64 (inputBytes)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.Ed25519.ScalarReduce (modulusWords)
open Crypto.Ed25519.ScalarReduce.X86_64 (poolRegion)
open Crypto.X25519.Add (fieldRegion Words)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.SHA512Block.X86_64 (blockObservation)
open EthLib.Base.ByteOrder (ofLE)
open Native (Replay)

def signatureR (root : Cpu) := fieldAt root (root.regs.get .rdx)
def signatureS (root : Cpu) := fieldAt root (root.regs.get .rdx + 32#64)

theorem EntryInput.sigHigh {profile base scope root t events} (c : EntryInput profile base scope root)
    (ran : Replay scope root events t) (regs : OuterRegisters root t) :
    fieldAt t (t.regs.get .r12 + 32#64) = signatureS root := by
  have region : fieldRegion (root.regs.get .rdx + 32#64) = regionSlice (signatureRegion root) 32 32 := rfl
  have bound := regionSlice_valid (signatureRegion root) 32 32 c.signatureValid (by change _ ≤ 64; decide)
  rw [regs.signature]
  exact congrArg Words.bytes (memoryWordsAgrees t root _ (region ▸ bound) (fun p h =>
    ran.frame p (c.frameInput.separate p (c.signatureOwned p
      (Crypto.HMACSHA256.regionSlice_inside _ _ _ c.signatureValid (by change _ ≤ 64; decide) p (region ▸ h))))))

theorem EntryInput.sigLow {profile base scope root t events} (c : EntryInput profile base scope root)
    (ran : Replay scope root events t) (regs : OuterRegisters root t) :
    fieldAt t (t.regs.get .r12) = signatureR root := by
  have region : fieldRegion (root.regs.get .rdx) = regionSlice (signatureRegion root) 0 32 := by
    change (⟨root.regs.get .rdx, 32⟩ : Region) = ⟨root.regs.get .rdx + 0#64, 32⟩
    rw [BitVec.add_zero]
  have bound := regionSlice_valid (signatureRegion root) 0 32 c.signatureValid (by change _ ≤ 64; decide)
  rw [regs.signature]
  exact congrArg Words.bytes (memoryWordsAgrees t root _ (region ▸ bound) (fun p h =>
    ran.frame p (c.frameInput.separate p (c.signatureOwned p
      (Crypto.HMACSHA256.regionSlice_inside _ _ _ c.signatureValid (by change _ ≤ 64; decide) p (region ▸ h))))))

theorem EntryInput.orderValue {profile base scope root t events}
    (c : EntryInput profile base scope root) (ran : Replay scope root events t) :
    ofLE (fieldAt t (orderRegion base).base) = ScalarAdd.order := by
  let p := (orderRegion base).base
  have pEq : p = (poolRegion (reduceBase base)).base := by rw [pool_layout]; rfl
  have table r : r < 4 →
      t.mem.readSize .q (p + BitVec.ofNat 64 (8*r)) = BitVec.ofNat 64 modulusWords[r]! := by
    intro fit
    rw [pEq]
    have endFit : 8*r + 8 ≤ (poolRegion (reduceBase base)).bytes := by
      rw [pool_layout]; change 8*r+8 ≤ 136; omega
    have agree := Crypto.Ed25519.Sign.X86_64.readWord_slice
      (before := root) (after := t) c.reduce.tableValid (8*r) endFit
      (fun p h => ran.frame p (c.frameInput.separate p (c.reduce.tableOwned p h)))
    exact agree.trans (c.reduce.tableWords ⟨r, by omega⟩)
  rw [← readWords_value]
  change (readWords t.mem p).value = _
  have k0 := table 0 (by decide)
  have k1 := table 1 (by decide)
  have k2 := table 2 (by decide)
  have k3 := table 3 (by decide)
  change t.mem.readSize .q (p + 0#64) = _ at k0
  rw [BitVec.add_zero] at k0
  unfold readWords
  rw [k0, show t.mem.readSize .q (p + 8#64) = _ from k1,
    show t.mem.readSize .q (p + 16#64) = _ from k2, show t.mem.readSize .q (p + 24#64) = _ from k3]
  decide +kernel

theorem EntryInput.scalarRead {profile base scope root t} (c : EntryInput profile base scope root)
    (regs : OuterRegisters root t) (pc : t.rip = base + 56#64) (live : t.ms = none) :
    GateRead c.localAuthority (step loadOrder t) := by
  rw [order_lea t live]
  constructor
  · intro j fit
    change canonical ((t.regs.set .rcx (t.rip + 0x1a28#64)).get .r12 + 32#64 + BitVec.ofNat 64 j) = true ∧ _
    simp only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ GPR.r12), regs.signature]
    have a := caller_region_contains_offset (signatureRegion root) c.signatureValid (32+j) (by change 32+j < 64; omega)
    change (signatureRegion root).Contains (root.regs.get .rdx + BitVec.ofNat 64 (32+j)) at a
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at a
    have h := c.signatureOwned _ a
    exact ⟨c.frameInput.canonical _ (.inl h), .inl h, c.signatureRead _ a⟩
  · intro j fit
    change canonical ((t.regs.set .rcx (t.rip + 0x1a28#64)).get .rcx + BitVec.ofNat 64 j) = true ∧ _
    rw [Regs.get_set_same, pc, BitVec.add_assoc (base : Val) (56#64) (0x1a28#64)]
    rw [show (56#64 + 0x1a28#64) = 0x1a60#64 by decide +kernel]
    have valid : (poolRegion (reduceBase base)).Valid := c.reduce.tableValid
    have h := caller_region_contains_offset (poolRegion (reduceBase base)) valid j
      (by rw [pool_layout]; change j < 136; omega)
    have address : (poolRegion (reduceBase base)).base = base + 0x1a60#64 := by rw [pool_layout]
    rw [address] at h
    change canonical (base + 0x1a60#64 + BitVec.ofNat 64 j) = true ∧
      c.localAuthority.readable (base + 0x1a60#64 + BitVec.ofNat 64 j)
    have grant := c.reduce.tableOwned _ h
    exact ⟨c.frameInput.canonical _ (.inl grant), .inl grant, c.reduce.tableRead _ h⟩

theorem EntryInput.keyGateRun {profile base scope root t events} (c : EntryInput profile base scope root)
    (ran : Replay scope root events t) (regs : OuterRegisters root t)
    (pc : t.rip = base + 41#64) (live : t.ms = none) :
    Replay scope t (keyTrace base (decide (t.regs.get .rax = 0#64))) (keyGate t) ∧
      OuterRegisters root (keyGate t) ∧ (keyGate t).ms = none ∧
      (keyGate t).rip = (if t.regs.get .rax = 0#64 then base + 56#64 else base + 517#64) ∧
      (keyGate t).regs.get .rax = (if t.regs.get .rax = 0#64 then 0#64 else 5#64) ∧
      (keyGate t).mem = t.mem := by
  have good : canonical (t.rip + 15#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact c.frameInput.canonical _ (c.ownsText 56 (by decide +kernel))
  have bad : canonical (t.rip + 476#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact c.frameInput.canonical _ (c.ownsText 517 (by decide +kernel))
  obtain ⟨location, saved, frame, running⟩ := key_gate t live good bad
  have keep (r : GPR) (ne : GPR.rax ≠ r) : (keyGate t).regs.get r = t.regs.get r := by
    rw [saved]
    split <;> first | rfl | exact Regs.get_set_ne _ _ _ _ ne
  refine ⟨Replay.ofSign (key_replay pc live (c.rootBytes ran) c.textAuthority c.localScoped c.ownsText c.keepsText good bad),
    ⟨(keep .rsp (by decide)).trans regs.stack, (keep .rbx (by decide)).trans regs.key,
      (keep .rbp (by decide)).trans regs.descriptor, (keep .r12 (by decide)).trans regs.signature,
      (keep .r13 (by decide)).trans regs.flag⟩, running, ?_, ?_, frame⟩
  · rw [location, pc]
    by_cases ok : t.regs.get .rax = 0#64 <;> simp only [ok, if_true, if_false, BitVec.add_assoc] <;> rfl
  · rw [saved]
    by_cases ok : t.regs.get .rax = 0#64
    · simp [ok]
    · simp [ok, Regs.get_set_same]

theorem EntryInput.scalarGateRun {profile base scope root t events} (c : EntryInput profile base scope root)
    (ran : Replay scope root events t) (regs : OuterRegisters root t)
    (pc : t.rip = base + 56#64) (live : t.ms = none) :
    Replay scope t (blockObservation scalarGateCode t) (scalarGate t) ∧
      OuterRegisters root (scalarGate t) ∧ (scalarGate t).ms = none ∧
      (scalarGate t).rip = (if ofLE (signatureS root) < ScalarAdd.order then base + 104#64 else base + 504#64) ∧
      (scalarGate t).mem = t.mem := by
  have order : ofLE (fieldAt t (t.rip + 0x1a28#64)) = ScalarAdd.order := by
    rw [pc, BitVec.add_assoc]
    exact c.orderValue ran
  have target : canonical (t.rip + 0x1c0#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact c.frameInput.canonical _ (c.ownsText 504 (by decide +kernel))
  obtain ⟨location, memory, running, saved⟩ := scalar_gate t live order target
  have keep : ∀ i : Fin 6, (scalarGate t).regs.get (savedReg i) = t.regs.get (savedReg i) :=
    fun i => saved _ (by revert i; decide +kernel) (by revert i; decide +kernel)
  refine ⟨Replay.ofSign (scalar_gate_replay pc live (c.rootBytes ran) c.textAuthority c.localScoped c.ownsText
    (c.scalarRead regs pc live) running), regs.preserve (saved .rsp (by decide) (by decide)) keep,
    running, ?_, memory⟩
  rw [location, c.sigHigh ran regs, pc]
  split <;> simp only [BitVec.add_assoc] <;> rfl

#print axioms EntryInput.scalarGateRun

end Crypto.Ed25519.Verify.X86_64
