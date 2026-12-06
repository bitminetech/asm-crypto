import Proofs.Ed25519PublicKey.X86CallerSHACompressorEntry

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack caller_enter_execution entered_caller_state)
open Crypto.X86_64.FieldReplay (loaded decodeAt)
open Crypto.Keccak256 (DecodedBytes decodedBytes instructionAt)

private abbrev NativeAccess := MachineSeedAccess decodeChunk blockImage

private theorem compressorParcel {off : Nat} {i : Instr} (found : decodeAt decodeChunk blockImage off = some i) :
    Nonempty (DecodedBytes decodeChunk Instr.len blockImage 0 off i) := by
  unfold decodeAt instructionAt at found
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨entry, picked, result⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, i) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj result)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  exact decodedBytes scanned present

theorem compressorFragment {base auth s code} (access : NativeAccess base auth s code) :
    FragmentPlacement base auth s code := by
  induction access with
  | nil => exact .nil _
  | next one rest ih =>
    obtain ⟨parcel⟩ := compressorParcel one.instruction
    have inside : parcel.bytes ∈ blockImage :=
      Eq.mpr (congrArg (List.Mem parcel.bytes) parcel.partition)
        (List.mem_append_right _ List.mem_cons_self)
    exact .next ⟨one.off, one.fits, one.site, one.instruction, one.live, one.code, parcel.bytes,
      inside, parcel.decoded, one.data, one.reads, one.grants⟩ ih

structure SHACompressorOpenMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  origin : s.rip = base
  text : loaded blockImage base s
  code : CodeAuthority blockImage base auth
  live : s.ms = none
  one : s.regs.get .rdx = 1#64
  save : ∀ j < 48, canonical (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j)
  count : ∀ j < 8, canonical (s.regs.get .rsp - 56#64 + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rsp - 56#64 + BitVec.ofNat 64 j)

structure SHACompressorOpen (base : Val) (auth : Authority) (s : Cpu) : Prop where
  save : FragmentPlacement base auth s blockEnterCode
  guard : FragmentPlacement base auth (blockSaved s) blockGateCode
  setup : FragmentPlacement base auth (blockPassed s) blockSetupCode
  text : loaded blockImage base (blockPrepared s)
  ready : BlockEntryView s (blockPrepared s)

private theorem saveOffset (sp : Val) (n : Nat) (within : n ≤ 48) :
    sp - BitVec.ofNat 64 n = sp - 48#64 + BitVec.ofNat 64 (48 - n) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) within]
  calc
    sp - BitVec.ofNat 64 n = sp + (-BitVec.ofNat 64 n) := BitVec.sub_eq_add_neg _ _
    _ = (sp - 48#64 + 48#64) + (-BitVec.ofNat 64 n) := by rw [BitVec.sub_add_cancel]
    _ = (sp - 48#64) + (48#64 - BitVec.ofNat 64 n) := by rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg]

set_option maxRecDepth 8192 in
theorem seedSHACompressorOpen_fromMemory {base auth s} (entry : SHACompressorOpenMemory base auth s) :
    SHACompressorOpen base auth s := by
  let saved := blockSaved s
  let gated := blockPassed s
  have saveView := caller_enter_execution s 648#64 7 entry.live
  have frame := entered_caller_state s 648#64 7
  have saveLive : saved.ms = none := by rw [show saved = _ from saveView, frame.1]; exact entry.live
  have savePC : saved.rip = base + 17#64 := by rw [show saved = _ from saveView, frame.2.1, entry.origin]; rfl
  have saveData := callerEnter_granted 648#64 7 entry.live (fun i fit p ⟨j, small, addr⟩ => by
    change j < 8 at small
    subst p
    change canonical (s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j) = true ∧ _
    rw [saveOffset _ _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.save _ (by omega))
  have first : NativeAccess base auth s blockEnterCode := fragmentPlacement_fromText (off := 0)
    (by decide +kernel) (by simpa using entry.origin) entry.text entry.code saveData saveLive
  have saveText := fragment_keepsText first entry.code entry.text
  have regCount : saved.regs.get .rdx = 1#64 := by
    rw [show saved = _ from saveView, frame.2.2.1, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx)]
    exact entry.one
  have guard := blockGate_effect saved regCount saveLive
  have second : NativeAccess base auth saved blockGateCode := fragmentPlacement_fromText (off := 17)
    (by decide +kernel) savePC saveText entry.code ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ guard.live
  have gateText := fragment_keepsText second entry.code saveText
  have pc : gated.rip = base + 26#64 := by
    rw [show gated.rip = _ from guard.pc, savePC, BitVec.add_assoc]
    rfl
  have slot : gated.regs.get .rsp + 640#64 = s.regs.get .rsp - 56#64 := by
    rw [show gated.regs = _ from guard.regs, show saved = _ from saveView, frame.2.2.1, Regs.get_set_same,
      callerStack, BitVec.sub_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have grants : observedDataGrants auth blockSetupCode gated := by
    refine ⟨⟨[⟨true, gated.regs.get .rsp + 640#64, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
    · simp [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        blockCountSlot, Ea.addr, Ea.offset]
    · intro a aa p byte
      rw [List.mem_singleton] at aa
      subst a
      obtain ⟨j, fit, addr⟩ := byte
      subst p
      change canonical (gated.regs.get .rsp + 640#64 + BitVec.ofNat 64 j) = true ∧ auth.writable _
      rw [slot]
      exact entry.count j fit
  have start := blockPrepared_effect s entry.one entry.live
  have third : NativeAccess base auth gated blockSetupCode :=
    fragmentPlacement_fromText (off := 26) (by decide +kernel) pc gateText entry.code grants start.live
  exact ⟨compressorFragment first, compressorFragment second, compressorFragment third,
    fragment_keepsText third entry.code gateText, start⟩

end Crypto.Ed25519.PublicKey.X86_64
