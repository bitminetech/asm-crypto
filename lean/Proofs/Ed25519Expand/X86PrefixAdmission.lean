import Proofs.Ed25519Expand.X86PrefixControl

namespace Crypto.Ed25519.Expand.X86_64

open X86 Crypto.Baseline Crypto.Ed25519.PublicKey.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (SeedCallPlacement blockObservation)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

structure ExpandEntryMemory (windows : LinkProfile) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  code : CodeAuthority (expandImage windows) base auth
  text : loaded (expandImage windows) base s
  stack : ∀ j < 128, canonical ((s.regs.get .rsp - 128#64) + BitVec.ofNat 64 j) = true ∧
    auth.writable ((s.regs.get .rsp - 128#64) + BitVec.ofNat 64 j)
  seed : ∀ j < 32, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rdi + BitVec.ofNat 64 j)
  sha : canonical (base + hashOffset windows) = true

structure ExpandPrefixPlacement (windows : LinkProfile) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  save : ExpandAccess windows base auth s expandSave
  header : ExpandAccess windows base auth (expandSaved s) expandDescriptorHeader
  payload : ExpandAccess windows base auth (expandHeader s) expandDescriptorPayload
  args : ExpandAccess windows base auth (expandPayload s) expandHashArgs
  call : SeedCallPlacement (expandImage windows) base auth (expandCallSite s) 84 (hashOffset windows - 89#64)

private theorem saveRange (sp : Val) (n : Nat) (small : n ≤ 128) :
    sp - BitVec.ofNat 64 n = (sp - 128#64) + BitVec.ofNat 64 (128 - n) := by
  have delta : BitVec.ofNat 64 128 - BitVec.ofNat 64 n = BitVec.ofNat 64 (128 - n) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) small
  rw [← delta]
  calc
    sp - BitVec.ofNat 64 n = sp + (-BitVec.ofNat 64 n) := BitVec.sub_eq_add_neg _ _
    _ = (sp - 128#64 + 128#64) + (-BitVec.ofNat 64 n) := by rw [BitVec.sub_add_cancel]
    _ = (sp - 128#64) + (128#64 - BitVec.ofNat 64 n) := by rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg]

private theorem stackAccess {windows base auth s} (c : ExpandEntryMemory windows base auth s)
    (off : Nat) (bound : off + 16 ≤ 128) (p : Val)
    (byte : DataByte ⟨true, s.regs.get .rsp - 120#64 + BitVec.ofNat 64 off, 8⟩ p) :
    canonical p = true ∧ auth.writable p := by
  obtain ⟨j, small, rfl⟩ := byte
  change j < 8 at small
  rw [saveRange _ 120 (by decide), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact c.stack _ (by omega)

private theorem seedAccess {windows base auth s} (c : ExpandEntryMemory windows base auth s)
    (off : Nat) (bound : off + 8 ≤ 32) (p : Val)
    (byte : DataByte ⟨false, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩ p) :
    canonical p = true ∧ auth.readable p := by
  obtain ⟨j, small, rfl⟩ := byte
  change j < 8 at small
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.seed _ (by omega)

private theorem headerForms (i : Instr) (present : i ∈ expandDescriptorHeader) (u : Cpu) :
    (localAccesses u i).isSome = true := by
  simp only [expandDescriptorHeader, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl <;> rfl

private theorem payloadForms (i : Instr) (present : i ∈ expandDescriptorPayload) (u : Cpu) :
    (localAccesses u i).isSome = true := by
  have code : expandDescriptorPayload = expandWord 0 ++ expandWord 1 ++ expandWord 2 ++ expandWord 3 := rfl
  rw [code] at present
  simp only [expandWord, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option maxRecDepth 8192 in
private theorem headerGranted {windows base auth s} (c : ExpandEntryMemory windows base auth s)
    (control : ExpandPrefixControl s) :
    observedDataGrants auth expandDescriptorHeader (expandSaved s) := by
  apply fragmentDataGrants_fromObservations headerForms
  intro e hit a seen p byte
  rw [expandHeader_observed _ control.savedLive, control.savedStack, headerEvents] at hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · cases seen
  · rw [List.mem_singleton] at seen
    subst a
    exact stackAccess c 0 (by decide) p (by simpa using byte)
  · rw [List.mem_singleton] at seen
    subst a
    exact stackAccess c 8 (by decide) p byte
  · rw [List.mem_singleton] at seen
    subst a
    exact stackAccess c 16 (by decide) p byte

set_option maxRecDepth 8192 in
private theorem payloadGranted {windows base auth s} (c : ExpandEntryMemory windows base auth s)
    (control : ExpandPrefixControl s) :
    observedDataGrants auth expandDescriptorPayload (expandHeader s) := by
  apply fragmentDataGrants_fromObservations payloadForms
  intro e hit a seen p byte
  rw [expandPayload_observed _ control.headerLive, control.headerStack, control.headerSource, payloadEvents] at hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [List.mem_singleton] at seen <;> subst a
  · exact seedAccess c 0 (by decide) p (by simpa using byte)
  · exact stackAccess c 24 (by decide) p byte
  · exact seedAccess c 8 (by decide) p byte
  · exact stackAccess c 32 (by decide) p byte
  · exact seedAccess c 16 (by decide) p byte
  · exact stackAccess c 40 (by decide) p byte
  · exact seedAccess c 24 (by decide) p byte
  · exact stackAccess c 48 (by decide) p byte

private theorem argsGranted (auth : Authority) (s : Cpu) : observedDataGrants auth expandHashArgs s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem expandPrefix_fromMemory {windows base auth s} (c : ExpandEntryMemory windows base auth s) :
    ExpandPrefixPlacement windows base auth s := by
  have view := expandPrefix_control s c.live
  have saveGrants := callerEnter_granted 72#64 4 c.live (fun i hi p ⟨j, hj, pos⟩ => by
    change j < 8 at hj
    subst p
    rw [saveRange _ _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.stack _ (by omega))
  have decodeSave : checkedFragment expandDecode (expandImage windows) 0 expandSave = true := by
    cases windows <;> decide +kernel
  have save : ExpandAccess windows base auth s expandSave :=
    fragmentPlacement_fromText decodeSave (by simpa using c.pc) c.text c.code saveGrants view.savedLive
  have savedText := fragment_keepsText save c.code c.text
  have header : ExpandAccess windows base auth (expandSaved s) expandDescriptorHeader :=
    fragmentPlacement_fromText
      (show checkedFragment expandDecode (expandImage windows) 14 expandDescriptorHeader = true by cases windows <;> decide +kernel)
      (view.savedPC.trans (congrArg (· + 14#64) c.pc)) savedText c.code (headerGranted c view) view.headerLive
  have headerText := fragment_keepsText header c.code savedText
  have payload : ExpandAccess windows base auth (expandHeader s) expandDescriptorPayload :=
    fragmentPlacement_fromText
      (show checkedFragment expandDecode (expandImage windows) 43 expandDescriptorPayload = true by cases windows <;> decide +kernel)
      (view.headerPC.trans (congrArg (· + 43#64) c.pc)) headerText c.code (payloadGranted c view) view.payloadLive
  have payloadText := fragment_keepsText payload c.code headerText
  have args : ExpandAccess windows base auth (expandPayload s) expandHashArgs :=
    fragmentPlacement_fromText
      (show checkedFragment expandDecode (expandImage windows) 78 expandHashArgs = true by cases windows <;> decide +kernel)
      (view.payloadPC.trans (congrArg (· + 78#64) c.pc)) payloadText c.code (argsGranted auth _) view.readyLive
  have argsText := fragment_keepsText args c.code payloadText
  have site : (expandCallSite s).rip = base + 84#64 := view.readyPC.trans (congrArg (· + 84#64) c.pc)
  refine ⟨save, header, payload, args, ⟨site, argsText, view.readyLive, ⟨?_, ?_⟩, ?_⟩⟩
  · rintro p ⟨j, hj, pos⟩
    change j < 5 at hj
    subst p
    change canonical ((expandCallSite s).rip + BitVec.ofNat 64 j) = true ∧ auth.executable _
    rw [site, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.code.code _ (by
      have len : 89 ≤ Crypto.Keccak256.byteLength (expandImage windows) := by cases windows <;> decide +kernel
      omega)
  · intro a seen p h
    unfold Crypto.SHA512Block.X86_64.seedCallAccess at seen
    rw [List.mem_singleton] at seen
    subst a
    obtain ⟨j, hj, pos⟩ := h
    change j < 8 at hj
    subst p
    change canonical ((expandCallSite s).regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ auth.writable _
    rw [view.readyStack, BitVec.sub_sub, show 120#64 + 8#64 = 128#64 from rfl]
    exact c.stack _ (by omega)
  · have target : base + 84#64 + 5#64 + (hashOffset windows - 89#64) = base + hashOffset windows := by
      calc
        _ = base + (89#64 + (hashOffset windows - 89#64)) := by
          rw [BitVec.add_assoc base, BitVec.add_assoc base]
          rfl
        _ = _ := by rw [BitVec.add_comm 89#64, BitVec.sub_add_cancel]
    rw [site, target]
    exact c.sha

end Crypto.Ed25519.Expand.X86_64
