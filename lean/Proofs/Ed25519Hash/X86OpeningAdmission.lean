import Proofs.Ed25519Hash.X86Opening

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (seedDecode SeedCallPlacement seedCallAccess blockObservation)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment observedDataGrants fragmentDataGrants_fromObservations
  fragment_keepsText fragmentPlacement_fromText)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

def openingFrame (s : Cpu) := stackRegion (s.regs.get .rsp) 1104
def prefixRegion (s : Cpu) (words : Nat) : Region := ⟨s.regs.get .rdi, 8 * words⟩
def countRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 8⟩

structure OpeningMemory (profile : LinkProfile) (base : Val) (rights : Authority) (s : Cpu) (words : Nat) : Prop where
  wordsFit : words = 4 ∨ words = 8
  stackSpace : 1104 ≤ (s.regs.get .rsp).toNat
  start : s.rip = base
  live : s.ms = none
  text : loaded (image profile).toList base s
  code : CodeAuthority (image profile).toList base rights
  stackWrite : ∀ p, (openingFrame s).Contains p → canonical p = true ∧ rights.writable p
  prefixRead : ∀ p, (prefixRegion s words).Contains p → canonical p = true ∧ rights.readable p
  countRead : ∀ p, (countRegion s).Contains p → canonical p = true ∧ rights.readable p
  prefixValid : (prefixRegion s words).Valid
  countValid : (countRegion s).Valid
  prefixFrame : (openingFrame s).Disjoint (prefixRegion s words)
  countFrame : (openingFrame s).Disjoint (countRegion s)
  count : s.mem.readSize .q (s.regs.get .rsi) = BitVec.ofNat 64 (8 * words)
  child : canonical (base + shaBaseOffset profile + 80#64) = true

structure HeaderView (s out : Cpu) (words : Nat) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp - 328#64
  prefixPtr : out.regs.get .rdi = s.regs.get .rdi
  zero : out.regs.get .rcx = 0#64
  digest : out.regs.get .rbx = s.regs.get .rcx
  message : out.regs.get .rbp = s.regs.get .rdx
  count : out.regs.get .rdx = BitVec.ofNat 64 (8 * words)
  pc : out.rip = s.rip + 52#64
  live : out.ms = none

private theorem stackWrites {profile base rights s words} (c : OpeningMemory profile base rights s words)
    {addr : Val} {off : Nat} (pos : addr = (openingFrame s).base + BitVec.ofNat 64 off)
    (fits : off + 8 ≤ 1104) :
    ∀ p, DataByte ⟨true, addr, 8⟩ p → canonical p = true ∧ rights.writable p := by
  rintro p ⟨j, bound, rfl⟩
  change j < 8 at bound
  rw [pos, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.stackWrite _ (caller_region_contains_offset _ (stackRegion_valid _ _ c.stackSpace) _
    (by change off + j < 1104; omega))

private theorem entryGrants {profile base rights s words} (c : OpeningMemory profile base rights s words) :
    observedDataGrants rights wrapperEnter s := by
  apply fragmentDataGrants_fromObservations
  · intro i hit u
    simp only [wrapperEnter, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl <;> rfl
  · intro e hit a seen p byte
    rw [wrapperEnter_events s c.live, enterEvents] at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · obtain rfl := List.mem_singleton.mp seen
      exact stackWrites c (off := 1096) (by unfold openingFrame stackRegion; bv_omega) (by decide) p byte
    · obtain rfl := List.mem_singleton.mp seen
      exact stackWrites c (off := 1088) (by unfold openingFrame stackRegion; bv_omega) (by decide) p byte
    · cases seen

private theorem headerGrants {profile base rights s words} (c : OpeningMemory profile base rights s words) :
    observedDataGrants rights wrapperHeader (entered s) := by
  have a := enter_effect s c.live
  have regs : (entered s).regs = s.regs.set .rsp (s.regs.get .rsp - 328#64) := a.2.2.1
  have stack : (entered s).regs.get .rsp = s.regs.get .rsp - 328#64 := by rw [regs, Regs.get_set_same]
  have src : (entered s).regs.get .rsi = s.regs.get .rsi := by rw [regs]; rfl
  apply fragmentDataGrants_fromObservations
  · intro i hit u
    simp only [wrapperHeader, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro e hit access seen p byte
    rw [wrapperHeader_events (entered s) (show (entered s).ms = none from a.1), stack, src, headerEvents] at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases seen
    · cases seen
    · obtain rfl := List.mem_singleton.mp seen
      obtain ⟨j, hj, rfl⟩ := byte
      exact c.countRead _ (caller_region_contains_offset _ c.countValid j hj)
    · obtain rfl := List.mem_singleton.mp seen
      exact stackWrites c (off := 984) (by unfold openingFrame stackRegion; bv_omega) (by decide) p byte
    · obtain rfl := List.mem_singleton.mp seen
      exact stackWrites c (off := 992) (by unfold openingFrame stackRegion; bv_omega) (by decide) p byte
    · obtain rfl := List.mem_singleton.mp seen
      exact stackWrites c (off := 1000) (by unfold openingFrame stackRegion; bv_omega) (by decide) p byte
    · cases seen

theorem savedLength {profile base rights s words} (c : OpeningMemory profile base rights s words) :
    (entered s).mem.readSize .q (s.regs.get .rsi) = s.mem.readSize .q (s.regs.get .rsi) := by
  have a := enter_effect s c.live
  rw [show (entered s).mem = _ from a.2.2.2]
  apply lengthUnchanged
  intro j hj
  let p := s.regs.get .rsi + BitVec.ofNat 64 j
  have keep : ¬ (openingFrame s).Contains p := fun stack =>
    c.countFrame p ⟨stack, caller_region_contains_offset _ c.countValid j hj⟩
  have valid := stackRegion_valid _ _ c.stackSpace
  have away (off : Nat) (limit : off + 8 ≤ 1104) :
      8 ≤ (p - (regionSlice (openingFrame s) off 8).base).toNat := by
    apply caller_outside_delta _ (regionSlice_valid _ _ _ valid limit)
    exact fun h => keep (regionSlice_inside _ _ _ valid limit _ h)
  have one : (regionSlice (openingFrame s) 1096 8).base = s.regs.get .rsp - 8#64 := by
    unfold regionSlice openingFrame stackRegion
    change s.regs.get .rsp - 1104#64 + 1096#64 = _
    bv_omega
  have two : (regionSlice (openingFrame s) 1088 8).base = s.regs.get .rsp - 16#64 := by
    unfold regionSlice openingFrame stackRegion
    change s.regs.get .rsp - 1104#64 + 1088#64 = _
    bv_omega
  exact ⟨one ▸ away 1096 (by decide), two ▸ away 1088 (by decide)⟩

theorem headerView {profile base rights s words} (c : OpeningMemory profile base rights s words) :
    HeaderView s (described s) words := by
  have ent := enter_effect s c.live
  have head := header_effect (entered s) (show (entered s).ms = none from ent.1)
  have regs : (entered s).regs = s.regs.set .rsp (s.regs.get .rsp - 328#64) := ent.2.2.1
  refine ⟨head.2.2.1.trans (by rw [regs, Regs.get_set_same]),
    head.2.2.2.1.trans (by rw [regs]; rfl), head.2.2.2.2.1, head.2.2.2.2.2.1.trans (by rw [regs]; rfl),
    head.2.2.2.2.2.2.1.trans (by rw [regs]; rfl), ?_, ?_, head.2.1⟩
  · rw [show (described s).regs.get .rdx = _ from head.2.2.2.2.2.2.2.1]
    have len : (entered s).regs.get .rsi = s.regs.get .rsi := by rw [regs]; rfl
    rw [len, savedLength c, c.count]
  · rw [show (described s).rip = _ from head.1, show (entered s).rip = _ from ent.2.1, BitVec.add_assoc]
    rfl


private theorem prefixPlace {profile base rights s words} (c : OpeningMemory profile base rights s words) :
    PrefixPlacement (described s) words ∧ PrefixRights (described s) words rights := by
  have view := headerView c
  have pc : (described s).rip = base + 52#64 := view.pc.trans (congrArg (· + 52#64) c.start)
  have canonicalPC : canonical (described s).rip = true := by
    rw [pc]
    exact (c.code.code 52 (by cases profile <;> decide +kernel)).1
  have source : prefixSource (described s) = (prefixRegion s words).base := view.prefixPtr
  have destination : prefixDestination (described s) = (regionSlice (openingFrame s) 1008 (8 * words)).base := by
    unfold prefixDestination regionSlice openingFrame stackRegion
    rw [view.stack]
    change s.regs.get .rsp - 328#64 + 232#64 = s.regs.get .rsp - 1104#64 + 1008#64
    bv_omega
  have size : 1008 + 8 * words ≤ 1104 := by rcases c.wordsFit with rfl | rfl <;> decide
  have valid := stackRegion_valid _ _ c.stackSpace
  have slice := regionSlice_valid _ _ _ valid size
  refine ⟨⟨c.wordsFit, view.live, canonicalPC, view.zero, view.count, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change (⟨prefixSource (described s), 8 * words⟩ : Region).Valid
    rw [source]
    exact c.prefixValid
  · change (⟨prefixDestination (described s), 8 * words⟩ : Region).Valid
    rw [destination]
    exact slice
  · intro p hit
    apply c.prefixFrame p
    refine ⟨regionSlice_inside _ _ _ valid size p ?_, ?_⟩
    · have inside := hit.1
      change (⟨prefixDestination (described s), 8 * words⟩ : Region).Contains p at inside
      rw [destination] at inside
      exact inside
    · have inside := hit.2
      change (⟨prefixSource (described s), 8 * words⟩ : Region).Contains p at inside
      rw [source] at inside
      exact inside
  · intro j inside
    rw [source]
    exact c.prefixRead _ (caller_region_contains_offset _ c.prefixValid j inside)
  · intro j inside
    rw [destination]
    apply c.stackWrite
    exact regionSlice_inside _ _ _ valid size _ (caller_region_contains_offset _ slice _ inside)

theorem HashCall.place {profile base rights s} (site : HashCall)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (live : s.ms = none) (text : loaded (image profile).toList base s)
    (code : CodeAuthority (image profile).toList base rights)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ rights.writable p)
    (target : canonical (base + shaBaseOffset profile + site.childOffset) = true) :
    SeedCallPlacement (image profile).toList base rights s site.offset (site.displacement profile) := by
  refine ⟨pc, text, live, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨j, inside, rfl⟩
    change j < 5 at inside
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply code.code
    have fit : site.offset + 5 ≤ Crypto.Keccak256.byteLength (image profile).toList := by
      cases site <;> cases profile <;> decide +kernel
    omega
  · intro access seen p member
    unfold seedCallAccess at seen
    obtain rfl := List.mem_singleton.mp seen
    exact slot p member
  · rw [pc]
    have branch : base + BitVec.ofNat 64 site.offset + 5#64 + site.displacement profile =
        base + shaBaseOffset profile + site.childOffset := by
      cases site <;> simp only [HashCall.offset, HashCall.displacement, HashCall.childOffset] <;> bv_omega
    rwa [branch]

set_option maxRecDepth 12000 in
theorem OpeningMemory.placement {profile base rights s words} (c : OpeningMemory profile base rights s words) :
    OpeningPlacement profile base rights s words := by
  have view := headerView c
  obtain ⟨copy, authority⟩ := prefixPlace c
  have save := entryGrants c
  have head := headerGrants c
  have ent := enter_effect s c.live
  have enter := fragmentPlacement_fromText (show checkedFragment seedDecode (image profile).toList 0 wrapperEnter = true by
    cases profile <;> decide +kernel) (by simpa using c.start) c.text c.code save ent.1
  have text := fragment_keepsText enter c.code c.text
  have describe := fragmentPlacement_fromText (show checkedFragment seedDecode (image profile).toList 9 wrapperHeader = true by
    cases profile <;> decide +kernel) (ent.2.1.trans (congrArg (· + 9#64) c.start)) text c.code head view.live
  have headerText := fragment_keepsText describe c.code text
  have pc : (described s).rip = base + 52#64 := view.pc.trans (congrArg (· + 52#64) c.start)
  obtain ⟨_, _, _, copyText, _, _⟩ := copyPrefix_matched words le_rfl copy copy authority authority
    c.code c.code headerText headerText pc pc rfl rfl
  have v := prefix_effect (described s) words copy words le_rfl
  have start : (copied s words).rip = base + 71#64 := by rw [copied, v.pc, if_neg (Nat.lt_irrefl _), pc, BitVec.add_assoc]; rfl
  have shape := HashCall.init.argument_effect (copied s words) v.live
  have grants : observedDataGrants rights initArgs (copied s words) := by exact ⟨⟨[], rfl, by simp⟩, trivial⟩
  have setup := fragmentPlacement_fromText (HashCall.init.checked profile) start copyText c.code grants shape.2.1
  have callText := fragment_keepsText setup c.code copyText
  refine ⟨c.start, c.live, c.text, c.code, save, head, copy, authority, grants,
    HashCall.init.place ?_ shape.2.1 callText c.code ?_ c.child⟩
  · rw [show (run initArgs (copied s words)).rip = _ from shape.1, start, BitVec.add_assoc]
    rfl
  · apply stackWrites c (off := 768) _ (by decide)
    rw [show (run initArgs (copied s words)).regs.get .rsp = _ from shape.2.2.2.1,
      show (copied s words).regs.get .rsp = _ from v.stackReg, view.stack]
    unfold openingFrame stackRegion
    change s.regs.get .rsp - 328#64 - 8#64 = s.regs.get .rsp - 1104#64 + 768#64
    bv_omega

end Crypto.Ed25519.Hash.X86_64
