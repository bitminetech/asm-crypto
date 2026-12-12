import Proofs.Ed25519PointDecode.X86BodyGrants
import Proofs.Ed25519PointDecode.X86RangeFromEntry
import Proofs.Poly1305.X86MacStart

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants data_grants_append push_grants)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess blockObservation)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment observedDataGrants fragmentPlacement_fromText)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside)
open Crypto.Ed25519.Freeze.X86_64 (copy shr63 btr63)

theorem Caller.wrapperCode {base : Val} (c : Caller base) : CodeAuthority instructions base c.clipped := by
  simpa [Routine.image, Routine.address, Routine.offset] using c.text .decode

theorem Caller.wrapperLoaded {base : Val} (c : Caller base) : loaded instructions base c.cpu := by
  simpa [Routine.image, Routine.address, Routine.offset] using c.image .decode

theorem frameBase_isFrame (s : Cpu) : frameBase s = (frameArea s).base := by
  unfold frameBase frameArea Crypto.Poly1305.X86_64.callerStack
  simp only [BitVec.sub_sub, BitVec.reduceAdd]

theorem frameArea_slice (s : Cpu) : frameArea s = slice (storage s) 240 408 := by
  change (⟨(frameArea s).base, 408⟩ : Region) = ⟨(storage s).base + 240#64, 408⟩
  exact congrArg (fun p : Val => (⟨p, 408⟩ : Region)) ((frameBase_isFrame s).symm.trans (frameBase_eq s))

theorem Caller.frameValid {base : Val} (c : Caller base) : (frameArea c.cpu).Valid := by
  rw [frameArea_slice]
  exact slice_valid c.storageValid (by decide : 240 + 408 ≤ 648) (by decide)

theorem Caller.frameInput {base : Val} (c : Caller base) : (frameArea c.cpu).Disjoint (inputArea c.cpu) := by
  rw [frameArea_slice]
  exact fun p h => c.stackSeparate p
    (slice_inside c.storageValid (by decide : 240 + 408 ≤ 648) (by decide) p h.1) (.inr (.inl h.2))

set_option maxRecDepth 16000 in
private theorem entryFragments :
    checkedFragment decode instructions 0 saveFrame = true ∧
    checkedFragment decode instructions 17 readInput = true ∧
    checkedFragment decode instructions 35 [copy .rbp .r11, shr63 .rbp] = true ∧
    decodeAt decode instructions 42 = some (btr63 .r11) ∧
    checkedFragment decode instructions 47 writeOrdinate = true ∧
    checkedFragment decode instructions 66 rangeWords = true ∧
    checkedFragment decode instructions 77 rangeTop = true ∧
    checkedFragment decode instructions 86 rangeLow = true := by decide +kernel

theorem keepText {base : Val} {c : Caller base} {s out : Cpu} {events : List Event}
    (start : ∀ r : Routine, loaded r.image (r.address base) s)
    (ran : NativePath base c.clipped s events out) :
    ∀ r : Routine, loaded r.image (r.address base) out :=
  fun r => ran.keepsImage r (start r)

theorem entryReplay {base : Val} {c : Caller base} {s : Cpu} {i : Nat} {ops : List Instr}
    (checked : checkedFragment decode instructions i ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 i)
    (text : ∀ r : Routine, loaded r.image (r.address base) s)
    (data : observedDataGrants c.clipped ops s) (live : (run ops s).ms = none) :
    ∃ events, NativePath base c.clipped s events (run ops s) ∧ events.length = ops.length ∧
      events = blockObservation ops s := by
  have code : loaded instructions base s := by simpa [Routine.image, Routine.address, Routine.offset] using text .decode
  obtain ⟨events, path, count, observed⟩ := NativePath.ofSeedAccess
    (fragmentPlacement_fromText checked pc code c.wrapperCode data live)
  exact ⟨events, path, count, observed⟩

private theorem saveGrants {base : Val} (c : Caller base) :
    observedDataGrants c.clipped saveFrame c.cpu := by
  change DataGrants c.clipped saveFrame c.cpu
  unfold saveFrame Crypto.Poly1305.X86_64.callerEnter
  rw [data_grants_append]
  refine ⟨push_grants _ _ _ c.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  intro i fit j byte _
  change i < 48 at fit
  have addr : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      (storage c.cpu).base + BitVec.ofNat 64 (640 - i + j) := by
    unfold storage
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [addr]
  exact c.stackWritable (c.storageByte (by omega))

theorem saveReplay {base : Val} (c : Caller base) :
    ∃ events, NativePath base c.clipped c.cpu events (savedFrame c.cpu) ∧ events.length = saveFrame.length ∧
      events = blockObservation saveFrame c.cpu := by
  exact entryReplay entryFragments.1 (by simpa using c.entry) c.image (saveGrants c) (savedFrame_shape c.cpu c.live).2.1

private abbrev Allowed (a : Authority) (d : DataAccess) :=
  ∀ p, DataByte d p → canonical p = true ∧ (if d.write then a.writable p else a.readable p)

private theorem inputWord {base : Val} (c : Caller base) (s : Cpu)
    (ptr : s.regs.get .rdi = c.cpu.regs.get .rdi) (off : Nat) (fit : off + 8 ≤ 32) :
    Allowed c.clipped ⟨false, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩ := by
  rintro p ⟨j, small, rfl⟩
  change j < 8 at small
  let p := s.regs.get .rdi + BitVec.ofNat 64 off + BitVec.ofNat 64 j
  change canonical p = true ∧ c.clipped.readable p
  dsimp [p]
  rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hit := caller_region_contains_offset _ c.inputValid (off + j) (by change off + j < 32; omega)
  have shared : (Borrowed base c.cpu).protected _ := .inl (.inr (.inl hit))
  exact ⟨c.address _ shared, c.inputRead _ hit, shared⟩

private theorem localWord {base : Val} (c : Caller base) (s : Cpu)
    (sp : s.regs.get .rsp = frameBase c.cpu) (off : Nat) (fit : off + 8 ≤ 352) :
    Allowed c.clipped ⟨true, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩ := by
  rintro p ⟨j, small, rfl⟩
  change j < 8 at small
  let p := s.regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 j
  change canonical p = true ∧ c.clipped.writable p
  dsimp [p]
  rw [sp, frameBase_eq]
  have calcAddr : (storage c.cpu).base + 240#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
    (storage c.cpu).base + BitVec.ofNat 64 (240 + off + j) := by
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
  rw [calcAddr]
  exact c.stackWritable (c.storageByte (by omega))

private theorem loadGrants {base : Val} (c : Caller base) (s : Cpu)
    (ptr : s.regs.get .rdi = c.cpu.regs.get .rdi)
    (r : GPR) (off len : Nat) (fit : off + 8 ≤ 32) :
    ∃ data, Crypto.BlsFpNeg.X86_64.localAccesses s (loadInput r (BitVec.ofNat 64 off) len) = some data ∧
      ∀ a ∈ data, Allowed c.clipped a := by
  refine ⟨[⟨false, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩], ?_, ?_⟩
  · simp [loadInput, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
  · intro a hit
    obtain rfl := List.mem_singleton.mp hit
    exact inputWord c s ptr off fit

private theorem storeGrants {base : Val} (c : Caller base) (s : Cpu)
    (sp : s.regs.get .rsp = frameBase c.cpu)
    (r : GPR) (off len : Nat) (fit : off + 8 ≤ 352) :
    ∃ data, Crypto.BlsFpNeg.X86_64.localAccesses s (storeOrdinate r (BitVec.ofNat 64 off) len) = some data ∧
      ∀ a ∈ data, Allowed c.clipped a := by
  refine ⟨[⟨true, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩], ?_, ?_⟩
  · simp [storeOrdinate, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
  · intro a hit
    obtain rfl := List.mem_singleton.mp hit
    exact localWord c s sp off fit

private theorem readGrants {base : Val} (c : Caller base) (s : Cpu) (live : s.ms = none)
    (ptr : s.regs.get .rdi = c.cpu.regs.get .rdi) : observedDataGrants c.clipped readInput s := by
  let a := step (copy .rbx .rsi) s
  let b := step (loadInput .r8 0 3) a
  let d := step (loadInput .r9 8 4) b
  let e := step (loadInput .r10 16 4) d
  have aPtr : a.regs.get .rdi = c.cpu.regs.get .rdi := by
    simp [a, copy, step_mov_reg_reg, Live, live, Cpu.getReg, Regs.get_set_ne, ptr]
  have bLive : b.ms = none := by
    simp [a, b, copy, loadInput, step_mov_reg_reg, step_mov_reg_mem, Live, live]
  have bPtr : b.regs.get .rdi = c.cpu.regs.get .rdi := by
    simp [a, b, copy, loadInput, step_mov_reg_reg, step_mov_reg_mem, Live, live, Regs.get_set_ne, ptr]
  have dPtr : d.regs.get .rdi = c.cpu.regs.get .rdi := by
    simp [a, b, d, copy, loadInput, step_mov_reg_reg, step_mov_reg_mem, Live, live, Regs.get_set_ne, ptr]
  have ePtr : e.regs.get .rdi = c.cpu.regs.get .rdi := by
    simp [a, b, d, e, copy, loadInput, step_mov_reg_reg, step_mov_reg_mem, Live, live, Regs.get_set_ne, ptr]
  exact ⟨⟨[], rfl, by simp⟩, loadGrants c a aPtr .r8 0 3 (by decide),
    loadGrants c b bPtr .r9 8 4 (by decide), loadGrants c d dPtr .r10 16 4 (by decide),
    loadGrants c e ePtr .r11 24 4 (by decide), trivial⟩

private theorem writeGrants {base : Val} (c : Caller base) (s : Cpu) (live : s.ms = none)
    (sp : s.regs.get .rsp = frameBase c.cpu) : observedDataGrants c.clipped writeOrdinate s := by
  let a := step (storeOrdinate .r8 0 4) s
  let b := step (storeOrdinate .r9 8 5) a
  let d := step (storeOrdinate .r10 16 5) b
  have ap : a.regs.get .rsp = frameBase c.cpu := by simp [a, storeOrdinate, step_mov_mem_reg, Live, live, sp]
  have bp : b.regs.get .rsp = frameBase c.cpu := by simp [a, b, storeOrdinate, step_mov_mem_reg, Live, live, sp]
  have dp : d.regs.get .rsp = frameBase c.cpu := by simp [a, b, d, storeOrdinate, step_mov_mem_reg, Live, live, sp]
  exact ⟨storeGrants c s sp .r8 0 4 (by decide), storeGrants c a ap .r9 8 5 (by decide),
    storeGrants c b bp .r10 16 5 (by decide), storeGrants c d dp .r11 24 5 (by decide), trivial⟩

def signPre : List Instr := [copy .rbp .r11, shr63 .rbp]

private theorem signPre_live (s : Cpu) (live : s.ms = none) : (run signPre s).ms = none := by
  have before : Live (step (copy .rbp .r11) s) := by
    simp [copy, step_mov_reg_reg, Live, live]
  change (step (shr63 .rbp) (step (copy .rbp .r11) s)).ms = _
  rw [show step (shr63 .rbp) _ = _ from step_shift_reg_nonzero .shr .q .rbp 63 before (by decide)]
  exact before

private theorem signPre_pc (s : Cpu) (live : s.ms = none) : (run signPre s).rip = s.rip + 7#64 := by
  have before : Live (step (copy .rbp .r11) s) := by
    simp [copy, step_mov_reg_reg, Live, live]
  change (step (shr63 .rbp) (step (copy .rbp .r11) s)).rip = _
  rw [show step (shr63 .rbp) _ = _ from step_shift_reg_nonzero .shr .q .rbp 63 before (by decide)]
  simp [copy, step_mov_reg_reg, Live, live, BitVec.add_assoc]

private theorem clearBitReplay {base : Val} {c : Caller base} {s : Cpu}
    (text : ∀ r : Routine, loaded r.image (r.address base) s)
    (pc : s.rip = base + 42#64) (live : s.ms = none) :
    NativePath base c.clipped s [(s.rip, btr63 .r11, [])] (step (btr63 .r11) s) := by
  have code : loaded instructions base s := by simpa [Routine.image, Routine.address, Routine.offset] using text .decode
  have fetched := fetch_loaded code pc (by decide : 42 < 2^64) entryFragments.2.2.2.1
  refine .step live (.dispatch fetched) (.clearTop rfl rfl) ⟨?_, by simp⟩ (.nil _)
  rintro p ⟨j, fit, rfl⟩
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.wrapperCode.code _ (by
    have size : 47 ≤ byteLength instructions := by decide +kernel
    change j < 5 at fit
    omega)

def prepareEvents (s : Cpu) : List Event :=
  let saved := savedFrame s
  let read := run readInput saved
  let before := run signPre read
  let signed := step (btr63 .r11) before
  (((blockObservation saveFrame s ++ blockObservation readInput saved) ++ blockObservation signPre read) ++
    [(before.rip, btr63 .r11, [])]) ++ blockObservation writeOrdinate signed

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem prepareReplay {base : Val} (c : Caller base) :
    ∃ events, NativePath base c.clipped c.cpu events (preparedInput (savedFrame c.cpu)) ∧ events.length = 19 ∧
      events = prepareEvents c.cpu := by
  let saved := savedFrame c.cpu
  let read := run readInput saved
  let before := run signPre read
  let signed := step (btr63 .r11) before
  obtain ⟨a, front, aCount, aObserved⟩ := saveReplay c
  obtain ⟨savePC, saveLive, saveRegs, _⟩ := savedFrame_shape c.cpu c.live
  obtain ⟨readPC, readSP, _, _, _, _, _, _, readLive⟩ := readInput_effect saved saveLive
  have ptr : saved.regs.get .rdi = c.cpu.regs.get .rdi := by
    rw [saveRegs, Regs.get_set_ne _ _ _ _ (by decide)]
  have site17 : saved.rip = base + 17#64 := by rw [savePC, c.entry]
  obtain ⟨b, loads, bCount, bObserved⟩ := entryReplay (c := c) entryFragments.2.1 site17 (keepText c.image front)
    (readGrants c saved saveLive ptr) readLive
  have site35 : read.rip = base + 35#64 := by rw [readPC, site17, BitVec.add_assoc]; rfl
  have beforeLive := signPre_live read readLive
  have signOnly : observedDataGrants c.clipped signPre read := ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  obtain ⟨d, sign, dCount, dObserved⟩ := entryReplay (c := c) entryFragments.2.2.1 site35
    (keepText (keepText c.image front) loads) signOnly beforeLive
  have site42 : before.rip = base + 42#64 := by
    rw [show before.rip = read.rip + 7#64 from signPre_pc read readLive, site35, BitVec.add_assoc]
    rfl
  have clear := clearBitReplay (c := c) (keepText (keepText (keepText c.image front) loads) sign) site42 beforeLive
  obtain ⟨signPC, signSP, _, _, _, _, _, _, _, signLive⟩ := separateSign_effect read readLive
  have site47 : signed.rip = base + 47#64 := by
    change (run separateSign read).rip = _
    rw [signPC, site35, BitVec.add_assoc]
    rfl
  have sp : signed.regs.get .rsp = frameBase c.cpu := by
    change (run separateSign read).regs.get .rsp = _
    rw [signSP, readSP, saveRegs, Regs.get_set_same, frameBase_isFrame]
  have writtenLive := (writeOrdinate_effect signed signLive).2.2.1
  obtain ⟨e, stored, eCount, eObserved⟩ := entryReplay (c := c) entryFragments.2.2.2.2.1 site47
    (keepText (keepText (keepText (keepText c.image front) loads) sign) clear)
    (writeGrants c signed signLive sp) writtenLive
  refine ⟨_, (((front.append loads).append sign).append clear).append stored, ?_, ?_⟩
  · simp only [List.length_append, aCount, bCount, dCount, eCount, List.length_singleton]
    decide +kernel
  · rw [aObserved, bObserved, dObserved, eObserved]
    rfl

private theorem rangeGrants (authority : Authority) :
    (∀ s, observedDataGrants authority rangeWords s) ∧
    (∀ s, observedDataGrants authority rangeTop s) ∧
    (∀ s, observedDataGrants authority rangeLow s) := by
  refine ⟨fun _ => ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩,
    fun _ => ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩,
    fun _ => ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩⟩

theorem Caller.canonicalDecoder {base : Val} (c : Caller base) (off : Nat) (fit : off < byteLength instructions) :
    canonical (base + BitVec.ofNat 64 off) = true := by
  simpa [Routine.address, Routine.offset] using c.codeCanonical .decode off fit

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
def rangeEvents (s : Cpu) : List Event :=
  let words := run rangeWords s
  blockObservation rangeWords s ++ if words.rip = s.rip + 11#64 then
    let top := run rangeTop words
    blockObservation rangeTop words ++ if top.rip = s.rip + 20#64 then blockObservation rangeLow top else []
  else []

theorem rangeReplay {base : Val} {c : Caller base} {s : Cpu}
    (pc : s.rip = base + 66#64) (live : s.ms = none)
    (text : ∀ r : Routine, loaded r.image (r.address base) s) :
    ∃ events, NativePath base c.clipped s events (runRange s) ∧ events.length ≤ 9 ∧ events = rangeEvents s := by
  have pass : canonical (s.rip + 30#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact c.canonicalDecoder 96 (by decide +kernel)
  have fail : canonical (s.rip + 965#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact c.canonicalDecoder 1031 (by decide +kernel)
  let w := run rangeWords s
  obtain ⟨_, _, _, _, wLive, _⟩ := rangeWords_effect s live pass
  obtain ⟨a, front, aCount, aObserved⟩ := entryReplay (c := c) entryFragments.2.2.2.2.2.1 pc text
    ((rangeGrants c.clipped).1 s) wLive
  unfold runRange
  dsimp only
  by_cases words : w.rip = s.rip + 11#64
  · rw [if_pos words]
    have passW : canonical (w.rip + 19#64) = true := by
      rw [words, BitVec.add_assoc]
      exact pass
    have siteW : w.rip = base + 77#64 := by rw [words, pc, BitVec.add_assoc]; rfl
    let t := run rangeTop w
    obtain ⟨_, _, _, tLive, _⟩ := rangeTop_effect w wLive passW
    obtain ⟨b, middle, bCount, bObserved⟩ := entryReplay (c := c) entryFragments.2.2.2.2.2.2.1 siteW (keepText text front)
      ((rangeGrants c.clipped).2.1 w) tLive
    by_cases top : t.rip = s.rip + 20#64
    · rw [if_pos top]
      have failT : canonical (t.rip + 945#64) = true := by
        rw [top, BitVec.add_assoc]
        exact fail
      have siteT : t.rip = base + 86#64 := by rw [top, pc, BitVec.add_assoc]; rfl
      obtain ⟨_, _, zLive, _⟩ := rangeLow_effect t tLive failT
      obtain ⟨d, last, dCount, dObserved⟩ := entryReplay (c := c) entryFragments.2.2.2.2.2.2.2 siteT
        (keepText (keepText text front) middle) ((rangeGrants c.clipped).2.2 t) zLive
      refine ⟨_, (front.append middle).append last, by simp only [List.length_append, aCount, bCount, dCount]; decide +kernel, ?_⟩
      simp only [rangeEvents, w, t, if_pos words, if_pos top, aObserved, bObserved, dObserved, List.append_assoc]
    · rw [if_neg top]
      refine ⟨_, front.append middle, by simp only [List.length_append, aCount, bCount]; decide +kernel, ?_⟩
      simp only [rangeEvents, w, t, if_pos words, if_neg top, aObserved, bObserved, List.append_nil]
  · rw [if_neg words]
    refine ⟨_, front, by rw [aCount]; decide +kernel, ?_⟩
    simp only [rangeEvents, w, if_neg words, aObserved, List.append_nil]

end Crypto.Ed25519.PointDecode.X86_64
