import Proofs.HKDFSHA256.X86ExtractCall
import Proofs.HMACSHA256.X86EntryProfileSchedule

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset memoryBytes32)
open Crypto.HMACSHA256 (frame_base_end regionSlice_inside regionSlice_valid stackRegion_valid)
open Crypto.HMACSHA256.X86_64
open Crypto.HMACSHA256.KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def profileExtractScope (fast : Bool) (os : System) (base : Val) (s : Cpu) (sn mn capacity : Nat) : BorrowScope where
  shared p := (profileEntryScope fast os base (extractCallee base s) sn mn capacity).shared p ∨
    (extractCodeRegion base).Contains p ∨ (extractReturnSlot s).Contains p
  exclusive p := (profileEntryScope fast os base (extractCallee base s) sn mn capacity).exclusive p ∨
    (extractFrame s).Contains p

structure ProfileExtractCaller (fast : Bool) (os : System) (base : Val) (s : Cpu)
    (salt ikm : ByteList) (sn mn capacity : Nat) (authority : Authority) : Prop where
  pc : s.rip = routineAddress base extract
  live : s.ms = none
  direction : s.flags.df = false
  loaded : extract.Loaded (routineAddress base extract) s.mem.read
  textValid : (extractCodeRegion base).Valid
  text : ∀ p, (extractCodeRegion base).Contains p → canonical p = true ∧ authority.executable p
  textShared : (extractCodeRegion base).Disjoint (extractFrame s)
  nestedText : ∀ p, (extractCodeRegion base).Contains p →
    ¬ (profileEntryScope fast os base (extractCallee base s) sn mn capacity).exclusive p
  pushWrite : ∀ p, DataByte ⟨true, s.regs.get .rsp - 16#64, 8⟩ p →
    canonical p = true ∧ authority.writable p
  slotRead : ∀ p, DataByte ⟨false, s.regs.get .rsp, 8⟩ p →
    canonical p = true ∧ authority.readable p
  target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  stackAvailable : profileEntryFrameBytes fast + 16 ≤ (s.regs.get .rsp).toNat
  slotValid : (extractReturnSlot s).Valid
  saltAway : (extractFrame s).Disjoint (entryInputKey (extractCallee base s) sn)
  ikmAway : (extractFrame s).Disjoint (entryMessage (extractCallee base s) mn)
  scratchAway : (extractFrame s).Disjoint (entryScratch (extractCallee base s) capacity)
  outputAway : (extractFrame s).Disjoint (entryMac (extractCallee base s))
  linkScratch : (extractReturnSlot s).Disjoint (entryScratch (extractCallee base s) capacity)
  linkOutput : (extractReturnSlot s).Disjoint (entryMac (extractCallee base s))
  callee : ProfileEntryCaller fast os base (extractCallee base s) salt ikm sn mn capacity authority

def profileExtractAuthority (scope : BorrowScope) (authority : Authority) : Authority :=
  ⟨fun p => authority.readable p ∧ scope.protected p, fun p => authority.writable p ∧ scope.exclusive p,
    fun p => authority.executable p ∧ scope.protected p⟩

def ProfileExtractScheduled (fast : Bool) (os : System) (base : Val) (s : Cpu)
    (sn mn capacity : Nat) (authority : Authority) (env : Environment (profileExtractScope fast os base s sn mn capacity))
    (tick : Nat) (inner : List Event) (out : Cpu) : Prop :=
  let proof := profileExtractAuthority (profileExtractScope fast os base s sn mn capacity) authority
  let front := extractEntryEvents (routineAddress base extract) (s.regs.get .rsp)
  let tail := extractReturnEvents (routineAddress base extract + 9#64) (s.regs.get .rsp - 8#64)
  ∃ entered middle,
    LinkedSchedule base proof env tick s front entered ∧
    EntryScheduled fast os base (extractCallee base s) sn mn capacity authority env (tick + front.length) entered inner middle ∧
    LinkedSchedule base proof env (tick + front.length + inner.length) middle tail out

structure ProfileExtractResult (fast : Bool) (base : Val) (s out : Cpu) (salt ikm : ByteList) (capacity : Nat)
    (scope : BorrowScope) : Prop where
  status : out.regs.get .rax = BitVec.ofNat 64 (hkdfExtract salt ikm capacity).status
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : FinishSHAPlatform out = FinishSHAPlatform s
  smallFrame : capacity < hmacScratchRequired ikm →
    ∀ p, scope.protected p → ¬ (extractFrame s).Contains p → ¬ (entrySaved (extractCallee base s)).Contains p →
      out.mem.read p = s.mem.read p
  prk : hmacScratchRequired ikm ≤ capacity →
    memoryBytes32 (byteView out.mem) (s.regs.get .rcx) =
      (EthLib.Cryptography.Hash.Hmac.hmac32 salt.bytes ikm.bytes).map UInt8.toBitVec
  scratch : hmacScratchRequired ikm ≤ capacity →
    Crypto.HMACSHA256.EncodedByteList (byteView out.mem) (s.regs.get .rdx + 8#64) (hmacInner ikm (hmacKey salt) capacity)
  frame : ∀ p, scope.protected p → ¬ (extractFrame s).Contains p →
    ¬ (profileEntryWorkspace fast (extractCallee base s)).Contains p →
    ¬ (⟨s.regs.get .rdx + 8#64, 88 + ikm.bytes.size⟩ : Region).Contains p →
    ¬ (entryMac s).Contains p → out.mem.read p = s.mem.read p

theorem profile_extract_run {fast os base s salt ikm sn mn capacity authority}
    (g : ProfileExtractCaller fast os base s salt ikm sn mn capacity authority)
    (env : Environment (profileExtractScope fast os base s sn mn capacity)) (tick : Nat) :
    ∃ out inner, ProfileExtractScheduled fast os base s sn mn capacity authority env tick inner out ∧
      EntryTrace fast os base (extractCallee base s) salt ikm sn capacity
        (profileEntryAuthority fast os base (extractCallee base s) sn mn capacity authority) inner ∧
      ProfileExtractResult fast base s out salt ikm capacity (profileExtractScope fast os base s sn mn capacity) ∧
      (∀ e ∈ extractEntryEvents (routineAddress base extract) (s.regs.get .rsp) ++ inner ++
          extractReturnEvents (routineAddress base extract + 9#64) (s.regs.get .rsp - 8#64),
        CallAccess (profileExtractScope fast os base s sn mn capacity) (ReportedAccess e.1 e.2.1 e.2.2)) := by
  let entering := extractCallee base s
  let scope := profileExtractScope fast os base s sn mn capacity
  let proof := profileExtractAuthority scope authority
  let work := profileEntryWorkspace fast entering
  have available : 16 ≤ (s.regs.get .rsp).toNat := by have := g.stackAvailable; omega
  have frameValid : (extractFrame s).Valid := stackRegion_valid _ _ available
  have textAt (i : Nat) (hi : i < extract.image.size) : (extractCodeRegion base).Contains
      (routineAddress base extract + BitVec.ofNat 64 i) :=
    caller_region_contains_offset (extractCodeRegion base) g.textValid i hi
  have rights : ScopedAuthority scope proof := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩
  have text : ExtractTextRights base proof := by
    intro i hi
    have hit := textAt i hi
    refine ⟨(g.text _ hit).1, ⟨(g.text _ hit).2, .inl (.inr (.inl hit))⟩, ?_⟩
    rintro ⟨_, inner | frame⟩
    · exact g.nestedText _ hit inner
    · exact g.textShared _ ⟨hit, frame⟩
  have push p (h : DataByte ⟨true, s.regs.get .rsp - 16#64, 8⟩ p) :
      canonical p = true ∧ proof.writable p := by
    refine ⟨(g.pushWrite p h).1, (g.pushWrite p h).2, .inr ?_⟩
    obtain ⟨i, hi, rfl⟩ := h
    change i < 8 at hi
    exact caller_region_contains_offset (extractFrame s) frameValid i (by change i < 16; omega)
  have read p (h : DataByte ⟨false, s.regs.get .rsp, 8⟩ p) :
      canonical p = true ∧ proof.readable p := by
    refine ⟨(g.slotRead p h).1, (g.slotRead p h).2, .inl (.inr (.inr ?_))⟩
    obtain ⟨i, hi, rfl⟩ := h
    exact caller_region_contains_offset (extractReturnSlot s) g.slotValid i hi
  have covers : NestedScope (profileEntryScope fast os base entering sn mn capacity) scope :=
    ⟨fun _ h => h.imp Or.inl Or.inl, fun _ h => .inl h⟩
  have innerSP := extractCallee_stack base s g.live
  have innerMem := extractCallee_mem base s g.live
  have outsideWrite p (off : ¬ (extractFrame s).Contains p) : entering.mem.read p = s.mem.read p := by
    rw [innerMem]
    exact store64_outside _ _ _ _ ((by decide : 8 ≤ 16).trans (caller_outside_delta _ frameValid p off))
  have savedInside p (h : (entrySaved entering).Contains p) : work.Contains p := by
    have minimum := profile_entry_frame_min fast
    rw [← profile_entry_saved_slice] at h
    exact regionSlice_inside work (profileEntryFrameBytes fast - 48) 48
      (stackRegion_valid _ _ g.callee.available) (by change _ ≤ profileEntryFrameBytes fast; omega) p h
  have readSlotAway p (h : (extractReturnSlot s).Contains p) :
      ¬ (extractFrame s).Contains p ∧ ¬ work.Contains p := by
    have endFrame := frame_base_end (s.regs.get .rsp) 16 available
    have endWork := frame_base_end (entering.regs.get .rsp) (profileEntryFrameBytes fast) g.callee.available
    have first : (s.regs.get .rsp - 16#64).toNat + 16 = (s.regs.get .rsp).toNat := endFrame
    change (s.regs.get .rsp).toNat ≤ p.toNat ∧ _ at h
    constructor
    · intro hit
      change _ ∧ p.toNat < (s.regs.get .rsp - BitVec.ofNat 64 16).toNat + 16 at hit
      omega
    · intro hit
      change _ ∧ p.toNat < (entering.regs.get .rsp - BitVec.ofNat 64 (profileEntryFrameBytes fast)).toNat +
        profileEntryFrameBytes fast at hit
      rw [innerSP] at endWork hit
      omega
  have scratchFits (enough : hmacScratchRequired ikm ≤ capacity) : 8 + (88 + ikm.bytes.size) ≤ capacity := by change 96 + ikm.bytes.size ≤ capacity at enough; omega
  have front := extract_prefix_fetched base proof s g.pc g.live g.direction
    (g.callee.codeCanonical _ (.inl (by
      simpa [entryImage] using caller_region_contains_offset (entryImage base) g.callee.entryTextValid 0
        (by change 0 < entry.image.size; decide))))
    g.loaded text push
  rw [entry_events s g.live, g.pc] at front
  have frontOwned := front.borrowed_accesses rights
  obtain ⟨entryMem, started, keptEntry⟩ := front.schedule env frontOwned tick s.mem (KeepsBorrowed.refl scope _)
  obtain ⟨serial, middle, trace, ran, description, result, innerOwned, ⟨middleMem, rfl, keptMiddle⟩, stable⟩ :=
    profile_entry_scheduled_in_scope g.callee covers env (tick + 2) entryMem keptEntry
  have stack : serial.regs.get .rsp = s.regs.get .rsp - 8#64 := by rw [result.stack, innerSP]; bv_omega
  have afterSP : serial.regs.get .rsp + 8#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have resume : serial.rip = routineAddress base extract + 9#64 := by
    rw [result.link, innerSP, innerMem]
    exact read64_write64 _ _ _
  have df : serial.flags.df = false :=
    (congrArg (fun v => v.2.2.2.2) stable).trans g.callee.direction
  have returnWord : serial.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    apply Mem.readN_congr
    intro i hi
    have hit := caller_region_contains_offset (extractReturnSlot s) g.slotValid i hi
    obtain ⟨offFrame, offWork⟩ := readSlotAway _ hit
    apply Eq.trans _ (outsideWrite _ offFrame)
    by_cases small : capacity < hmacScratchRequired ikm
    · exact result.failure small _ (fun h => offWork (savedInside _ h))
    · exact result.frame _ offWork (fun overlap =>
        g.linkScratch _ ⟨hit, regionSlice_inside (entryScratch entering capacity) 8
          (88 + ikm.bytes.size) g.callee.scratchValid (scratchFits (Nat.le_of_not_gt small)) _ overlap⟩)
        (fun overlap => g.linkOutput _ ⟨hit, overlap⟩)
  have stillLoaded : extract.Loaded (routineAddress base extract) serial.mem.read := by
    intro i hi
    have hit := textAt i hi
    have away := g.nestedText _ hit
    have offWork : ¬ work.Contains (routineAddress base extract + BitVec.ofNat 64 i) := fun h => away (.inl h)
    have same : serial.mem.read (routineAddress base extract + BitVec.ofNat 64 i) =
        entering.mem.read (routineAddress base extract + BitVec.ofNat 64 i) := by
      by_cases small : capacity < hmacScratchRequired ikm
      · exact result.failure small _ (fun h => offWork (savedInside _ h))
      · apply result.frame _ offWork
        · intro overlap
          exact away (.inr (.inl (regionSlice_inside (entryScratch entering capacity) 8
            (88 + ikm.bytes.size) g.callee.scratchValid (scratchFits (Nat.le_of_not_gt small)) _ overlap)))
        · exact fun h => away (.inr (.inr h))
    rw [same, outsideWrite _ (fun h => g.textShared _ ⟨hit, h⟩)]
    exact g.loaded i hi
  have tail := extract_suffix_fetched base proof serial resume result.live df
    (by rw [afterSP, returnWord]; exact g.target) stillLoaded text (by rw [afterSP]; exact read)
  rw [return_events serial result.live, resume, stack] at tail
  have tailOwned := tail.borrowed_accesses rights
  obtain ⟨final, returned, keptFinal⟩ := tail.schedule env tailOwned (tick + 2 + trace.length) middleMem keptMiddle
  have prkPtr := extractCallee_reg base s .rcx (by decide) g.live
  have scratchPtr := extractCallee_reg base s .rdx (by decide) g.live
  let out : Cpu := {extractReturn serial with mem := final}
  refine ⟨out, trace, ⟨_, _, started, ran, returned⟩, description,
    ⟨(extractReturn_reg serial .rax (by decide)).trans result.status, result.live,
      by change serial.regs.get .rsp + 8#64 + 8#64 = _; rw [afterSP],
      by change serial.mem.readSize .q (serial.regs.get .rsp + 8#64) = _; rw [afterSP, returnWord],
      fun i => (extractReturn_reg serial _ (saved_ne_rsp i)).trans
        ((result.registers i).trans (extractCallee_reg base s _ (saved_ne_rsp i) g.live)),
      (platformSame tail.platform).trans (stable.trans (platformSame front.platform)),
      ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro small p hp offFrame offSave
    exact (keptFinal p hp).trans ((result.failure small p offSave).trans (outsideWrite p offFrame))
  · intro enough
    have mac := result.digest enough
    rw [show entering.regs.get .rcx = _ from prkPtr] at mac
    change memoryBytes32 (byteView final) (s.regs.get .rcx) = _
    rw [← mac]
    apply Vector.ext
    intro i hi
    simp only [memoryBytes32, Vector.getElem_ofFn, byteView_read]
    have hit := caller_region_contains_offset (entryMac entering) g.callee.macValid i hi
    rw [show (entryMac entering).base = _ from prkPtr] at hit
    exact keptFinal _ (.inr (.inl (.inr (.inr hit))))
  · intro enough
    have inner := result.inner enough
    rw [show entering.regs.get .rdx = _ from scratchPtr] at inner
    have fits : 8 + (capacity - 8) ≤ capacity := by have := g.callee.capacityMin; omega
    have sameScratch : entryScratch entering capacity = entryScratch s capacity := by simp [entryScratch, entering, scratchPtr]
    have valid : (entryScratch s capacity).Valid := sameScratch ▸ g.callee.scratchValid
    apply inner.preserved (hmacInner_layout _ _ _ enough) (extent := capacity - 8) (by rfl)
      (regionSlice_valid _ 8 _ valid fits)
    intro p hit
    exact congrArg (fun byte => some (none, byte)) (keptFinal p (.inr (.inl (.inr (.inl
      (sameScratch.symm ▸ regionSlice_inside _ 8 _ valid fits p hit))))))
  · intro p hp offFrame offWork offScratch offPrk
    have h := result.frame p offWork
      (by change ¬ (⟨entering.regs.get .rdx + 8#64, 88 + ikm.bytes.size⟩ : Region).Contains p; rwa [scratchPtr])
      (by change ¬ (⟨entering.regs.get .rcx, 32⟩ : Region).Contains p; rwa [prkPtr])
    exact (keptFinal p hp).trans (h.trans (outsideWrite p offFrame))
  · intro e h
    obtain pre | last := List.mem_append.mp h
    · exact (List.mem_append.mp pre).elim (frontOwned e) (innerOwned e)
    · exact tailOwned e last

end Crypto.HKDFSHA256.X86_64
