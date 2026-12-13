import Proofs.HKDFSHA256.X86Extract
import Proofs.HMACSHA256.X86EntryConcurrency

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList frame_base_end regionSlice_inside stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (EntryCall routineAddress entry LinkedExecution entryInputKey
  entryMessage entryWorkspace entryReturn entrySaved entryScratch entryMac entryNativeEvents
  staticEvents rangeEvents releaseFrame release_step store64_outside entry_slice_inside entry_slice savedBase)
open Crypto.ARM64.Imported (DataAccess caller_outside_delta caller_region_contains_offset memoryBytes32)

def extractFrame (s : Cpu) : Region := ⟨s.regs.get .rsp - 16#64, 16⟩

def extractReturnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def extractCodeRegion (base : Val) : Region := ⟨routineAddress base extract, extract.image.size⟩

structure ExtractCall (base : Val) (s : Cpu) (salt ikm : ByteList)
    (saltExtent ikmExtent capacity : Nat) (authority : Authority) : Prop where
  pc : s.rip = routineAddress base extract
  live : s.ms = none
  direction : s.flags.df = false
  loaded : extract.Loaded (routineAddress base extract) s.mem.read
  text : ExtractTextRights base authority
  pushWrite : ∀ p, DataByte ⟨true, s.regs.get .rsp - 16#64, 8⟩ p →
    canonical p = true ∧ authority.writable p
  slotRead : ∀ p, DataByte ⟨false, s.regs.get .rsp, 8⟩ p →
    canonical p = true ∧ authority.readable p
  target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  stackAvailable : 840 ≤ (s.regs.get .rsp).toNat
  slotValid : (extractReturnSlot s).Valid
  saltAway : (extractFrame s).Disjoint (entryInputKey (extractCallee base s) saltExtent)
  ikmAway : (extractFrame s).Disjoint (entryMessage (extractCallee base s) ikmExtent)
  scratchAway : (extractFrame s).Disjoint (entryScratch (extractCallee base s) capacity)
  outputAway : (extractFrame s).Disjoint (entryMac (extractCallee base s))
  linkScratch : (extractReturnSlot s).Disjoint (entryScratch (extractCallee base s) capacity)
  linkOutput : (extractReturnSlot s).Disjoint (entryMac (extractCallee base s))
  callee : EntryCall base (extractCallee base s) salt ikm saltExtent ikmExtent capacity authority

def extractEvents (base : Val) (s middle : Cpu) (salt ikm : ByteList) (capacity : Nat) : List Event :=
  rangeEvents extractEntryCode s ++ entryNativeEvents base (extractCallee base s) salt ikm capacity ++
    rangeEvents extractReturnCode middle

private theorem enterStack_register (s : Cpu) (r : GPR) (other : r ≠ .rsp)
    (live : s.ms = none) : (enterStack s).regs.get r = s.regs.get r := by
  simp [enterStack, step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Value.writeView, Regs.get_set_ne, Ne.symm other]

private theorem enterStack_memory (s : Cpu) (live : s.ms = none) : (enterStack s).mem = s.mem := by
  simp [enterStack, step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Value.writeView]

theorem extractCallee_reg (base : Val) (s : Cpu) (r : GPR) (other : r ≠ .rsp)
    (live : s.ms = none) : (extractCallee base s).regs.get r = s.regs.get r := by
  simp only [extractCallee, Cpu.push, Size.bytes, Cpu.setReg, Cpu.setRip, Value.writeView_q, Cpu.writeMem]
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  exact enterStack_register s r other live

theorem extractCallee_stack (base : Val) (s : Cpu) (live : s.ms = none) :
    (extractCallee base s).regs.get .rsp = s.regs.get .rsp - 16#64 := by
  simp only [extractCallee, Cpu.push, Size.bytes, Cpu.setReg, Cpu.setRip, Cpu.writeMem,
    Value.writeView_q, Regs.get_set_same]
  rw [enterStack_rsp s live, BitVec.sub_sub]
  rfl

theorem extractCallee_mem (base : Val) (s : Cpu) (live : s.ms = none) :
    (extractCallee base s).mem =
      s.mem.writeSize .q (s.regs.get .rsp - 16#64) (routineAddress base extract + 9#64) := by
  simp only [extractCallee, Cpu.push, Size.bytes, Cpu.setReg, Cpu.setRip, Cpu.writeMem,
    Value.writeView_q, enterStack_rsp s live, enterStack_memory s live, BitVec.sub_sub]
  rfl

theorem extractReturn_reg (s : Cpu) (r : GPR) (other : r ≠ .rsp) :
    (extractReturn s).regs.get r = s.regs.get r := by
  simp only [extractReturn, releaseFrame, Regs.get_set_ne _ _ _ _ (Ne.symm other)]

structure ExtractResult (base : Val) (s out : Cpu) (salt ikm : ByteList) (capacity : Nat)
    (protectedCells : Val → Prop) : Prop where
  status : out.regs.get .rax = BitVec.ofNat 64 (hkdfExtract salt ikm capacity).status
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  failure : capacity < hmacScratchRequired ikm →
    ∀ p, protectedCells p → ¬ (extractFrame s).Contains p → ¬ (entrySaved (extractCallee base s)).Contains p →
      out.mem.read p = s.mem.read p
  mac : hmacScratchRequired ikm ≤ capacity →
    memoryBytes32 (byteView out.mem) (s.regs.get .rcx) =
      (EthLib.Cryptography.Hash.Hmac.hmac32 salt.bytes ikm.bytes).map UInt8.toBitVec
  scratch : hmacScratchRequired ikm ≤ capacity →
    EncodedByteList (byteView out.mem) (s.regs.get .rdx + 8#64) (hmacInner ikm (hmacKey salt) capacity)
  frame : ∀ p, protectedCells p → ¬ (extractFrame s).Contains p → ¬ (entryWorkspace (extractCallee base s)).Contains p →
    ¬ (⟨s.regs.get .rdx + 8#64, 88 + ikm.bytes.size⟩ : Region).Contains p →
    ¬ (entryMac s).Contains p → out.mem.read p = s.mem.read p

theorem saved_ne_rsp : ∀ i : Fin 6, savedReg i ≠ .rsp := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem extract_serial {base : Val} {s : Cpu} {salt ikm : ByteList} {saltExtent ikmExtent capacity : Nat}
    {authority : Authority} (call : ExtractCall base s salt ikm saltExtent ikmExtent capacity authority) :
    ∃ out middle, LinkedExecution base authority s (extractEvents base s middle salt ikm capacity) out ∧
      ExtractResult base s out salt ikm capacity (fun _ => True) ∧
      middle.regs.get .rsp = s.regs.get .rsp - 8#64 ∧ middle.rip = routineAddress base extract + 9#64 ∧
      middle.ms = none := by
  let entering := extractCallee base s
  let inner := call.callee
  let g := inner.resources
  have innerSP : entering.regs.get .rsp = s.regs.get .rsp - 16#64 := extractCallee_stack base s call.live
  have innerMem := extractCallee_mem base s call.live
  have frameValid : (extractFrame s).Valid :=
    stackRegion_valid _ _ (Nat.le_trans (by decide : 16 ≤ 840) call.stackAvailable)
  have outsideWrite (p : Val) (off : ¬ (extractFrame s).Contains p) :
      entering.mem.read p = s.mem.read p := by
    rw [innerMem]
    exact store64_outside _ _ _ _ ((by decide : 8 ≤ 16).trans (caller_outside_delta _ frameValid p off))
  have slotAway (p : Val) (inside : (extractReturnSlot s).Contains p) : ¬ (extractFrame s).Contains p := by
    intro overlap
    have ending := frame_base_end (s.regs.get .rsp) 16
      (Nat.le_trans (by decide : 16 ≤ 840) call.stackAvailable)
    change (s.regs.get .rsp).toNat ≤ p.toNat ∧ _ at inside
    change _ ∧ p.toNat < (s.regs.get .rsp - BitVec.ofNat 64 16).toNat + 16 at overlap
    omega
  have slotStack (p : Val) (inside : (extractReturnSlot s).Contains p) : ¬ (entryWorkspace entering).Contains p := by
    intro overlap
    have ending := frame_base_end (entering.regs.get .rsp) 824 g.available
    have outer := frame_base_end (s.regs.get .rsp) 16
      (Nat.le_trans (by decide : 16 ≤ 840) call.stackAvailable)
    rw [innerSP] at ending
    change (s.regs.get .rsp).toNat ≤ p.toNat ∧ _ at inside
    change _ ∧ p.toNat < (entering.regs.get .rsp - BitVec.ofNat 64 824).toNat + 824 at overlap
    rw [innerSP] at overlap
    omega
  have scratchFits (enough : hmacScratchRequired ikm ≤ capacity) : 8 + (88 + ikm.bytes.size) ≤ capacity := by
    change 96 + ikm.bytes.size ≤ capacity at enough
    omega
  have savedSlice : entrySaved entering = Crypto.HMACSHA256.regionSlice (entryWorkspace entering) 776 48 := by
    rw [entry_slice entering 776 48 (by decide)]
    rfl
  obtain ⟨middle, ⟨run⟩⟩ :=
    Crypto.HMACSHA256.X86_64.entry_execution_from_caller base entering salt ikm saltExtent ikmExtent capacity authority
      inner.keyLayout inner.messageLayout inner.keyFits inner.messageFits inner.keySize inner.keyLength
      inner.messageLength inner.encodedKey inner.encodedMessage inner.size inner.minCap inner.cap64
      inner.pc inner.live inner.direction g inner.entryLoaded inner.keyLoaded inner.shaLoaded
  have execution := run.native inner.fetchAuthority
  have result := run.result
  have stackAt : middle.regs.get .rsp = s.regs.get .rsp - 8#64 := by
    rw [result.stack, innerSP]
    bv_omega
  have resume : middle.rip = routineAddress base extract + 9#64 := by
    rw [result.link, innerSP, innerMem]
    exact read64_write64 _ _ _
  have df : middle.flags.df = false := by
    exact (congrArg (fun v => v.2.2.2.2.2) execution.platform).trans inner.direction
  have returnWord : middle.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    apply Mem.readN_congr
    intro i hi
    have inside := caller_region_contains_offset (extractReturnSlot s) call.slotValid i hi
    apply Eq.trans _ (outsideWrite _ (slotAway _ inside))
    by_cases small : capacity < hmacScratchRequired ikm
    · exact result.failure small _ (fun overlap =>
        slotStack _ inside (entry_slice_inside g 776 48 (by decide) _ (savedSlice ▸ overlap)))
    · exact result.frame _ (slotStack _ inside) (fun overlap =>
        call.linkScratch _ ⟨inside, regionSlice_inside (entryScratch entering capacity) 8
          (88 + ikm.bytes.size) g.scratchValid (scratchFits (Nat.le_of_not_gt small)) _ overlap⟩)
        (fun overlap => call.linkOutput _ ⟨inside, overlap⟩)
  have afterSP : middle.regs.get .rsp + 8#64 = s.regs.get .rsp := by rw [stackAt]; bv_omega
  have before := extract_prefix_fetched base authority s call.pc call.live call.direction
    (by simpa only [BitVec.add_zero] using g.entry_pc_canonical 0 (by decide +kernel))
    call.loaded call.text call.pushWrite
  have through := before.append execution
  have after := extract_suffix_fetched base authority middle resume result.live df
    (by rw [afterSP, returnWord]; exact call.target)
    (through.keeps_routine extract call.loaded (fun i h => (call.text i h).2.2)) call.text
    (by rw [afterSP]; exact call.slotRead)
  let out := extractReturn middle
  refine ⟨out, middle, through.append after, ⟨?_, result.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, stackAt, resume, result.live⟩
  · exact (extractReturn_reg middle .rax (by decide)).trans result.status
  · change middle.regs.get .rsp + 8#64 + 8#64 = s.regs.get .rsp + 8#64
    rw [afterSP]
  · change middle.mem.readSize .q (middle.regs.get .rsp + 8#64) = _
    rw [afterSP, returnWord]
  · intro i
    exact (extractReturn_reg middle _ (saved_ne_rsp i)).trans
      ((result.registers i).trans (extractCallee_reg base s _ (saved_ne_rsp i) call.live))
  · intro small p _ offFrame offSave
    exact (result.failure small p offSave).trans (outsideWrite p offFrame)
  · intro enough
    change memoryBytes32 (byteView middle.mem) (s.regs.get .rcx) = _
    have hash := result.digest enough
    rw [show entering.regs.get .rcx = s.regs.get .rcx from extractCallee_reg base s .rcx (by decide) call.live] at hash
    exact hash
  · intro enough
    change EncodedByteList (byteView middle.mem) (s.regs.get .rdx + 8#64) _
    have scratch := result.inner enough
    rw [show entering.regs.get .rdx = s.regs.get .rdx from extractCallee_reg base s .rdx (by decide) call.live] at scratch
    exact scratch
  · intro p _ offFrame offStack offScratch offMac
    change middle.mem.read p = s.mem.read p
    have scratch : entering.regs.get .rdx = s.regs.get .rdx :=
      extractCallee_reg base s .rdx (by decide) call.live
    have output : entering.regs.get .rcx = s.regs.get .rcx :=
      extractCallee_reg base s .rcx (by decide) call.live
    have offWritten : ¬ (⟨entering.regs.get .rdx + 8#64, 88 + ikm.bytes.size⟩ : Region).Contains p := by
      rw [scratch]
      exact offScratch
    have offMacInner : ¬ (entryMac entering).Contains p := by
      unfold entryMac
      rw [output]
      exact offMac
    exact (result.frame p offStack offWritten offMacInner).trans (outsideWrite p offFrame)

def extractEntryEvents (pc sp : Val) : List Event :=
  staticEvents pc extractEntryCode [[], [⟨true, sp - 16#64, 8⟩]]

def extractReturnEvents (pc sp : Val) : List Event :=
  staticEvents pc extractReturnCode [[], [⟨false, sp + 8#64, 8⟩]]

theorem entry_events (s : Cpu) (live : s.ms = none) :
    rangeEvents extractEntryCode s = extractEntryEvents s.rip (s.regs.get .rsp) := by
  have address : (enterStack s).regs.get .rsp - 8#64 = s.regs.get .rsp - 16#64 := by
    rw [enterStack_rsp s live, BitVec.sub_sub]
    rfl
  change [(s.rip, extractEntryCode[0]!, []),
    ((enterStack s).rip, extractEntryCode[1]!, ([⟨true, (enterStack s).regs.get .rsp - 8#64, 8⟩] : List DataAccess))] = _
  rw [address, enterStack_PC s live]
  rfl

theorem return_events (s : Cpu) (live : s.ms = none) :
    rangeEvents extractReturnCode s = extractReturnEvents s.rip (s.regs.get .rsp) := by
  let middle := step ⟨.bin .add .q (.reg .rsp) (.imm 8#64), 4⟩ s
  change [(s.rip, extractReturnCode[0]!, []),
    (middle.rip, extractReturnCode[1]!, ([⟨false, middle.regs.get .rsp, 8⟩] : List DataAccess))] = _
  dsimp only [middle]
  rw [release_step _ _ _ live]
  simp [extractReturnEvents, staticEvents, extractReturnCode, releaseFrame, Regs.get_set_same,
    Crypto.HMACSHA256.X86_64.rangeAddresses]

end Crypto.HKDFSHA256.X86_64
