import Proofs.BlsG1Uncompress.X86CallerReturn
import Proofs.BlsG1Uncompress.X86InfinityScan

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

theorem caller_header_frame (s : Cpu) (live : s.ms = none) :
    (callerHeaderState s).regs.get .rsp = s.regs.get .rsp - 264#64 ∧
    (callerHeaderState s).mem = pushedMemory s 6 := by
  have capture := capture_effect s live
  have header := read_header (execute X86_64.capture s) capture.live
  change (step readHeader (execute X86_64.capture s)).regs.get .rsp = _ ∧
    (step readHeader (execute X86_64.capture s)).mem = _
  exact ⟨by rw [header.registers]; simpa [Regs.get_set_ne] using capture.stack,
    header.memory.trans capture.memory⟩

theorem capture_outside_frame {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) (p : Val)
    (outside : ¬(callerFrame s).Contains p) : (pushedMemory s 6).read p = s.mem.read p := by
  rw [← (capture_effect s resources.live).memory]
  apply capture_frame_byte s resources.live p
  by_contra! inside
  let offset := (p - savedBase s).toNat
  have addr : p = (callerFrame s).base + BitVec.ofNat 64 (1320 + offset) := by
    change p = s.regs.get .rsp - 1368#64 + _
    rw [BitVec.ofNat_add]
    have roundtrip : BitVec.ofNat 64 offset = p - savedBase s := by simpa only [offset, BitVec.setWidth_eq] using BitVec.ofNat_toNat 64 (p - savedBase s)
    rw [roundtrip]
    unfold savedBase
    bv_omega
  apply outside
  rw [addr]
  exact caller_region_contains_offset (callerFrame s) (caller_frame_valid resources)
    (1320 + offset) (by change _ < 1368; omega)

def callerEncoded (s : Cpu) :=
  Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView s.mem) (s.regs.get .rdi)

private theorem read_byte (m : Mem) (p : Val) :
    m.readSize .b p = (m.read p).zeroExtend 64 := by
  simp [Mem.readSize, Size.bytes, Mem.readN, BitVec.zeroExtend]

set_option maxHeartbeats 120000 in
theorem caller_header_word {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) :
    (callerHeaderState s).regs.get .r12 = s.mem.readSize .b (s.regs.get .rdi) := by
  have c := capture_effect s resources.live
  have h := read_header (execute capture s) c.live
  have held := caller_region_contains_offset (callerInput s) resources.inputValid 0 (by change 0 < 48; decide)
  change (callerInput s).Contains (s.regs.get .rdi + 0#64) at held
  rw [BitVec.add_zero] at held
  have outside : ¬(callerFrame s).Contains (s.regs.get .rdi) := fun inside =>
    resources.separate _ (Or.inl inside) (Or.inl held)
  have byte := capture_outside_frame resources _ outside
  change (step readHeader (execute capture s)).regs.get .r12 = _
  rw [h.header, c.input, c.memory, read_byte, read_byte, byte]
  have mask (octet : BitVec 8) : octet.zeroExtend 64 &&& 255#64 = octet.zeroExtend 64 :=
    zero_extend_low_mask (k := 8) octet (by decide) (by decide)
  exact mask _

set_option maxHeartbeats 120000 in
theorem caller_uncompressed_reference {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s)
    (plain : (callerHeaderState s).regs.get .r12 &&& 128#64 = 0#64) :
    Crypto.BlsG1Uncompress.reference (callerEncoded s) = none := by
  refine (Crypto.BlsG1Uncompress.schedule_eq_reference (callerEncoded s)).symm.trans
    (Crypto.BlsG1Uncompress.schedule_uncompressed (callerEncoded s) ?_)
  rw [caller_header_word resources, read_byte] at plain
  have uncompressed (octet : BitVec 8)
      (h : octet.zeroExtend 64 &&& 128#64 = 0#64) : UInt8.ofBitVec octet &&& 128 = 0 := by
    apply UInt8.toBitVec_inj.mp
    rw [UInt8.toBitVec_and]
    change octet &&& 128#8 = 0#8
    have all : ∀ i : Fin 256, let x : BitVec 8 := ⟨i⟩;
        x.zeroExtend 64 &&& 128#64 = 0#64 → (UInt8.ofBitVec x).toBitVec &&& 128#8 = 0#8 := by decide +kernel
    exact all octet.toFin h
  simp only [callerEncoded, Crypto.BlsG1Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn,
    show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero, Crypto.X86_64.byteView_read]
  exact uncompressed _ plain

structure ScheduledRejection (fast : Bool) (base : Val) (rights : Authority) (s : Cpu)
    (env : Environment (callerScope fast base s)) (events : List Crypto.X86_64.Event) (t : Cpu) : Prop where
  run : LinkedSchedule (completeFamily fast base) rights env 0 s events t
  abi : CallerABI s t
  status : t.regs.get .rax = 10#64
  readonly : ∀ p, (callerScope fast base s).shared p → t.mem.read p = s.mem.read p
  rollback : ∀ p, (callerOutput s).Contains p → t.mem.read p = s.mem.read p
  platform : platformState t = platformState s
  access : ∀ e ∈ events, CallAccess (callerScope fast base s) (ReportedAccess e.1 e.2.1 e.2.2)

theorem schedule_rejection {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu} {events}
    (resources : CallerResources fast base rights s)
    (path : LinkedReplay (completeFamily fast base) (callerAuthority fast base s rights) s events t)
    (env : Environment (callerScope fast base s)) (abi : CallerABI s t)
    (status : t.regs.get .rax = 10#64)
    (rollback : ∀ p, (callerOutput s).Contains p → t.mem.read p = s.mem.read p) :
    ∃ out, ScheduledRejection fast base rights s env events out := by
  obtain ⟨mem, run, same, owned⟩ := caller_schedule resources path env
  exact ⟨_, run, ⟨abi.stack, abi.returnPC, abi.saved, abi.live⟩, status,
    fun p held => (same p (Or.inl held)).trans (path.keeps_unwritable p (fun write =>
      resources.separate p write.2 held)),
    fun p held => (same p (Or.inr (Or.inr held))).trans (rollback p held), path.keeps_platform, owned⟩

theorem paired_caller_bad_compressed (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (left : CallerResources fast base rightsA a) (right : CallerResources fast base rightsB b)
    (stack : a.regs.get .rsp = b.regs.get .rsp) (input : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (plain : (callerHeaderState a).regs.get .r12 &&& 128#64 = 0#64)
    (envA : Environment (callerScope fast base a)) (envB : Environment (callerScope fast base b)) :
    ∃ events x y, ScheduledRejection fast base rightsA a envA events x ∧
      ScheduledRejection fast base rightsB b envB events y ∧ events.length = 21 := by
  let ha := callerHeaderState a
  let hb := callerHeaderState b
  let test := HeaderTest.compressed
  let ra := execute [test.check, test.branch] ha
  let rb := execute [test.check, test.branch] hb
  obtain ⟨head, prefixA, prefixB, publicHead, headA, headB, liveA, liveB, prefixCount⟩ :=
    paired_caller_header left right stack input header
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  have target : canonical (base + 0x3ea#64) = true :=
    caller_wrapper_target left 0x3ea (by cases fast <;> decide +kernel)
  have cA : canonical (ha.rip + 13#64 + test.displacement) = true := by
    rw [headA]; simpa only [test, HeaderTest.displacement, BitVec.add_assoc,
      show 0x1b#64 + (13#64 + 962#64) = 0x3ea#64 by decide] using target
  have cB : canonical (hb.rip + 13#64 + test.displacement) = true := by
    rw [headB]; simpa only [test, HeaderTest.displacement, BitVec.add_assoc,
      show 0x1b#64 + (13#64 + 962#64) = 0x3ea#64 by decide] using target
  obtain ⟨dispatched, branchA, branchB, routeA, routeB, _, dispatchCount⟩ :=
    profile_paired_header_linked fast test ha hb headA headB
      (prefixA.keeps_code ⟨codeA.code, codeA.separate⟩ imageA)
      (prefixB.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
      codeA codeB liveA liveB publicHead cA cB
  have takeA : test.taken (ha.regs.get .r12) = true := by simpa [ha, test, HeaderTest.taken] using plain
  have takeB : test.taken (hb.regs.get .r12) = true := by rw [← publicHead]; exact takeA
  have retpcA : ra.rip = base + BitVec.ofNat 64 (returnOffset false) := by
    rw [routeA.pc, takeA, headA]; simp [test, HeaderTest.displacement, returnOffset, BitVec.add_assoc]
  have retpcB : rb.rip = base + BitVec.ofNat 64 (returnOffset false) := by
    rw [routeB.pc, takeB, headB]; simp [test, HeaderTest.displacement, returnOffset, BitVec.add_assoc]
  have spA : ra.regs.get .rsp = a.regs.get .rsp - 264#64 := by rw [routeA.registers]; exact (caller_header_frame a left.live).1
  have spB : rb.regs.get .rsp = b.regs.get .rsp - 264#64 := by rw [routeB.registers]; exact (caller_header_frame b right.live).1
  have walkA := prefixA.append (wrapper_in_complete branchA)
  have walkB := prefixB.append (wrapper_in_complete branchB)
  obtain ⟨ending, retA, retB, returnCount⟩ := profile_return_paired fast false ra rb retpcA retpcB
    (walkA.keeps_code ⟨codeA.code, codeA.separate⟩ imageA) (walkB.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
    codeA codeB routeA.live routeB.live (caller_return_target left walkA spA) (caller_return_target right walkB spB)
    (by rw [spA, spB, stack])
    (return_grants _ false ra routeA.live (caller_return_read left spA))
    (return_grants _ false rb routeB.live (caller_return_read right spB))
  have saveA : ra.mem = pushedMemory a 6 := routeA.memory.trans (caller_header_frame a left.live).2
  have saveB : rb.mem = pushedMemory b 6 := routeB.memory.trans (caller_header_frame b right.live).2
  have abiA := caller_return_abi left walkA spA routeA.live (fun _ => by rw [saveA]) false
  have abiB := caller_return_abi right walkB spB routeB.live (fun _ => by rw [saveB]) false
  have memoryA := (return_effect false ra routeA.live (caller_return_target left walkA spA)).2.2.2.1
  have memoryB := (return_effect false rb routeB.live (caller_return_target right walkB spB)).2.2.2.1
  obtain ⟨x, failA⟩ := schedule_rejection left (walkA.append (wrapper_in_complete retA)) envA abiA.1 abiA.2
    (fun p hit => by rw [memoryA, saveA]; exact capture_outside_frame left p (fun inside =>
      left.stackOutput p ⟨inside, hit⟩))
  obtain ⟨y, failB⟩ := schedule_rejection right (walkB.append (wrapper_in_complete retB)) envB abiB.1 abiB.2
    (fun p hit => by rw [memoryB, saveB]; exact capture_outside_frame right p (fun inside =>
      right.stackOutput p ⟨inside, hit⟩))
  exact ⟨_, x, y, failA, failB, by simp only [List.length_append, prefixCount, dispatchCount, returnCount]⟩

end Crypto.BlsG1Uncompress.X86_64
