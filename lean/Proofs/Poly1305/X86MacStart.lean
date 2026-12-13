import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86TraceFragment
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (DataByte Event byteView byteView_read64)
open Crypto.ChaCha20 (readBytes)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256 (EncodedByteList copy_offset_distance)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses enteredFrame pushedMemory savedBase
  frame_saved_outside saveSlots saveRegister run_save_registers)
open Crypto.Keccak256 (byteLength)
open Crypto.Reference (ByteList)
open EthLib.Cryptography.ChaCha20Poly1305 (Key)

def macRoutines : List CallRoutine := [.authenticate, .initialize, .absorb, .emit]
def linkedRegion (base : Word) (r : CallRoutine) : Region :=
  ⟨routineAddress base r, byteLength (routineInstructions r)⟩
def macKeyRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def macMessageRegion (s : Cpu) (m : ByteList) : Region := ⟨s.regs.get .rsi, m.size⟩
def macHeaderRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 24⟩
def macPayloadRegion (s : Cpu) (m : ByteList) : Region :=
  ⟨s.regs.get .rsi + BitVec.ofNat 64 m.offset, m.bytes.size⟩
def macTagRegion (s : Cpu) : Region := ⟨s.regs.get .rdx, 16⟩
def macStackRegion (s : Cpu) : Region := ⟨s.regs.get .rsp - 232#64, 232⟩
def macLinkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def macScope (base : Word) (s : Cpu) (m : ByteList) : BorrowScope where
  shared p := (macKeyRegion s).Contains p ∨ (macHeaderRegion s).Contains p ∨
    (macPayloadRegion s m).Contains p ∨ (macLinkRegion s).Contains p ∨
    ∃ r ∈ macRoutines, (linkedRegion base r).Contains p
  exclusive p := (macStackRegion s).Contains p ∨ (macTagRegion s).Contains p

structure MacInvocation (base : Word) where
  cpu : Cpu
  pc : cpu.rip = routineAddress base .authenticate
  live : cpu.ms = none
  authority : Authority
  code : ∀ r ∈ macRoutines, loaded (routineInstructions r) (routineAddress base r) cpu
  codeGrants : ∀ r ∈ macRoutines, CodeAuthority (routineInstructions r) (routineAddress base r) authority
  codeExtent : ∀ r ∈ macRoutines, (linkedRegion base r).Valid
  stackAlign : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  key : Key
  message : ByteList
  keyEncoding : readBytes (byteView cpu.mem) (macKeyRegion cpu).base 32 = key
  layout : message.WellFormed
  encoded : EncodedByteList (byteView cpu.mem) (macMessageRegion cpu message).base message
  keyExtent : (macKeyRegion cpu).Valid
  messageExtent : (macMessageRegion cpu message).Valid
  stackExtent : (macStackRegion cpu).Valid
  tagExtent : (macTagRegion cpu).Valid
  linkExtent : (macLinkRegion cpu).Valid
  stackKey : (macStackRegion cpu).Disjoint (macKeyRegion cpu)
  stackMessage : (macStackRegion cpu).Disjoint (macMessageRegion cpu message)
  stackTag : (macStackRegion cpu).Disjoint (macTagRegion cpu)
  stackLink : (macStackRegion cpu).Disjoint (macLinkRegion cpu)
  tagKey : (macTagRegion cpu).Disjoint (macKeyRegion cpu)
  tagMessage : (macTagRegion cpu).Disjoint (macMessageRegion cpu message)
  tagLink : (macTagRegion cpu).Disjoint (macLinkRegion cpu)
  stackCode : ∀ r ∈ macRoutines, (macStackRegion cpu).Disjoint (linkedRegion base r)
  tagCode : ∀ r ∈ macRoutines, (macTagRegion cpu).Disjoint (linkedRegion base r)
  keyRead : ∀ p, (macKeyRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  headerRead : ∀ p, (macHeaderRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  payloadRead : ∀ p, (macPayloadRegion cpu message).Contains p → canonical p = true ∧ authority.readable p
  tagWrite : ∀ p, (macTagRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  stackRead : ∀ p, (macStackRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  stackWrite : ∀ p, (macStackRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  linkRead : ∀ p, (macLinkRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  permissionScope : ScopedAuthority (macScope base cpu message) authority

def macWorkspace (s : Cpu) : Word := callerStack s 104#64

theorem mac_workspace (s : Cpu) : macWorkspace s = (macStackRegion s).base + 80#64 := by
  simp only [macWorkspace, callerStack, macStackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem mac_saved_base (s : Cpu) : savedBase s = (macStackRegion s).base + 184#64 := by
  simp only [savedBase, macStackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem MacInvocation.stack_write {base : Word} (call : MacInvocation base) (i : Nat) (fits : i < 232) :
    let p := (macStackRegion call.cpu).base + BitVec.ofNat 64 i
    canonical p = true ∧ call.authority.writable p :=
  call.stackWrite _ (caller_region_contains_offset _ call.stackExtent _ fits)

theorem MacInvocation.stack_read {base : Word} (call : MacInvocation base) (i : Nat) (fits : i < 232) :
    let p := (macStackRegion call.cpu).base + BitVec.ofNat 64 i
    canonical p = true ∧ call.authority.readable p :=
  call.stackRead _ (caller_region_contains_offset _ call.stackExtent _ fits)

theorem mac_frame_outside (s : Cpu) (p : Word) (outside : 232 ≤ (p - (macStackRegion s).base).toNat) :
    (pushedMemory s 6).read p = s.mem.read p := by
  have preserved : 48 ≤ (p - savedBase s).toNat := by
    rw [mac_saved_base, copy_offset_distance _ _ 184 (by omega)]
    omega
  simpa only [Crypto.HMACSHA256.X86_64.frame_saved_memory] using frame_saved_outside .entry s p preserved

theorem MacInvocation.frame_header {base : Word} (call : MacInvocation base) :
    EncodedByteList (byteView (pushedMemory call.cpu 6)) (call.cpu.regs.get .rsi) call.message :=
  call.encoded.preserved call.layout (Nat.le_refl _) call.messageExtent (fun p inside => by
    have untouched := mac_frame_outside call.cpu p (caller_outside_delta _ call.stackExtent p
      (fun hit => call.stackMessage p ⟨hit, inside⟩))
    simp only [byteView, Arm64.Memory.ofFn, untouched])

theorem LinkedReplay.fragment {base : Word} {routines : List CallRoutine} {s t : Cpu} {a : Authority}
    {first : List Event} (prior : LinkedReplay routines base a s first t) {r : CallRoutine}
    {off : Nat} {ops : List Instr} (member : r ∈ routines)
    (checked : checkFragment (routineInstructions r) off ops = true)
    (pc : t.rip = routineAddress base r + BitVec.ofNat 64 off)
    (code : loaded (routineInstructions r) (routineAddress base r) s)
    (grants : CodeAuthority (routineInstructions r) (routineAddress base r) a)
    (data : DataGrants a ops t) (live : (execute ops t).ms = none) :
    ∃ events, LinkedReplay routines base a s (first ++ events) (execute ops t) ∧
      Replay (routineInstructions r) (routineAddress base r) a t ops events (execute ops t) := by
  obtain ⟨events, run⟩ := fragment_replay checked pc (prior.keeps_code grants code) grants data live
  exact ⟨events, prior.append (run.linked member), run⟩

theorem push_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (safe : ∀ i < 8 * slots.length, ∀ j < 8, i % 8 = 0 →
      let p := s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j
      canonical p = true ∧ a.writable p) :
    DataGrants a (slots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot more ih =>
    let inst : Instr := ⟨.push .q (.reg slot.1), slot.2⟩
    have effect : step inst s = saveRegister s slot := by
      change step ⟨.push .q (.reg slot.1), slot.2⟩ s = _
      rw [step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Value.trunc_q, Size.bytes]
    change DataGrants a (inst :: _) s
    refine ⟨⟨[⟨true, s.regs.get .rsp - 8#64, 8⟩], rfl, ?_⟩, ?_⟩
    · intro access hit p inside
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j, hj, rfl⟩ := inside
      exact safe 0 (by simp) j hj rfl
    · rw [effect]
      apply ih (saveRegister s slot) (by exact live)
      intro i hi j hj aligned
      have next := safe (i + 8) (by simp; omega) j hj (by omega)
      simpa only [saveRegister, Regs.get_set_same, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm 8] using next

private theorem mac_enter_grants {base : Word} (call : MacInvocation base) :
    DataGrants call.authority (callerEnter 104#64 4) call.cpu := by
  rw [callerEnter, data_grants_append]
  refine ⟨push_grants _ _ _ call.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  intro i hi j hj _
  have limit : i < 48 := by exact hi
  have dst : call.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      (macStackRegion call.cpu).base + BitVec.ofNat 64 (224 - i + j) := by
    change call.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      call.cpu.regs.get .rsp - 232#64 + BitVec.ofNat 64 (224 - i + j)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [dst]
  exact call.stack_write _ (by omega)

private theorem mac_header_grants {base : Word} (call : MacInvocation base) (s : Cpu)
    (live : s.ms = none) (rsi : s.regs.get .rsi = call.cpu.regs.get .rsi) :
    DataGrants call.authority macHeader s := by
  have extent : (macHeaderRegion call.cpu).Valid := by
    have valid := call.messageExtent
    change (call.cpu.regs.get .rsi).toNat + call.message.size ≤ 2 ^ 64 at valid
    change (call.cpu.regs.get .rsi).toNat + 24 ≤ 2 ^ 64
    obtain ⟨_, _, _, _⟩ := call.layout
    omega
  have read (i : Nat) (fit : i + 8 ≤ 24) (a : DataAccess)
      (hit : a ∈ [⟨false, call.cpu.regs.get .rsi + BitVec.ofNat 64 i, 8⟩])
      (p : Word) (inside : DataByte a p) :
      canonical p = true ∧ (if a.write then call.authority.writable p else call.authority.readable p) := by
    obtain rfl := List.mem_singleton.mp hit
    obtain ⟨j, hj, rfl⟩ := inside
    change j < 8 at hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.headerRead _ (caller_region_contains_offset _ extent _ (by change i + j < 24; omega))
  simp only [macHeader, DataGrants]
  refine ⟨⟨[], rfl, by simp⟩, ⟨_, ?_, read 8 (by decide)⟩, ⟨[], rfl, by simp⟩,
    ⟨_, ?_, read 16 (by decide)⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · rw [move_effect _ _ _ live]
    simp (config := {decide := true}) [localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      loadWord, fromReg, Ea.addr, Ea.offset, rsi, BitVec.add_comm]
  · rw [move_effect _ _ _ live, load_word_effect _ _ _ _ _ (by exact live)]
    simp (config := {decide := true}) [addReg, step_add_reg_reg, Live, live, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, loadWord, fromReg, Ea.addr, Ea.offset, rsi, BitVec.add_comm]

structure MacHeaderState (base : Word) (call : MacInvocation base) (out : Cpu) : Prop where
  pc : out.rip = callPC base .macInit
  live : out.ms = none
  stack : out.regs.get .rsp = macWorkspace call.cpu
  key : out.regs.get .rdi = (macKeyRegion call.cpu).base
  state : out.regs.get .rsi = macWorkspace call.cpu
  target : out.regs.get .r12 = (macTagRegion call.cpu).base
  source : out.regs.get .rbp = (macPayloadRegion call.cpu call.message).base
  count : out.regs.get .r13 = BitVec.ofNat 64 call.message.bytes.size
  memory : out.mem = pushedMemory call.cpu 6

def startObservations (s : Cpu) : List Event :=
  observations (callerEnter 104#64 4) s ++ observations macHeader (execute (callerEnter 104#64 4) s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem mac_start {base : Word} (call : MacInvocation base) :
    ∃ out events, LinkedReplay macRoutines base call.authority call.cpu events out ∧
      events.length = 14 ∧ MacHeaderState base call out ∧ events = startObservations call.cpu := by
  let s := call.cpu
  let entered := execute (callerEnter 104#64 4) s
  have exec := caller_enter_execution s 104#64 4 call.live
  obtain ⟨live, pc, regs, memory⟩ := entered_caller_state s 104#64 4
  have init : entered.ms = none := by rw [show entered = _ from exec, live]; exact call.live
  have mem : entered.mem = pushedMemory s 6 := by rw [show entered = _ from exec, memory]
  have stack : entered.regs.get .rsp = macWorkspace s := by
    rw [show entered = _ from exec, regs, Regs.get_set_same]
    rfl
  have keeps (r : GPR) (ne : r ≠ .rsp) : entered.regs.get r = s.regs.get r := by
    rw [show entered = _ from exec, regs]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm ne)
  have next : entered.rip = routineAddress base .authenticate + 14#64 := by
    rw [show entered = _ from exec, pc, show s.rip = _ from call.pc]
    rfl
  have member : CallRoutine.authenticate ∈ macRoutines := by simp [macRoutines]
  have code := call.code .authenticate member
  have grants := call.codeGrants .authenticate member
  obtain ⟨front, prologue⟩ := fragment_replay caller_frames_checked.1
    (by simpa only [BitVec.add_zero] using call.pc) code grants (mac_enter_grants call) init
  have prior := prologue.linked (r := .authenticate) member
  have spec := mac_header_effect entered init
  obtain ⟨last, both, header⟩ := prior.fragment member mac_fragments_checked.1 next code grants
    (mac_header_grants call entered init (keeps .rsi (by decide))) spec.2.1
  obtain ⟨moved, running, outMem, outStack, ptr, count, tag, state, key⟩ := spec
  refine ⟨_, front ++ last, both, ?_, ⟨?_, running, outStack.trans stack, key.trans (keeps .rdi (by decide)),
    state.trans stack, tag.trans (keeps .rdx (by decide)), ?_, ?_, outMem.trans mem⟩, by rw [prologue.observations_eq, header.observations_eq]; rfl⟩
  · rw [List.length_append, prologue.event_count, header.event_count]
    decide +kernel
  · rw [moved, next, BitVec.add_assoc]
    rfl
  · rw [ptr, keeps .rsi (by decide), mem, byteView_read64, call.frame_header.offset]
    rfl
  · rw [count, keeps .rsi (by decide), mem, byteView_read64, call.frame_header.count]

end Crypto.Poly1305.X86_64
