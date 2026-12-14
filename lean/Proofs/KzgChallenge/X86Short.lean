import Proofs.KzgChallenge.X86Schedule
import Proofs.KzgChallenge.X86Reject
import Proofs.KzgChallenge.X86PublicLocal

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte savedReg platformState)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay LinkedSchedule)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority saveCode savedBase entered_frame_pc entered_frame_stack
  entered_frame_live entered_frame_register rangeEvents returnCode frame_prologue_events frame_return_events)
open Crypto.Keccak256 (byteLength)
open Qualified (guardCode rejectCode rejectOps)

def allocation (s : Cpu) : Region := ⟨s.regs.get .rdx, (s.mem.readSize .q (s.regs.get .rdx)).toNat⟩

def shortShared (image : Image) (base : Val) (s : Cpu) : List Region :=
  [blobRegion s, commitmentRegion s, resultRegion s, capacityRegion s, allocation s, linkage s, codeRegion image base]

def shortScope (image : Image) (base : Val) (s : Cpu) : BorrowScope where
  shared p := ∃ r ∈ shortShared image base s, r.Contains p
  exclusive p := (savedRegion s).Contains p

structure Short (image : Image) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  direction : cpu.flags.df = false
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  availableStack : 56 ≤ (cpu.regs.get .rsp).toNat
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  header : 8 ≤ (allocation cpu).bytes
  short : (allocation cpu).bytes < 131240
  valid : ∀ r ∈ shortShared image base cpu, r.Valid
  validStack : (savedRegion cpu).Valid
  disjoint : ∀ r ∈ shortShared image base cpu, (savedRegion cpu).Disjoint r
  canonicalData : ∀ p, (shortScope image base cpu).protected p → canonical p = true
  grants : ScopedAuthority (shortScope image base cpu) authority
  readable : ∀ p, (shortScope image base cpu).protected p → authority.readable p
  writable : ∀ p, (savedRegion cpu).Contains p → authority.writable p
  text : CodeAuthority (chunks image) base authority
  loaded : Crypto.X86_64.FieldReplay.loaded (chunks image) base cpu

namespace Short
variable {image : Image} {base : Val}

theorem header_outside (c : Short image base) :
    ∀ j < 8, 48 ≤ (c.cpu.regs.get .rdx + BitVec.ofNat 64 j - savedBase c.cpu).toNat := by
  intro j hj
  have m : capacityRegion c.cpu ∈ shortShared image base c.cpu := by simp [shortShared]
  have hit := caller_region_contains_offset _ (c.valid _ m) j hj
  exact caller_outside_delta _ c.validStack _ (fun h => c.disjoint _ m _ ⟨h, hit⟩)

theorem saved_readable (c : Short image base) (j : Nat) (hj : j < 56) :
    canonical (savedBase c.cpu + BitVec.ofNat 64 j) = true ∧
      c.authority.readable (savedBase c.cpu + BitVec.ofNat 64 j) := by
  have h : (shortScope image base c.cpu).protected (savedBase c.cpu + BitVec.ofNat 64 j) := by
    by_cases small : j < 48
    · exact .inr (caller_region_contains_offset _ c.validStack _ small)
    have link : linkage c.cpu ∈ shortShared image base c.cpu := by simp [shortShared]
    have addr : savedBase c.cpu + BitVec.ofNat 64 j = c.cpu.regs.get .rsp + BitVec.ofNat 64 (j - 48) := by
      unfold savedBase
      conv_lhs => rw [show j = 48 + (j - 48) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [show BitVec.ofNat 64 48 = 48#64 from rfl, BitVec.sub_add_cancel]
    rw [addr]
    exact .inl ⟨_, link, caller_region_contains_offset _ (c.valid _ link) _ (by change _ < 8; omega)⟩
  exact ⟨c.canonicalData _ h, c.readable _ h⟩

def checked (s : Cpu) : Cpu := X86.run guardCode (framed s)
def mark : Instr := ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩
def marked (s : Cpu) : Cpu := X86.step mark (checked s)

theorem destination (c : Short image base) : canonical (c.cpu.rip + 164#64) = true := by
  rw [c.pc]
  exact (c.text.code 164 (by rw [chunk_span]; decide)).1

theorem branch (c : Short image base) :
    (checked c.cpu).rip = base + 164#64 ∧ (checked c.cpu).ms = none ∧
      (checked c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 56#64 := by
  have live := (entered_frame_live .key c.cpu).trans c.live
  have advance : (framed c.cpu).rip + 150#64 = c.cpu.rip + 164#64 := by
    rw [framed, entered_frame_pc, BitVec.add_assoc]; rfl
  have cap : (framed c.cpu).mem.readSize .q ((framed c.cpu).regs.get .rdx) =
      c.cpu.mem.readSize .q (c.cpu.regs.get .rdx) := by
    rw [framed, entered_frame_register .key c.cpu .rdx (by decide)]
    exact Qualified.saved_read c.cpu _ c.header_outside
  have take := Qualified.guard_effect (framed c.cpu) live (by rw [advance]; exact c.destination)
  have small : (c.cpu.mem.readSize .q (c.cpu.regs.get .rdx)).toNat < 131240 := c.short
  rw [cap, if_pos small] at take
  unfold checked
  rw [take]
  refine ⟨advance.trans (by rw [c.pc]), live, ?_⟩
  change (framed c.cpu).regs.get .rsp = _
  rw [framed, entered_frame_stack, BitVec.sub_sub]; rfl

theorem post_status (c : Short image base) :
    (marked c.cpu).rip = base + 169#64 ∧ (marked c.cpu).ms = none ∧
    (marked c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 56#64 := by
  obtain ⟨pc, live, stack⟩ := c.branch
  rw [marked, mark, Qualified.set_status _ live]
  refine ⟨?_, live, ?_⟩
  · change (checked c.cpu).rip + 5#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  · change ((checked c.cpu).regs.set .rax 1#64).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), stack]

def events (c : Short image base) :=
  rangeEvents (saveCode .key) c.cpu ++ rangeEvents guardCode (framed c.cpu) ++
    rangeEvents rejectCode (checked c.cpu)

theorem serial (c : Short image base) :
    LinkedReplay (family image base) c.authority c.cpu c.events (X86.run rejectOps c.cpu) := by
  have ready : Ready c.authority c.cpu (saveCode .key) := by
    refine save_ready c.text c.pc c.live c.direction ?_
    intro i hi
    have hit := caller_region_contains_offset _ c.validStack i hi
    exact ⟨c.canonicalData _ (.inr hit), c.writable _ hit⟩
  obtain ⟨_, enter, _, rfl⟩ := replay_sequence (checked_entry_parts image).1
    (by rw [c.pc]; simp) c.text c.loaded ready
  rw [save_effect image _ c.live] at enter
  have pc : (framed c.cpu).rip = base + 14#64 := by rw [framed, entered_frame_pc, c.pc]; rfl
  have live : (framed c.cpu).ms = none := (entered_frame_live .key c.cpu).trans c.live
  have granted : Ready c.authority (framed c.cpu) guardCode := by
    apply capacity_ready _ c.text pc live
    rintro _ ⟨i, hi, rfl⟩
    have m : capacityRegion c.cpu ∈ shortShared image base c.cpu := by simp [shortShared]
    have h : (shortScope image base c.cpu).shared (c.cpu.regs.get .rdx + BitVec.ofNat 64 i) :=
      ⟨_, m, caller_region_contains_offset _ (c.valid _ m) _ hi⟩
    exact ⟨c.canonicalData _ (.inl h), c.readable _ (.inl h)⟩
  obtain ⟨_, check, _, rfl⟩ := replay_sequence (checked_capacity_paths image).1 pc
    c.text (enter.keeps_code c.text c.loaded) granted
  have front : LinkedReplay (family image base) c.authority c.cpu _ (checked c.cpu) := enter.append check
  have df : (checked c.cpu).flags.df = false :=
    (congrArg (fun x => x.2.2.2.2.2) front.keeps_platform).trans c.direction
  have markedDF : (marked c.cpu).flags.df = false := by
    rw [marked, mark, Qualified.set_status _ c.branch.2.1]; exact df
  have last : Ready c.authority (checked c.cpu) rejectCode := by
    refine ⟨c.branch.2.1, ⟨[], rfl, text_byte c.text (off := 164) (len := 5) c.branch.1
      (by rw [chunk_span]; decide), by simp⟩, ?_⟩
    have legal := restore_ready c.cpu (marked c.cpu) c.text c.saved_readable
      c.post_status.1 c.post_status.2.2 c.post_status.2.1 markedDF
    rw [return_decoded] at legal
    exact legal
  obtain ⟨_, leave, _, rfl⟩ := replay_sequence (checked_capacity_paths image).2.2 c.branch.1
    c.text (front.keeps_code c.text c.loaded) last
  have shape : X86.run rejectOps c.cpu = X86.run rejectCode (checked c.cpu) := by
    change X86.run rejectCode (X86.run guardCode (X86.run (saveCode .key) c.cpu)) = _
    rw [save_effect image _ c.live]; rfl
  rw [shape]
  exact front.append leave

#print axioms serial
end Short
end Crypto.Kzg.Challenge.X86_64
