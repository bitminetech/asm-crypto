import Proofs.KzgCellChallenge.X86DomainRights
import Proofs.KzgCellChallenge.X86WriteWord
import Proofs.HMACSHA256.X86FrameMemory

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (enteredFrame entered_frame_register entered_frame_stack entered_frame_pc
  entered_frame_live frame_saved_outside savedBase)

def framed (s : Cpu) := enteredFrame .key s
def countLoaded (s : Cpu) := run arguments (framed s)
def sized (s : Cpu) := run countCode (countLoaded s)
def headerStart (s : Cpu) := run countStores (sized s)

theorem framed_safe {image : Image} {base : Val} (c : Invocation image base) (p : Val)
    (away : ¬(frame c.cpu).Contains p) : (framed c.cpu).mem.read p = c.cpu.mem.read p := by
  have member : frame c.cpu ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by
    simp [exclusive]
  have valid := c.geometry.valid _ (List.mem_append_right _ member)
  have nonMember : ¬(regionSlice (frame c.cpu) 520 48).Contains p :=
    fun hit => away (regionSlice_inside _ _ _ valid (by change _ ≤ 568; decide) p hit)
  have saved : (regionSlice (frame c.cpu) 520 48).base = savedBase c.cpu := by
    change c.cpu.regs.get .rsp - 568#64 + 520#64 = c.cpu.regs.get .rsp - 48#64
    bv_omega
  apply frame_saved_outside
  rw [← saved]
  exact caller_outside_delta _ (regionSlice_valid _ _ _ valid (by change _ ≤ 568; decide)) _ nonMember

theorem framed_view {image : Image} {base : Val} (c : Invocation image base) : View c (framed c.cpu).mem := by
  refine ⟨?_⟩
  rintro p ⟨r, listed, here⟩
  have member : frame c.cpu ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by
    simp [exclusive]
  exact framed_safe c p (fun hit => c.geometry.readWrite _ member _ listed p ⟨hit, here⟩)

structure MetadataInputs {image : Image} {base : Val} (c : Invocation image base) (s : Cpu) : Prop where
  view : View c s.mem
  live : s.ms = none
  work : s.regs.get .r12 = c.cpu.regs.get .rdx
  request : s.regs.get .rbp = c.request.base
  result : s.regs.get .rbx = c.cpu.regs.get .rdi
  commitments : s.regs.get .r13 = BitVec.ofNat 64 c.args.commitments.size
  entries : s.regs.get .r14 = BitVec.ofNat 64 c.args.entries.size
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64

theorem counts_loaded {image : Image} {base : Val} (c : Invocation image base) :
    MetadataInputs c (countLoaded c.cpu) := by
  let f := framed c.cpu
  have live : f.ms = none := (entered_frame_live .key c.cpu).trans c.live
  have rsi : f.regs.get .rsi = c.request.base := (entered_frame_register .key c.cpu .rsi (by decide)).trans c.requestAddress
  have rdi : f.regs.get .rdi = c.cpu.regs.get .rdi := entered_frame_register .key c.cpu .rdi (by decide)
  have rdx : f.regs.get .rdx = c.cpu.regs.get .rdx := entered_frame_register .key c.cpu .rdx (by decide)
  have stack : f.regs.get .rsp = c.cpu.regs.get .rsp - 56#64 := by
    change (enteredFrame .key c.cpu).regs.get .rsp = _
    rw [entered_frame_stack, BitVec.sub_sub]
    rfl
  have memory := framed_view c
  have m : f.mem.readSize .q (f.regs.get .rsi) = BitVec.ofNat 64 c.args.commitments.size := by
    rw [rsi]
    have word : f.mem.readSize .q (c.request.base + 0#64) = BitVec.ofNat 64 c.args.commitments.size :=
      memory.requestWord 0
    simpa only [BitVec.add_zero] using word
  have n : f.mem.readSize .q (f.regs.get .rsi + 16#64) = BitVec.ofNat 64 c.args.entries.size := by
    rw [rsi]
    exact memory.requestWord 2
  change MetadataInputs c (run arguments f)
  rw [arguments_effect _ live]
  exact ⟨memory, live, by simp [argumentState, Regs.get_set_ne, Regs.get_set_same, rdx],
    by simp [argumentState, Regs.get_set_ne, Regs.get_set_same, rsi],
    by simp [argumentState, Regs.get_set_ne, Regs.get_set_same, rdi],
    by simp [argumentState, Regs.get_set_ne, Regs.get_set_same, m],
    by simp [argumentState, Regs.get_set_ne, Regs.get_set_same, n],
    by simp [argumentState, Regs.get_set_ne, Regs.get_set_same, stack]⟩

theorem count_register (s : Cpu) (live : s.ms = none) (r : GPR) (ax : r ≠ .rax) (cx : r ≠ .rcx) :
    (run countCode s).regs.get r = s.regs.get r := by
  simp only [countCode, run, List.foldl_cons, List.foldl_nil]
  rw [step_imulr .q .rax (.reg .r13) (some 48#64) live (by decide) rfl]
  dsimp only
  rw [step_imulr .q .rcx (.reg .r14) (some 2112#64) (by exact live) (by decide) rfl]
  dsimp only
  rw [step_lea .q .rax {base := some .rax, index := some .rcx, disp := 48#64} (by exact live) rfl]
  simp [Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.undefBit, Regs.get_set_ne, Ne.symm ax, Ne.symm cx]

theorem sized_args {image : Image} {base : Val} (c : Invocation image base) :
    MetadataInputs c (sized c.cpu) := by
  let s := countLoaded c.cpu
  have h := counts_loaded c
  have count := arithmetic s h.live
  have keep (r : GPR) (ax : r ≠ .rax) (cx : r ≠ .rcx) : (sized c.cpu).regs.get r = s.regs.get r :=
    count_register s h.live r ax cx
  exact ⟨count.mem.symm ▸ h.view, count.live.trans h.live,
    (keep _ (by decide) (by decide)).trans h.work, (keep _ (by decide) (by decide)).trans h.request,
    (keep _ (by decide) (by decide)).trans h.result, (keep _ (by decide) (by decide)).trans h.commitments,
    (keep _ (by decide) (by decide)).trans h.entries, count.stack.trans h.stack⟩

theorem sized_count {image : Image} {base : Val} (c : Invocation image base) :
    (sized c.cpu).regs.get .rax = BitVec.ofNat 64 (48 + 48 * c.args.commitments.size + 2112 * c.args.entries.size) := by
  have h := counts_loaded c
  change (run countCode (countLoaded c.cpu)).regs.get .rax = _
  rw [(arithmetic _ h.live).value, h.commitments, h.entries]
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]
  bv_omega

theorem metadata_memory {image : Image} {base : Val} (c : Invocation image base) :
    let work := c.cpu.regs.get .rdx
    let count := BitVec.ofNat 64 (48 + 48 * c.args.commitments.size + 2112 * c.args.entries.size)
    (headerStart c.cpu).mem = (((sized c.cpu).mem.writeSize .q (work + 16#64) count).writeSize .q work
      (BitVec.ofNat 64 (inputExtent c.args.commitments.size c.args.entries.size))).writeSize .q (work + 8#64) 24#64 := by
  have h := sized_args c
  dsimp only
  rw [headerStart, (count_stores _ h.live).1]
  simp only [countMemory, h.work, sized_count]
  congr 2
  simp only [inputExtent, BitVec.ofNat_add]
  bv_omega

theorem metadata_state {image : Image} {base : Val} (c : Invocation image base) :
    MetadataInputs c (headerStart c.cpu) := by
  let work := c.args.work (c.cpu.regs.get .rdx)
  let t := sized c.cpu
  let value := BitVec.ofNat 64 (48 + 48 * c.args.commitments.size + 2112 * c.args.entries.size)
  let size := BitVec.ofNat 64 (inputExtent c.args.commitments.size c.args.entries.size)
  have h := sized_args c
  have effect := count_stores t h.live
  have member : work ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) :=
    by simp [work, exclusive]
  have room (o : Nat) (fits : o ≤ 16) : o + 8 ≤ work.bytes := by
    change _ ≤ workExtent _ _
    unfold workExtent inputExtent
    omega
  have one := (h.view.writeWord member 16 (room _ (by decide)) value).1
  have two := (one.writeWord member 0 (room _ (by decide)) size).1
  have three := (two.writeWord member 8 (room _ (by decide)) 24#64).1
  have view : View c (headerStart c.cpu).mem := by
    rw [metadata_memory c]
    simpa only [BitVec.add_zero] using three
  have keep (r : GPR) (away : r ≠ .rax) : (headerStart c.cpu).regs.get r = t.regs.get r :=
    effect.2.2.2 r away
  exact ⟨view, effect.2.2.1,
    (keep _ (by decide)).trans h.work, (keep _ (by decide)).trans h.request,
    (keep _ (by decide)).trans h.result, (keep _ (by decide)).trans h.commitments,
    (keep _ (by decide)).trans h.entries, (keep _ (by decide)).trans h.stack⟩

end Crypto.Kzg.CellChallenge.X86_64
