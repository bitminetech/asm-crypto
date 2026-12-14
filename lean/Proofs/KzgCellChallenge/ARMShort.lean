import Proofs.KzgCellChallenge.ARMEntry

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.CellChallenge.ARM64.Qualified

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256.ARM64 (frameMem saveCode restoreCode enter_code decodedEvents
  frameReturnEvents restore_code_events savedRegister writeWords_word writeWords_canRead)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFp12Mul.ARM64 (view code_view view_scoped restore_linked_path)
open Crypto.Kzg.Challenge.ARM64 (keepPlatformRegister)

variable {image : Image} {base : Word}

def shortShared (c : Entry base) : List Region :=
  c.request.shared ++ [⟨base, 412⟩, ⟨c.cpu.readReg64 .x1, c.extent⟩, ⟨c.cpu.readReg64 .x2, 32⟩]

def shortScope (c : Entry base) : BorrowScope where
  shared p := ∃ r ∈ shortShared c, r.Contains p
  exclusive p := (Crypto.HMACSHA256.stackRegion c.cpu.sp 96).Contains p

structure Short (image : Image) (base : Word) extends Entry base where
  insufficient : extent < toEntry.need
  front : Front image toEntry (shortScope toEntry)
  separate : ∀ p, (shortScope toEntry).shared p → ¬(shortScope toEntry).exclusive p

def marked (s : State) := runDecoded shortOps (checked s)
def rejected (s : State) := runDecoded (restoreCode 96#64) (marked s)
def failureEvents (base sp lr : Word) : List InstructionObservation :=
  let pc := base + 84#64
  let top := sp - 96#64
  [⟨pc, pc + 4#64, top, top, []⟩, ⟨pc + 4#64, base + 384#64, top, top, []⟩] ++
    frameReturnEvents (base + 384#64) top 96#64 lr

theorem reject_events (s : State) (h : EntryGrants s)
    (pc : s.pc = base) (pos : (checked s).pc = s.pc + 84#64)
    (exitPC : (marked s).pc = s.pc + 384#64) :
    decodedEvents shortOps (checked s) ++ decodedEvents (restoreCode 96#64) (marked s) =
    failureEvents base s.sp (s.readReg64 .lr) := by
  have st := (after_check s h).2.2.2.2.1
  have sp : (marked s).sp = s.sp - 96#64 := st
  have mem : (marked s).mem = frameMem s 96#64 := (after_check s h).2.2.2.2.2.1
  have aligned : (marked s).spAligned = true := by rw [State.spAligned, sp, h.frameAligned]; rfl
  have read (i : Fin 12) : (marked s).mem.canRead ((marked s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [sp, mem]
    exact writeWords_canRead _ _ _ _ _ _ (h.frameRead i)
  have link : (frameMem s 96#64).read64 (s.sp - 96#64 + 8#64) = s.readReg64 .lr :=
    writeWords_word s.mem (s.sp - 96#64) (fun i => s.readReg64 (savedRegister i)) 12 1 (by decide) (by decide)
  have pair : decodedEvents shortOps (checked s) =
      [⟨(checked s).pc, (checked s).pc + 4#64, (checked s).sp, (checked s).sp, []⟩,
       ⟨(checked s).pc + 4#64, (marked s).pc, (checked s).sp, (checked s).sp, []⟩] := rfl
  rw [pair, restore_code_events _ _ aligned read, exitPC, pos, st, sp, mem, link, pc]
  rfl

noncomputable def Short.events (c : Short image base) : List InstructionObservation :=
  initialEvents (c.toEntry.small (shortScope c.toEntry)) ++ failureEvents base c.cpu.sp (c.cpu.readReg64 .lr)

theorem Short.count (c : Short image base) : c.events.length = 30 := by
  rw [events, List.length_append, initial_count]; rfl

theorem Short.path (c : Short image base) :
    let s := c.toEntry.small (shortScope c.toEntry)
    let last := rejected s
    LinkedExecution (programs image base) s c.events last ∧ last.pc = s.readReg64 .lr ∧
    last.sp = s.sp ∧ last.status = .Running ∧ last.readReg64 .x0 = 1#64 ∧
    ∀ i : Fin 12, last.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) := by
  let s := c.toEntry.small (shortScope c.toEntry)
  have h := c.front.grants
  have small : (s.mem.read64 (s.readReg64 .x1)).toNat < (required s).toNat := by
    unfold s; rw [Entry.capacity, Entry.threshold]; exact c.insufficient
  have fail := short_execution s h small
  dsimp only at fail
  rw [show runDecoded (saveCode 96#64) s = framed s from
    enter_code _ _ h.aligned h.frameAligned h.frameWrite] at fail
  obtain ⟨pos, exitPC, status, returned, stack, _, live, saved⟩ := fail
  have first := c.front.linked
  have loaded := first.keeps_code (code_view c.front.loaded c.front.codeHeld)
  have baseEq : base + 64#64 - 64#64 = s.pc := (BitVec.add_sub_cancel _ _).trans c.pc.symm
  have active : (marked s).status = .Running := (after_check s h).2.2.2.2.2.2.trans c.running
  have one := run_piece (base := base + 64#64) (image := image) .short (checked s)
    (by rw [baseEq]; exact pos) loaded active
  have two := run_piece (base := base + 64#64) (image := image) .exit (marked s)
    (by rw [baseEq]; exact exitPC) (one.keeps_code loaded) (live.trans c.running)
  refine ⟨?_, returned, stack, live.trans c.running, status, saved⟩
  have t := reject_events (base := base) s h c.pc pos exitPC
  change LinkedExecution _ s (initialEvents s ++ failureEvents base s.sp (s.readReg64 .lr)) (rejected s)
  rw [← t]
  exact first.append (one.append two)

structure Short.Result (c : Short image base) (out : State) : Prop where
  status : out.readReg64 .x0 = 1#64
  insufficient : c.extent < c.toEntry.need
  returned : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  unchanged : ∀ p, (shortScope c.toEntry).shared p → out.mem.cells p = c.cpu.mem.cells p

theorem Short.execute (c : Short image base) (env : BorrowEnvironment (shortScope c.toEntry) (fun _ => True)) :
    ∃ out, LinkedSchedule (programs image base) env 0 c.cpu c.events out ∧ Short.Result c out ∧
      ∀ e ∈ c.events, CallAccess (shortScope c.toEntry) (observedAccessEvent e) := by
  let s := c.toEntry.small (shortScope c.toEntry)
  let last := rejected s
  obtain ⟨path, returned, stack, live, status, saved⟩ := c.path
  have owned := path.borrowed_accesses (view_scoped (shortScope c.toEntry) c.cpu.mem)
  obtain ⟨serial, ran, exactView, frame⟩ :=
    restore_linked_path (scope := shortScope c.toEntry) path c.cpu rfl
  obtain ⟨out, scheduled, cpu, cells⟩ := ran.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  have projection : CPUProjection last = CPUProjection out := by
    change CPUProjection (rejected _) = _
    rw [exactView]; exact cpu
  have regs := decoded_register_frame keepPlatformRegister
    (saveCode 96#64 ++ (checkOps ++ (shortOps ++ restoreCode 96#64))) s (by decide +kernel)
  have h := c.front.grants
  simp only [Crypto.Poly1305.ARM64.run_append, show runDecoded (saveCode 96#64) s = framed s from
    enter_code _ _ h.aligned h.frameAligned h.frameWrite] at regs
  have reg (r : Arm64.Reg) : out.readReg64 r = last.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s => s.readReg64 r) projection).symm
  refine ⟨out, scheduled, ⟨(reg _).trans status, c.insufficient,
    (congrArg State.pc projection).symm.trans returned, (congrArg State.status projection).symm.trans live,
    ⟨?_, (congrArg State.sp projection).symm.trans stack, (congrArg State.vregs projection).symm.trans regs.vectors,
      (congrArg State.fpsr projection).symm.trans regs.fpsr,
      (congrArg State.tpidrEl0 projection).symm.trans regs.threadPointer⟩,
    fun p hold => (cells p (.inl hold)).symm.trans (frame p (c.separate p hold))⟩, owned⟩
  funext i
  unfold nonvolatile
  refine (reg _).trans ?_
  by_cases x18 : i.val = 0
  · rw [x18]; exact regs.regs 18#5 (by decide)
  · obtain ⟨j, eq⟩ := saved_index i x18
    rw [← eq]; exact saved j

#print axioms Short.execute
end Crypto.Kzg.CellChallenge.ARM64.Qualified
