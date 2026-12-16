import Proofs.KzgInterpolate.X86Tail
import Proofs.KzgFrInverse.X86Return
import Proofs.HMACSHA256.X86Return

set_option autoImplicit false

namespace Crypto.Kzg.Interpolate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess DataByte MemoryEffect savedReg platformState byteView_read64)
open Crypto.Kzg.FrInverse.X86_64 (execute_return)
open Crypto.Kzg.FrPow.X86_64 (region_data same_cell_of_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset returnCode returnSlots release_step releaseFrame
  popInstruction return_run restored_status)
open Crypto.ChaCha20.X86_64 (returnInstr)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted restore_grants)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.Keccak256 (byteLength)

private theorem return_grants {a : Authority} (bottom : Val) (off : Nat) (s : Cpu) (frame : Val)
    (live : s.ms = none) (stack : s.regs.get .rsp + frame = bottom + BitVec.ofNat 64 off)
    (aligned : off % 8 = 0)
    (rights : ∀ j, off ≤ j → j % 8 = 0 → j + 8 ≤ off + 56 →
      DataPermitted a ⟨false, bottom + BitVec.ofNat 64 j, 8⟩) :
    DataGrants a (returnCode frame 4) s := by
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  change DataGrants a (returnSlots.map popInstruction ++ [returnInstr])
    (step ⟨.bin .add .q (.reg .rsp) (.imm frame), 4⟩ s)
  rw [release_step s frame 4 live]
  have atFrame : (releaseFrame s frame 4).regs.get .rsp = bottom + BitVec.ofNat 64 off := by
    simpa only [releaseFrame, Regs.get_set_same] using stack
  exact restore_grants returnSlots bottom off _ live atFrame (by decide) aligned rights


private theorem granted_observations {authority : Authority} {code : List Instr} {s : Cpu}
    (same : ∀ i ∈ code, ∀ u, Crypto.Poly1305.X86_64.localAccesses u i = Crypto.HMACSHA256.X86_64.localAccesses u i)
    (grants : DataGrants authority code s) :
    ∀ e ∈ observations code s, ∀ a ∈ e.2.2, ∀ p, DataByte a p →
      canonical p = true ∧ (if a.write then authority.writable p else authority.readable p) := by
  induction code generalizing s with
  | nil => simp [observations, Crypto.HMACSHA256.X86_64.rangeEvents]
  | cons op rest ih =>
    obtain ⟨⟨data, obs, permit⟩, later⟩ := grants
    rw [same op List.mem_cons_self s] at obs
    intro e hit a member p byte
    rw [observations, Crypto.HMACSHA256.X86_64.rangeEvents, obs, Option.getD_some] at hit
    rcases List.mem_cons.mp hit with rfl | seen
    · exact permit a member p byte
    · exact ih (fun j selected => same j (List.mem_cons_of_mem _ selected)) later e seen a member p byte

private theorem finish_observes (i : Instr) (hit : i ∈ finishCode) (s : Cpu) :
    Crypto.Poly1305.X86_64.localAccesses s i = Crypto.HMACSHA256.X86_64.localAccesses s i := by
  simp only [finishCode, Crypto.HMACSHA256.X86_64.returnCode, Crypto.HMACSHA256.X86_64.returnSlots,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem Invocation.return_rights {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) (j : Nat)
    (above : 344 ≤ j) (aligned : j % 8 = 0) (fit : j + 8 ≤ 400) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.authority ⟨false, (frame s).base + BitVec.ofNat 64 j, 8⟩ := by
  by_cases owned : j + 8 ≤ 392
  · exact region_data c.authority (frame s) c.frame_valid false (fun p h => c.readable p (.inr (.inl h))) j 8 owned
  · have last : j = 392 := by omega
    subst j
    have address : (frame s).base + BitVec.ofNat 64 392 = (incoming s).base := by
      change s.regs.get .rsp - 392#64 + 392#64 = s.regs.get .rsp
      rw [BitVec.sub_add_cancel]
    rw [address, ← BitVec.add_zero (incoming s).base]
    exact region_data c.authority (incoming s) (c.fixedValid _ List.mem_cons_self) false
      (fun p h => c.readable p (.inl ⟨_, List.mem_cons_self, h⟩)) 0 8 (by change 0 + 8 ≤ 8; decide)

structure FinishRun {profile : Profile} {base : Val} {s reversed : Cpu} (c : Invocation profile base s) (env : Environment c)
    (tick : Nat) (trace : List Event) (out : Cpu) : Prop where
  ran : LinkedSchedule (family profile base) c.authority env tick reversed trace out
  accesses : ∀ e ∈ trace, CallAccess (scope profile base s) (ReportedAccess e.1 e.2.1 e.2.2)
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  status : out.regs.get .rax = 0
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  cells : KeepsBorrowed (scope profile base s) reversed.mem.read out.mem.read
  nativeTrace : trace = observations finishCode reversed

set_option maxHeartbeats 4500000 in
theorem Shifting.Run.returned {profile : Profile} {base : Val} {s u reversed : Cpu}
    {c : Invocation profile base s} {env : Environment c} {tick : Nat} {events : List Event}
    (a : Shifting c env u tick) (run : a.Run events reversed) :
    reversed.rip = base + 122#64 ∧ reversed.regs.get .rsp = s.regs.get .rsp - 56#64 ∧
      reversed.ms = none ∧ reversed.regs.get .rax = 0 := by
  refine ⟨run.pc.trans a.h.link,run.stack.trans ((congrArg (· + 8#64) a.h.stack).trans ?_),run.live,run.status⟩
  rw [childStack,show (64#64 : Val) = 56#64 + 8#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxHeartbeats 900000 in
theorem Shifting.Run.finish {profile : Profile} {base : Val} {s u reversed prior : Cpu}
    {c : Invocation profile base s} {env : Environment c} {tick : Nat} {events : List Event}
    (a : Shifting c env u tick) (run : a.Run events reversed)
    (fixed : ∀ p, staticRegion profile base s p → u.mem.read p = s.mem.read p)
    (same : ∀ p, (outerSaves s).Contains p → u.mem.read p = prior.mem.read p)
    (priorWord : ∀ i : Fin 6, prior.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i)) :
    ∃ trace out, FinishRun (reversed := reversed) c env (tick + events.length) trace out := by
  obtain ⟨pc,stack,live,status⟩ := run.returned a
  have kept {r : Region} (l : r ∈ immutable profile base s) (p : Val) (hit : r.Contains p) :
      reversed.mem.read p = s.mem.read p := by
    have listed := immutable_list l
    exact (run.keep a p (.inl ⟨_,listed,hit⟩)
      (fun st => c.frameFixed _ listed p ⟨a.h.stack_inside c _ st,hit⟩)
      (fun data => c.polyFixed _ listed p ⟨data,hit⟩)).trans (fixed p ⟨_,l,hit⟩)
  have saved (i : Fin 6) :
      reversed.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
    have within : savedOffset i + 8 ≤ 48 := by unfold savedOffset;have := i.isLt;omega
    refine Eq.trans ?_ (priorWord i)
    rw [byteView_read64,byteView_read64]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc,← BitVec.ofNat_add,← outer_saves_base]
    have hit := caller_region_contains_offset _ c.outer_saves_valid (savedOffset i+j.val)
      (by change savedOffset i + j.val < 48;have := j.isLt;omega)
    exact same_cell_of_read ((run.saved a _ hit).trans (same _ hit))
  have readPos : reversed.regs.get .rsp + 8#64 + 48#64 = s.regs.get .rsp := by
    rw [stack, BitVec.add_assoc]
    exact BitVec.sub_add_cancel _ _
  have sameLink : reversed.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    exact same_cell_of_read (kept (r := incoming s) List.mem_cons_self _
      (caller_region_contains_offset _ (c.fixedValid (incoming s) List.mem_cons_self) j.val j.isLt))
  have target : canonical (reversed.mem.readSize .q (reversed.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [readPos, sameLink]
    exact c.returnAddress
  have facts := execute_return reversed 8#64 live target
  let serial := execute finishCode reversed
  change serial.regs.get .rsp = reversed.regs.get .rsp + 8#64 + 56#64 ∧
    serial.rip = reversed.mem.readSize .q (reversed.regs.get .rsp + 8#64 + 48#64) ∧
    serial.mem = reversed.mem ∧ serial.ms = none ∧ _ at facts
  have stackMemory : reversed.regs.get .rsp + 8#64 = (frame s).base + BitVec.ofNat 64 344 := by
    rw [stack]
    change s.regs.get .rsp - 56#64 + 8#64 = _
    have shift := frame_shifted (s.regs.get .rsp) 48 (by decide)
    change s.regs.get .rsp - 48#64 = (frame s).base + BitVec.ofNat 64 344 at shift
    rw [← shift, show (56#64 : Val) = 48#64 + 8#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have grant : DataGrants c.authority finishCode reversed :=
    return_grants (frame s).base 344 reversed 8#64 live stackMemory (by decide) c.return_rights
  have code : Crypto.X86_64.FieldReplay.loaded profile.bytes base reversed := by
    intro j fits
    have listed : codeRegion profile base ∈ fixedRegions profile base s := List.mem_cons_of_mem _ List.mem_cons_self
    have cell := kept (r := codeRegion profile base) (List.mem_cons_of_mem _ List.mem_cons_self) _ (caller_region_contains_offset _ (c.fixedValid _ listed) j fits)
    exact (congrArg UInt8.ofBitVec cell).trans (c.parentCode j fits)
  have replay := fragment_replay (finish_checked profile) pc code c.wrapper_code
    (granted_observations finish_observes grant) facts.2.2.2.1
  obtain ⟨memory, ran, held⟩ := replay.scheduled env c.permissions c.wrapper_held
    (tick + events.length) reversed.mem (KeepsBorrowed.refl _ _)
  let out : Cpu := {serial with mem := memory}
  have initial : ({reversed with mem := reversed.mem} : Cpu) = reversed := by cases reversed; rfl
  have scheduled : LinkedSchedule (family profile base) c.authority env
      (tick + events.length) reversed (observations finishCode reversed) out :=
    Eq.mp (congrArg (fun u : Cpu => LinkedSchedule (family profile base) c.authority env
      (tick + events.length) u (observations finishCode reversed) out) initial) ran
  refine ⟨_, out, scheduled, replay.borrowed_accesses c.permissions, ?_, ?_, facts.2.2.2.1, ?_, ?_, ?_, rfl⟩
  · exact facts.2.1.trans ((congrArg (reversed.mem.readSize .q) readPos).trans sameLink)
  · change serial.regs.get .rsp = _
    rw [facts.1, stack, BitVec.add_assoc,
      show (8#64 : Val) + 56#64 = 56#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · change (X86.run (returnCode 8#64 4) reversed).regs.get .rax = 0
    rw [return_run _ _ _ live target, restored_status]
    exact status
  · intro i
    change serial.regs.get (savedReg i) = _
    calc
      serial.regs.get (savedReg i) = reversed.mem.readSize .q
          (reversed.regs.get .rsp + 8#64 + BitVec.ofNat 64 (savedOffset i)) := facts.2.2.2.2 i
      _ = reversed.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) := by
        rw [stackMemory, ← outer_saves_base]
        rfl
      _ = _ := saved i
  · intro p owned
    exact (held p owned).trans (congrArg (fun m : Mem => m.read p) facts.2.2.1)

end Crypto.Kzg.Interpolate.X86_64
