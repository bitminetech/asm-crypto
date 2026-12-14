import Proofs.KzgChallenge.X86Short
import Proofs.KzgChallenge.X86Full

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

namespace Crypto.Kzg.Challenge.X86_64.Short
open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (HmacRoutine saveCode savedBase entered_frame_pc
  entered_frame_live entered_frame_register rangeEvents returnCode frame_prologue_events frame_return_events)
open Crypto.Keccak256 (byteLength)
open Qualified (guardCode rejectCode rejectOps)

variable {image : Image} {base : Val}

structure Result (c : Short image base) (out : Cpu) : Prop where
  status : out.regs.get .rax = 1#64
  returned : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ r ∈ shortShared image base c.cpu, ∀ p, r.Contains p → out.mem.read p = c.cpu.mem.read p

abbrev Environment (c : Short image base) := Crypto.X86_64.Environment (shortScope image base c.cpu)

def Execution (c : Short image base) (env : c.Environment) (trace : List Event) (out : Cpu) :=
  LinkedSchedule (family image base) c.authority env 0 c.cpu trace out

theorem run (c : Short image base) (env : c.Environment) :
    ∃ out, c.Execution env c.events out ∧ c.events.length = 18 ∧ c.Result out ∧
      ∀ e ∈ c.events, CallAccess (shortScope image base c.cpu) (eventAccess e) := by
  have path := c.serial
  have held (r : Unit) (i : Nat) (hi : i < byteLength ((family image base).bytes r)) :
      (shortScope image base c.cpu).protected ((family image base).address r + BitVec.ofNat 64 i) := by
    have mem : codeRegion image base ∈ shortShared image base c.cpu := by simp [shortShared]
    exact .inl ⟨_, mem, caller_region_contains_offset _ (c.valid _ mem) i hi⟩
  obtain ⟨m, ran, same⟩ := path.scheduled env c.grants held 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at ran
  obtain ⟨pc, sp, live, status, save, frame⟩ := Qualified.reject_effect c.cpu c.live c.destination
    c.returnCanonical c.header_outside c.short
  refine ⟨_, ran, ?_, ⟨status, pc, sp, live, save, path.keeps_platform, ?_⟩, path.borrowed_accesses c.grants⟩
  · simp only [events, List.length_append, event_count]; rfl
  · intro r hr p hit
    have dis := caller_outside_delta _ c.validStack p (fun h => c.disjoint _ hr p ⟨h, hit⟩)
    exact (same p (.inl ⟨_, hr, hit⟩)).trans (frame p dis)

private theorem tail_shape (c : Short image base) :
    rangeEvents rejectCode (checked c.cpu) =
      (base + 164#64, mark, []) :: rangeEvents (returnCode HmacRoutine.key.locals HmacRoutine.key.allocLength)
        (marked c.cpu) := by
  change ((checked c.cpu).rip, mark, []) :: rangeEvents _ (marked c.cpu) = _
  rw [c.branch.1]
  rfl

theorem public_events {a b : Short image base}
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (work : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx) : a.events = b.events := by
  have pc := a.pc.trans b.pc.symm
  have al : (framed a.cpu).ms = none := (entered_frame_live .key a.cpu).trans a.live
  have bl : (framed b.cpu).ms = none := (entered_frame_live .key b.cpu).trans b.live
  have framePC : (framed a.cpu).rip = (framed b.cpu).rip := by simp only [framed, entered_frame_pc, pc]
  have frameWork : (framed a.cpu).regs.get .rdx = (framed b.cpu).regs.get .rdx :=
    (entered_frame_register .key a.cpu .rdx (by decide)).trans
      (work.trans (entered_frame_register .key b.cpu .rdx (by decide)).symm)
  rw [events, events, frame_prologue_events _ _ a.live, frame_prologue_events _ _ b.live, pc, stack,
    guard_public _ _ al bl framePC frameWork, a.tail_shape, b.tail_shape,
    frame_return_events _ _ a.post_status.2.1, frame_return_events _ _ b.post_status.2.1,
    a.post_status.1, b.post_status.1, a.post_status.2.2, b.post_status.2.2, stack]

#print axioms run
#print axioms public_events

end Crypto.Kzg.Challenge.X86_64.Short
