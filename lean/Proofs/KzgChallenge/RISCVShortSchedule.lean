import Proofs.KzgChallenge.RISCVShort

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (Op Replay observations)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Qualified (rejected)

variable {image : Image} {base : Addr}

structure Short.Environment (c : Short image base) where
  schedule : MemorySchedule (shortScope image base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (shortScope image base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ r ∈ shortShared image base c.cpu ++ [shortFrame c.cpu], RAMWindow r.base r.bytes

structure Short.Result (c : Short image base) (out : CPU) : Prop where
  status : out.reg 10#5 = 1#64
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  fixed : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  unchanged : ∀ r ∈ shortShared image base c.cpu, ∀ p, r.Contains p → out.mem.cells p = c.cpu.mem.cells p

def Short.events (c : Short image base) := observations (shortOps image) c.cpu

def Short.Execution (c : Short image base) (env : c.Environment) (events : List (List Access))
    (out : CPU × Machine) : Prop :=
  ScalarRun env.schedule 0 env.machine c.cpu events out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2

theorem Short.run (c : Short image base) (env : c.Environment) :
    ∃ out, c.Execution env c.events out ∧ c.events.length = 34 ∧ c.Result out.1 ∧
      ∀ e ∈ c.events, ∀ a ∈ e, CallAccess (shortScope image base c.cpu) (memoryEvent a) := by
  obtain ⟨events, path⟩ := c.serial
  have code : codeRegion image base ∈ shortShared image base c.cpu := by simp [shortShared]
  have held : ∀ i < byteLength image.chunks + 2,
      (shortScope image base c.cpu).protected (base + BitVec.ofNat 64 i) :=
    fun i hi => .inl ⟨_, code, caller_region_contains_offset _ (c.valid _ code) i hi⟩
  have place : ChunkCodePlacement image.chunks base c.cpu.mem :=
    ⟨env.ram _ (List.mem_append_left _ code), c.executable, Code.packed image .wrapper⟩
  have byte (p : Addr) (h : (shortScope image base c.cpu).protected p) : RAMWindow p 1 := by
    have ext : ∃ r ∈ shortShared image base c.cpu ++ [shortFrame c.cpu], r.Contains p := by
      rcases h with ⟨r, member, hit⟩ | hit
      · exact ⟨r, List.mem_append_left _ member, hit⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), hit⟩
    obtain ⟨r, member, hit⟩ := ext
    obtain ⟨off, rfl⟩ := Crypto.ARM64.Imported.disclosure_region_offset r p hit
    exact (env.ram _ member).offset (k := off.val) (size := 1) (by have := off.isLt; omega) (by decide)
  obtain ⟨final, actual, run, view, system, agree⟩ := schedule_segment path _ c.permissions
    env.schedule 0 (BorrowAgreement.refl _ _) c.code place held byte (wrapper_valid image)
    (sail_certificate image) env.board env.initial
  obtain ⟨_, _, pc, sp, status, save, memory⟩ :=
    Qualified.reject_effect image c.cpu c.header_outside c.returnAligned c.short
  have reg (r : Reg) : actual.reg r = (rejected image c.cpu).reg r := by
    unfold CPU.reg
    rw [← agree.registers]
  have shape : c.events = events := path.observations_eq.symm
  rw [shape]
  refine ⟨(actual, final), ⟨run, view, system⟩, path.event_count.trans ?_,
    ⟨(reg _).trans status, agree.pc.symm.trans pc, (reg _).trans sp, fun i => (reg _).trans (save i),
      fun r h => (reg _).trans (wrapper_fixed path c.code c.grants r h), ?_⟩, path.borrowed_accesses c.permissions⟩
  · cases image <;> decide +kernel
  · intro r member p hit
    have far := caller_outside_delta _ c.validStack p (fun h => c.disjoint _ member p ⟨h, hit⟩)
    exact (agree.memory p (.inl ⟨_, member, hit⟩)).symm.trans
      (memory p (Nat.le_trans (by decide : 104 ≤ 112) far))

#print axioms Short.run

end Crypto.Kzg.Challenge.RISCV64
