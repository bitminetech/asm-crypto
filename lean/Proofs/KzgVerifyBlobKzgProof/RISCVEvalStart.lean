import Proofs.KzgVerifyBlobKzgProof.RISCVEvalLanding
import Proofs.BlsClearCofactor.RISCVProgram

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Evaluate.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.Domain.Qualified.RISCV64 (scope)

set_option maxRecDepth 22000
set_option maxHeartbeats 3200000


open Crypto.Kzg.Domain.Qualified.RISCV64 (frame table fixedRegion constants)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)
variable {base : Addr} {c : Caller base} {env : c.Environment} {m : Machine} {mem : Arm64.Memory}


open Crypto.BlsClearCofactor.RISCV64 (Ambient Included)
variable {parent : BorrowScope} {ctx : Ambient parent} {tick : Nat}
  {a b s t : CPU} {d n : Machine} {es fs : Events}

def Caller.nested (c : Caller base) (ctx : Ambient parent) (tick : Nat)
    (h : Included (sc c.cpu) parent) : c.Environment where
  schedule := ⟨fun i s => ctx.schedule.advance (tick + i) s,
    fun i s p hp => ctx.schedule.preserves (tick + i) s p (h.protectedAt p hp)⟩
  event := fun i s => ctx.event (tick + i) s
  permitted := fun i s => ctx.restricted_event h (tick + i) s

structure Start (c : Caller base) (ctx : Ambient parent) (tick : Nat) (d : Machine) (a : CPU)
    (h : Included (sc c.cpu) parent) (m : Machine) (mem : Arm64.Memory) (s : CPU) : Prop where
  landing : Landing c (c.nested ctx tick h) m mem
  pre : c.ctx.Path c.cpu (preludeTrace c.ctx) s
  origin : Origin c s
  run : SailRun c.cpu.pc ctx.schedule tick d a (preludeTrace c.ctx) m {(callee c.ctx) with mem := mem}
  system : SystemRegistersAgree d m
  same : ∀ p, parent.protected p → s.mem.cells p = mem.cells p

theorem Caller.launch (c : Caller base) (ctx : Ambient parent) (tick : Nat)
    (h : Included (sc c.cpu) parent) (live : Crypto.BlsClearCofactor.RISCV64.Live parent d c.cpu a) :
    ∃ m mem s, Start c ctx tick d a h m mem s := by
  have cells (r : Piece) (i : Nat) (hi : i < Crypto.Keccak256.byteLength ((images c.cpu.pc).bytes r)+2) :=
    live.agree.memory _ (h.protectedAt _ (c.held _ ⟨r,i,hi,rfl⟩))
  have image : Loaded (images c.cpu.pc) a.mem := by
    refine ⟨?_,?_⟩
    · intro r i hi
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells r i (by omega)).symm)).trans
        (c.code.bytes r i hi)
    · intro r i hi
      have eq := cells r i (by omega)
      simpa only [Arm64.Memory.perm, ← eq] using c.code.readOnly r i hi
  have place (r : Piece) : ChunkCodePlacement ((images c.cpu.pc).bytes r) ((images c.cpu.pc).address r) a.mem :=
    ⟨(c.place r).window,(canExec_cells_eq _ _ _ _ (cells r)).symm.trans (c.place r).executable,(c.place r).packed⟩
  have held := fun p hp => h.protectedAt p (c.held p hp)
  have run := c.dispatch.path
  have rights := run.borrowed_accesses (restricted_scope (sc c.cpu) c.cpu.mem)
  have wide := h.permissions rights
  obtain ⟨serial,p,eq,frame⟩ := restore_replay (scope := sc c.cpu) run c.cpu rfl
  obtain ⟨out,path,same⟩ := p.scheduled ctx.schedule tick live.agree
    (fun i hi a ha => within_scope (wide i hi a ha)) (fun i j hj => held _ ⟨i,j,Nat.lt_of_lt_of_le hj (Nat.le_add_right _ 2),rfl⟩)
  obtain ⟨fin,sail,v,sys⟩ := scheduled_transfer_preserves_system c.cpu path image
    place held ctx.ram wide live.board live.state
  have outEq : {(callee c.ctx) with mem := out.mem} = out := by
    rw [eq]
    change ({pc := serial.pc,regs := serial.regs,mem := out.mem} : CPU) = out
    rw [same.pc,same.registers]
  refine ⟨fin,out.mem,serial,⟨rights,by rw [outEq];exact v,live.board.of_system sys,?_,?_,?_⟩,
    p,⟨eq,frame⟩,by rw [outEq];exact sail,sys,same.memory⟩
  · intro i hi
    rw [eq]
    exact replay_platform c.cpu c.cpu serial p c.code i hi
  · intro p hp
    exact (same.memory p (h.protectedAt p (.inl hp))).symm.trans (frame p (fun hit => c.separate p hit hp))
  · intro p hp
    rw [eq]
    exact (same.memory p (h.protectedAt p (.inr hp))).symm.trans (owned_cells _ serial p hp).symm

variable {inc : Included (sc c.cpu) parent} {st : Start c ctx tick d a inc m mem s}

theorem Start.agree (st : Start c ctx tick d a inc m mem s) (v : Passage st.landing es t) :
    BorrowAgreement parent.protected (overlay c s t) t := by
  refine ⟨rfl,rfl,?_⟩
  intro p hp
  by_cases hit : (scope c.ctx.domain (callee c.ctx)).exclusive p
  · exact overlay_in hit
  rw [overlay_out hit]
  have kept (i : Nat) (u : CPU) : (st.landing.ambient.schedule.advance i u).cells p = u.mem.cells p :=
    (ctx.schedule.preserves (tick+((preludeTrace c.ctx).length + i)) u p hp).symm
  exact (st.same p hp).trans (QuotientInDomain.RISCV64.DomainSerial.frame v.run p kept hit).symm

#print axioms Caller.launch
#print axioms Start.agree

end Crypto.Kzg.Evaluate.RISCV64
