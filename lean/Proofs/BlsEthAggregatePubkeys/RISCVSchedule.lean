import Proofs.BlsEthAggregatePubkeys.RISCVResources
import Proofs.BlsEthAggregatePubkeys.RISCVPrologue

namespace Crypto.BlsEthAggregatePubkeys.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view restricted_scope)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

abbrev Events := List (List Access)

open Crypto.BlsKeyValidatePoint.RISCV64 (Path)
open Crypto.BlsG1Mul.Standard.RISCV64 (clipped_loaded)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm view_mem restricted_exec)

def sc (s : CPU) := scopeAt s.pc s
structure Position where
  cpu : CPU
  machine : Machine
  tick : Nat

structure Session where
  cpu : CPU
  res : Resources cpu.pc cpu
  sched : MemorySchedule (sc cpu).protected
  machine : Machine
  board : ScalarBoard machine
  agree : StateAgrees machine cpu

def Session.first (s : Session) : Position := ⟨s.cpu,s.machine,0⟩

structure Route (s : Session) (t : Position) (e : Events) (u : Position) : Prop where
  path : Path (sc s.cpu) s.sched t.tick t.machine t.cpu e u.machine u.cpu
  tick : u.tick = t.tick + e.length
  gp : u.cpu.reg 3#5 = t.cpu.reg 3#5
  tp : u.cpu.reg 4#5 = t.cpu.reg 4#5

variable {s : Session} {t u v : Position} {e f : Events}

theorem Route.append (a : Route s t e u) (b : Route s u f v) : Route s t (e ++ f) v := by
  have h := b.path
  rw [a.tick] at h
  exact ⟨a.path.append h,by rw [b.tick,a.tick,List.length_append,Nat.add_assoc],
    b.gp.trans a.gp,b.tp.trans a.tp⟩

theorem Route.nil (s : Session) (t : Position) (state : StateAgrees t.machine t.cpu) : Route s t [] t :=
  ⟨⟨.nil ..,state,fun _ _ => rfl,by simp⟩,rfl,rfl,rfl⟩

structure Running (s : Session) (t : Position) : Prop where
  path : ∃ e, Route s s.first e t

theorem Session.begin (s : Session) : Running s s.first := ⟨⟨_,Route.nil _ _ s.agree⟩⟩

theorem Running.next (a : Running s t) (b : Route s t e u) : Running s u := by
  obtain ⟨_,run⟩ := a.path
  exact ⟨⟨_,run.append b⟩⟩

theorem Running.board (a : Running s t) : ScalarBoard t.machine :=
  s.board.of_system a.path.choose_spec.path.system

theorem Running.state (a : Running s t) : StateAgrees t.machine t.cpu := a.path.choose_spec.path.state

theorem Running.static (a : Running s t) (p) (hit : (sc s.cpu).shared p) :
    t.cpu.mem.cells p = s.cpu.mem.cells p :=
  a.path.choose_spec.path.frame p (.inl hit) (fun w => s.res.separated p w hit)

theorem Running.grants (a : Running s t) (p) (hit : (sc s.cpu).protected p) :
    t.cpu.mem.canWrite p 1 = s.cpu.mem.canWrite p 1 ∧
    (s.cpu.mem.canRead p 1 = true → t.cpu.mem.canRead p 1 = true) :=
  a.path.choose_spec.path.run.grants p hit

noncomputable def localCPU (s : Session) (t : Position) := view (sc s.cpu) t.cpu

structure Visible (s : Session) (x : CPU) (t : Position) : Prop where
  pc : x.pc = t.cpu.pc
  regs : x.regs = t.cpu.regs
  owned : ∀ p, (sc s.cpu).exclusive p → x.mem.cells p = t.cpu.mem.cells p

theorem Visible.reg {x} (a : Visible s x t) (i) : x.reg i = t.cpu.reg i := by rw [CPU.reg,CPU.reg,a.regs]

theorem restricted_owned (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) (h : scope.exclusive p) :
    (restrictMem scope m).cells p = m.cells p := by
  simp [restrictMem,restrictPerm,show scope.protected p from .inr h,h]

theorem Session.code_held (s : Session) (p) (hit : codeBytes s.cpu p) : (sc s.cpu).shared p := by
  obtain ⟨i,j,lt,rfl⟩ := hit
  cases i
  exact .inl (.inl (caller_region_contains_offset (wrapperArea s.cpu.pc) s.res.placement.window.noWrap j lt))

structure Live (s : Session) (t : Position) : Prop where
  board : ScalarBoard t.machine
  state : StateAgrees t.machine t.cpu
  static : ∀ p, (sc s.cpu).shared p → t.cpu.mem.cells p = s.cpu.mem.cells p

theorem Running.live (a : Running s t) : Live s t := ⟨a.board,a.state,a.static⟩

theorem Live.next (a : Live s t) (b : Route s t e u) : Live s u :=
  ⟨a.board.of_system b.path.system,b.path.state,fun p hit =>
    (b.path.frame p (.inl hit) (fun w => s.res.separated p w hit)).trans (a.static p hit)⟩

theorem Live.code (a : Live s t) :
    Loaded (imagesAt s.cpu) t.cpu.mem ∧
    ∀ r : Part, ChunkCodePlacement ((imagesAt s.cpu).bytes r) ((imagesAt s.cpu).address r) t.cpu.mem := by
  have cells (i : Part) (j : Nat) (hj : j < byteLength ((imagesAt s.cpu).bytes i) + 2) :=
    a.static _ (s.code_held _ ⟨i,j,hj,rfl⟩)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro rt j hj
    exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells rt j (by omega)))).trans
      (s.res.loaded.bytes rt j hj)
  · intro rt j hj
    have same := cells rt j (by omega)
    simpa only [Arm64.Memory.perm, same] using s.res.loaded.readOnly rt j hj
  · intro rt
    exact ⟨s.res.placement.window,(Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells rt)).trans
      s.res.placement.executable,s.res.placement.packed⟩

theorem Live.loaded (a : Live s t) : Loaded (imagesAt s.cpu) (localCPU s t).mem :=
  clipped_loaded _ _ _ a.code.1

abbrev Executable (entry s : CPU) :=
  Crypto.Poly1305.RISCV64.CodeGrants ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s

theorem Live.exec (a : Live s t) : Executable s.cpu (localCPU s t) := by
  refine ⟨?_,?_⟩
  · change s.cpu.pc.toNat % 2 = 0
    have := s.res.aligned
    omega
  · let n := byteLength ((imagesAt s.cpu).bytes .main)
    let p := (imagesAt s.cpu).address .main
    have held : ∀ i < n, (sc s.cpu).protected (p + BitVec.ofNat 64 i) :=
      fun i h => .inl (s.code_held _ ⟨.main,i,Nat.lt_add_right 2 h,rfl⟩)
    change (restrictMem (sc s.cpu) t.cpu.mem).canExec p n = true
    rw [restricted_exec held]
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i h
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (a.code.2 .main).executable i
      (Nat.lt_add_right 2 h)

theorem Live.retire (start : Live s t) {b : CPU} (run : Replay (imagesAt s.cpu) (localCPU s t) e b) :
    ∃ u, Route s t e u ∧ Visible s b u := by
  have rights := run.borrowed_accesses (restricted_scope (sc s.cpu) t.cpu.mem)
  obtain ⟨serial,p,eq,frame⟩ := restore_replay run t.cpu rfl
  have held : ∀ p, codeBytes s.cpu p → (sc s.cpu).protected p := fun _ h => .inl (s.code_held _ h)
  obtain ⟨out,path,same⟩ := p.scheduled s.sched t.tick (BorrowAgreement.refl _ _)
    (fun i hi a ha => within_scope (rights i hi a ha)) (fun i j hj => held _ ⟨i,j,by omega,rfl⟩)
  obtain ⟨fin,sail,v,sys⟩ := scheduled_transfer_preserves_system s.cpu path start.code.1
    start.code.2 held s.res.ram rights start.board start.state
  have reg (i) (hi : i = 3#5 ∨ i = 4#5) : out.reg i = t.cpu.reg i := by
    have h := replay_platform s.cpu t.cpu serial p start.code.1 i hi
    rw [CPU.reg,← same.registers]
    exact h
  refine ⟨⟨out,fin,t.tick+e.length⟩,⟨⟨by simpa only [List.append_nil] using (BlsKeyValidatePoint.RISCV64.NativeRun.segment .scalar sail (.nil ..)),v,sys,rights⟩,rfl,
    reg _ (.inl rfl),reg _ (.inr rfl)⟩,?_,?_,?_⟩
  · rw [eq];exact same.pc
  · rw [eq];exact same.registers
  · intro x owned
    rw [eq]
    exact (restricted_owned _ _ _ owned).trans (same.memory _ (.inr owned))

end Crypto.BlsEthAggregatePubkeys.RISCV64
