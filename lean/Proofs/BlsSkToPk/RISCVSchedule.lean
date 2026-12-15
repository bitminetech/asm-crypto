import Proofs.BlsSkToPk.RISCVAmbientCaller
import Proofs.BlsSkToPk.RISCVLengths
import Proofs.BlsSkToPk.RISCVNativeFrame

namespace Crypto.BlsSkToPk.RISCV64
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
def Rights (s : CPU) (e : Events) := ∀ i ∈ e, ∀ a ∈ i, CallAccess (scopeAt s) (memoryEvent a)
def Frame (s t u : CPU) := ∀ p, (scopeAt s).protected p → ¬(scopeAt s).exclusive p →
  u.mem.cells p = t.mem.cells p

structure Code (s t : CPU) : Prop where
  loaded : Loaded (imagesAt s) t.mem
  place : ∀ r : Part, ChunkCodePlacement ((imagesAt s).bytes r) ((imagesAt s).address r) t.mem

structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  resources : Resources (view (scopeAt cpu) cpu)

variable {base : Addr} {s t u : CPU}

noncomputable def Call.entry (c : Call base) := view (scopeAt c.cpu) c.cpu

theorem entry_scope (c : Call base) : scopeAt c.entry = scopeAt c.cpu := by rfl

structure Call.Environment (c : Call base) where
  schedule : MemorySchedule (scopeAt c.entry).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scopeAt c.entry) (event tick s)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  code : Code c.entry c.cpu

theorem sharedCode (r : Resources s) (p) (h : codeBytes s p) : (scopeAt s).shared p := by
  obtain ⟨i,j,lt,rfl⟩ := h
  exact .inl ⟨i,caller_region_contains_offset _ (r.validImages i) j lt⟩

theorem Code.keep (code : Code s t) (r : Resources s) (f : Frame s t u) : Code s u := by
  have cells (i : Part) (j : Nat) (hj : j < byteLength ((imagesAt s).bytes i) + 2) :
      t.mem.cells ((imagesAt s).address i + BitVec.ofNat 64 j) =
      u.mem.cells ((imagesAt s).address i + BitVec.ofNat 64 j) := by
    have sh := sharedCode r _ ⟨i,j,hj,rfl⟩
    refine (f _ (.inl sh) ?_).symm
    rintro (h|h)
    · exact r.stackAway _ h sh
    · exact r.outputAway _ h (.inl sh)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro rt j hj
    exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells rt j (by omega)).symm)).trans
      (code.loaded.bytes rt j hj)
  · intro rt j hj
    have same := cells rt j (by omega)
    simpa only [Arm64.Memory.perm, ← same] using code.loaded.readOnly rt j hj
  · intro rt
    exact ⟨(code.place rt).window,(Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells rt)).symm.trans
      (code.place rt).executable,(code.place rt).packed⟩

structure Running (s t : CPU) (m : Machine) : Prop where
  code : Code s t
  board : ScalarBoard m
  agree : StateAgrees m t

variable {m n : Machine} {e : Events} {k : Nat} {env : MemorySchedule (scopeAt s).protected}

structure Segment (s : CPU) (env : MemorySchedule (scopeAt s).protected) (k : Nat)
    (m : Machine) (t : CPU) (e : Events) (n : Machine) (u : CPU) : Prop where
  path : SailRun env k m t e n u
  running : Running s u n
  system : SystemRegistersAgree m n
  rights : Rights s e
  frame : Frame s t u
  gp : u.reg 3#5 = t.reg 3#5
  tp : u.reg 4#5 = t.reg 4#5

theorem advance (r : Resources s) (start : Running s t m)
    (sched : MemorySchedule (scopeAt s).protected) (tick : Nat) {a b : CPU}
    (seen : a = view (scopeAt s) t) (run : Replay (imagesAt s) a e b) :
    ∃ n u, Segment s sched tick m t e n u ∧ Visible (scopeAt s) b u := by
  subst a
  have rights := run.borrowed_accesses (restricted_scope (scopeAt s) t.mem)
  obtain ⟨serial,p,eq,frame⟩ := restore_replay run t rfl
  have held : ∀ p, codeBytes s p → (scopeAt s).protected p := fun _ h => .inl (sharedCode r _ h)
  obtain ⟨out,path,same⟩ := p.scheduled sched tick (BorrowAgreement.refl _ _)
    (fun i hi a ha => within_scope (rights i hi a ha)) (fun i j hj => held _ ⟨i,j,by omega,rfl⟩)
  obtain ⟨fin,sail,v,sys⟩ := scheduled_transfer_preserves_system s path start.code.loaded
    start.code.place held r.ram rights start.board start.agree
  have keep : Frame s t out := fun p h no => (same.memory p h).symm.trans (frame p no)
  have reg (i) (hi : i = 3#5 ∨ i = 4#5) : out.reg i = t.reg i := by
    have h := replay_platform s t serial p start.code.loaded i hi
    rw [CPU.reg,← same.registers]
    exact h
  exact ⟨fin,out,⟨sail,⟨start.code.keep r keep,start.board.of_system sys,v⟩,sys,rights,keep,
    reg _ (.inl rfl),reg _ (.inr rfl)⟩,visible eq same⟩

end Crypto.BlsSkToPk.RISCV64
