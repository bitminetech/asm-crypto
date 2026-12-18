import Proofs.BlsG2Decode.RISCVScope
import Proofs.BlsG2Decode.RISCVTracked
import Proofs.BlsG1InSubgroup.RISCVLaunchAmbient

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree RAMWindow ChunkCodePlacement ScheduledCode)
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.BlsG2Decode.Image (riscvInstructions)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read8 restricted_exec restricted_scope)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun Replay checkFragment fragment_replay)
open Crypto.AES128CTR.RISCV64 (Op observations runDecoded DataGrants)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Keccak256 (CodeLoaded byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)

open Crypto.ARM64.Imported (read8_of_cell canExec_cells_eq)

theorem code_across_cells {P : Addr → Prop} {env : MemorySchedule P} {chunks : List (Array UInt8)}
    {whereAt : Addr} {s t : CPU}
    (code : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) whereAt chunks)
    (place : ChunkCodePlacement chunks whereAt s.mem)
    (held : ∀ j < byteLength chunks + 2, P (whereAt + BitVec.ofNat 64 j))
    (cells : ∀ j < byteLength chunks + 2,
      t.mem.cells (whereAt + BitVec.ofNat 64 j) = s.mem.cells (whereAt + BitVec.ofNat 64 j)) :
    ScheduledCode env chunks whereAt t := by
  exact ⟨fun j hj => (congrArg UInt8.ofBitVec (read8_of_cell _ (cells j (by omega)))).trans (code j hj),
    ⟨place.window, (canExec_cells_eq _ _ _ _ cells).trans place.executable, place.packed⟩,
    fun j hj => held j (by omega), fun tick cpu ok =>
      (canExec_cells_eq _ _ _ _ (fun j hj => (env.preserves tick cpu _ (held j hj)).symm)).trans ok⟩

theorem Resources.wrapperAt {base : Addr} {s t : CPU} (h : Resources base s)
    (env : MemorySchedule (scopeAt base s).protected)
    (cells : ∀ p, (wrapperArea base).Contains p → t.mem.cells p = s.mem.cells p) :
    ScheduledCode env riscvInstructions base t := by
  have hit (j : Nat) (hj : j < byteLength riscvInstructions + 2) :
      (wrapperArea base).Contains (base + BitVec.ofNat 64 j) :=
    caller_region_contains_offset (wrapperArea base) h.placement.window.noWrap j hj
  exact code_across_cells h.wrapper h.placement
    (fun j hj => .inl (.inl (hit j hj))) (fun j hj => cells _ (hit j hj))

theorem retire_owned_replay {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s expected : CPU} {events : List (List Access)} {machine : Machine}
    (replay : Replay riscvInstructions base s events expected)
    (access : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    (placed : ScheduledCode env riscvInstructions base s)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ final out, Tracked env tick machine s events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧ BorrowAgreement scope.protected expected out := by
  obtain ⟨out,scheduled,same⟩ := replay.scheduled env tick (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (access e he a ha)) placed.held
  obtain ⟨final,run,observed,stable⟩ := scheduled.to_sail wrapper_sail_image placed ram access board state
  exact ⟨final,out,Tracked.ops .aes run,observed,stable,same⟩

theorem retire_ambient_fragment {base : Addr} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick off : Nat}
    {s : CPU} {machine : Machine} {ops : List Op}
    (checked : checkFragment riscvInstructions off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (align : base.toNat % 2 = 0)
    (placed : ScheduledCode env riscvInstructions base s)
    (grants : DataGrants ops s) (localGrants : DataGrants ops (view scope s))
    (trace : observations ops (view scope s) = observations ops s)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ final out, Tracked env tick machine s (observations ops s) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected (runDecoded ops s) out ∧
      ∀ e ∈ observations ops s, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  let localCPU := view scope s
  have localImage : CodeLoaded (fun p => UInt8.ofBitVec (localCPU.mem.read8 p)) base riscvInstructions := by
    intro j hj
    change UInt8.ofBitVec ((view scope s).mem.read8 _) = _
    rw [view_mem,restricted_read8]
    exact placed.image j hj
  have exec : s.mem.canExec base (byteLength riscvInstructions) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j hj
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp placed.place.executable j (by omega)
  have localCode : Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions base localCPU :=
    ⟨align, by rw [show localCPU.mem = _ from view_mem _ _, restricted_exec placed.held]; exact exec⟩
  have localReplay := fragment_replay checked (show localCPU.pc = _ from pc) localImage localCode localGrants
  have access := localReplay.borrowed_accesses (restricted_scope scope s.mem)
  rw [trace] at access
  have replay := fragment_replay checked pc placed.image ⟨align,exec⟩ grants
  obtain ⟨final,out,run,observed,stable,same⟩ := retire_owned_replay replay access placed ram board state
  exact ⟨final,out,run,observed,stable,same,access⟩

theorem keep_if_owned {scope : BorrowScope} {env : MemorySchedule scope.protected} {tick : Nat}
    {m n : Machine} {s t : CPU} {events : List (List Access)} {p : Addr}
    (run : Tracked env tick m s events n t)
    (owned : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    (held : scope.protected p) (outside : ¬ scope.exclusive p) :
    t.mem.cells p = s.mem.cells p :=
  run.frame p held (fun e he a ha written => outside ((owned e he a ha).2.1 p written))

theorem native_agree_reg {P : Addr → Prop} {s t : CPU} (h : BorrowAgreement P s t) (r : Crypto.RISCV64.Reg) :
    t.reg r = s.reg r := by simp only [Crypto.RISCV64.CPU.reg, h.registers]

#print axioms code_across_cells
#print axioms Resources.wrapperAt
#print axioms retire_owned_replay
#print axioms retire_ambient_fragment
#print axioms keep_if_owned
#print axioms native_agree_reg

end Crypto.BlsG2Decode.RISCV64
