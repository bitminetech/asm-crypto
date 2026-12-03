import Proofs.RISCV64.SailChunkRun
import Models.RISCV64SailWindow
import Proofs.HMACSHA256.RISCV64Scheduling

namespace Crypto.RISCV64.SailPort

theorem data_window_of_scope {scope : Baseline.BorrowScope} {a : Access}
    (borrowing : Baseline.CallAccess scope (memoryEvent a))
    (ram : ∀ p, scope.protected p → RAMWindow p 1) (kind : a.isData = true) :
    RAMWindow a.span.1 a.span.2 := by
  have within := Crypto.HMACSHA256.RISCV64.within_scope borrowing
  cases a with
  | fetch => cases kind
  | read | write =>
    apply RAMWindow.of_bytes
    exact fun i hi => ram _ (within i hi)

/-- Memory effects of the scheduled integer instructions needed to carry
    executable image bytes across independently decoded call fragments. -/
inductive ScheduledCodeFrame {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → CPU → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : ScheduledCodeFrame env tick s s
  | step {tick : Nat} {s next out : CPU}
      (permissions : ∀ p, next.mem.perm p = (env.advance tick s).perm p)
      (protect : ∀ p, ((env.advance tick s).perm p).x = true →
        next.mem.cells p = (env.advance tick s).cells p)
      (later : ScheduledCodeFrame env (tick + 1) next out) : ScheduledCodeFrame env tick s out

/-- Code bytes in the borrowed scope and extra executable fetch padding. -/
structure ScheduledCode {P : Addr → Prop} (env : MemorySchedule P)
    (chunks : List (Array UInt8)) (base : Addr) (s : CPU) : Prop where
  image : Crypto.Keccak256.CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base chunks
  place : ChunkCodePlacement chunks base s.mem
  held : ∀ j < Crypto.Keccak256.byteLength chunks, P (base + BitVec.ofNat 64 j)
  executable : ∀ tick cpu, cpu.mem.canExec base (Crypto.Keccak256.byteLength chunks + 2) = true →
    (env.advance tick cpu).canExec base (Crypto.Keccak256.byteLength chunks + 2) = true

theorem ScheduledCodeFrame.keep {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} (frame : ScheduledCodeFrame env tick s out)
    {chunks : List (Array UInt8)} {base : Addr} (code : ScheduledCode env chunks base s) :
    ScheduledCode env chunks base out := by
  induction frame with
  | nil => exact code
  | @step tick s next out permissions preservedCell _ ih =>
    have exec := code.executable tick s code.place.executable
    have nextExec : next.mem.canExec base (Crypto.Keccak256.byteLength chunks + 2) = true := by
      have keep := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm permissions
        (·.x) base (Crypto.Keccak256.byteLength chunks + 2)
      simpa only [Arm64.Memory.canExec, keep] using exec
    have image : Crypto.Keccak256.CodeLoaded (fun p => UInt8.ofBitVec (next.mem.read8 p)) base chunks := by
      intro j hj
      have grant := (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mp exec j (by omega)
      have cells := (preservedCell _ grant).trans (env.preserves tick s _ (code.held j hj)).symm
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ cells)).trans (code.image j hj)
    exact ih ⟨image, ⟨code.place.window, nextExec, code.place.packed⟩, code.held, code.executable⟩

end Crypto.RISCV64.SailPort
