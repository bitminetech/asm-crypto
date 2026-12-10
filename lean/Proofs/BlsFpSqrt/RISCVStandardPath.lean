import Proofs.BlsFpSqrt.RISCVStandardResult
import Proofs.BlsFpPow.RISCVStandardPlatform

namespace Crypto.BlsFpSqrt.RISCV64.Standard
open Crypto.BlsFpSqrt.RISCV64 (chosen)

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.Poly1305.RISCV64 (Replay loaded CodeGrants Op)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

theorem not_stack_code {base : Addr} (c : Invocation base) (i : Image) (j : Nat)
    (fits : j < byteLength i.bytes + 2) : ¬(frame c.cpu).Contains (i.address base + BitVec.ofNat 64 j) := by
  intro stack
  apply c.separated _ (.inr stack) (.inl ⟨i, ?_⟩)
  exact caller_region_contains_offset (imageArea base i) (c.imagePlacement i).window.noWrap j fits

theorem code_after {base : Addr} (c : Invocation base) (s : CPU)
    (kept : ∀ p, ¬(frame c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p) (i : Image) :
    loaded i.bytes (i.address base) s ∧ ChunkCodePlacement i.bytes (i.address base) s.mem := by
  have place := c.imagePlacement i
  have cells : ∀ j < byteLength i.bytes + 2,
      s.mem.cells (i.address base + BitVec.ofNat 64 j) = c.cpu.mem.cells (i.address base + BitVec.ofNat 64 j) :=
    fun j h => kept _ (not_stack_code c i j h)
  refine ⟨?_, ⟨place.window, (canExec_cells_eq _ _ _ _ cells).trans place.executable, place.packed⟩⟩
  intro j h
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells j (by omega)))).trans (c.image i j h)

theorem wrapper_rights {base : Addr} (c : Invocation base) {s : CPU}
    (place : ChunkCodePlacement riscvInstructions base s.mem) : CodeGrants riscvInstructions base s := by
  refine ⟨c.codeAligned, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i h
  exact (allPerm_true_iff _ _ _ _).mp place.executable i (by omega)

private theorem platform_block {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Op} {events : List (List Access)} (run : Replay bytes base s ops events t)
    (checked : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → (ops.all fun op => decide (op.target ≠ some r)) = true)
    (r : Reg) (known : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r :=
  run.keeps_register r (fun op found => of_decide_eq_true (List.all_eq_true.mp (checked r known) op found))

structure AfterPower {base : Addr} (c : Invocation base) (s : CPU) (events : List (List Access)) : Prop where
  path : Native base c.cpu events s
  value : Powered c s
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → s.reg r = c.cpu.reg r

theorem prefix_platform {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay riscvInstructions base s (entry ++ [call 0]) events t)
    (r : Reg) (h : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r :=
  platform_block run (by intro r hr; rcases hr with rfl | rfl <;> decide +kernel) r h

theorem power_stage {base : Addr} (c : Invocation base) : ∃ s events, AfterPower c s events := by
  obtain ⟨first, setup⟩ := power_prelude c
  obtain ⟨t, powerEvents, _, path, result, _⟩ := power_serial c setup
  exact ⟨t, first ++ (powerEvents ++ []),
    ⟨.block .sqrt (c.image .sqrt) (c.imagePlacement .sqrt) setup (.power path (.done t)),
      result, fun r h => (path.platform r h).trans (prefix_platform setup r h)⟩⟩

structure AfterSquare {base : Addr} (c : Invocation base) (s t : CPU) (events : List (List Access)) : Prop where
  path : Native base s events t
  value : Squared c s t
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r

theorem square_images {base : Addr} {c : Invocation base} {s : CPU} (pow : Powered c s) :
    loaded Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base 1) (squareEntry base s) ∧
      ChunkCodePlacement Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base 1) (squareEntry base s).mem :=
  code_after c _ (fun p h => ((congrArg (fun m : Arm64.Memory => m.cells p) (square_entry pow).mem).trans (pow.frame p h))) .multiply

theorem square_platform {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay riscvInstructions base s (squareArguments ++ [call 1]) events t)
    (r : Reg) (h : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r :=
  platform_block run (by intro r hr; rcases hr with rfl | rfl <;> decide +kernel) r h

theorem product_platform {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay Crypto.BlsFpMul.Standard.riscvInstructions base s Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode events t)
    (r : Reg) (h : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r :=
  platform_block run (by intro r hr; rcases hr with rfl | rfl <;> decide +kernel) r h

theorem square_stage {base : Addr} {c : Invocation base} {s : CPU} (pow : Powered c s) :
    ∃ t events, AfterSquare c s t events := by
  obtain ⟨initial, placement⟩ := code_after c s pow.frame .sqrt
  obtain ⟨setupEvents, setup⟩ := square_replay pow initial (wrapper_rights c placement)
  obtain ⟨code, place⟩ := square_images pow
  obtain ⟨out, productEvents, product, result, _⟩ := square_serial pow
  exact ⟨out, setupEvents ++ (productEvents ++ []),
    ⟨.block .sqrt initial placement setup (.block .multiply code place product (.done out)),
      result, fun r h => (product_platform product r h).trans (square_platform setup r h)⟩⟩

theorem decision_platform {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay riscvInstructions base s decisionProgram events t)
    (r : Reg) (h : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r :=
  platform_block run (by intro r hr; rcases hr with rfl | rfl <;> decide +kernel) r h

theorem tail_platform {base : Addr} {s t : CPU} {events : List (List Access)} (ok : Bool)
    (run : Replay riscvInstructions base s (tailProgram ok) events t)
    (r : Reg) (h : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r :=
  platform_block run (by intro r hr; cases ok <;> rcases hr with rfl | rfl <;> decide +kernel) r h

structure AfterTail {base : Addr} (c : Invocation base) (s out : CPU) (events : List (List Access)) : Prop where
  path : Native base s events out
  value : SerialResult c out
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = s.reg r

theorem after_square {base : Addr} {c : Invocation base} {s t : CPU} (sq : Squared c s t) :
    ∃ out events, AfterTail c t out events := by
  obtain ⟨initial, placement⟩ := code_after c t sq.frame .sqrt
  have rights := wrapper_rights c placement
  obtain ⟨decisionEvents, decision⟩ := decision_replay sq initial rights
  have atTail := ready_tail sq
  obtain ⟨code, grant⟩ := decision.keeps_code initial rights
  obtain ⟨tailEvents, tail⟩ := tail_replay atTail code grant
  let out := finalState (chosen t) (accepted c.cpu)
  exact ⟨out, (decisionEvents ++ tailEvents) ++ [],
    ⟨.block .sqrt initial placement (decision.append tail) (.done out), serial_result atTail,
      fun r h => (tail_platform _ tail r h).trans (decision_platform decision r h)⟩⟩

end Crypto.BlsFpSqrt.RISCV64.Standard
